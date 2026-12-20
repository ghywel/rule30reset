// Build with swiftc -O -parse-as-library Plan.swift -o plan
// The plan describes preferred devices and workload estimates. It is not runtime profiling.
import Foundation
import CoreML

@available(macOS 14.4, *)
private func label(_ d: MLComputeDevice) -> String {
    switch d {
    case .cpu: return "CPU"
    case .gpu: return "GPU"
    case .neuralEngine: return "ANE"
    @unknown default: return "other"
    }
}

@available(macOS 14.4, *)
private func inspect(_ url: URL, cpuOnly: Bool) async throws {
    let temporary = url.pathExtension.lowercased() != "mlmodelc"
    let compiled = temporary ? try await MLModel.compileModel(at: url) : url
    defer { if temporary { try? FileManager.default.removeItem(at: compiled) } }
    let config = MLModelConfiguration()
    config.computeUnits = cpuOnly ? .cpuOnly : .cpuAndNeuralEngine
    let plan = try await MLComputePlan.load(contentsOf: compiled, configuration: config)
    var rows = [[String: Any]]()
    var counts = [String: Int]()
    var estimates = [String: Double]()
    var missing = 0

    func append(_ name: String, _ output: [String], _ op: String,
                _ usage: MLComputePlan.DeviceUsage?, _ weight: Double?) {
        let device = usage.map { label($0.preferred) } ?? "unknown"
        counts[device, default: 0] += 1
        if let weight = weight { estimates[device, default: 0] += weight }
        else { missing += 1 }
        rows.append(["location": name, "outputs": output, "operation": op,
                     "preferred": device,
                     "supported": usage?.supported.map(label).sorted() ?? [],
                     "estimated_weight": weight as Any? ?? NSNull()])
    }
    func block(_ body: MLModelStructure.Program.Block, _ path: String) {
        for (i, op) in body.operations.enumerated() {
            let name = path + "/\(i)"
            append(name, op.outputs.map(\.name), op.operatorName,
                   plan.deviceUsage(for: op), plan.estimatedCost(of: op)?.weight)
            for (j, sub) in op.blocks.enumerated() { block(sub, name + "/block\(j)") }
        }
    }
    func walk(_ structure: MLModelStructure, _ path: String) {
        switch structure {
        case .program(let program):
            for (name, fn) in program.functions.sorted(by: { $0.key < $1.key }) {
                block(fn.block, path + name)
            }
        case .neuralNetwork(let network):
            for layer in network.layers {
                append(path + layer.name, layer.outputNames, layer.type, plan.deviceUsage(for: layer), nil)
            }
        case .pipeline(let pipeline):
            for (name, sub) in zip(pipeline.subModelNames, pipeline.subModels) { walk(sub, path + name + "/") }
        default: break
        }
    }
    walk(plan.modelStructure, "")
    let summary: [String: Any] = [
        "configuration": cpuOnly ? "cpuOnly" : "cpuAndNeuralEngine",
        "available": MLModel.availableComputeDevices.map(label).sorted(),
        "preferred_counts": counts, "estimated_weight_by_preference": estimates,
        "operations_without_cost": missing, "operations": rows
    ]
    let data = try JSONSerialization.data(withJSONObject: summary, options: [.sortedKeys,.prettyPrinted,.withoutEscapingSlashes])
    print(String(decoding: data, as: UTF8.self))
}

@main
enum Plan {
    static func main() async {
        let args = CommandLine.arguments
        guard args.count == 2 || (args.count == 3 && args[2] == "--cpu") else {
            FileHandle.standardError.write(Data("Usage: plan MODEL.mlpackage|MODEL.mlmodel|MODEL.mlmodelc [--cpu]\n".utf8))
            exit(64)
        }
        guard #available(macOS 14.4, *) else {
            FileHandle.standardError.write(Data("MLComputePlan requires macOS 14.4 or later.\n".utf8))
            exit(69)
        }
        do { try await inspect(URL(fileURLWithPath: args[1]), cpuOnly: args.count == 3) }
        catch {
            FileHandle.standardError.write(Data("Plan failed: \(error)\n".utf8))
            exit(1)
        }
    }
}
