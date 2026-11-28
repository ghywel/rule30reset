"""Generate the two ranked physical extensions behind the 23-column parity theorem.

Run with an explicit output path, e.g.
  py physical_cert_data.py PhysicalCertificateData.lean
Each half certificate is replayed against Rule 30. Lean independently verifies the
coverage of the enumerated halves and checks every full-width physical successor.
"""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
from claudeM5_two_certs import bits, ev_final, lag_records, lean_ev, lean_list, pack, perms_of, permit
from survivor_joint_replay import edges_for



@lru_cache(None)
def live_part(word):
    certificate = ev_final(word)
    items = [i for i, live in enumerate(certificate["live"]) if live]
    index = dict(zip(items, range(len(items))))
    return certificate, items, index


def half_term(word, name):
    certificate, items, index = live_part(word)
    item_bits = len(word) + 1
    index_bits = bits(len(items) - 1)
    indices = [index.get(i, 0) for i in range(certificate["size"])]
    return (lean_ev(name + "Ev", certificate).replace("def ", "private def ", 1) + "\n"
            + f"private def {name} : LiveHalf := ⟨{len(word)}, {name}Ev, {len(items)}, "
            + f"{item_bits}, {hex(pack(items, item_bits))}, {index_bits}, {hex(pack(indices, index_bits))}⟩")


def pages(name, records, record_width):
    leaf_ids = {}
    defs = []
    pages = []
    for start in range(0, len(records), 256):
        word = pack(records[start:start + 256], record_width)
        if word not in leaf_ids:
            key = f"{name}p{len(leaf_ids)}"
            leaf_ids[word] = key
            defs.append(f"private def {key} : RankPages := .page {hex(word)}")
        pages.append(leaf_ids[word])

    def tree(parts):
        if len(parts) == 1:
            return parts[0]
        return f"(.fork {tree(parts[::2])} {tree(parts[1::2])})"

    power = 1 << (len(pages) - 1).bit_length()
    pages.extend([pages[0]] * (power - len(pages)))
    return defs, tree(pages)


def padded_graph(word, cut, extra):
    width = len(word)
    left, right = word[:cut], word[cut:]
    _, li, _ = live_part(left)
    _, ri, _ = live_part(right)
    nodes = []
    addresses = []
    for i, u in enumerate(li):
        phase, a = divmod(u, 1 << cut)
        for j, v in enumerate(ri):
            q, b = divmod(v, 1 << (width - cut))
            if phase != q:
                continue
            for z in range(1 << extra):
                nodes.append((phase, a + (b << cut) + (z << width)))
                addresses.append(((i * len(ri) + j) << extra) + z)
    extended = width + extra
    allowed = [permit(word, p) + (((1 << extra) - 1) << width) for p in (0, 1)]
    edges = edges_for(extended, nodes, allowed)
    rb, cb, values, classes = lag_records(edges, lambda i: nodes[i][1], extended)
    recs = [0] * (len(li) * len(ri) * (1 << extra))
    for idx, value in zip(addresses, values):
        recs[idx] = value
    return rb, cb, recs, classes, len(nodes)


def chunked_check(name, A, B, w, padding, count):
    """Split the kernel replay by west-side index to bound peak memory."""
    body = []
    fn = f"(checkWestIndex {A} {B} {name} {w} {padding})"
    def visit(start, length):
        ident = f"{name}Window{start}n{length}"
        if length <= max(1, 64 >> padding):
            proof = "by decide +kernel"
        else:
            split = length // 2
            left = visit(start, split)
            right = visit(start + split, length - split)
            proof = f"checkWindow_join (s:={start}) (a:={split}) (b:={length - split}) {left} {right}"
        body.append(f"private theorem {ident} : checkWindow {fn} {start} {length} = true := {proof}")
        return ident
    whole = visit(0, count)
    return body, f"(checkPadding_of_window {whole})"


def build(output):
    header = """module

public import PhysicalCertificate

/-! Two certified extensions of the fifteen-cell calendar with a single central phase change. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FallParities

set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    out = [header]
    halves = {}
    for last, padding, suffix in ((0, 5, "zero"), (1, 1, "one")):
        word = tuple([0] * 7 + [1] + [0] * 7 + [last])
        cut = 10
        name = f"pad_{suffix}"
        left, right = word[:cut], word[cut:]
        for part in (left, right):
            if part not in halves:
                part_name = f"half{len(halves)}"
                halves[part] = part_name
                out.append(half_term(part, part_name))
                out.append(f"private theorem {part_name}Valid : checkEv {len(part)} 2 {part_name}.ev = true := by decide +kernel")
                out.append(f"private theorem {part_name}Covered : {part_name}.cover = true := by decide +kernel")
        rb, cb, recs, classes, count = padded_graph(word, cut, padding)
        defs, tree = pages(name, recs, rb + cb + 5)
        out.extend(defs)
        out.append(f"private def {name} : PadCert := ⟨{lean_list(word)}, {hex(perms_of(word))}, "
                   + f"{rb}, {cb}, {tree}, {hex(classes)}⟩")
        A, B = halves[left], halves[right]
        chunks, checked = chunked_check(name, A, B, 16, padding, len(live_part(left)[1]))
        out.extend(chunks)
        out.append(f"theorem physical16_{suffix} : PaddedPair 16 {padding} {lean_list(word)} :=\n"
                   + f"  padded_pair (A:={A}) (B:={B}) (C:={name}) rfl rfl rfl (by decide +kernel)\n"
                   + f"    {A}Valid {B}Valid {A}Covered {B}Covered {checked}")
        print(suffix, "".join(map(str, word)), padding, count, len(recs), len(defs), flush=True)
    out.append("end Ruliology.CellularAutomata.Rule30FallParities\n")
    output.write_text("\n\n".join(out), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    build(Path(sys.argv[1]))
