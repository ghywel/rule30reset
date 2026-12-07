import ForestTrace

/-! Short checked segments keep the memory used by each kernel reduction bounded.
The intermediate values are witnesses. Each segment is replayed from the previous one. -/
namespace M269.Trace
open M269.Physical32
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem older0 : trace covered 92352 0 = ⟨0,0,true⟩ := rfl
private theorem older1 : trace covered 92352 2048 = ⟨2048,841,true⟩ :=
  extend_trace (n := 2048) older0 (by decide +kernel)
private theorem older2 : trace covered 92352 4096 = ⟨4096,1685,true⟩ :=
  extend_trace (n := 2048) older1 (by decide +kernel)
private theorem older3 : trace covered 92352 6144 = ⟨6144,2561,true⟩ :=
  extend_trace (n := 2048) older2 (by decide +kernel)
private theorem older4 : trace covered 92352 8192 = ⟨8192,3416,true⟩ :=
  extend_trace (n := 2048) older3 (by decide +kernel)
private theorem older5 : trace covered 92352 10240 = ⟨10240,4293,true⟩ :=
  extend_trace (n := 2048) older4 (by decide +kernel)
private theorem older6 : trace covered 92352 12288 = ⟨12288,5164,true⟩ :=
  extend_trace (n := 2048) older5 (by decide +kernel)
private theorem older7 : trace covered 92352 14336 = ⟨14336,6025,true⟩ :=
  extend_trace (n := 2048) older6 (by decide +kernel)
private theorem older8 : trace covered 92352 16384 = ⟨16384,6877,true⟩ :=
  extend_trace (n := 2048) older7 (by decide +kernel)
private theorem older9 : trace covered 92352 18432 = ⟨18432,7729,true⟩ :=
  extend_trace (n := 2048) older8 (by decide +kernel)
private theorem older10 : trace covered 92352 20480 = ⟨20480,8586,true⟩ :=
  extend_trace (n := 2048) older9 (by decide +kernel)
private theorem older11 : trace covered 92352 22528 = ⟨22528,9434,true⟩ :=
  extend_trace (n := 2048) older10 (by decide +kernel)
private theorem older12 : trace covered 92352 24576 = ⟨24576,10276,true⟩ :=
  extend_trace (n := 2048) older11 (by decide +kernel)
private theorem older13 : trace covered 92352 26624 = ⟨26624,11145,true⟩ :=
  extend_trace (n := 2048) older12 (by decide +kernel)
private theorem older14 : trace covered 92352 28672 = ⟨28672,11969,true⟩ :=
  extend_trace (n := 2048) older13 (by decide +kernel)
private theorem older15 : trace covered 92352 30720 = ⟨30720,12810,true⟩ :=
  extend_trace (n := 2048) older14 (by decide +kernel)
private theorem older16 : trace covered 92352 32768 = ⟨32768,13698,true⟩ :=
  extend_trace (n := 2048) older15 (by decide +kernel)
private theorem older17 : trace covered 92352 34816 = ⟨34816,14538,true⟩ :=
  extend_trace (n := 2048) older16 (by decide +kernel)
private theorem older18 : trace covered 92352 36864 = ⟨36864,15413,true⟩ :=
  extend_trace (n := 2048) older17 (by decide +kernel)
private theorem older19 : trace covered 92352 38912 = ⟨38912,16285,true⟩ :=
  extend_trace (n := 2048) older18 (by decide +kernel)
private theorem older20 : trace covered 92352 40960 = ⟨40960,17150,true⟩ :=
  extend_trace (n := 2048) older19 (by decide +kernel)
private theorem older21 : trace covered 92352 43008 = ⟨43008,17977,true⟩ :=
  extend_trace (n := 2048) older20 (by decide +kernel)
private theorem older22 : trace covered 92352 45056 = ⟨45056,18815,true⟩ :=
  extend_trace (n := 2048) older21 (by decide +kernel)
private theorem older23 : trace covered 92352 47104 = ⟨47104,19660,true⟩ :=
  extend_trace (n := 2048) older22 (by decide +kernel)
private theorem older24 : trace covered 92352 49152 = ⟨49152,20532,true⟩ :=
  extend_trace (n := 2048) older23 (by decide +kernel)
private theorem older25 : trace covered 92352 51200 = ⟨51200,21369,true⟩ :=
  extend_trace (n := 2048) older24 (by decide +kernel)
private theorem older26 : trace covered 92352 53248 = ⟨53248,22200,true⟩ :=
  extend_trace (n := 2048) older25 (by decide +kernel)
private theorem older27 : trace covered 92352 55296 = ⟨55296,23059,true⟩ :=
  extend_trace (n := 2048) older26 (by decide +kernel)
private theorem older28 : trace covered 92352 57344 = ⟨57344,23928,true⟩ :=
  extend_trace (n := 2048) older27 (by decide +kernel)
private theorem older29 : trace covered 92352 59392 = ⟨59392,24796,true⟩ :=
  extend_trace (n := 2048) older28 (by decide +kernel)
private theorem older30 : trace covered 92352 61440 = ⟨61440,25675,true⟩ :=
  extend_trace (n := 2048) older29 (by decide +kernel)
theorem older_previous : trace covered 92352 62577 = ⟨62577,26177,true⟩ :=
  extend_trace (n := 1137) older30 (by decide +kernel)
theorem older_trace : trace covered 92352 62578 = ⟨62578,26178,true⟩ :=
  extend_trace (n := 1) older_previous (by decide +kernel)

private theorem younger0 : trace covered 92353 0 = ⟨0,0,true⟩ := rfl
private theorem younger1 : trace covered 92353 2048 = ⟨2048,862,true⟩ :=
  extend_trace (n := 2048) younger0 (by decide +kernel)
private theorem younger2 : trace covered 92353 4096 = ⟨4096,1708,true⟩ :=
  extend_trace (n := 2048) younger1 (by decide +kernel)
private theorem younger3 : trace covered 92353 6144 = ⟨6144,2583,true⟩ :=
  extend_trace (n := 2048) younger2 (by decide +kernel)
private theorem younger4 : trace covered 92353 8192 = ⟨8192,3438,true⟩ :=
  extend_trace (n := 2048) younger3 (by decide +kernel)
private theorem younger5 : trace covered 92353 10240 = ⟨10240,4313,true⟩ :=
  extend_trace (n := 2048) younger4 (by decide +kernel)
private theorem younger6 : trace covered 92353 12288 = ⟨12288,5184,true⟩ :=
  extend_trace (n := 2048) younger5 (by decide +kernel)
private theorem younger7 : trace covered 92353 14336 = ⟨14336,6048,true⟩ :=
  extend_trace (n := 2048) younger6 (by decide +kernel)
private theorem younger8 : trace covered 92353 16384 = ⟨16384,6898,true⟩ :=
  extend_trace (n := 2048) younger7 (by decide +kernel)
private theorem younger9 : trace covered 92353 18432 = ⟨18432,7748,true⟩ :=
  extend_trace (n := 2048) younger8 (by decide +kernel)
private theorem younger10 : trace covered 92353 20480 = ⟨20480,8609,true⟩ :=
  extend_trace (n := 2048) younger9 (by decide +kernel)
private theorem younger11 : trace covered 92353 22528 = ⟨22528,9456,true⟩ :=
  extend_trace (n := 2048) younger10 (by decide +kernel)
private theorem younger12 : trace covered 92353 24576 = ⟨24576,10298,true⟩ :=
  extend_trace (n := 2048) younger11 (by decide +kernel)
private theorem younger13 : trace covered 92353 26624 = ⟨26624,11166,true⟩ :=
  extend_trace (n := 2048) younger12 (by decide +kernel)
private theorem younger14 : trace covered 92353 28672 = ⟨28672,11989,true⟩ :=
  extend_trace (n := 2048) younger13 (by decide +kernel)
private theorem younger15 : trace covered 92353 30720 = ⟨30720,12832,true⟩ :=
  extend_trace (n := 2048) younger14 (by decide +kernel)
private theorem younger16 : trace covered 92353 32768 = ⟨32768,13718,true⟩ :=
  extend_trace (n := 2048) younger15 (by decide +kernel)
private theorem younger17 : trace covered 92353 34816 = ⟨34816,14558,true⟩ :=
  extend_trace (n := 2048) younger16 (by decide +kernel)
private theorem younger18 : trace covered 92353 36864 = ⟨36864,15435,true⟩ :=
  extend_trace (n := 2048) younger17 (by decide +kernel)
private theorem younger19 : trace covered 92353 38912 = ⟨38912,16305,true⟩ :=
  extend_trace (n := 2048) younger18 (by decide +kernel)
private theorem younger20 : trace covered 92353 40960 = ⟨40960,17173,true⟩ :=
  extend_trace (n := 2048) younger19 (by decide +kernel)
private theorem younger21 : trace covered 92353 43008 = ⟨43008,17999,true⟩ :=
  extend_trace (n := 2048) younger20 (by decide +kernel)
private theorem younger22 : trace covered 92353 45056 = ⟨45056,18836,true⟩ :=
  extend_trace (n := 2048) younger21 (by decide +kernel)
private theorem younger23 : trace covered 92353 47104 = ⟨47104,19683,true⟩ :=
  extend_trace (n := 2048) younger22 (by decide +kernel)
private theorem younger24 : trace covered 92353 49152 = ⟨49152,20551,true⟩ :=
  extend_trace (n := 2048) younger23 (by decide +kernel)
private theorem younger25 : trace covered 92353 51200 = ⟨51200,21390,true⟩ :=
  extend_trace (n := 2048) younger24 (by decide +kernel)
private theorem younger26 : trace covered 92353 53248 = ⟨53248,22219,true⟩ :=
  extend_trace (n := 2048) younger25 (by decide +kernel)
private theorem younger27 : trace covered 92353 55296 = ⟨55296,23083,true⟩ :=
  extend_trace (n := 2048) younger26 (by decide +kernel)
private theorem younger28 : trace covered 92353 57344 = ⟨57344,23949,true⟩ :=
  extend_trace (n := 2048) younger27 (by decide +kernel)
private theorem younger29 : trace covered 92353 59392 = ⟨59392,24818,true⟩ :=
  extend_trace (n := 2048) younger28 (by decide +kernel)
private theorem younger30 : trace covered 92353 61440 = ⟨61440,25698,true⟩ :=
  extend_trace (n := 2048) younger29 (by decide +kernel)
theorem younger_previous : trace covered 92353 62578 = ⟨62578,26177,true⟩ :=
  extend_trace (n := 1138) younger30 (by decide +kernel)
theorem younger_trace : trace covered 92353 62579 = ⟨62579,26177,true⟩ :=
  extend_trace (n := 1) younger_previous (by decide +kernel)

end M269.Trace
