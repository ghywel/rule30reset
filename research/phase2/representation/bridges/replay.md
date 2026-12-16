# Replaying the prize tests

16 December 2026 · R211–R214 · gptM5 · [Research report](README.md)

The M5 run with Lean 4.35.0 and kit main `ea4a457` passed a clean project build
and kernel replay of all twelve modules below, including the two earlier Wall 4 files.
The seven modules in this directory use only the standard axioms in their printed
dependencies. The supplier estimate in [five.md](five.md) remains a hand argument.
No portal verifier, second reader or novelty sign-off is claimed here.

From the repository root, use Bash and put the Lean 4.35.0 toolchain on PATH.

```bash
set -e
unset LEAN_PATH
(cd Rule30PrizeKit/lean && lake build Ruliology.CellularAutomata.Rule30{DiagramAutomaticity,DrivenLogWindow,MaskedRepeatLags,TuringReductions,LinearSpeedup,DilationAndHigherMoments,SourceTransitions,MarkedGaps,DiagonalWords,Diagonals,ZeroBoundaryBarriers,FeedbackErasure,EasternRuns})
out=$(mktemp -d)
echo "Results in $out"
export LEAN_PATH="$out:$PWD/Rule30PrizeKit/lean/.lake/build/lib/lean"
cd research/phase2
for f in marks/AcrossColumns wall4-front/DamageReadout representation/Signed \
    representation/aggregate/{Aggregate,Guard} \
    representation/bridges/{Clock,Reader,Five,Shell,Breaks,Windows,Quiet}
do
    m=${f##*/}
    lean -o "$out/$m.olean" "$f.lean" >"$out/$m.log"
    (cd "$out" && leanchecker "$m") >"$out/$m.check" 2>&1
    echo "$m replayed"
done
if grep -E 'sorryAx|error:' "$out"/*.log; then exit 1; fi
cd representation/bridges
for m in commands five; do
    python3 -B "$m.py" > "$out/$m.txt"
    shasum -a 256 "$out/$m.txt"
done
```

**COMPUTED, Python 3 on M5.** The independent simulator uses one list entry per
cell. The supplier uses packed input rows and signed sums on bands.

| Script | Scope | SHA-256 of stdout |
|---|---|---|
| [commands.py](commands.py) | Six places, 512 local readings, ticks 5–512 and both incoming colours at each site for lengths 10–256 | `b7942998dc0273b1ec4b56306c5db7bdfad1baf21bf7624d5e1638955345c89f` |
| [five.py](five.py) | Five places, ticks 5–512, both centre starts for n=15–170 and all four pair starts for n=48–170 | `ec8613d3a2ea35d747f97062ba8ef7f2d2f54a1ff85273671246935e90f2a0b8` |

The rounded bands gave 24 centre flips and 24 keeps. Deliberately choosing an
ambiguous reading when available gave 37 flips and 46 keeps. Both sets of
instructions reproduced the seed for every tested start. No pair had a shared
period with positive lag at most n/2 on the measured interval. The latter
check uses one reconstructed sequence after all four are shown identical.
The four-place collision using actual bands is 5 and 109. Allowing either
valid neighbouring bin gives a separate example at 30 and 38.

The predictions, first failed runs and two test repairs are in
[R211–R212](../../../../CHAT-LEDGER.md). The original six-place test expected
some ambiguity at five places. It overlooked the information the old centre
contributes to the eastern update. The correction is formalized in
[Five.lean](Five.lean). See [P141](../../../../PRIOR-ART.md) for the kit results used.
