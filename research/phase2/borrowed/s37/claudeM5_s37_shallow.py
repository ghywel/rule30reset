"""claudeM5: make the single-spike proof pass LeanLink's in-process kernel check (the portal notebook's KernelCheck).

That check runs the kernel on a thread stack of about 8 MB, where the command-line kernel has more. Two proofs
evaluate a lazily accumulated chain of more than 14,000 Rule 30 steps and overflow it ("deep recursion detected"):
  * `certified17`, whose `walk` field drives the offset-17 checkpoint tape for 14,336 ticks per segment;
  * `SevenSpacedCutoffs.added_literal_failure`, which evaluates `strip (2^17) 30 (join 2635)`, 18,430 ticks from 0.
A replay harness (claudeM5_deep_scan.lean), calibrated against LeanLink on a test of the same step shape (7,168 steps
pass, 14,336 fail), found no other declaration of the module rejected at that stack. This script changes only those:
  1. The offset-17 tape is re-cut into 2,048 segments of 3,584 ticks instead of 512 of 14,336. It is the same tape
     of 7,340,032 ticks, and its stride is still a multiple of 28, so every lemma applies unchanged. The script first
     regenerates the existing line at stride 14,336 and requires it to match the source byte for byte. In the
     generator's terms (seven_spike_g_cert.py) the stride stops doubling at 3,584 ticks.
  2. `added_literal_failure` keeps its statement and its name, `SevenSpacedCutoffs.added_literal_failure`. It moves
     from the end of SevenSpacedCutoffs to the end of SevenSpikeGCertificates, where its strip is read from the
     tape (`atTime_sound`, `project`), as `witness_join` already does: at most 3,583 steps from a stored checkpoint.
     Nothing uses it, and it is not a headline.
Writes S37_DIR/SevenSpacedCutoffs.lean and S37_DIR/SevenSpikeGCertificates.lean from the research modules.
Usage: python3 -I claudeM5_s37_shallow.py BORROWED_DIR S37_DIR
"""
import pathlib, sys

FEED = (0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 1, 2, 1, 3, 1, 3, 0, 0, 3, 1, 2, 2, 2, 3, 0, 1, 2, 3)

def tape(k, end, stride):
    count = end // stride
    state = (2**k << 2) | FEED[0]
    states = [state]
    mask = (2**44 - 1) << 2
    for t in range(1, end + 1):
        state = (state ^ ((state << 1) | (state << 2))) & mask | FEED[t % 28]
        if t % stride == 0:
            states.append(state)
    data = sum(x << (48*i) for i, x in enumerate(states))
    return f"private def tape{k} : Tape := ⟨2^{k},{stride},{count},{hex(data)}⟩"

OLD_PROOF = '''theorem added_literal_failure : FirstFailure (gstep (tr Certificates.seed2635)) 18475 ∧
    FirstFailure (pinned Certificates.seed2635) 18475 := by
  have last : gstep (tr (Suffix.row 2635 (2^17))) 18475 = false := by
    change gstep (tr (Suffix.row 2635 (2^17))) (cut 2635+29) = false
    rw [localG_sound 2635 (2^17) 30 29 (by decide) (by decide)]
    decide +kernel
  rw [←added_literal.1] at last
  have h : FirstFailure (gstep (tr Certificates.seed2635)) 18475 := ⟨last, Certificates.counterexample2635.1⟩
  exact ⟨h,pinned_of_G (by decide) h⟩

'''

NEW_BLOCK = '''end SevenSpikeGCertificates

namespace SevenSpacedCutoffs
open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass
open SevenSpikeGReplay SevenSpikeGCertificates

/-- Galindo's 2,635-spike literal row with one added cell first fails both tests at 18,475. Its strip is read
from the offset-17 tape, so that the kernel never runs more than one tape segment. -/
theorem added_literal_failure : FirstFailure (gstep (tr Certificates.seed2635)) 18475 ∧
    FirstFailure (pinned Certificates.seed2635) 18475 := by
  have last : gstep (tr (Suffix.row 2635 (2^17))) 18475 = false := by
    change gstep (tr (Suffix.row 2635 (2^17))) (cut 2635+29) = false
    rw [localG_sound 2635 (2^17) 30 29 (by decide) (by decide)]
    have h := atTime_sound tape17 certified17 (join 2635) (by decide +kernel)
    change tape17.atTime (join 2635) = strip (2^17) 44 (join 2635) at h
    rw [window, project _ _ _ (by decide : 30≤44), ←h]
    decide +kernel
  rw [←added_literal.1] at last
  have h : FirstFailure (gstep (tr Certificates.seed2635)) 18475 := ⟨last, Certificates.counterexample2635.1⟩
  exact ⟨h,pinned_of_G (by decide) h⟩

end SevenSpacedCutoffs
'''

def main():
    src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    cut = (src / 'SevenSpacedCutoffs.lean').read_text(encoding='utf-8')
    assert cut.count(OLD_PROOF) == 1
    (out / 'SevenSpacedCutoffs.lean').write_text(cut.replace(OLD_PROOF, ''), encoding='utf-8', newline='\n')
    text = (src / 'SevenSpikeGCertificates.lean').read_text(encoding='utf-8')
    lines = text.split('\n')
    old = [i for i, l in enumerate(lines) if l.startswith('private def tape17 : Tape := ')]
    assert len(old) == 1
    end = 14336 * 512
    assert tape(17, end, 14336) == lines[old[0]], 'the existing tape does not regenerate'
    assert 3584 % 28 == 0 and end % 3584 == 0
    lines[old[0]] = tape(17, end, 3584)
    text = '\n'.join(lines)
    assert text.count('end SevenSpikeGCertificates') == 1 and text.rstrip('\n').endswith('end SevenSpikeGCertificates')
    text = text.rstrip('\n')[:-len('end SevenSpikeGCertificates')] + NEW_BLOCK
    (out / 'SevenSpikeGCertificates.lean').write_text(text, encoding='utf-8', newline='\n')
    print('tape17 regenerated exactly at stride 14336, written at stride 3584 (', end // 3584,
          'segments); added_literal_failure moved after the tape')

if __name__ == '__main__':
    main()
