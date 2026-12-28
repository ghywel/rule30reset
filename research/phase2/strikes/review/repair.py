"""Adapt K154's generated source to the full verifier root. Never edits the proposal."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
S68 = HERE.parent / 's68'


def repair(source):
    for old, new in [
        ('by_cases gt : j<i', 'by_cases gt : j < i'),
        ('simp only [d,law.1]', 'exact law.1 (t + 2^0)'),
        ('unfold next Touch; split <;> simp <;> omega', 'unfold next Touch; split <;> simp'),
        ('rw [this]; exact Nat.le_refl _', 'rw [this]'),
        ('simp only at * <;> first | omega | contradiction', 'simp only at * <;> omega'),
        ('rw [e]; exact Int.le_refl _', 'rw [e]'),
    ]:
        if source.count(old) != 1:
            raise ValueError(f'Expected one occurrence of {old!r}')
        source = source.replace(old, new)
    return source


if __name__ == '__main__':
    sys.stdout.write(repair((S68 / 'Rule30Submission.lean').read_text()))
