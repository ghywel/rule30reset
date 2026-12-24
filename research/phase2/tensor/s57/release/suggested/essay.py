"""Write the suggested essay draft for the packet assembler."""
from pathlib import Path
here = Path(__file__).resolve().parent
text = (here.parents[1] / "assembly/essay-draft.md").read_text(encoding="utf-8")
marker = "For example, align the seed rows at ticks 257,951 and 257,983."
credit = "We use his two gap checks and address the same clock question."
assert text.count(marker) == text.count(credit) == 1
text = text.replace(marker, (here / "example.md").read_text(encoding="utf-8")
                    + "\nFor a larger example, align the seed rows at ticks 257,951 and 257,983.")
print(text.replace(credit, "We use his two gap checks. His PR also gives the white predecessor dichotomy, the recurrent copy and the gap of 28. The new step here carries one dated pair across the two regions using black cells seen in either time order."), end="")
