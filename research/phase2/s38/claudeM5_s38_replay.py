"""claudeM5: replay of S38's strip computations and the forced-flank test, with claudeM5_s38_strip.cpp.

Labels: 0/1 the site falls only on ticks of that parity; 2 a physical site with unrestricted falls; 3 a site that
falls on both parities arbitrarily late. --any is the screen "two eventually periodic columns", which the kit's
`Rule30FiniteConfigs.periodic_column_unique` excludes for any row with a leftmost black cell.
Usage: python3 -I claudeM5_s38_replay.py PATH_TO_BINARY > claudeM5-s38-replay.txt
(build: clang++ -O2 -std=c++17 -o BINARY claudeM5_s38_strip.cpp)
"""
import itertools, re, subprocess, sys

BIN = sys.argv[1]
CAL = "0000001000000010000000"   # the one 22-site calendar left by `unique_22_calendar`
SHORT = ("000120", "021000", "010020", "002010", "011121", "020010", "0200010", "0111121", "0111120",
         "01211111", "02000010", "02101110", "000000210", "021011110", "000020001", "0111111211",
         "0000200001", "0000021011", "02000000010", "01111121111", "000000200000")
FINAL = "000000200002"


def run(word, *opts):
    out = subprocess.run([BIN, word, "--any", *opts], capture_output=True, text=True, check=True).stdout
    return out.strip().split("\n")


def survivors(line):
    return int(re.search(r": (\d+) surviving", line).group(1))


def event(word):
    """In the event templates the 2 at index m is the designated mixed site; the last 2 of FINAL is free."""
    m = word.index("2")
    return word[:m] + "3" + word[m+1:]


def main():
    print("## 1. Replay of I367's event windows (designated site as 3)")
    for w in SHORT + (FINAL,):
        line = run(event(w))[-1]
        print(f"{w:>14}  {survivors(line)} surviving")
        assert survivors(line) == 0
    line = run(event(FINAL)[:-1])[-1]
    print(f"{FINAL[:-1]:>14}  {survivors(line)} surviving (I367: 112 without the last free cell)")

    print("\n## 2. Replay of the controls")
    for word, note in ((CAL + "30000", "I365: 530"), (CAL + "3000", "I367: 636")):
        print(word, run(word)[-1], f"({note})")
    print(CAL + "3000", run(CAL + "3000", "--east", "16")[-1], "(I367: 2,108)")
    print(CAL, [l for l in run(CAL, "--pad", "6") if l.startswith("total")][-1], "(I365: all splits of six)")

    print("\n## 3. The flanks of a 22-site gap")
    print("Sites 0..21 unmixed carry CAL. One in 23 makes -1 and 22 mixed; two in 27 adds one more in -5..-2")
    print("and one more in 23..26. Each of those four sites is 0, 1 or 3, with at least one 3.")
    flanks = ["".join(t) for t in itertools.product("013", repeat=4) if "3" in t]
    west = [x for x in flanks if survivors(run(x + "3" + CAL + "3")[-1])]
    east = [x for x in flanks if survivors(run("3" + CAL + "3" + x)[-1])]
    print(f"west labellings of -5..-2 surviving: {west} of {len(flanks)}")
    print(f"east labellings of 23..26 surviving: {east} of {len(flanks)}")
    print("Shortest calendar prefix that excludes each other west labelling (word = x + '3' + CAL[:k]):")
    need = {}
    for x in flanks:
        if x in west:
            continue
        need[x] = next(k for k in range(23) if survivors(run(x + "3" + CAL[:k])[-1]) == 0)
    print(" ", {k: sorted(x for x in need if need[x] == k) for k in sorted(set(need.values()))})
    print("Framed by the west survivor, then with added physical cells to the east:")
    alive = []
    for x in east:
        word = west[0] + "3" + CAL + "3" + x
        base = survivors(run(word)[-1])
        lines = run(word, "--east", "7")
        dead = next((int(re.search(r"east (\d+) width", l).group(1)) for l in lines[2:] if survivors(l) == 0), None)
        print(f"  {x}: {base} surviving at width 32;", "survives seven east cells" if dead is None
              else f"none after {dead} east cell(s)")
        if dead is None:
            alive.append(x)
    print("Survivors through every split of eight added cells, and twelve east cells:")
    for x in alive:
        word = west[0] + "3" + CAL + "3" + x
        tot = [l for l in run(word, "--pad", "8") if l.startswith("total")][-1]
        print(f"  {x}: {tot}; {run(word, '--east', '12')[-1].split(';')[0]}")
    word = "3" + CAL + "3000" + "3"
    print("I367's 26-site word with both neighbours mixed:", run(word, "--east", "16")[-1].split(";")[0])


if __name__ == "__main__":
    main()
