# How many matches can precede the shortest break?

Drive the eastern half of Rule 30 with 0111, starting white. Read site +1 before each block of four ticks. A 28-sample window matches if it is white or a rotation of [Condrey’s five-hit word](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md) `1001001000000000101000000000`.

Consider two matching windows starting at local dates 0 and 15 with fourteen failed starts between. S54 gives the two possible phase pairs, counting left rotations from the start of each window. Their 13-sample overlap fixes a 43-sample record. Extend the first pattern backwards by m samples and the second forwards by m. One extra sample on a side means one extra matching start there.

| Eastern row | Phases | Largest m | Consecutive matches on each side attained | First impossible left extension |
|---|---|---:|---:|---:|
| In A | 18, 17 | 0 | 1 | 1 |
| In A | 2, 5 | 1 | 2 | 2 |
| Unrestricted | 18, 17 | 2 | 3 | 3 |
| Unrestricted | 2, 5 | 3 | 4 | 4 |

The final column holds **even without extending to the right**. Every longer left extension contains the excluded word, and an occurrence at any later sample gives a new driven initial row there. Thus five consecutive matching starts cannot lead into a fourteen-failure break between matches on any driven east. In A even three consecutive matches suffice to rule it out. No bound on a right extension alone is asserted.

[Unrestricted witnesses](unrestricted.txt) and [witnesses in A](component.txt) give the attaining initial rows as integers with site +1 at bit zero. Each starts at the earliest sample, date −m. The programs verify every sample, every window decision and all six slips by iterating the actual row. These are externally driven examples. No single-seed ancestry is claimed.

## Why the exclusions are exhaustive

For a prescribed word of n samples set T = 4(n−1). Encode the first T+w sites initially, shortening by one site at each tick to end with w sites. Each child is forced by all eight entries of the Rule 30 truth table, with the left boundary fixed at site 0. Unit clauses fix the required readings. The cone is exact for finite or infinite initial rows because no later test can depend on a site outside it. For unrestricted rows w = 1.

For the component test w = 20. Compute A by forward and reverse reachability from 825650 in the graph of 20-site prefixes under all sixteen four-bit extensions. The program checks the membership decision diagram on every one of the 2²⁰ prefixes. Requiring A at both ends forces it throughout, since the actual trajectory is a path and A is a strongly connected component.

Run these commands from this directory with Python, NumPy, CaDiCaL, lrat-check and cake_lpr on the path.

```sh
python3 -I -B unrestricted.py
python3 -I -B component.py
```

For each exclusion both checkers independently verify CaDiCaL's LRAT proof of unsatisfiability. The scripts print SHA-256 hashes of the formulas and proofs and discard the temporary files. Proof hashes can depend on solver version. These are external checks. The translation from the spacetime cone to clauses is given in the scripts.
