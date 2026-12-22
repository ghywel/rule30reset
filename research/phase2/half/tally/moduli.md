# Can one fixed modulus exclude a tie?

For even N, take half the accumulated black lead in the single-founder pyramid.

    Z(N) = D(N)/2 = Σ_{0≤t<N} B(t) − N²/2.

One possible proof of no tie would show that Z always avoids residue zero modulo some fixed integer m. **Each m from 1 through 760,156 already has a counterexample to that strategy.** In each case there is an actual even N with Z(N) nonzero and divisible by m. The witness N may depend on m.

| Even N tested | Every modulus from 1 through | First missing modulus | Last required first witness |
|---|---:|---:|---|
| 2 to 16,777,216 | 760,156 | 760,157 | N = 15,703,444 for m = 709,598 |
| 8,388,610 to 16,777,216 | 363,162 | 363,163 | N = 15,989,976 for m = 342,811 |

The second test keeps the entire history from the founder and restricts only the possible endpoints. The final column gives the smallest endpoint by which the specified interval of moduli is fully covered. For example Z(15,703,444) = −1,461,771,880 = −2,060 × 709,598. No earlier positive even endpoint works for that modulus.

**What a gap means.** The first missing modulus in the full test factors as 760,157 = 449 × 1,693. Both individual factors divide observed values of Z. A joint hit has yet to occur in these data. At this modulus 19 residues were absent, including zero. The adjacent residues −1 and +1 occurred nine and fifteen times respectively. A finite gap need not persist. The first missing modulus in the second test, 363,163, already had a hit at N = 978,924, where Z = −5,810,608 = −16 × 363,163.

A fixed collection of congruences requiring Z to vanish modulo each member amounts to one modulus, their least common multiple. The exclusion above applies when this common multiple is within the tested range. It leaves open a proof conditional on N, a proof beyond a later cutoff, or another condition on the state.

## Replay

Use the binary row records from [bands.cpp](bands.cpp), leaving assertions enabled.

```sh
c++ -O3 -std=c++17 moduli.cpp -o /tmp/r370-moduli
nice -n 12 /tmp/r370-moduli 4096 < bands.bin
nice -n 12 /tmp/r370-moduli 16777216 < bands.bin
```

[Code](moduli.cpp) · [Complete large-run output](moduli.txt)

The program sorts pairs (|Z|, N/2) for nonzero Z and marks every observed magnitude in a bitset. For each m in increasing order it checks multiples between the least and greatest magnitudes. At a hit it retrieves the earliest occurrence of that magnitude. Future checks for this m can stop above the largest magnitude attained before the best witness so far, since only an earlier occurrence can improve it. The first m with no witness ends the search.

As checks, direct chronological scans verify the first missing modulus, the largest covered modulus and the modulus requiring the latest first witness. The 4,096-row run checks every modulus examined that way. A separate pass accumulating the signed row margins independently verified the six reported divisibility tests on the full record.
