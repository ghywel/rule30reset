# Reproduction and scope

Use this directory as the working directory and choose fresh output paths.
The compiled kit checkout needs its Lean build and git object fc680a6.
The session used Lean 4.35.0 and checkout 056463a with the original S49
source isolated by the earlier replay scripts. Kit main was 95a302d.

```sh
bash verify.sh BUILT_KIT_CHECKOUT NEW_LEAN_OUTPUT
sh ../predictor/reproduce.sh NEW_M305_DATA
bash rerun.sh NEW_M305_DATA | diff -u exact.txt -
python3 -B eight.py NEW_M305_DATA/seed20.cols
bash ten.sh NEW_TEN_OUTPUT
python3 -B frequency.py | diff -u frequency.txt -
python3 -B calendar.py | diff -u calendar.txt -
```

Use C++17 and Python 3.9 or later, with assertions enabled. ten.sh also
accepts an existing full data file as an optional second argument and
checks both its digest and the M304 prefix. Large inputs and generated
tables stay outside git.

## Lean

The fresh [replay](verify.sh) passed with warnings as errors, leanchecker
and the kit partial check. All headlines passed with no new axioms.
The two deliberately absent ancestor headlines failed as intended.

| Module | Headlines | Replayed constants | Scope |
|---|---:|---:|---|
| M305 Predictor | 10 | 80 | Predictor existence and consequences |
| [Components](Components.lean) | 7 | 38 | Finite components, fixed visit and two witnesses |
| [Growing](Growing.lean) | 2 | 55 | Iteration to an infinite family |
| [Exclusion](Exclusion.lean) | 6 | 20 | Immediate rejection, inheritance, forced steps and shorter histories |
| [Interval](Interval.lean) | 4 | 53 | Exact white interval and its two outer readings |
| [Shift](Shift.lean) | 3 | 19 | Earlier contact at the same marker within one return gap |

The inference rules are formal. The large enumerations, sensor tables,
density inequalities and their applications are separate evidence. No
kernel claim is made for millions of simulated ticks.

## Independent checks

* M305's census and two controls reproduced byte for byte.
  [A forward fold](exact.cpp) corrects the marker counts using whole
  histories only. [A direct check](eight.py) tests every pair in the
  56-member silent set, the two quartets and all length-eight words.
* [The new seed sweep](ten.md) used a tiled bit-packed kernel and
  regenerated the full data from scratch. The first million-tick digest
  agrees with M304's independently generated columns. [cover.cpp](cover.cpp)
  enumerates driven eastern histories. [direct.cpp](direct.cpp) separately
  classifies all 21-site rows and checks the four exceptional starts.
  [pair.cpp](pair.cpp) exhausts the 25-site comparison against the
  generated witness catalogue. [frontier.py](frontier.py) tracks
  eastern completions of the remaining eleven-step markers. [rows.cpp](rows.cpp)
  cross-checks their preimages on every 23-site input.
* [frequency.py](frequency.py) checks small recurrent graphs and a
  cyclic inequality on 4,465,338 oriented markers. The proof in
  [frequency.md](frequency.md) is by hand, independent of those tests.
* [calendar.py](calendar.py) verifies 108,164 shifts including 285
  nontrivial moves, 6,400 unrestricted families and 24,584 binary tests.
  The finite iteration and the infinite density arguments are hand proofs.
