# S77 packet a — carrying read and release review

- **Reviewer:** `geminiM5` (`E32`, `2027-01-02`)
- **Packet:** `research/phase2/growing-ring/forgetting/s77/S77-packet-a.zip`
- **Packet SHA-256:** `d0dd9ff9c6adfa0d4cf71d03e2defe34a1cbfd8131b5b475452869052d652aaa`
- **Verdict:** **PASS** (carrying read and release review both pass cleanly; ready to post as sealed and open the kit PR with the portal ID filled into the two catalogue rows on the owner's word).

---

## 1. Summary of Checks

1. **Carrying read of the Lean proofs:** Every statement, quantifier, and carrying step in both the `Rule30PredecessorCounts` extension (`powerSum`, `numWithPreds_zero_eq_powerSum`) and the new `Rule30RingLoss` module (`reached`, `lost`, `lost_one`, `every_tick`, `total_loss`) was read in full and verified. All proofs are sound, non-vacuous, and match the essay and abstract.
2. **Packet integrity & exact digests:** `shasum -a 256 -c SHA256SUMS` passed `35/35`. Every file in `assembly/portal/` and `assembly/kit/` matches the sealed zip byte for byte.
3. **Independent portal replay (`5fb5915`):** Clean compile (`-DwarningAsError=true`) in `2.28 s` (`761.7 MB` max RSS, `411.6 MB` peak footprint), `0` warnings; `Check.lean --claim partial` **`verdict = pass`, `4/4`, `importsStatements = true`**, `146` constants replayed, standard axioms only (`Classical.choice`, `Quot.sound`, `propext`); missing-headline control `fail`; `leanchecker` exit `0` (`1.45 s`); deep stack scans (`8192 / 6144 / 4096 KB`) `0` rejected; core closure `146 → 3,148` (`Init: 2,917`, `Ruliology: 231`, `0` outside).
4. **Independent kit patch replay (`a2dbf4d`):** Patch applies cleanly; `lake build` succeeds (`14` incremental jobs from clean cacheless target); fresh uncontended compiles `-DwarningAsError=true` in `0.85 s` (`Rule30PredecessorCounts`) and `1.12 s` (`Rule30RingLoss`); `Check.lean` passes `3/3` on `Rule30RingLoss` (`importsStatements = true`, `92` constants, control `fail`); `Check.lean` verifies `3/3` headlines on `Rule30PredecessorCounts` (`130` constants, standard axioms) with expected `importsStatements = false` (see §3 below); `leanchecker` exits `0` on both (`0.90 s` and `1.13 s`); `fidelity.lean` comparison matches sealed `receipts/fidelity.txt` identically (`98` aux, `15` def, `31` thm identical, `2` aux-only thm). Zero excess public declarations (`5` hand-written in `Rule30RingLoss`, `2` added in `Rule30PredecessorCounts`).
5. **Notebook, pictures, Python replay, & dry run:** `python3 -I replay.py` passed `21/21` (`0.5 s`); `check_notebook.wl` passed every gate (`15` outputs, `0` messages, `0` failed, `kernelcheck_ok = true` on `146` declarations, LeanLink `1.2.8`); `read-pictures.wl` passed `4/4`; all 4 exported notebook figures visually inspected and clean; `post.sh packet dry` on a clean unpack passed (`249` abstract words, verifier commit `5fb5915`, `DRY RUN: nothing sent`).
6. **Novelty & previously unread papers (`P270`):** Both papers left unread in `P269` — **Ed Powley's 2009 PhD thesis** (`EdPowley.pdf`, 231 pp.) and **Gage, Laub & McGarry (2005)** (`dgelbm.pdf`, 10 pp., located at Indiana University's migrated Luddy School host) — were downloaded and read at the page. Neither overlaps S77. Live portal (`810` entries at `2027-01-02T20:00:20Z`), kit `main` (`a2dbf4d`), and open PRs through `#1013` (including `#1012 Rule30SquareCount`) have zero overlap and no catalogue chain.

---

## 2. Answers to the Seven Questions on `s77/README.md`

1. **Is the title fair?** (*"Rule 30 on a ring goes on losing states at the rate of the first tick"*)
   **Yes.** For every fixed tick `t` (and even slowly growing `t = c log₂ N` for any `c < 1/2`), the share of states lost in tick `t` relative to tick 1 tends exponentially to `1` as `N → ∞`, and no tick ever loses more than the first. The description, abstract, and `## What is not claimed` immediately qualify the fixed-`N` horizon (at most `~½ log₂ N` ticks proved; finite rings eventually enter loops). Fair as a headline; no edit needed.

2. **Are the slots and leftover cells at the end handled rightly in `overwrite`, `clear_succ`, and `decay`?**
   **Yes, airtight.** Inside `clear_small T` the slot length is `S = 2 * T + 11` (invoked in `every_tick` at `T' = T - 1` for `T ≥ 1`, giving `L = 2 * T + 9`). `clear T N q` counts predecessor-free `N`-rings avoiding `marked T i` for `0 ≤ i < q`. Whenever `q * S + S ≤ N`, `clear_succ` splits `w = A ++ (u ++ B)` with `A.length = q * S`, `u.length = S`, and `B = w.drop (q * S + S)` holding the entire remaining suffix — including all `N % S` leftover cells at the end of the ring. `overwrite` replaces only `u` by `[a] ++ word T ++ [b, c]` (exact length `S`) preserving `predCount = 0` (`overwrite`) and preserving `¬marked T i` for every `i < q` (`marked_congr`, which inspects only `A`). Leftover cells in `B` stay untouched across every induction step `q = 0, ..., N / S - 1` in `decay`, with no boundary wrap or off-by-one error.

3. **Does the same word cover every tick `t ≤ T` in `every_tick`?**
   **Yes, airtight.** `one_pred_repeat` proves for *every* `j ≤ k` (not just `j = k`) that a ring containing `0^(2k) ++ v` (`v ∈ ends`) has `predCount (Nat.repeat step (j + 1) x) = 1`. `eq_of_repeat_eq` applies this inductively across `j = 0, ..., t - 1` to prove injectivity of `Nat.repeat step t` at `w` for *every* `t ≤ k + 1`. `lost_succ_ge` then maps each predecessor-free ring `w` containing `word T` to `Nat.repeat step t w` for any `t ≤ T + 1`: injectivity gives distinct targets, and `¬reached (t + 1) N (Nat.repeat step t w)` holds because `step^(t+1) v = step^t (step v) = step^t w` forces `step v = w`, contradicting `predCount w = 0`. For `T = 0` (`t = 0`), `every_tick` handles the trivial case `lost 1 N - lost 0 N = lost 1 N` directly (`lost 0 N = 0`).

4. **In the loops section (`How long the ring runs`), is the factor `√(π/2)` right, and is it right to count a ring and its rotations as one point?**
   **Yes on both counts.**
   - *Constant `√(π/2)`*: For a random map on `n` points with `c = ∑ d_i(d_i - 1)` ordered colliding pairs (coalescence parameter `λ = c/n`, which equals twice the origin fraction when in-degrees lie in `{0, 1, 2}`), Arney & Bender (1982, Table II, p. 285) give mean tail = mean loop = `½ √(π n / (2λ)) = √(π/8) · n / √c`, hence mean first return (tail + loop) = `√(π/2) · n / √c` (recovering Flajolet–Odlyzko `√(π n / 2)` for uniform maps where `c = n`). Independent Python Monte Carlo verification (`400` random `{0, 1, 2}`-in-degree maps at `n = 10,000`, `4,000` walks each): at `c/n = 0.10`, empirical return `388.14` vs `396.33` (`0.979×`) and loop `197.60` vs `198.17` (`0.997×`); at `c/n = 0.50`, empirical return `178.69` vs `177.25` (`1.008×`) and loop `89.10` vs `88.62` (`1.005×`).
   - *Rotational quotient*: Rule 30 commutes with cyclic shifts (`F ∘ R = R ∘ F`), so the map descends to rotation classes (necklaces). Almost all `2^N` rings are primitive, giving `n = 2^N/N + O(2^{N/2})` classes. Two distinct classes `([x], [y])` collide in the quotient iff `F(y) = R^k F(x)`, i.e. `F(R^{-k} y) = F(x)`, which accounts for **exactly `N`** ordered colliding pairs `(R^j x, R^{j-k} y)` of full rings (up to `O(2^{N/2})` non-primitive rings), so `c_quot = (1 + p(N))/N + O(2^{N/2})`. Direct exact enumeration on Rule 30 (`N = 5..15`) confirms rapid convergence: at `N = 15`, `n_quot = 2,192` vs `2^15/15 = 2,184.5`, `c_quot = 186` vs `(1 + p(15))/15 = 183.2`, giving `pred_exact = 201.44` vs `pred_asymp = 202.28` (`0.4%`). Both `rings[n]` (`N = 5..18`) and `loops.cpp`'s `sample` (`N = 19..46`, verified `0` mismatches against `loops.txt`) measure first return on the same rotation quotient. (Non-blocking note: Wolfram 1986 / NKS tabulated unshifted ring cycles, which differ from shifted quotient cycles by at most a factor `N`, invisible in the exponential rate `2^(0.619 N)` compared in the essay.)

5. **Should `Problem 1` stay in `Keywords`?**
   **Yes.** The portal API requires `problem ∈ {1, 2, 3}` (`pins.json` sets `"problem": "1"`, matching earlier structural ring/periodicity entries), and `abstract.txt`, `essay.md`, and `pr-body.md` all state explicitly that the theorems are about rings only and no prize problem is decided.

6. **Is the authors line (`Gareth Herbert; Claude (Anthropic)`) fair?**
   **Yes.** Matches the actual authors of S77's proofs, code, and essay (`E30`'s breathing-ring work is excluded from S77) and matches `essay.md` front matter and `authors.txt`.

7. **Exact bytes, kit patch, and PR text:**
   **Pass.** See §§3–5 below. All prose numbers verified independently (`T = 1` gives `L = 11`, `90%` share threshold at `N = 51,865 ≈ 52,000`; raw Rule 30 `N = 14` second-tick share = `798/813 = 98.15%`, vs `89.11%` at `N = 10`; single `^` in `abstract.txt`'s `2^-L` renders as clean plain text in `essay.nb`, `249` words).

---

## 3. Explanation of the `Check.lean` `importsStatements` Message

This message is **not** a bug in S77:

- **Portal submission (`Rule30Submission.lean`):** Imports `Rule30SpatialPeriodLifting` (which transitively imports `Rule30Prize`). `Check.lean` returns **`verdict = pass`, `importsStatements = true`, `4/4` headlines**.
- **New kit module (`Rule30RingLoss.lean`):** Also imports `Rule30SpatialPeriodLifting`. `Check.lean` returns **`verdict = pass`, `importsStatements = true`, `3/3` headlines**.
- **Existing kit module (`Rule30PredecessorCounts.lean`):** An original `2026-10-10` catalogue module whose sole import on kit `main` (`a2dbf4d`) is `Rule30Predecessors` (neither module imports `Rule30Prize`). Running the portal checker `Check.lean` directly on `Rule30PredecessorCounts` therefore emits `importsStatements = false` (`"the module does not import Ruliology.CellularAutomata.Rule30Prize, the official statements: import Rule30PrizeKit"`) **identically on unpatched kit `main` and after S77's patch**, while all three headlines (`sum_predCount`, `numWithPreds_zero`, `numWithPreds_zero_eq_powerSum`) verify `ok = true` with standard axioms (`130` constants replayed) and `leanchecker` exits `0`.

`kit/pr-body.md` already reports this accurately (*"`Check.lean` passes on the 3 theorems of `Rule30RingLoss` with the standard axioms only, and `leanchecker` replays both modules"*). Do not add a dummy unused `Rule30Prize` import to `Rule30PredecessorCounts.lean` unless maintainers request one.

---

## 4. Sourcing and Reading the Two Previously Unread Papers (Closing `P269`)

Both sources flagged as unread in `P269` were downloaded and read directly at the page (recorded in `P270`):

1. **Ed Powley (2009), *Global Properties of Cellular Automata*, PhD thesis, University of York (231 pp.)** — downloaded from `https://www.cs.york.ac.uk/nature/group/theses/EdPowley.pdf`:
   - Read Ch. 3 (pp. 38–40, Garden of Eden counts for Rule 90), Ch. 4 (pp. 43–51, reverse algorithm and de Bruijn matrices; Rule 30 Example 4.8 on p. 51), Ch. 6–7 (pp. 71, 81, transition graph and automorphisms for Rule 30 on `Z_10`), Ch. 9 (pp. 108–120, counting preimages of homogeneous configurations `0^N`, `1^N` and Rule 110 ether `e` via `Tr(D_q^N)`), Ch. 11 (pp. 151–153, main contributions), and Appendices C–D (pp. 181, 198, Rule 30 transition graphs on `Z_10`, `Z_11`).
   - **Zero overlap with S77:** Powley counts preimages of a *single* homogeneous or spatially periodic configuration, never total Garden-of-Eden counts over all `2^N` Rule 30 rings, never `x^3 = x^2 + 2` / `1.69562`, never multi-tick state loss, and never Arney–Bender loop-length scaling.

2. **Dustin Gage, Eric Laub & Briana McGarry (2005), *Cellular Automata: Is Rule 30 Random?*, Midwest NKS Conference, Indiana University (10 pp.)** — located at the migrated Indiana University Luddy School URL `https://homes.luddy.indiana.edu/dgerman/2005midwestNKSconference/dgelbm.pdf` (confirmed via OEIS `A334497`) and read whole (pp. 1–10):
   - Local statistical testing (NIST/Golomb, pp. 1–5); shift-equivalence / Gray-code enumeration of Rule 30 cyclic state diagrams for `N = 5..24` (Table 1, p. 6: max cycle, tails in max cycle, `% in tails` vs `% in cycles`, and max-cycle basin fraction fit `2^(0.928 N - 0.1017)`); corrected maximum cycle lengths `Π_N` for `N = 4..36` with fit `2^(0.621 N + 0.5081)` combining with Wolfram's `N = 37..54` (Table 2, p. 7); and "Divisor Cycles" / trapped tails on even `N = 6..24` (Table 3, pp. 7–8).
   - **Zero overlap with S77:** Purely empirical cycle/tail tables and divisor-cycle bad seeds; no exact 1-tick lost-state count, no multi-tick loss theorem, and no random-map coalescence connection.

---

## 5. Exact Digest & Replay Ledger

| Item | SHA-256 | Independent Check |
|---|---|---|
| `S77-packet-a.zip` | `d0dd9ff9c6adfa0d4cf71d03e2defe34a1cbfd8131b5b475452869052d652aaa` | `35/35` `SHA256SUMS` OK |
| `packet/Rule30Submission.lean` (= `assembly/portal/`) | `ffda8fa7c77f0db26666b7e2bbc67d055251ea2c434a4d6c94c7b48809e9cec1` | `5fb5915`: `2.28 s`, `4/4 pass`, `146` consts, `leanchecker` `1.45 s`, deep scans `0` rej |
| `packet/essay.nb` | `685c45f82986a4fb683a751469d273a166829184f4da527d5d60f36bbd848198` | `check_notebook.wl` `15` outputs, `0` msgs, `kernelcheck_ok=true`, `4/4` figs OK |
| `packet/essay.md` | `bd073d62289f094b7f667cd88bcd83dac19704516f21a710ff1575aa2c9c96e6` | All prose claims & `sample` (`0` mismatches vs `loops.txt`) verified |
| `packet/title.txt` | `297f18d636ead9efa9755d67a701d3f7ec3d64ecc9957c9ce1731b033561675a` | Matches front matter |
| `packet/abstract.txt` | `757d6d28092e79c7c4bd2775e33ca8fa603a61b9b2ab3bcc49ea2b402ba11203` | `249` words, `2^-L` clean plain text in notebook |
| `packet/headlines.txt` | `213af3344a6b0b30c30368588d5f432f75d209f4605234e7fcfaa4558540c8df` | `4` headlines |
| `packet/authors.txt` | `6d40f9c79dbe28d8daa2a88730eb7a8681c521e0007c66d75c04b0dda7fb4bf0` | `Gareth Herbert; Claude (Anthropic)` |
| `kit/s77-kit-a2dbf4d.patch` (= `assembly/kit/`) | `5bbcdc5c8af2bf090523604b070916ff37c846f99342c3cc0515c557f1735a66` | `a2dbf4d`: `0.85 s` + `1.12 s`, `leanchecker` `0.90 s` + `1.13 s`, fidelity exact |
| `kit/pr-body.md` (= `assembly/kit/`) | `db8c22e3acb4c5f93321c0548c1753a95dedff909eb03e7eb283df5dc381a05c` | Matches module scope & checker receipts |
| Clean-unpack `post.sh packet dry` | — | PASS (`5fb5915`, `problem: 1`, `claim: partial`, `249` words, nothing sent) |
| `replay.py` | — | `21` checks, `0` failures (`0.5 s`) |
| Live novelty (`2027-01-02 20:00 UTC`) | — | Portal `810` entries, kit `a2dbf4d`, PRs `#502–#1013`, `P270`: zero overlap |

- Zero leftover Lean / Lake / Wolfram background processes after replay; temporary kit worktree removed.
- No Linux memory run performed in this review (lightweight core-Lean module: `146` constants, `411.6 MB` peak footprint).
