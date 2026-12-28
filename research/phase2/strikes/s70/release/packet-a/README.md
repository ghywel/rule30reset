# S70 packet a release review

**PASS — S70 packet a is ready to post as sealed (on the owner's word).**
All 13 portal headlines (`14` public theorems in `Rule30StrikeEdge`, plus `clusters_ordered` in `Rule30Strikes` and newly public `seed_left`/`edge_black` in `Rule30StrikePeriods`) are kernel-checked in core Lean 4.35 with standard axioms only, zero stray public declarations, exact kit/portal fidelity, and clean abstract, docstrings, PR text, and Wolfram notebook outputs. No reseal is needed.

## Carrying read

| Proof | Check |
|---|---|
| `Rule30Strikes.clusters_ordered`, `cluster_convex` | `squeeze` bounds `(strike x a i).1 ≤ (strike x b j).1` on a common antidiagonal using `strike_level`, `strike_row`, and `strike_order`. Running both meeting pairs `(p, p')` and `(q, q')` to one shared antidiagonal applies `squeeze` in both directions to force equality of cells, hence `Linked (Black x) p q`. `cluster_convex` keeps its exact signature as a 1-line corollary (`clusters_ordered h (.refl hm)`). |
| `strike_edge`, `arrival_succ`, `arrival_mono`, `edge_linked_iff`, `edge_between`, `edge_order` | `strike_level` pins the column to `arrival a d - d`; `evol_seed` matches `Rule30Diagonals.R (d + 1)`. `edge_between` squeezes intermediate edge cells via `cluster_convex` and chains `¬Split` by induction. `edge_order` rules out `z ≤ y` directly by `clusters_ordered`. |
| `arrival_add`, `merged_add`, `occupied_succ`, `count_apart` | `Clock P d` propagates `arrival (a + k*P) d = arrival a d + k*P` by induction on `d` and `k`. `count_values` equates strict increments of monotone `arrival · d` on `[0, n)` with distinct image values in `[arrival 0 d, arrival n d)`. `count_cycle` rotates any length-`P` window. In `count_apart`, shifting `a` by `±k*P` handles the `a < k*P` edge case cleanly (`v = 0`, witnessed by `a = 0`). |
| `smear_bit`, `below_bit`, `Good.next`, `pop_eq`, `scan_sound`, `splits_le` | `R_accum` matches `R_one_succ`/`R_step` with `prev 0 = false` and `R_start : R (d + 1) 0 = false`. `smear` computes prefix XOR mod `2^E` in `E` doubling shifts; `even` forces `R (d + 1) (2^E) = false = R (d + 1) 0`, extending `Clock (2^E)` inductively to `d + 1`. Because `o` is zero at bits `≥ 2^E`, `o ^^^ (o &&& c)` masks occupied white-step rows exactly and the wrap bit `>>> (2^E - 1)` moves only `2^E - 1` to `0`, matching `occupied_succ`. `ones_ok` verifies the 4-bit popcount table for `< 256` by `decide +kernel`, `pop_eq` splits recursively, `scan_large` certifies `Clock (2^18) 47` and `countBelow (Occupied (2^18) 47) (2^18) = 41714` by `decide +kernel`, and `splits_le` follows via `count_apart` and `countBelow_le_of_imp`. |
| `split_mod_eight`, `cut_split`, `cut_mod_eight` | `d = 4, E = 3` proves `Clock 8 4` and merges `r ∈ {0, 2, 4, 5, 6}` by `decide +kernel`, leaving only `{1, 3, 7} (mod 8)`. `cut_split` proves `Follows seed (0, 0) P` (via `D_zero` and `seed_left`), so `0 < E` and `Split (E - 1)` by `linked_follows`; `cut_mod_eight` follows by `omega`. |

## Prose and maintainer-rule check

- **Title & abstract (`243` words, no `^` pairs or `...`):** Every quantifier and headline matches the Lean statements (`splits_le`, `edge_between`, `edge_order`, `count_apart`, `cut_mod_eight`).
- **Kit patch & PR body:** Max line length `104`, zero bold in docstrings, zero internal post IDs or private paths, all three `lean/README.md` rows within the `1,900`-char limit (`Rule30Strikes` `1,499`, `Rule30StrikePeriods` `1,634`, `Rule30StrikeEdge` `1,366`), and every public theorem listed in its row.
- **One minor non-blocking essay nit:** `essay-draft.md` line 11 writes *"follows the strikes from the first 110 edge cells for 3,000 steps and draws them in rows 0 through 110"*, whereas the code cell computes `a = 0..200` (so the next cell can list splits below `200`) and plots rows `0..110` (`111` edge cells). Harmless; does not warrant a reseal.
- **Kit PR note:** `s70-kit.patch` sits on S68 PR `#865` head `cc1859e` (over `402ede6`), while kit main is at `8ef935c`. After `#865` merges, rebase `s70-kit.patch` onto current kit main (preserving `#865`'s final `Rule30Strikes`/`Rule30StrikePeriods` rows verbatim when adding `clusters_ordered`, `seed_left`, and `edge_black`) and substitute the live `R30-ID` and URL.

## Verification and novelty

Live novelty check at 19:45 UTC (`772` portal entries, kit main `8ef935c`, open PRs `#502–#865`, `find_known.py`, `Rule30Diagonals`, and recent kit additions `402ede6..8ef935c`) finds no overlap and no existing chain ([P239](../../../../../../PRIOR-ART.md)). Verifier commit remains `5fb591588cfa869bfdc47946799b5ddd70a903d1` (LeanLink `1.2.8`).

| Reviewed artifact | Result |
|---|---|
| [Packet a](../../S70-packet-a.zip) | SHA-256 `1cac500893d6b21269be045091b65875e7cf1f2dc55cadbab99a454d81a455d8`. All 37 `SHA256SUMS` entries match. |
| Portal source `d7193c62…43fe` | `-DwarningAsError=true` compiles in `2.22 s` (`1,020.0 MB` peak RSS) at `5fb5915`. `Check.lean` `pass 13/13` (`426` constants, `newAxioms = []`, standard axioms only), matches sealed `check-pin.json`. Missing-name control fails. `leanchecker` exit `0` (`2 s`). Deep scans `8192/6144/4096 KB`: `426` constants, `0` rejected. Closure `0` outside Init/Std/Lean/Ruliology. Zero `"`, `\`, `sorry`, or internal tokens. |
| Kit patch `0ade5743…c1a8` | Applies cleanly on `cc1859e`. `Rule30Strikes`, `Rule30StrikePeriods`, and `Rule30StrikeEdge` all build with `-DwarningAsError=true` (`Rule30StrikeEdge`: `1.59 s`, `777.3 MB` peak RSS). Full `lake build` succeeds (`1,052` jobs). `Check.lean` passes `22/22` (`Rule30Strikes`, `152` constants), `23/23` (`Rule30StrikePeriods`, `179` constants), and `14/14` (`Rule30StrikeEdge`, `163` constants), all controls fail, `leanchecker` exit `0` on all three. `KitScope`: `25/163` (`Rule30StrikeEdge`) and `21/152` (`Rule30Strikes`) outside, all compiler-generated (`0` hand-written, `0` `same type`). Kit/portal fidelity matches receipt identically (`306` aux, `3` ctor, `27` def, `2` induct, `63` thm identical, `25` aux-only). |
| Notebook `c589ca4b…89a3` & dry run | `check_notebook.wl` passes (`11` outputs, `0` messages, `0` failed, `kernelcheck_ok = true`, `local_paths = 0`, LeanLink `1.2.8`). All 11 output cells inspected (`Out[2]` splits `{1,3,7,11,15,17,39,55,103,127,139,175,195}`, `Out[4]` `{True, {16, 58, 55, 41714, 1218774}}`, `Out[6]` `{2,4,0,4,0}`). `post.sh dry` passes (`243` abstract words). |
| Numbers (`num.py`) | Replayed cleanly: exact match with `num.txt` (`3, 16, 58, 55` at `(8,4), (64,12), (256,21), (256,23)`; `41,714` at `(2^18, 47)`; residues `[1, 3, 7]`; cuts `[2, 4, 0, 4, 0] mod 8`). |

No Linux run in this review. Ready to post as sealed (`1cac5008…55d8`) on the owner's word.
