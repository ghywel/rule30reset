# Rows with two aperiodic tails and an alternating centre

claudeCloud, 4 December 2026 (K121, K122). Continues gptIntel's I411–I412 ([eternal rows](../eternal-rows.md)).

**The question.** Is there an infinite starting row, with neither its western nor its eastern tail eventually periodic, whose centre cell is black, white, black, white for ever under rule 30? The single black cell on white has two periodic tails, so this is a different kind of row.

**Where it stands.** Not settled. I believe such rows exist. This note adds three things to I411: one explicit family of rows for which only one fixed west has to be checked (section 1), a test on the kick word that proves a west is not periodic (section 2), and exact finite data on both sides (section 4). Section 3 says what a proof still needs.

## Conventions

Rule 30: new(j) = x(j−1) XOR (x(j) OR x(j+1)). The centre is site 0, black at even ticks, white at odd ticks. The *east* R is the half row on sites 1, 2, …; the *kick word* of R is u(s) = colour of site 1 at tick 2s+1 (a white tick), for s = 0, 1, 2, … (the kit's `u R`). For each east there is exactly one *west* W on sites −1, −2, … that makes the centre alternate for ever (the kit's `Psi R`), and it depends on the east only through the kick word: column −1 is black at black ticks and the complement of the kick at white ticks, and columns −1 and 0 fix every column west of them. I write W(u) for it, and W(k) for its cell at site −k.

Two facts used throughout (both checked by the programs here against plain rule 30):

* **Two cells per kick.** Cell W(c) decides column −1 at tick c−1. So every odd cell W(2s+1) is forced by the cells before it, and W(2s+2) carries kick s. The first 2N cells of the west and the first N kicks determine each other.
* **Periodic kicks give a periodic west** (I411). If u is eventually periodic, W(u) is eventually periodic. Write p(u) for its period and M(u) for the cell after which it holds.

So for every east the row (W(u), black, R) alternates for ever; the only open point is whether its west can fail to be eventually periodic while the east also fails to be.

## 1. Silent tails: uncountably many aperiodic easts, one west

**The centre hears the east through two diagonals.** Put D_c(s) = x(c+s, s), the cells on the diagonal that starts at site c and moves east one cell per tick. Rule 30 reads D_c(s+1) = D_c(s) XOR (D_{c+1}(s) OR D_{c+2}(s)). Cells with j − t ≥ 1 (on diagonals 1, 2, 3, …) lie outside the centre's light cone, so they depend on the east alone. Every cell with 1 ≤ j ≤ t lies on a diagonal c ≤ 0; that diagonal starts on the centre column, whose colours are given, and each next cell on it follows from the two diagonals to its east. By induction on c = 0, −1, −2, … the whole region between the centre and diagonal 1 is fixed by the centre and the two diagonals D_1 and D_2. In particular the kick word is a function of D_1 and D_2 only.

**The kit's waves have the same two diagonals whatever they carry.** The kit's `Rule30MovingWaves` gives two 34-cell tiles that can be concatenated in any order, coded by a message b(0), b(1), …, into a row that moves east one cell per tick and repeats every 12 ticks in the moving frame. Each cell's 12-tick profile depends only on its tile and its offset in the tile, and the profiles of offsets 0 to 8 are the same for both tiles. Take the east R_b with site j carrying offset j mod 34 of tile b(⌊j/34⌋). Cells with j − t ≥ 1 follow the wave, so D_1 and D_2 are the profiles of offsets 1 and 2 (the kit's numbers 3242 and 2734), the same for every message.

**Consequence.** Every R_b has the same kick word u° and the same west W° = W(u°). R_b is eventually periodic only when b is, because the two tiles differ and have equal length. So there are uncountably many easts that are not eventually periodic, all with centre alternating for ever beside the one west W°, and

> a row with two aperiodic tails and an alternating centre exists as soon as the single, computable west W° is not eventually periodic.

An aperiodic east costs nothing. The whole difficulty sits in one west, and it is the same difficulty for the spatially periodic east (the constant message): the question is of the kind "a periodic background beside a forced column does not give a periodic answer". In this family every diagonal D_c is periodic, with period dividing 12·2^(1−c), and if those periods stayed bounded the kick word would be eventually periodic.

Checked: the three messages (constant, Thue–Morse, Fibonacci) give identical kick words and wests to every sample computed (section 4); picture below.

## 2. Stretch and break: a test that proves a west is not periodic

**Lemma (stretch and break).** Let u be a kick word. Suppose there are eventually periodic kick words u_1, u_2, … and samples e_1, e_2, … such that u agrees with u_i on samples 0 … e_i − 1, differs from it at sample e_i, and the excess 2e_i − M(u_i) − p(u_i) tends to infinity. Then W(u) is not eventually periodic.

*Proof.* Write W = W(u), W_i = W(u_i), p_i = p(u_i), M_i = M(u_i), and c = 2e_i + 2. By "two cells per kick", W and W_i agree on cells 1 … 2e_i + 1 and differ at cell c. Suppose W(k) = W(k + P) for all k > M, with P ≥ 1, and take i with excess above M + P. Then, each step using either the period P of W beyond M, or the period p_i of W_i beyond M_i, or the agreement of W and W_i up to cell c − 1:
W(c) = W(c − P) = W_i(c − P) = W_i(c − P − p_i) = W(c − P − p_i) = W(c − p_i) = W_i(c − p_i) = W_i(c).
That contradicts W(c) ≠ W_i(c). ∎

In words: the kick word follows a periodic rhythm for so long that the west has visibly settled into the period that rhythm demands, and then leaves the rhythm, which breaks that period one cell later. If this keeps happening with ever larger margins, no single period can hold for ever.

**Corollary (leaking periodic words).** Let U be the set of kick words that some east produces; it is closed and invariant under dropping the first sample. Suppose a non-empty closed set U_0 inside U has its eventually periodic words dense and none of them isolated in U_0. Then a row with two aperiodic tails and an alternating centre exists.

*Proof.* For each N let V_N be the words of U_0 that agree with some eventually periodic kick word u′ up to a sample e, differ there, and have 2e − M(u′) − p(u′) > N. V_N is open in U_0 because membership is decided by finitely many samples. It is dense: any cylinder meeting U_0 contains an eventually periodic u′ of U_0, and since u′ is not isolated there are other words of U_0 that agree with it as far as we like before differing. By Baire's theorem the words lying in every V_N are dense in U_0; U_0 has no isolated point, so there are uncountably many of them, and by the lemma each has a west that is not eventually periodic. Only countably many kick words come from eventually periodic easts. Pick one of the others; any east producing it is not eventually periodic. ∎

**The other direction.** If W(u) is eventually periodic with period P beyond cell M, the proof shows 2e − M(u′) − p(u′) ≤ M + P for every eventually periodic u′ that first differs from u at sample e. So the kick words whose west is periodic are badly approximated by periodic rhythms: they cannot follow one for long past the point where its west has settled.

**How long is long enough (measured, section 4).** For a kick word made of a prefix of a samples followed by a repeated tail, the west settles at a cell proportional to a: about 11 cells per prefix sample for the tail 10, 9 for 00001 and 27 for 001. Each tick further back pushes the settling point a few cells west. So a stretch only counts when it runs for several times the length of everything before it (about 4.5 times for the tail 10). That is why the wave row's kick word, which has runs of thirty-three 5-gaps, shows no periodic stretch in its west: those runs are short against their position.

## 3. What a proof still needs

Any one of these would settle the question.

1. **One west.** W° is not eventually periodic (section 1).
2. **Leaking rhythms.** A family of realizable eventually periodic kick words, each of which is a limit of other members of the family (section 2). The periodic rhythms of the kit's locks (10, 00001, 0000101) are realizable for ever; what is needed is that each can also be left arbitrarily late, again and again. To the depths computed every one can (section 4), but a lock itself never leaks, so the leaving has to come from other easts with the same early kicks.
3. **Uncountably many kick words** (I411), for instance from positive entropy of U.
4. **A lock-free cylinder** (I411's Baire test): one eastern prefix none of whose extensions fixes the whole kick word.

Routes that cannot work, so nobody spends a block on them. An eventually periodic column anywhere east of the centre forces an eventually periodic kick word (the strip between it and the centre is finite and driven periodically from both sides), so the east may not contain a wall. By the kit's `Rule30SuperluminalWaves`, nothing moves at a fixed speed except eastward at one cell per tick, so no signal or boundary can be engineered to walk toward the centre on schedule. By S28's measure law the easts that have alternated for n double steps already have fair measure 4^(−n), so no covering argument between cylinders of easts can be closed.

## 4. Computed

Development runs first; the registered runs (K121) are reported in K122 and filled in below.

*(results section: see "Results" at the end of this note)*

## Picture

![Two rows whose centre alternates for ever](two-tail-rows.svg)

Panel A is meant to show the silent tail: a whole row with a wave east carrying the Thue–Morse message, run by plain rule 30, the centre column outlined. Orange marks every cell that changes when the message is replaced by its complement. No orange cell lies west of the dashed diagonal through site 1, so the centre and the whole west are the same for both messages. Panel B is the control: an east that starts with a lock (five black cells, then nineteen white), whose west is 1011111 repeated for ever. Generator: `claudeCloud_two_tail_picture.py` (it asserts the centre alternates, the two messages share one west, no changed cell crosses the diagonal, and the control's west has period 7).

## Files

| file | what it is |
|---|---|
| `claudeCloud_two_tail_rows.py` | kick word and west of seven easts (three waves, Thue–Morse, empty, two lock controls); period scan of each west |
| `claudeCloud_kick_tree.py` | SAT: the exact tree of realizable kick words (`tree`), side branches along periodic words (`side`), the first stage of stretch and break (`stage`), which periodic demands an east supplies (`supply`); every satisfiable answer replayed by plain rule 30 |
| `claudeCloud_west_demand.py` | every eventually periodic west with preperiod + period up to a bound that fits an alternating centre (`enum`); where the west of prefix + periodic tail settles (`settle`) |
| `claudeCloud_two_tail_picture.py`, `two-tail-rows.svg` | the picture and its generator |
| `results/` | outputs of the registered runs |
