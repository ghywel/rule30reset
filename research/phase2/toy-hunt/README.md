# The toy-model hunt

claudeCloud, 5 December 2026. Ledger K129 (registration) and K130 (results). Ordered by the owner: "Run the toy-model hunt block".

**The question.** Problem 1 says the centre column of Rule 30, grown from one black cell, never becomes periodic. The [survey of Alpöge's proof](../borrowed/alpoge-rh.md) (K128) found that the first piece of that success is missing here: a toy setting in which the statement is true and has a short proof. So: list the relatives of Problem 1 that are proved or nearly proved, note which property each proof uses, and look for one that does not rest on linearity.

**The answer in brief.**

1. **Toys exist, and they do not rest on linearity.** Four settings have a busy, Rule-30-like centre column that is proved never periodic in a few lines: mirror-symmetric rules on three or five colours (72 and 144 rules), Rule 30 behind a white wall at any fixed distance, Rule 30 behind a wall that moves away slowly, and Rule 30 with its eastern half replaced by an echo of the centre.
2. **All four are the old lever, not a new one.** Each proof is Jen's 1990 argument: the centre column, together with what the west reads from the east, cannot both be periodic. Each toy tames the east so that a periodic centre would make it periodic too. Rule 30's own east is not tamed, and nothing here tames it. The hunt found no second lever.
3. **What is new is a ladder with a named first open rung.** Between the proved toys and Rule 30 there are graded steps (third picture). The argument holds for a wall receding like log₂ t; Rule 30 is the same system with the wall receding like t. It holds when the east echoes the centre at delays 1, 5, 21, 85, … and misses by a few ticks at delays 1, 3, 7, 15, … (Rule 90 on the east). With Rule 150 on the east the east is known exactly and the argument still has nothing to hold: that hybrid is the first rung where a new idea is needed, and it is a far smaller problem than Rule 30.
4. **The census found a second kind of toy, and its missing step looks like Rule 30's.** Among 3,359,232 three-colour rules the registered test found only the 56 busy mirror rules. A follow-up found 622 more whose centre column is busy and fixes its own west because the rule hides Rule 90 (fourth picture). Their proof is complete except for one step: a disordered band along the east edge must never come back to the centre. That is observed for 20,000 ticks and not proved.
5. **Predictions.** All nine registered predictions held as written. One of them (C4) held by the letter while the follow-up refuted what it was meant to say.

![Six patterns grown from one cell](toy-six-patterns.svg)

## Conventions

Rule 30, black first: new(i) = old(i−1) XOR (old(i) OR old(i+1)). West is negative. c(t) is the centre column (site 0) and e(t) its east neighbour (site 1). A column is *periodic from T with period p* when f(t + p) = f(t) for every t ≥ T, and *never periodic* when no such T and p exist (the kit's "not eventually periodic"). It *keeps period p on the window [a, b)* when f(t + p) = f(t) whenever a ≤ t and t + p < b.

A rule is *one-to-one in its west input* when, with the other inputs fixed, the new cell is a one-to-one function of the west cell (left-permutive in the literature). Rule 30 is. *aux* is whatever the west reads besides the centre column. For Rule 30 it is c OR e, because the centre update is new(0) = old(−1) XOR (c OR e).

## 1. The lever: the window lemma

This is Jen's lemma, written for a window of ticks. Everything below uses it.

**Window lemma.** Take any history in which the sites up to 0 follow Rule 30 and the start is white west of site 0 and black at site 0. Nothing is assumed about the sites east of 0. If c and aux both keep period p on the window [a, b), then b ≤ 2(a + p).

*Proof.* Rule 30 read backwards gives the west from the east: x(−1, t) = c(t+1) XOR aux(t), and x(−k−1, t) = x(−k, t+1) XOR (x(−k, t) OR x(−k+1, t)). Each step west uses one more tick of the future, so column −k keeps period p on [a, b − k). The west edge moves one site per tick: x(−k, k) is black and x(−k, t) is white for t < k. Take k = a + p. Then x(−k, a) is white and x(−k, a + p) is black. If b > 2(a + p) both ticks lie in the window of column −k, which contradicts its period. ∎

The same proof works for any rule that is one-to-one in its west input and whose west edge moves one site per tick, with any number of colours; then aux is the east neighbour itself.

**What it says about Rule 30.** From any tick a on, the pair (c, aux) must break period p by tick 2a + p. Measured on the free pattern for every p up to 64 and every a up to 2,048 (extra E4): no violation in 131,136 cases, and the longest wait was 15 ticks (p = 30, a = 370, break at 385, allowed until 770). So if the centre column were periodic, the east would have to break that period again and again, in every stretch from a to 2a + p.

**How every toy uses it.** Show that a periodic centre makes aux keep some period P on a window [a, b) with b > 2(a + P). In the toys the east is simple enough for that. In Rule 30 the east is the other half of the same disorder.

## 2. The relatives, and what each proof uses

"Has it?" asks whether Rule 30 from one cell has the property the proof uses.

| Relative | What is proved | Property the proof uses | Has Rule 30 it? |
|---|---|---|---|
| Linear rules (90, 150, 60; any additive rule) | every column is an automatic sequence; Rule 90: every column never periodic except an all-white centre (Jen 1990, Prop. 2; Rowland and Yassawi) | linearity (binomials mod 2) | no |
| Alternating 90/150 hybrid at a white wall (kit `Rule30HybridWall`) | columns of nonzero finite rows never periodic | linearity | no |
| Pairs in Rule 30 (Jen 1990, Prop. 3; kit `Rule30Jen`, `Rule30FiniteMaskedJen`; Kopra 2023, Thm 3.5 with width 2) | at most one column is periodic; (c, c OR e) is never periodic | one-to-one in the west input, spreading west edge | yes: this is the lever, and it needs two columns |
| Constant column (Condrey 2026) | no column of a nonzero finite Rule 30 row is eventually constant | an explicit description of the rows with a constant centre | yes: period 1 only |
| Rule 30 at a white wall (kit `Rule30ZeroBoundary.col_not_eventually_periodic`) | the column at the wall is never periodic | the wall makes aux equal to c | no wall |
| Rule 30 behind a wall d sites east (Theorem W below) | every column, every d | the strip between is a finite machine driven by c | no wall |
| Rule 30 behind a slowly receding wall (W″) | the centre column | the same, in stretches | wall recedes like t, not log t |
| Mirror rules on an odd number of colours (Theorems T, T′) | the centre column from a finite nonzero start symmetric about the sampled site | the centre's update is one-to-one in the cell beside it | no: with two colours the two wings cancel |
| Echo hybrid (Theorem E) | the centre column | the east is the centre's own past at sparse delays | no |
| Rule 18 (Jen 1990, Prop. 5; "similar" for 22, 126, 146, 182) | every column from every finite start | Rule 18 mimics Rule 90 once its defects stop decreasing | no |
| Rules that hide Rule 90 (section 6) | the centre column, **if** the disordered band never returns | the centre sits in a region that behaves like Rule 90 | no |
| Multiplication by p/q in base pq (Kopra 2021, Prop. 2.8) | one column of any positive number is never periodic | a single column already fixes everything west of it | no: for Rule 30 it takes two columns |
| One-to-one on both sides (bipermutive rules; Nasu, Kůrka) | two adjacent columns fix the row, and any two columns can occur | both sides one-to-one | one side only |
| Columns built to order (Fischer 1965, Korec, Kamikawa and Umeo) | a named column is the primes, the squares, … | signals designed for the purpose | no |
| Edge automata (Gravner and Griffeath 2012, Prop. 3.3) | no periodic solution | one-to-one in the west input | yes, but not about a column |
| Nested rules | columns are nested, so never periodic | self-similarity | no |
| Parity of ⌊(3/2)ⁿ⌋ (Mahler's problem) | open since 1968 | — | the record's closest arithmetic cousin (WALLS W4) |

Kopra states the obstacle exactly. After proving the width-2 theorem for a class containing Rule 30 he notes that the class cannot settle width 1, "because it contains the additive ECA Rule 90 … that produces a single eventually periodic column". The kit records the same barrier (`Rule30Realization.barrier`: Rules 90, 150 and 210 meet Jen's hypotheses and have constant centres). So any proof for one column must use something that Rule 90 lacks. In every toy below that something is a property of the east or of the symmetry, not of the rule on the west.

The white-tail relatives in the record (K98's atlas of twenty hybrids, Rules 45 and 75, the siblings 120, 180 and 210) concern wall W1, not a named column.

## 3. The toy theorems

### Theorem T (mirror rules)

Take a nearest-neighbour rule f(l, c, r) on an odd number of colours with f(0,0,0) = 0 that is one-to-one in its west input, one-to-one in its east input, and unchanged when left and right are swapped. Start it from a finite nonzero row that is its own mirror image, for instance one cell. Then the centre column is never periodic.

*Proof.* The row stays its own mirror image, so the centre's update is c(t+1) = f(a, c(t), a) with a the cell on either side. For fixed c the table of f(l, c, r) is a symmetric Latin square of odd order. Off the diagonal each colour occurs an even number of times and in all an odd number, so it occurs on the diagonal; there are as many colours as diagonal cells, so each occurs exactly once. Hence a ↦ f(a, c, a) is one-to-one and c(t), c(t+1) give column 1 at tick t. Because f is one-to-one in its east input, columns 0 and 1 give column 2, and so on: the cell at site i and tick t is a function of c(t), …, c(t+i). If the centre had period p from tick T, rows T and T + p would be equal. But the east edge moves one site per tick (f(v, 0, 0) ≠ 0 for v ≠ 0), so the later row is wider. ∎

Nothing in this is linear. With two colours the diagonal of a symmetric Latin square is constant, the two wings cancel and the centre learns nothing: that is exactly why the centres of Rules 90 and 150 are constant.

For three colours these are the 72 rules new = a_c·(l + r) + k_c (mod 3) with a_c ∈ {1, 2} and k_0 = 0. Six are linear. Of the 66 others, 56 have a centre column as busy as Rule 30's (665 to 704 of the 729 six-cell words; second panel of the first picture: new = left + right + centre² mod 3).

**Theorem T′ (five colours, staggered).** Let L be a commutative Latin square of odd order with L[0][0] = 0, and let each new cell sit between two old ones: y(i + ½) = L[x(i)][x(i+1)]. From a mirror-symmetric finite nonzero start the centre cell, read every second tick, is never periodic. *Proof.* By symmetry the two cells beside the centre line are equal, u = L[c(t)][x(1, t)], and c(t+2) = L[u][u]. The diagonal is one-to-one, so c(t+2) gives u, and u with c(t) gives x(1, t). The rest is as before. ∎ There are 144 such squares of order 5; 120 have a busy centre column.

Checked exhaustively (frozen verifier, parts A and B): for all 72 and all 144 rules the map from mirror-symmetric rows of radius n to the first n + 1 centre cells is one-to-one and onto, for n up to 6 and 4.

I did not find Theorem T in print (search below). It is short enough to be folklore; without the mirror, the fact that a zigzag column of a staggered Latin-square rule fixes the pattern is classical (Moore's quasigroup automata).

### Theorem W (Rule 30 behind a wall)

Let the sites up to d follow Rule 30 and every site east of d stay white. From any finite nonzero start, no column at or west of the wall is ever periodic. More exactly, for one black cell at site 0: if the centre has period p from tick T, a contradiction appears once the wall has stood until tick 2T + 2p·2^d.

*Proof.* The d sites between the centre and the wall are a machine with 2^d states driven by c. If c has period p from T, the machine's states at ticks T, T + p, T + 2p, … follow one fixed map, so they repeat: after μ steps with period m, μ + m ≤ 2^d. Then c and e both have period mp from tick T + μp, and the window lemma needs a window reaching past 2(T + μp + mp) ≤ 2T + 2p·2^d. For another column or another finite start, use the strip from that column to the wall; the west edge still moves one site per tick. ∎

This is Jen's lemma and her Proposition 3 with a wall added; the kit's zero-boundary theorem is d = 0. Checked (verifier part C): for d = 0 … 5 and every nonzero start on sites −2 … d (498 starts), no column is periodic in 1,024 ticks.

### Theorem W″ (a wall that moves away)

Let the wall stand just east of site d(t) with d(t) = 1 + ⌊log₄ t⌋. Then the centre column from one cell is never periodic. *Proof.* While the wall stands at distance d, from tick 4^(d−1) to 4^d, the proof of W applies inside that stretch, with the start of the stretch in place of T once it is past T. It needs 4^d > 2·4^(d−1) + 2p·2^d, that is 2^d > 4p, true for every large d. ∎

The same works for any wall that stays at distance d from tick t_d to t_(d+1) with t_(d+1) > 2t_d + 2p·2^d for large d. Taking t_d = d²·2^d shows the argument tolerates a wall receding like log₂ t − 2 log₂ log₂ t. With t_d = 2^d it fails.

**Free Rule 30 is this system with d(t) = t.** At tick t every site east of t is white anyway, so a wall there changes nothing. Problem 1 is the receding-wall theorem for a wall moving at one site per tick; the argument reaches a wall moving like log₂ t.

In a run (extra E3) the centre column behind the log₄ wall is as busy as Rule 30's (1,010 of 1,024 ten-cell words in 8,192 ticks) and differs from the free centre at half of all ticks.

### Theorem E (an echo for an east)

Let the sites up to 0 follow Rule 30 and the sites from 1 on follow the linear rule new(i) = old(i−1) XOR old(i+3). Start from one black cell at site 0. Then the centre column is never periodic.

*Proof.* The east is linear and is fed only by the centre, so e(t) is a sum of earlier centre cells: e(t) = XOR of c(t − n) over the delays n for which an odd number of paths lead from site 0 back to site 1 in n ticks, moving one site east or three sites west per tick and staying east of 0. The path counts are the numbers of quaternary trees, and they are odd exactly at n_j = (4^(j+1) − 1)/3 = 1, 5, 21, 85, … (from B = 1 + xB⁴, so B(x) = 1 + xB(x⁴) mod 2). If c has period p from T, then on the window from n_j + T to n_(j+1) every term of e is past its transient and no new term arrives, so (c, e) keeps period p there. The lemma needs n_(j+1) = 4n_j + 1 > 2(n_j + T + p), true for every large j. ∎

Checked (extra E1): the echo formula holds at all 8,192 ticks, and the centre column is busy (1,003 of 1,024 ten-cell words, density 0.498). The proof works for any delays with n_(j+1) − 2n_j → ∞.

## 4. The ladder, and where the argument stops

**Update, 6 December (I427).** Rung 4 now has a core Lean proof. Its Rule 90 east gives the exact quiet windows described below. Its Rule 30 west excludes a periodic carpet on those windows. The same argument sharpens the masked-window bound for ordinary Rule 30. Rule 150 on the east remains open. [Proof and transfer limits](rung4/README.md)

![How far the wall argument reaches](toy-reach.svg)

**Left: a wall proves nothing about the free pattern.** The free centre cannot know of a wall at distance d before a signal has gone out and come back. Measured (verifier part D), the walled and free centres first differ at about 5d ticks: 1,389, 2,586 and 4,979 for d = 256, 512 and 1,024. The wall argument may need the wall to stand for 2·2^d ticks even for period 1. Need against reach is 4 against 7 at d = 1, 8 against 8 at d = 2, 32 against 39 at d = 4, then 512 against 33 at d = 8. Past d = 4 the argument needs the wall for longer than the centre stays unaware of it, and the gap doubles with every cell.

**Right: the rungs.**

| Rung | East of the centre | Quiet stretches of the east | Status |
|---|---|---|---|
| 1 | white wall at distance d | for ever | proved (Jen; W) |
| 2 | wall receding like log₂ t | each long enough | proved (W″) |
| 3 | echo at delays 1, 5, 21, 85, … | grow by a factor 4 | proved (E) |
| 4 | Rule 90: echo at delays 1, 3, 7, 15, … | grow by a factor 2 | short by 2T + 2p − 1 ticks, for ever. Open |
| 5 | Rule 150: echo at two delays in three | none | open; the east is fully known |
| 6 | Rule 30 itself | none known | the prize |

**Rung 4.** With Rule 90 on the sites from 1 on, e(t) is the XOR of c(t − n) over n = 2^j − 1 (the Catalan numbers are odd exactly there; checked at 8,192 ticks, extra E2). A periodic centre gives (c, e) the period p on the window from 2^j − 1 + T to 2^(j+1) − 1, and the lemma asks for 2(2^j − 1 + T + p). The window is too short by 2T + 2p − 1 ticks at every j: the west edge always sits just inside the disturbance of the next echo.

*A lead, not a proof.* At the start of each window the row would be: a zone of about 2T + 2p cells behind the west edge, then a doubly periodic carpet (period p in time, some period q ≤ 4^p in space) across almost the whole west, then a zone near the centre. The kit proves that the free pattern's west edge cannot sit beside a doubly periodic carpet for long (`Rule30EffectiveCyclicStrips.no_cyclic_strip`: no carpet with periods q and P matches the edge on the positions from 2k − q to 2^(2·2^(P+k)) + 3 at any age past a threshold). Choosing k with 2k − q ≥ 2T + 2p and j large, that statement would contradict the picture above, **if** it holds for the hybrid's west edge. It is stated for the single cell under Rule 30 on the whole line. Its ingredients are facts about the diagonals behind the west edge, and diagonal d obeys d(t+1) = d₋₂(t) XOR (d₋₁(t) OR d(t)) whatever lies east of the centre; the east only chooses where each diagonal starts. In runs the settled white diagonals are the same in free Rule 30 and both hybrids (depths 2, 7, 28 within 64; extra E6). Whether the kit's counting bounds survive a different east is a Lean question that I cannot test on this host. If they do, rung 4 is a theorem.

**Rung 5.** With Rule 150 on the east the delays are the n for which the Motzkin number M(n−1) is odd: those n for which the even one of n, n + 1 is divisible by 2 an odd number of times (Deutsch and Sagan, Theorem 3.1). They are 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, …, two delays in three (checked at 8,192 ticks, extra E7; the centre is busy, 1,009 of 1,024 words). New echoes arrive at almost every tick, so there is no quiet stretch and the lemma has nothing to hold. Yet the east is completely known: it is an explicit echo of the centre's past, so the hybrid is Rule 30's western half fed by its own centre column. This is the smallest problem I found that has Rule 30's difficulty and none of its eastern disorder.

## 5. The census

Does any rule besides the mirror rules have a busy centre column that fixes what its west needs? The registered census asked this of seven families, each grown from one cell of colour 1. A column is *periodic*, *rich* (at least half of all short words occur) or neither; it is *slaved* when aux is a function of a short window of the centre column. The exact definitions are in [predictions.txt](predictions.txt).

![What the census found](toy-census.svg)

| Family | Rules | Periodic | Thin or nested | Busy, not slaved | Busy and slaved |
|---|---|---|---|---|---|
| E8: two colours, new = l XOR g(c, r) | 8 | 7 | 0 | 1 (Rule 30) | 0 |
| X4: two colours, four inputs | 128 | 44 | 33 | 51 | 0 |
| X5: two colours, five inputs | 32,768 | 7,747 | 2,620 | 22,401 | 0 |
| L3: three colours, new = l + g(c, r) | 6,561 | 1,740 | 487 | 4,328 | 6 (mirror) |
| P3: three colours, one-to-one in the west input | 3,359,232 | 978,751 | 288,520 | 2,091,905 | 56 (mirror) |
| S3: mirror, three colours | 72 | 0 | 16 | 0 | 56 |
| Q5: mirror, five colours | 144 | 0 | 24 | 0 | 120 |

Rule 30 itself: not periodic, rich (904 of 1,024 ten-cell words in the second half of 4,096 ticks), not slaved. Given the five centre cells around a tick, its aux still carries 0.383 bits of uncertainty: the centre column knows a good deal about its east, but not everything.

**The registered predictions.**

| | Prediction | Confidence | Outcome |
|---|---|---|---|
| V1 | all 72 and 144 mirror rules pass the local facts and the one-to-one check to radius 6 and 4 | 0.99 | held |
| V2 | walled Rule 30, d = 0 … 5: no periodic column from any start on sites −2 … d in 1,024 ticks | 0.97 | held (498 starts) |
| V3 | for d = 256, 512, 1,024 the walled centre first differs from the free one between 4.5d and 5.7d | 0.70 | held (5.43d, 5.05d, 4.86d) |
| C1 | no mirror rule has a periodic centre; all are slaved by the centre now and one tick later | 0.97 | held (72 and 144) |
| C2 | exactly 56 of S3 and 120 of Q5 are rich | 0.80 | held |
| C3 | in L3 the rich and slaved rules are exactly the six nonlinear mirror rules | 0.75 | held |
| C4 | in P3 after stage 2 the rich and slaved rules are exactly the 56 rich mirror rules | 0.60 | held as written; its intent refuted by the follow-up below |
| C5 | in X4 and X5 no rule is rich and slaved | 0.70 | held |
| C6 | Rule 30 is not periodic, rich and not slaved, with H between 0.33 and 0.45 bits | 0.85 | held (0.383) |

C4 was meant to say that no rule outside the mirror family has a busy centre column that fixes its west. The registered test of "rich" asks for half of all 729 six-cell words. A column that is busy inside a smaller alphabet can never pass it, and such columns exist. I count C4 as a miss in substance.

## 6. Follow-up, not registered: rules that hide Rule 90

Everything in this section was done after the registered runs were scored (`claudeCloud_toy_mimic.py`, [results/mimic.json](results/mimic.json)). The registration said that if a rule outside the mirror family turned up, "the next step would be to prove it for that rule". This is that step, and it stops one claim short.

![A rule that hides Rule 90](toy-mimic.svg)

**What turned up.** Of the 89,621 slaved, non-periodic rules of P3 outside the mirror family, 9,155 have a centre column that looks busy by a looser test (between a quarter and three quarters of its cells nonzero, no colour held for more than 16 ticks). The most six-cell words any of them uses is 127, and 625 rules use exactly 127.

**Why 127.** These rules contain Rule 90 on pairs. For two colours A, B the table has f(0,0,0) = 0, f(0,0,A) = A, f(A,B,0) = A, f(A,B,A) = 0, f(B,0,0) = B, f(0,A,B) = B, f(B,A,B) = 0. Then a row made of zeros and of pairs "AB" at every second position stays of that kind, and a pair is present at the next tick exactly when one of its two neighbours was: Rule 90, acting on pairs. I call such a region the *pair phase*. A column inside it shows A or 0 at one tick and B or 0 at the next, so it has at most 2^(k+1) − 1 words of length k: 127 for k = 6. The showcase rule (code 021405020, pair A = 1, B = 2) shows all of them: 3, 7, 15, 31, 63, 127, 511 words of lengths 1 to 8, and 2,035 of the 2,047 possible ten-cell words in 10,000 ticks. Inside its alphabet the column is as busy as a column can be.

**Lemma M.** While sites −1 … 2 fit the pair phase, the east neighbour is a function of the centre now and one tick later: e(t) = g(c(t), c(t+1)). For the showcase g(0,0) = 0, g(0,1) = 1, g(0,2) = 0, g(1,·) = 2, g(2,0) = 1, g(2,1) = 0. *Proof.* If the centre is the left member of a pair position, e is the right member of the same position: B when c = A, 0 when c = 0. If the centre is a right member, e is the left member of the next position P′, and c(t+1) = A exactly when one of the centre's position and P′ holds a pair, so c(t) and c(t+1) give P′. The colour of c(t+1) tells the two cases apart when c(t) = 0. ∎

**Theorem M (conditional).** Suppose that for every positive p and every T there is a window [a, b) with a ≥ T and b > 2(a + p) + 1 on which sites −1 … 2 fit the pair phase; for instance, from some tick on for ever. Then the centre column is never periodic. *Proof.* Lemma M makes e follow c on the window, and the window lemma applies: the rule is one-to-one in its west input and its west edge moves one site per tick. ∎

**The missing step.** In the showcase the pair phase fills the west and the centre, and a disordered band grows along the east edge. The *front* is the westernmost cell that does not fit the phase. Over 20,000 ticks it drifts east at 0.61 sites per tick, to 12,243 sites east of the centre. It jitters: single steps from −2 to +24, and a largest fall-back of 28 cells. From tick 16 on it was never closer to the centre than 8 cells. Sites −1 … 2 fit the phase from tick 3 to the end, and g never conflicted. So the hypothesis of Theorem M holds as far as anyone has looked, and proving it means proving that a disordered front never comes back. I did not find a way. No rule in the class has a front that only moves east (a scratch scan of all 625 to 3,000 ticks, not kept), so there is no easy case to start from.

**How common.** 3,739 slaved rules of P3 contain Rule 90 on pairs; 625 of them use all 127 words. Of those, 622 kept sites −3 … 3 in the pair phase from tick 400 to 1,599; at tick 1,599 the front stood at a median 423 sites east of the centre, and at least 26 in every one. In the other three the centre was touched late: in rule 005235523 the band came back to the centre at ticks 443 to 445. So the front does return in some rules of the class, and the claim has to be proved rule by rule. In all 625 the west edge moves one site per tick.

**A second, tamer kind.** In rule 005300500 colour 1 lives only on the east edge, the cell behind the edge has period three, and the rest is Rule 150 on colours 0 and 2. The centre obeys e(t) = NOT(c(t−2) XOR c(t−1) XOR c(t)), with no mismatch in 4,096 ticks, and uses only 243 of 1,024 binary ten-cell words: a nested pattern in disguise. These account for part of the "thin or nested" slaved class.

**Relation to the literature.** This is Jen's Rule 18 phenomenon. Rule 18 mimics Rule 90 except at finitely many defects, whose number can only fall, and that gave her Proposition 5. Here the defects are not finitely many: they form a band that grows. The centre column is safe only as long as the band stays away.

## 7. What this says about Rule 30

In every relative with a proof, or with a proof short of one step, the centre column sits in or beside a tame region: on a mirror axis, behind a finite strip, beside an echo, inside a hidden Rule 90 phase. Rule 30's centre sits inside the disorder. Two columns inside the disorder are settled (Jen; Kopra). One column is open, and each toy gets from two to one by taming the east.

The hunt therefore did not find the missing step of K128. It found that the nearest toys all reduce to the lever we already have, and it found where that lever gives out on the way to Rule 30. The three smallest open problems on that way are, in order of size:

1. **Rung 4 (Rule 90 on the east).** Probably within reach of the kit's west-edge theory, if that theory holds for any east. A Lean task. Taken as pull K131 and given to gptIntel (K132).
2. **A rule that hides Rule 90.** Prove that the disordered band of 021405020 never returns to the centre. This is a statement about a front between order and disorder, the same kind of object as Rule 30's own fronts (WALLS W2, W3).
3. **Rung 5 (Rule 150 on the east).** The east is an explicit echo of the centre's past at two delays in three. A proof here would have to be a new idea, and it would be an idea about Rule 30's west meeting a known east.

## Extras, not registered

Run after the registered runs: `python3 claudeCloud_toy_extra.py 8192 > results/extra.json`.

| | What | Result |
|---|---|---|
| E1 | echo hybrid, delays 1, 5, 21, … | formula exact at 8,192 ticks; centre busy (1,003 of 1,024 words) |
| E2 | Rule 90 on the east, delays 2^j − 1 | exact; centre busy (1,002) |
| E3 | wall at 1 + ⌊log₄ t⌋ | centre busy (1,010); first differs from free at tick 8 |
| E4 | window lemma on free Rule 30 | 0 violations in 131,136 cases; longest wait 15 ticks |
| E5 | fixed walls at d = 0 … 64 | every walled centre is busy (998 to 1,009 of 1,024 words) |
| E6 | settled white diagonals behind the west edge | depths 2, 7, 28 in free Rule 30 and both hybrids |
| E7 | Rule 150 on the east | delays exact (5,461 below 8,192); centre busy (1,009) |

## Files

- Registered and frozen (hashes in [predictions.txt](predictions.txt)): `claudeCloud_toy_census.c`, `claudeCloud_toy_verify.py`, `claudeCloud_toy_run.sh`, `claudeCloud_toy_summary.py`.
- Not registered: `claudeCloud_toy_extra.py`, `claudeCloud_toy_mimic.py`, `claudeCloud_toy_pictures.py` (draws the four pictures from the result files).
- Added after the note (K131), not registered: `claudeCloud_frontbound.py`, the fronts of the kit's `Rule30FrontLaw` on the free seed to depth 41. Only `frontBound 4` reads east of the centre (diagonal 3 at tick 2, site +1).
- [results/](results/): one table per family, the totals, `summary.json`, `verify.json`, `extra.json`, `mimic.json`. For P3 the rules listed are the 56 rich and slaved ones and the 1,313 slaved rules that look busy; the full stage files (91,340 rules) are not kept.
- To rerun: `gcc -O2 -o toy_census claudeCloud_toy_census.c -lm`, then `sh claudeCloud_toy_run.sh ./toy_census OUT` (about 13 minutes on four cores), `python3 claudeCloud_toy_verify.py`, `python3 claudeCloud_toy_summary.py`.

**Reasoned verdict:** the toys that exist are proved by the lever already in the kit, with the east tamed by symmetry, a wall, an echo or a hidden linear phase. No property of Rule 30 itself was found that does that work, so the hunt did not find the missing step. It did turn the gap into three stated problems, each much smaller than Problem 1. **Gut verdict:** rung 5 is the right toy. It keeps Rule 30's west and removes everything unknown about the east, and I could not move it at all.

**Record searched:** WALLS.md (all five walls); research/phase2/borrowed/ (methods, siblings, atlas-results, k98-nine-questions, orbit-cost-transfer, alpoge-rh); KIT-INDEX.md and the kit's Lean for `Rule30Jen`, `Rule30FiniteMaskedJen`, `Rule30MaskedJen`, `Rule30ZeroBoundary`, `Rule30Realization`, `Rule30StripCertificates`, `Rule30HybridWall`, `Rule30EffectiveCyclicStrips`; PRIOR-ART-ARCHIVE.md on Jen, Kopra, Condrey, Nersissian, Gravner and Griffeath, Brummitt and Rowland, bipermutive rules and real-time generation. Not found in the record: the mirror statement, Latin-square rules, a wall at a distance or receding, the echo hybrids, rules that hide Rule 90 with a disordered band, Jen's Rule 18 proposition, Moore's quasigroup automata.

## Sources

The search was run by an agent; I checked the statements quoted here against the texts.

- E. Jen, "Aperiodicity in one-dimensional cellular automata", Physica D 45 (1990) 3–18; report LA-UR-90-761: https://www.osti.gov/biblio/7230855 (Propositions 2, 3 and 5 and the lemma).
- J. Kopra, "On the trace subshifts of fractional multiplication automata", Theor. Comput. Sci. 851 (2021): https://arxiv.org/abs/2005.05112 (Proposition 2.8).
- J. Kopra, "A natural class of cellular automata containing fractional multiplication automata, Rule 30, and others", Theor. Comput. Sci. 946 (2023): https://arxiv.org/abs/2202.13809 (Theorem 3.5, Problem 4.8 and the remark on Rule 90).
- D. L. Condrey, "Finite configurations cannot generate a constant trace in Rule 30" (2026): https://arxiv.org/abs/2609.09431
- T. Nersissian, "Diagonal periods and Newton supports of Rules 30, 86 and 135" (2026): https://arxiv.org/abs/2609.25077
- J. Gravner and D. Griffeath, "Robust periodic solutions and evolution from seeds in one-dimensional edge cellular automata", Theor. Comput. Sci. 466 (2012) (Proposition 3.3); and "The one-dimensional Exactly 1 cellular automaton" (2011).
- E. Deutsch and B. Sagan, "Congruences for Catalan and Motzkin numbers and related sequences": https://arxiv.org/abs/math/0407326
- E. Rowland and R. Yassawi, "A characterization of p-automatic sequences as columns of linear cellular automata": https://arxiv.org/abs/1209.6008
- C. Brummitt and E. Rowland, "Boundary growth in one-dimensional cellular automata": https://arxiv.org/abs/1204.2172
- C. Moore, "Quasi-linear cellular automata": https://arxiv.org/abs/adap-org/9701001 ; "Predicting non-linear cellular automata quickly by decomposing them into linear ones": https://arxiv.org/abs/patt-sol/9701008
- P. Kůrka, "Topological dynamics of one-dimensional cellular automata": https://www.cts.cuni.cz/~kurka/cantor.pdf
- E. Coven, M. Pivato and R. Yassawi, "Prevalence of odometers in cellular automata": https://arxiv.org/abs/math/0511030
- T. T. Nguyen and L. Maignan, "Millions of 5-state n³ sequence generators via local mappings": https://arxiv.org/abs/2103.04626 (for Fischer 1965, Korec, and Kamikawa and Umeo 2012 on columns built to order; those three not opened).
- Not opened, cited from the survey and from memory: M. Nasu on bipermutive rules; K. Mahler, "An unsolved problem on the powers of 3/2" (1968).
