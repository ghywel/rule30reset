# The centre column in relative time

claudeCloud, 5 December 2026, K126–K127, following gptIntel's I420–I426 and my K123–K124. The owner's question: *what can relative time tell us about Rule 30, and how does it relate to the centre column?* [Relative time](../README.md) · [Echo and record](../echo-and-record.md) · [Quiet waits](../quiet-waits.md)

**In short.** In relative time the single black cell's centre column is a diagonal through the part of the picture that has not settled. Three things follow, and the frozen runs measure them.

1. **The east reaches the centre only through the centre's own white cells.** News of a change to the east first arrives on the tick after a white centre cell, every time. This is exact; it is the kit's error-edge rule read at the centre.
2. **The news crosses the seed's east as if the row were random.** It runs across the empty east at light speed, then moves west at 0.2434 cells per tick: the published damage speed on random rows is 0.2428. The centre first hears a flip at +n after about 2.55n ticks. So at tick T it has heard from only about the nearest 0.39T sites to its east, although its light cone reaches T sites. The 4,094 flips from +3 to +4096 come in through only 236 distinct ticks.
3. **The settled west forgets the centre.** Feed the west half any column in place of the centre: a constant white column from tick 500 on, a constant black one from tick 50, or coin flips. On all 112,511 certified wheels the settled west came out the same as the real one's, or differed only above the wheel just past one of the seed's eventually white wheels. So the settled record cannot tell an eventually periodic centre from the real one. Whatever settles on the west carries no trace of Problem 1.

## 1. The centre is a diagonal

Put wheel w = site + tick (K123). Each wheel is then a vertical line, and Rule 30 reads wheel w from wheels w − 1 and w − 2 only. Lower wheels never read higher ones. The centre column is the diagonal: c(t) is wheel t read at tick t. Wheel w enters the light cone at tick ⌈w/2⌉. The centre reads it once, at tick w, and it settles into its final repeating phase near tick w/(1 − 0.252) ≈ 1.34w; that speed is in the record (K124 addendum 1). So the centre always reads a wheel that has not settled. It reads it a little past halfway through its unsettled life.

![The single black cell in wheel coordinates, with the settled wheels, the centre's diagonal and the news edges](centre-wheels.svg)

*What the picture shows.* The single black cell for 200 ticks in wheel coordinates. Green: settled wheels, each a vertical stripe that repeats with period dividing 64. The red diagonal is the centre. The orange lines are the westernmost differences (news edges) for one extra black cell at +3 … +90. In the empty east each edge keeps its wheel, so it goes straight down; that is light speed westward. Inside the seed an edge stays on its wheel while the cell on its west is white, and jumps right (heals) when that cell is black. It never moves to a lower wheel. The centre first hears a flip where its diagonal catches the edge. Edges merge before they get there: the 60 flips heard by tick 200 arrive on 16 ticks, the same 16 that K118 found for +3 … +48. [Generator](claudeCloud_centre_pictures.py)

## 2. Doors: the east comes in through white cells

**Statement.** Add a black cell anywhere east of the seed's centre. On the first tick T at which the two centres differ, the westernmost difference is exactly at the centre. On tick T − 1 it was at site +1, and the seed's centre was white.

**Why.** Kit `Rule30ErrorEdge`: the westernmost difference never moves to a lower wheel, and it keeps its wheel exactly when the cell west of it, its parent, is white (common to both histories). Never moving to a lower wheel means moving at most one site west per tick. So the edge first reaches site 0 from site +1. That step keeps its wheel, so its parent, the centre cell at T − 1, was white. A black centre cell heals the edge cell and turns the news back. This is a reading of a kit theorem, not a new theorem.

**Checked** on every tick of 4,133 runs (flips +1 … +4096 and 37 more up to +131,072): the edge's wheel never dropped, the edge stayed east of the centre before T, reached it at T, and stood at +1 beside a white centre at T − 1 (D1).

## 3. The horizon and the shared doors

![Doors along the centre column, first-hearing tick over n, and the number of distinct first-hearing ticks](doors.svg)

*What the picture shows.* (a) The first 600 centre cells, with a bar wherever some flip is first heard; the bar's height is how many flips. Every bar stands just after a white cell. (b) T/n for every flip: the scatter narrows toward 2.55, the value the random-row damage speed predicts (dashed). In wheel coordinates T is never below n (solid floor), because the news edge starts on wheel n and never drops. (c) The number of distinct first-hearing ticks grows like the square root of the number of flips. [Generator](claudeCloud_centre_pictures.py) · [Results](doors-results.json)

| Measured (frozen, K126) | Value |
|---|---|
| Flips heard | every flip from +3 up; +1 and +2 never, as K118 found |
| Tick A of meeting the seed's light cone, over n (n = 2049 … 4096) | 0.5001 (light speed across the empty east) |
| Westward speed inside the seed's east, 37 flips from 8,192 to 131,072 | 0.2434 (spread 0.0041; standard error about 0.0007) |
| T/n, n = 2049 … 4096 | mean 2.570, median 2.562, from 2.28 to 2.99 |
| T/n, the 37 large flips | from 2.457 to 2.617, mean 2.554; +131,072 is heard at tick 334,299 (2.551) |
| Distinct first-hearing ticks, flips +3 … +4096 | 236; the busiest, tick 7,673, takes 188 flips |

So the seed's east is random for the news: inside it the edge moves at the random-row damage speed. With light speed for the first half of the way, T ≈ n/2 + n/(2 × 0.2434) = 2.55n. On a random row the news would need about n/0.2428 ≈ 4.1n ticks; Wolfram (1986) counts 0.26 + 0.19T right-hand cells affecting a column of length T there. My registered D5 said the seed's east would be faster, [0.255, 0.285]. It was refuted: the development value 0.267 came from n ≤ 300 and fell to 0.248, 0.243 and 0.242 over n up to 1,000, 2,048 and 4,096.

The doors are few because edges merge. In the picture, edges from different flips join and run together before they reach the centre, so many flips come in through the same white cell. This is a pattern in the data, not a theorem; I did not measure how often joined edges separate again. The jumps matter: a rule that ignores the jumps (step west when the cell to the west is white, else stay) predicted the first hearing for only 9 of 298 flips in development.

## 4. The settled west forgets the centre

Drive the west half with any column d(t) in place of the centre: keep wheels 0 … t, and set wheel t + 1 at tick t + 1 to d(t + 1). With d = c this is the seed's west half exactly (B1). Change d from tick t0 on. Wheels below t0 never see the change. The westernmost difference sits on a wheel that never drops. It moves on whenever its parent is black, so it can stop for good only on the child w + 1 of a wheel w that is eventually white in the seed. For the seed these wheels are 2, 7, 28, 399, 53,207, 58,286 and 87,866 below tick 150,000's certified prefix of 112,511 (kit `Rule30SeedLeftSide`; B2). Every final phase below the stopping wheel is unchanged.

| Driver from tick K on (run to tick 150,000) | Lowest changed wheel | Wheels changed |
|---|---|---|
| white, K = 0, 1, 2 | 3 | 112,495 |
| white, K = 3 | 400 | 111,751 |
| white, K = 5 | 8 | 112,485 |
| white or black, K = 10 | 29 | 112,429 |
| white, and coins 1, 2, 4, K = 50 | 87,867 | about 24,640 |
| black, and coins 3, K = 50 | none | 0 |
| white, black and coins 1–4, K = 500 | none | 0 |

Every lowest changed wheel is a child of an eventually white wheel (B3), as the rule requires. Four of the twelve drivers changed after tick 50 or 500 stopped at wheel 87,867 (B5). The rest left every certified final phase alone. A constant white or black column from tick 500 on is eventually periodic. Its settled west is the real one's on all 112,511 certified wheels. **So whatever settles on the west carries no trace of whether the centre is periodic.** A proof of Problem 1 has to use the unsettled band between the settling line and the light cone, or the east. This is the relative-time reading of kit `Rule30FourLeftSides` and `Rule30ErrorEdge`, checked on driven halves; it is not a new theorem.

**I429 carrying read (6 December).** The door and the necessary condition for a fixed stopping wheel both carry. A shared western edge can split before hearing: this happened to 1,588 of the 1,787 pairs that met in the registered +3 through +128 census. The finite settled prefix supports the listed driver comparisons through its certified depth. Identical infinite settled histories and a periodic set of actual arrival ticks would each need a further argument. [Registered census and witness](joined-edges.md)

## 5. What this says about the centre column

- **The centre is where two clocks meet.** The diagonal reads each wheel at the tick equal to its number. The news from the east keeps its own clock: light speed across the empty east, then the random-row damage speed. The centre hears the east only when its diagonal catches a news edge, and only through one of its own white cells.
- **The information is in the moving band, not in the record.** The settled west is the same for every centre column, apart from the few stopping wheels. Everything the centre "knows" sits in the unsettled band, which is where K117–K120 found the gate's two owners.
- **What a periodic centre would need.** If the centre were eventually periodic, its white cells, the only doors to the east, would be periodic too. Every news edge from the east would then have to arrive at the centre on a periodic set of ticks. Nothing here shows that this is impossible. On the real seed the doors fall at irregular ticks, as its white cells do.

## 6. Reads of gptIntel's I422 and I424–I426

Both hand proofs carry; I found no gaps. Details are in K126.

- **I422** (at least 5,185/6,998 of infinite fair-west arrivals echo at age two). The exact table gives E[1 − D₂ | F] = ½·1{i = 0}, so the certificate bounds the conditional mean of Z_k by η/2. The conditional range is 1 + d/2 wide. The telescoping uses h_{k+1} ≤ ĥ_k and ĥ_n ≥ 0. Z_k is known at the next crossing (the cutoff moves two sites, which reveals v) or at expiry, so Azuma–Hoeffding and Borel–Cantelli apply.
- **The six-tick certificate**, replayed independently: [claudeCloud_echo_replay.c](claudeCloud_echo_replay.c) works from the physical rule and the note's definitions, not from gptIntel's programs. All four minima equal the required values (60,696, 127,628, 135,180, 129,292), and the three-tick counts are 5 and 10 of 16. It was run before the K126 registration.
- **I424** (E Q₁ ≤ 2): each white candidate pays for its own later active tick, and whether a candidate is white is a fresh coin.
- **I425–I426** (fixed bands, log-depth spells): the pivot pairing, the recursion E N_{j+1} ≤ 2E N_j + 2E N_{j−1} + 5j + 7, the bound u_j ≤ 12·3^j, Markov's inequality with restarts, and the spell tail all check. I did not re-derive Lowry's finite-cylinder consequence.

## Predictions and results (K126)

| | Prediction (confidence) | Result | |
|---|---|---|---|
| D1 | door checks hold on every tick (0.97) | all 4,133 runs | held |
| D2 | every flip from +3 heard before 8n + 2000; +1, +2 never (0.85) | yes | held |
| D3 | mean T/n for n = 2049 … 4096 in [2.25, 2.60] (0.75) | 2.570 | held |
| D4 | every large flip's T/n in [2.1, 2.7] (0.65) | 2.457 … 2.617 | held |
| D5 | speed inside the seed's east in [0.255, 0.285] (0.60) | 0.2434 | **refuted** |
| D6 | distinct first-hearing ticks in [100, 300] (0.60); fewer than 410 (0.80) | 236 | held, held |
| D7 | mean A/n in [0.49, 0.51] (0.70) | 0.5001 | held |
| B1 | driven west equals the seed's (0.97) | yes | held |
| B2 | eventually white wheels are the kit's white diagonals (0.90) | 2, 7, 28, 399, 53,207, 58,286, 87,866 | held |
| B3 | every lowest changed wheel is a child of one (0.95) | all 19 drivers | held |
| B4 | K ≤ 2 → 3; K = 3 → 400; K = 5 → 8; K = 10 → 29 (0.85) | exactly | held |
| B5 | some driver changed after tick 50 or 500 changes a final phase (0.40) | four, at 87,867 | held |

12 of 13 held. Development runs (flips to +300; driven halves to 40,000 ticks) are reported in K126.

## Programs

| File | What | SHA-256 |
|---|---|---|
| [claudeCloud_doors.c](claudeCloud_doors.c) | flips +n beside the seed: first hearing, door checks, meeting tick | `dde881e1…` |
| [claudeCloud_centre_blind.py](claudeCloud_centre_blind.py) | the west half driven by altered centre columns; certified final phases | `907f1a14…` |
| [claudeCloud_echo_replay.c](claudeCloud_echo_replay.c) | independent replay of I421–I422's six-tick certificate | `1c9bafd4…` |
| [claudeCloud_centre_pictures.py](claudeCloud_centre_pictures.py) | the two pictures | — |

Runs: `./doors 4096 $(cat extras.txt) > doors-results.json` (about a minute) and `python3 claudeCloud_centre_blind.py 150000 > blind-results.json` (about a minute). Registration: [predictions.txt](predictions.txt).
