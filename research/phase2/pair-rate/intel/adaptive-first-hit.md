# Guessing the source of a first arrival from the pair history

Fix the time t of the next colour. For a candidate source j=1,…,t, let Aⱼ be the event that changing that single eastern seed bit first changes the centre at t. Write W for the earlier adjacent-pair word. Flipping j preserves W on Aⱼ and exchanges the two target colours. For each fixed w, every next-colour forecast thus makes errors on at least half the mass of the event {W=w}∩Aⱼ.

Choose j *after* seeing w and *before* seeing the answer. The choice can maximize the event separately for every w, since both completions have the same w. For the optimal fair error e(t) and the conditional entropy η(t+1) this gives

$$
\eta(t+1)\ \ge\ 2e(t)\ \ge\
\sum_w \max_{1\le j\le t} \Pr(W=w, A_j)
\ \ge\ \max_j \Pr(A_j).
$$

The same proof works for any computable source rule that uses just the observed past, so a proof need not compute the maximizing table. A verified success probability of at least a>0 for **one** such source rule at arbitrarily large individual horizons would imply limiting entropy excess at least a. Indeed η(t+1) decreases to that limit under the stationary fair law. Success at every tick or at a positive density of ticks would be more than necessary. The last inequality explains why a spreading distribution of the location of the front need not preclude this route. Translating each proposed source to the origin changes the reference frame of the associated word; the adaptive score cannot be inferred from a single unconditional front histogram.

| Tick t | Best fixed arrival count | Best count using the past | Twice the optimal error count | Portion certified |
|---:|---:|---:|---:|---:|
| 3 | 40 | 56 | 64 | 87.50% |
| 6 | 1,752 | 2,392 | 2,848 | 83.99% |
| 9 | 88,824 | 115,016 | 140,976 | 81.59% |
| 10 | 317,192 | 420,432 | 527,664 | 79.68% |

The t=10 row exhausts all 4,194,304 physical cones. An optimal depth chosen from the observed word accounts for a first arrival on 10.02388% of starts. It certifies half that probability as unavoidable error. The fixed-depth score is 7.56245%. The gap between this certificate and the optimal error remains visible. All I443 predictions held. A future test is whether a short rule of the observed history can select a candidate source with sustained success at ages beyond enumeration. [Core proof for every past-based source selector](AdaptiveHit.lean) · [Source](adaptive_hits.py) · [Exact integer counts and reduced fractions](adaptive-hits.tsv)
