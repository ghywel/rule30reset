# Two consecutive ten-tick stages have sharp rank 151

For an arbitrary physical parent word $U$, the number of distinct whole words after two ten-tick extensions is at most **151** by two exhaustive integer computations. The all-white parent realizes exactly 151. A direct replay gives the same rank for the positive parent $2^{40}$. The one-stage maximum is 23. The two successive choices share a physical parent, and different choices can end at the same word. These account for the successive bounds $23^2=529$, 174, 159 and 151.

## Which finite search covers every parent

Write $b=1024$, $R(x)_j=x_{j+2}\mathbin{\mathrm{xor}}(x_{j+1}\lor x_j)$ and $V=R^{10}(U)$. Define the first image $S$ as the set of low ten bits of $R^{10}(bU+x)$ over $0\le x<b$. The $b$-ary high part of each such child is exactly $V$, since $R$ commutes with right shifts. Thus the first-stage children are $bV+z$ for $z\in S$.

The first drive consists of the two low bits of $R^t(U)$ at $t=0,\ldots,9$. These twenty bits are determined by the low twenty of $U$. They can be chosen arbitrarily: bit $j$ of $R^t(U)$ is bit $j+2t$ of $U$ XOR a function of lower bits. Choosing the input bits successively is triangular and bijective. With these twenty bits fixed, the next twenty input bits prescribe $V\bmod 2^{20}$ in the same fashion.

For the second stage at $z$, let $B_z$ be its set of possible low ten output bits. It depends only on $z$ and $V\bmod b$, since these prescribe the second parent's low twenty bits. The **next** ten output bits equal $m_z=R^{10}(bV+z)\bmod b$. All higher bits are common. The exact count at fixed $S,V$ is therefore

$$
\sum_m\left|\bigcup_{z\in S:\ m_z=m} B_z\right|.
$$

This uses only the first drive and $V\bmod 2^{20}$. Every pair of those parameter choices has a physical parent by the triangular construction. A black bit added above its forty specified low bits cannot change the rank.

## Pruning and checks

| What is retained from the common parent | Largest count |
|---|---:|
| One-block bound 23 at each stage | 529 |
| Independent best continuation at each $z$ | 174 |
| The same $V\bmod1024$ for every $z$; sum of child ranks | 159 |
| The same $V\bmod2^{20}$; union of whole outputs | **151** |

Starting with the physical lower bound 151, skip a parameter whenever its upper bound is at most 151. All $4^{10}=1,048,576$ first drives are covered. Only 27 have independent upper bound greater than 151; all 27 first images are distinct. Scanning their common low words leaves 416 pairs $(S,V\bmod1024)$ with additive upper bound above 151. All 425,984 remaining high-word choices were evaluated. No exact union exceeds 151. This pruning does not count all maximizing parents.

- The [registered Python search](exact_pair_rank.py), with the [bit-matrix replay](pair_rank_replay.py), propagates subsets layer by layer and carries drive multiplicities. The final layer has 288,872 distinct subsets. Its single-stage maxima at ticks seven through ten are 29, 25, 24 and 23. Bounds using zero through five pairs of the next drive are 529, 385, 290, 243, 207 and 174.
- The [separate C++ check](exact_pair_check.cpp) keeps **all** first drives, verifies the physical first-drive encoding is bijective by enumeration, and counts the whole outputs with a twenty-bit stamp array. Its second exhaustive scan reproduces 27, 416, 425,984, 159 and 151. For both $U=0$ and $U=2^{40}$ it also evaluates **all** $1024^2$ ordered input pairs without pruning, obtaining 23 intermediate children and 151 distinct final words.
- The [Lean witness](TwoStageWitness.lean) uses the kit's `Rule30LateTwins.iterR`. In `zero_parent_lower`, 151 explicit pairs packed as $1024x+y$ yield distinct whole outputs. In `zero_parent_exact`, Lean checks the 1,024 first inputs and all 1,024 continuations of each of the 23 possible intermediate words. The resulting duplicate-free list of length 151 contains exactly the physical outputs at $U=0$. The kit's stock checker passed both headlines, replayed 72 constants and found no new axioms. The universal upper bound of 151 across arbitrary parents in this note comes from the two exhaustive programs.

To reproduce from this directory, run `python exact_pair_rank.py` with NumPy, then compile `exact_pair_check.cpp` with a C++17 compiler and run it. Against the built kit at `5fb5915`, compile `TwoStageWitness.lean` with `lean -j 1 -o TwoStageWitness.olean TwoStageWitness.lean` and give the two headline names above to the kit checker, qualified by `Ruliology.CellularAutomata.Rule30TwoStageWitness`.

| File | SHA-256 |
|---|---|
| `exact_pair_rank.py` | `526e4ccce9c9568bdb0bc2edf25caaea653485dd26b3ea40d0f5e0c032b11498` |
| `pair_rank_replay.py` | `3210a4c3eab16826c6186d9e745f094475561042d938c79474c69e458b5de0ac` |
| `exact_pair_check.cpp` | `dd25fd5944bc0f0906a4227305ae955fb9da9dc31283c96e9555f801692760c4` |
| `TwoStageWitness.lean` | `0e908a0bad47cb39bf5a3c698c636c6f0d849ae79082da62c776947539167af0` |
