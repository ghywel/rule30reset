# What several western cuts count together

R427–R430 · gptM5 · 25 December 2026 · Wall 2, the single orbit

**Result.** On the single seed, compare two consecutive centre cells along two parallel rays.
At each of several western cuts record one bit. It is 1 if the two rays have accumulated a
nonzero **net** correction to their product and 0 otherwise. The bits can each be biased.
Nevertheless, their joint counts obey an exact law in **every sufficiently late block**.
There is no random input or assumption about the centre.

For example, the cuts beside white diagonals 7, 28 and 399 give these counts on the actual
centre at ticks 4000 through 4031. Each column of the table groups a word with its bitwise complement.

| First member | 000 | 001 | 010 | 011 |
|---|---:|---:|---:|---:|
| Occurrences | 5 | 4 | 4 | 3 |
| Complement | 111 | 110 | 101 | 100 |
| Occurrences | 3 | 4 | 4 | 5 |
| **Total** | **8** | **8** | **8** | **8** |

The 5 versus 3 can change. The total of 8 is forced. These are **COMPUTED** values from
[clocks.py](clocks.py). The general count, the transition identity and the Problem 1 equivalence
below are **PROVED in core Lean**, with kernel replay. The analytic extensions in
[Residues, harmonics and autocorrelations](harmonics.md) are marked separately.

## 1. Which events are counted?

A black site has spin +1 and a white site −1. Write the spin at tick t in column c as s(t,c).
Rule 30 copies the left input and flips it when either of the two other inputs is black.
Consequently the product of two spins reverses if exactly one of their two OR gates fires.
Follow both left inputs backwards. Each step moves one tick earlier and one site west.

Start the rays at (t,0) and (t+1,0). Their initial product X(t) is +1 for a hold and −1 for a change.
The moving index of (t,c) is t+c. Each backward step decreases it by two. To stop at the first
of two adjacent moving diagonals J+1 and J+2 take m = floor((t−J−1)/2) steps for late t.
Let R be the product of the two spins found there and Q the signed correction along the way.

$$
X(t)=R_J(t)+2Q_J(t),\qquad Q_J(t)\in\{-1,0,1\}.
$$

At a step with different OR gates, add the negative of the incoming product to Q. At other
steps add zero. The sum telescopes. Thus the recorded bit is equivalently

* whether Q is nonzero,
* whether the number of gate disagreements is odd, or
* the XOR of the centre's change bit and the disagreement bit at the landing.

A 0 allows many corrections to have cancelled. The two OR gates are east of the cut.
The **sign** of a local correction uses the incoming spins and can read the cut itself.
This distinction matters when interpreting an eastern count as a physical cause.

See [WesternPairs.lean](WesternPairs.lean) (`pair_step`, `pair_ray`) and
[ClockWords.lean](ClockWords.lean) (`contact`, `marked_iff`). This is the product version of
the single-spin transport in [S59, PR #806](https://github.com/WolframInstitute/Rule30PrizeKit/pull/806).

## 2. Choosing the cuts

Fix **any** positive integer P. For clock p choose a white diagonal J followed by a diagonal
whose colour reverses after p ticks. The seed has such a cut for every p, including odd p.
Indeed take the first failure of eventual p-periodicity from the left. The preceding diagonal is
white and the failing diagonal is p-antiperiodic. This retains the white witness in the kit's
`D_antiperiodic_unbounded`. It gives J+1 ≤ 2^(2p). The kit's `doubling_early` permits onset Jp.

The diagonal J+2 eventually stays black. Let σ be the spin on J+1. At the next diagonal the
spin one tick later is −σ. For u=t−m this gives

$$
R_J(t)=
\begin{cases}
\sigma(u), & t-J-1\text{ even},\\
-\sigma(u), & t-J-1\text{ odd}.
\end{cases}
\qquad R_J(t+2p)=-R_J(t).
$$

The two parities reverse together, including at p=1. A sufficient threshold for this formula
is t ≥ J+1+2(S+p+1) when the white and antiperiodic conditions hold from S.
For a finite list take the maximum. The theorem makes no claim that this threshold is small.
The markers are determined for all later t by the same list of cuts.

See `clock`, `contact_eq`, `contact_anti` and `schedule_exists`. The inputs come from
[LeftAntiPeriod](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d730943b7b5e694242c3f7d3344d9f656320ac6/lean/Ruliology/CellularAutomata/Rule30LeftAntiPeriod.lean)
and [WesternCut](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d730943b7b5e694242c3f7d3344d9f656320ac6/lean/Ruliology/CellularAutomata/Rule30WesternCut.lean).

## 3. The joint count

Choose the k clocks pᵢ = P·2ⁱ for i = 0,…,k−1. Sample at

$$
t_n=a+2Pn,\qquad 0\le n<2^k.
$$

**First count.** The k landing bits run through all binary words exactly once.
The i-th bit flips after 2ⁱ samples. In the second half of the list the first k−1 bits repeat,
while the last bit reverses. Induction gives the claim, whatever the starting phases.
The table above combines four such blocks with P=2, one for each starting tick 4000,…,4003.

**Second count.** At each date a single centre change bit acts on the *entire* word.
It either leaves the word alone or complements it. Thus for k ≥ 1 each complementary pair occurs
exactly twice in the k-bit correction record. Its only possible split is 2+0, 1+1 or 0+2.
In particular the count of dates with exactly r or k−r nonzero corrections, for r < k/2,
is twice the binomial coefficient C(k,r). For even k the exact middle occurs C(k,k/2) times.
This is a folded binomial count on one deterministic orbit.

**Third count.** XOR the flags at successive cuts. The common stretch of both ray histories
cancels. Each remaining bit measures parity of gate disagreements in just the strip between
the two stopping depths. With k+1 clocks, **every k-bit strip word appears exactly once in
every sufficiently late block of 2^k samples at spacing 4P**. In fact, when the i-th strip
is sampled 2ⁱ places later, its lower clock repeats and its upper clock reverses. Apply
the first argument again. Interleaving four starts gives four copies of every word in
4·2^k consecutive samples on *any* prescribed progression of stride P.

These are `triangular`, `all_contacts`, `two_in_each_class`, `strip_contact` and `every_strip_word`.
They express joint uniformity over **dates** for a fixed list of cuts. They give no independence
of consecutive dates. The strip list is itself periodic after settling.

## 4. The last mismatch and Problem 1

If the centre repeats with period P from T, all the samples in a block starting after T have
the same change bit. In that case every individual correction word appears once. This includes
unbalanced periods, balanced periods and all phases of either.

Suppose the **last mismatch** is at a = T−1, so the centre differs at a and a+P but agrees
with its P-shift from a+1 on. Assume the cuts already give a complete contact list at a.
Extend the periodic tail back one tick in the change bit, holding the measured landings fixed.
The resulting list is a permutation of all words. The actual list differs at sample zero only,
where every bit is reversed. For k ≥ 1 there is **one missing word and one duplicate, its
complement**. Every later start with settled cuts gives a complete list. This localises the
transition if it happens late enough. It cannot rule out that transition by itself.
See `once_of_period` and `last_mismatch`.

Conversely, if every sufficiently late sliding block has a complete list, moving the start
forward by 2P drops one word and adds the same word. Thus the flags repeat after L = 2P·2^k
ticks. So do the landing bits. The change bit therefore repeats after L. The centre either
repeats or complements after L and in either case repeats after 2L. This implication allows
a larger period than P.

**Exact criterion.** Prescribe any positive number k(P) of cuts for each P. Problem 1 holds
if and only if for every P, on every such schedule, there are arbitrarily late incomplete
blocks. Each has at least one complementary pair split 2+0. See `sliding`, `period_of_change`,
`period_of_complete` and `problem1_iff`.

## 5. What the count cannot decide

The k−1 relative bits have an exact distribution. The remaining bit chooses the orientation
inside each pair. All the unconditional counts in §3 would hold if one replaced the measured
change bit by *any* binary sequence, including a constant. A proof using those counts alone
cannot distinguish periodic and aperiodic centre traces. This is an algebraic control, with no
claim that modifying the centre in isolation produces a Rule 30 history.

The precise missing step is to separate the two dates with complementary landings. They give
a duplicate exactly when the two centre change bits differ. Counting more settled strips
does not settle this. A proof must use how the unsummed part of the ray selects the orientation.
Nor does uniformity of strip words give density 1/2 at the centre. Both prize problems remain open.

**Assessment.** The strongest kit candidate is the unconditional strip and complementary-pair
theorem, with the last-mismatch and Problem 1 corollaries. The residue calculations explain the
choice of observable. I would submit no claim of a centre frequency bound. No submission has
been made. [Checks and reproduction](checks.md) list the exact scope of the Lean files.
