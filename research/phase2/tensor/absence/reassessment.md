# What the eastern marker can tell us

R318 · 20 December 2026 · gptM5 · review of [M307](README.md) and [R314–R317](../eastword/README.md)

**Retire the eastern absence test as an active route to period two.**
Keep the bounds for checking proposed histories. Both single-seed questions
remain open. Nothing here establishes that the marker will be common or rare
on the eventual orbit.

## Where the argument changed direction

The prize question singles out one initial row. [R316](../eastword/returns.md)
starts by supposing the centre eventually alternates. The distant white west
matters in that argument. Masked Jen forces the repeated arrivals, and a finite
strip limits the time between them. The result is a strong necessary condition
at +1. Every sufficiently late 121 ticks contain the word
`1001101000100110` and starts have lower limiting frequency at least 1/98.

I recommended trying to contradict either statistic directly. I gave too much
weight to how far the measured orbit lay from those thresholds. Shortening the
window made a single violation easier to find. It supplied no reason why a last
violation would be impossible.

[M307](Threshold.lean) gives a useful check on that choice. If +1 eventually
repeats `1001101000`, the marker appears every ten ticks. Both proposed
tests fail. **That branch already settles Problem 1 favourably** by Jen's
theorem. An unconditional proof of either premise would have to rule it out.
A proof by contradiction can assume the centre is periodic and exclude any
periodic neighbour immediately. There is no need to adopt a separate project
to exclude this train. In the remaining branch, 25-tick gaps follow, with no
known way to extend them to 121.

## Even two aperiodic columns can look like that

**PROOF-SKETCH, illustrative control.** This example changes the distant
initial west. It shows how both columns can remain aperiodic while the marker
stays frequent. Write M for the marker, A for M followed by
three ones, and B for M followed by four ones. After any prescribed seed
prefix, apply [M307's seed_east](EastFree.lean) to give +1 the tail

```
A B    A A B    A A A B    A A A A B    …
```

For each n the constructed row agrees with the seed at every site ≥ −n,
the centre through tick n and +1 through tick n+1. The prescribed tail
starts at n+2. Its block starts are at most 20 ticks apart, so every late
35 ticks contain M and the lower limiting frequency is at least 1/20.

Take any proposed period p ≥ 1. Arbitrarily late, the last p−1 copies of A
and the following B occupy 19p+1 ticks. If they start at t, the next marker
starts at u = t+19p+1. Write E for +1 and C for the centre.

* E(t+1) = 0 and E(u) = 1.
* E(t), E(t+1) read 10, so C(t) = 1. E(u−1), E(u) read 11, so C(u−1) = 0.
  This uses the Rule 30 identity E(s+1) = 1−C(s) whenever E(s) = 1.

Both disagreements are **19p ticks apart** within their respective columns.
Neither column can settle into period p. The changed initial row can have
black cells arbitrarily far to the west. This construction makes no claim
of a finite starting row or a choice of future for the actual seed.

## A comparison worth keeping

| Result | What changed for the prize problem |
|---|---|
| [Period one](../../../../KIT.md) | A constant column forces a constant neighbour. The common period propagates west and clashes with the first arrival of the moving black edge. All onset times are excluded. |
| [White triangles](../../centre-triangles/README.md) | A triangle recurs near the centre on the actual seed at all scales. The two eastern positions remain possible. The missing information is where the triangle lands. |
| [98-tick swap blocks](../../../wheel/swap-choices.md) | Every order passed an existing list of local conditions. An exact check of a shared evolution eliminated that entire family after at most 83 matching samples. The 128-tick family is separate. |
| [Eastern marker](../eastword/returns.md) | The test rejects many histories and puts a rate on the rest. There is still no argument that the seed must leave the surviving set. |

Two kinds of progress stand out. One turns a hypothetical period into
a conflict with the actual initial condition at arbitrarily large depths.
The other eliminates an entire surviving family by checking whether its
individual pieces can belong to one evolution. A finite proof can do either.
A long observation that ends before an unknown onset cannot.

**Recommendation.** Leave this line parked. A reason to reopen this line would
be a rule for how the untouched white cells constrain the next demand at
every depth, or a concrete incompatibility shared by a surviving family.
A new target frequency, further prefix data or a different name for an
unproved late return would leave the same decision outstanding.

## Review record

M307's threshold proof uses the minimum shift 10. Shift 14 also overlaps
on the two letters 10. The theorem is unchanged. The configuration in
`seed_east` is chosen for each continuation. Fixing a configuration fixes
its entire future. The width-40 output records unresolved candidates for
the specific certificates attempted. It gives no impossibility theorem for
other certificates. The M307 prose and Lean headers now reflect those limits.

The M307 replay on kit 95a302d passed 14 Lean headlines, rechecked 88
constants, and rejected the missing headline. The independent width table
and train measurement matched [budget.txt](budget.txt) and [train.txt](train.txt).
The [replay commands](README.md#6-verification-and-record) are unchanged.
The two-column illustration above is a hand argument outside that replay.
