# Why exactly half in Mahler's question?

[One half](README.md) · [Integer proof in Lean](Carry.lean) · [Checks](checks.md)

[Kurt Mahler's 1968 question](https://ems.press/books/dms/252/4994) asks whether some positive real α has

$$0\le\{\alpha(3/2)^n\}<1/2\quad\text{for every integer } n\ge0.$$

Braces mean the fractional part. This formulation is called the Z-number problem. It is separate from Mahler's classification of transcendental numbers. It can also be viewed as a state machine. At every tick multiply the state by 3/2 and reject it if its fractional part reaches half. What distinguishes this from the Rule 30 centre question is the condition on the orbit. Mahler forbids even one visit to the upper half. Rule 30 Problem 2 asks for a long-run frequency on one particular orbit.

## The next integer is forced

Write a surviving state as x=g+r, where g is an integer and 0≤r<1/2. At the next step require the same of x′=g′+r′.

* If g is even, the fractional contribution 3r/2 must stay below half. Thus r<1/3 and g′=3g/2.
* If g is odd, there is already a half in 3g/2. To get back into the allowed interval we must carry one, requiring r≥1/3. Then g′=(3g+1)/2.

So the next integer has to be the ceiling of 3g/2. Increase the allowed width by *any* positive amount, leaving its start at zero, and both x=1 and x=4/3 become admissible together with their next values. They share g=1 and lead to integer parts 1 and 2. The strict upper endpoint matters.

Two infinite survivors starting with the same g would have the same integer parts forever while their distance grew by 3/2 each tick. Their initial distance must be zero. This recovers the local reason for Mahler's at-most-one-per-unit-interval result. It does not decide whether there is even one survivor.

## A classification of the multipliers

**PROOF-SKETCH with the integer step checked in Lean.** Let p>q≥1 be coprime integers. Restrict both x and (p/q)x to have fractional parts in [0,h), with 0<h≤1. Call a width unambiguous if each g permits at most one next integer. A g with no possible transition is allowed.

**Half is the largest unambiguous width exactly when p=q+1.** This includes doubling, 3/2, 4/3, 5/4 and every subsequent ratio of consecutive integers. Since the interval starts at zero, a change of origin can change the answer.

Here is a general formula, including the endpoints.

$$h_*(p,q)=\min_{0\le j<q,\ j\text{ integer}}\max\left(\frac j q,\frac{q-j}{p}\right).$$

Write K=qg′−pg=pr−qr′. The range of possible K is the **open** interval (−qh,ph). Every integer in it congruent to −pg modulo q gives a possible successor. For K≥0 take r=K/p and r′=0. For K<0 take r=0 and r′=−K/q. Every residue class is realised by some positive integer g since p and q are coprime.

There is ambiguity precisely when the interval contains two integers q apart. If both are nonnegative, 0 and q fit. Both cannot be negative as h≤1. Otherwise the pair has the form −j and q−j with 0≤j<q. Its two endpoint tests are h>j/q and h>(q−j)/p. This proves the formula and shows that the threshold itself is still unambiguous.

At h=1/2 and p=q+1 the possible integers are

* −m+1 through m if q=2m,
* −m through m if q=2m+1.

There are exactly q of them, one of each residue. For a larger h at least one excluded endpoint enters, duplicating a residue. For p≥q+2 with q odd, duplication already occurs at half. For q even, coprimality forces p≥q+3 in this case, also enough for duplication. [Carry.lean](Carry.lean) proves the precise strict- and closed-interval integer statements. It uses only the parity implication of coprimality. The real-interval argument is given above.

At a consecutive ratio the local machine has a particularly simple form. It rounds (p/q)g to the nearest integer, rounding a tie upwards. For the neighbouring ratio 5/2 the threshold is 2/5. For 5/3 it is also 2/5, and for 7/4 it is 3/7.

## The origin also matters

For a translated guard [a,a+h) within [0,1), the carry interval becomes

$$((p-q)a-qh,\ (p-q)a+ph).$$

With 3/2 and [1/5,4/5) this is exactly (−1,2). Only 0 and 1 fit. The machine is still unambiguous at width **3/5**. No wider interval can work since an open interval of length greater than three contains at least three integers, duplicating a parity. Conversely [0,1/2] with its last point included already loses uniqueness. This explains exactly what is special about the original half.

Even more generally the real obstruction to one-step uniqueness is placing two congruent integer carries inside an interval. [Work on rational powers restricted to intervals](https://www.sciencedirect.com/science/article/pii/S0012365X19301050) also asks about survival over *all* times. The distinction in quantifiers matters.

## Where Rule 30 enters

In the project's [Mahler coordinates](../wall4-front/mahler/bridge.md) the integer part has the same forced map. The [tripling comparison](../representation/mahler-wheels.md) uses ordinary and signed digits of powers of three. Writing down a deterministic transition does not determine which initial points remain admissible. Equally, knowing the local rule of an automaton does not determine its long-time frequencies without an argument about that orbit.
