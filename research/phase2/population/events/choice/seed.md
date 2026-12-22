# Exact maximum and coincidence count for M320

For a launch T, hold the seed's west and centre at T fixed. Let D(T) be the
latest possible first centre interruption, measured in ticks from T, over
all replacement eastern halves. Let A(T) be the actual seed wait. An
interruption means two white centre ticks, counted at the second one.
This question concerns the centre alone, with no constraints on the timing
of interruptions at neighbours.

M320's shadow determines the centre while uninterrupted. On a black tick B
the east is unrestricted. On a white tick the east bit at +1 must be black
for a and white for b. Failure at shadow index j, starting at zero, gives an
interruption at j+1. Thus D(T) ≥ A(T).

For each width k, start with all 2^k possible rows on sites 1 through k.
At each tick discard rows that miss the demand. For survivors apply Rule 30
with the known shadow bit at 0, allowing either colour at k+1 at every step.
A black bit at k masks this extra input. With a white bit at k take both
successors. Deduplicate after the tick. By induction every true east that
meets the demands remains represented. An empty set after d ticks proves
D(T) ≤ d. A surviving strip alone cannot certify any lower bound. Lower
bounds use full eastern witnesses, white beyond the stated integer's bits,
site +1 least significant. A 128-bit word suffices for 99 ticks by locality.

Across the 1,048,173 launches T = 2 through 1,048,174, adaptive widths 5, 8,
12, 16, 21 suffice to prove D(T) ≤ 98 except at T = 64,304. There D(T) ≤ 99.
An ordinary Rule 30 replay with eastern integer 0x385d44b28f9 gives the first
interruption at 99, establishing the unique maximum. At T = 978,838, the
former dictionary maximum, width 8 and east 0x3d4 give D(T) = 35. Both
actual waits are one tick.

Cut the shadow after A(T) symbols. This gives 48,540 distinct words. Either
a width empties there, proving D = A, or a concrete east survives all A ticks,
proving D > A. Every launch resolves. Equality holds at 144,150 launches,
369 more than the length-22 dictionary certified. D > A holds at 904,023.
The longest A is 57. This is a finite result. It leaves the per-launch values
of D open wherever only a strict inequality or upper bound has been tested.

The previous longest wait came from stopping the dictionary at length 22.
The prefix of length 35 at T = 978,838 ends with the 29 letters
`aBBBBBBBbBBaBbBBbBBbBBBBBaBBa`. Width 8 rejects these letters on the last
tick. East masks `0xe8bd2b1` and `0xf007fb8` respectively pass the prefix
and suffix of length 28. Every proper factor therefore passes. The first
34 ticks of the full shadow also pass. This explains the missed earliest
deadline and gives a specific reason why even a length-28 list would miss it.

Run from the directory containing [exact.cpp](exact.cpp) and [exact.txt](exact.txt).

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror ../west/seedstrip.cpp -o seedstrip
c++ -O3 -std=c++17 -Wall -Wextra -Werror exact.cpp -o exact
./seedstrip 1048575 128 > strip
shasum -a 256 strip
./exact < strip > result.txt
diff -u exact.txt result.txt
```

The expected SHA-256 of strip is
`58b1fd0d7a857fe51a5bb917d35b7700cb201a0a0a6d08836aa90c30bccf6112`.
The peak witness was found using a SAT solver and shortened by direct replay.
Verification uses only C++ with unsigned 128-bit integers and no solver.
