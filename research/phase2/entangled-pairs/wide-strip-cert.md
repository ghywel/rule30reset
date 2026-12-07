# Permanent recovery from sites −64 and 0 in the ordinary singleton

From the two columns at −64 and 0 alone, the **63 intervening cells are uniquely known at age 336**. The proof uses the endpoint words between ages 222 and 336 inclusive. Every subsequent interior is computable with one ordinary strip update per observed endpoint pair. Thus this sixty-four-cell separation suffices to predict every future black-to-white centre transition one tick ahead, with no false calls. A shorter certificate does the same for −32 and 0 from age 63, using observations from time zero.

| Endpoints | First observation | First certified age in this reconstruction | Initial choices tested | Surviving starts | Unique final strip |
|---|---:|---:|---:|---:|---|
| −32, 0 | 0 | 63 | 8,192 | 1 | 0x2f79a4fa |
| −64, 0 | 222 | 336 | 8,388,608 | 28 | 0x1ea84413b69c02e8 |

The least significant bit denotes the interior cell immediately east of the western observer. The twenty-eight survivors in the second row are different possible starts of the strip that lead to the same current state. The decoder uses future endpoint observations only through the stated certification age. A separately evolved singleton supplies the two observed endpoint traces and checks the answer.

**Why the enumeration is exhaustive.** Let d be the distance and B the eastern endpoint. For the first d−1 updates, list every possible length-(d−1) time word C of the western neighbour of B. When B is black at t, C(t) is determined by the complement of B(t+1). When B is white the enumeration admits both choices. The two resulting adjacent time words suffice to reconstruct the entire strip at the first observation. From a right column R and its western neighbour C, the next column west is C(t+1) XOR (C(t) OR R(t)). Each step west shortens the available time word by one.

Advance each such strip using the observed endpoints. Reject it whenever its predicted centre update at a black tick is wrong. At each age t for which all the observations used are available, take the bitwise union and intersection of every surviving current strip. Their equality proves uniqueness. Admitting globally impossible initial assignments can delay certification and cannot create false agreement. Continued access to the two endpoints is required for subsequent predictions.

**Replay.** Compile [wide-strip-cert.cpp](wide-strip-cert.cpp) with a C++20 compiler and optimization, then run the executable with arguments `32 0 128` and `64 222 190`. The 64-cell certificate selects a short early interval in which only 23 of the first 63 centre observations are white. Any compatible full history must pass the same reconstruction, regardless of what happened before age 222. As an alternative check on the smaller gap, [the CNF generator](wide-strip-cert.py) with `32 128 --cnf example.cnf` excludes the true 31-bit interior at age 128 while leaving the initial interior free. Kissat reports UNSAT. The same generic SAT encoding at gap 64, age 256, was undecided in a 55-second exploratory run. The 64-cell certificate above uses exhaustive temporal reconstruction.
