Suppose a column of Rule 30 repeats with period p from time T, starting from any row with a leftmost black cell. Let k count white ticks in a period. We prove p ≤ B(k), where B begins 0, 9, 23, 48, 82, 223, 592 (`periodLimit`). For three whites we improve 48 to 47 (`period47`).

If k = 1 or p > 9 + B(k−1), then p is the least eventual period (`least`, `threshold`, `bands`). From T+p the western neighbour is fixed separately on every phase except one. That phase is white. For every positive multiple h of p, both neighbours change together there between t and t+h for arbitrarily late t (`uniquePhase`).

`Rule30FivePairRelay` gave 48 and 139 for three and four whites. We combine its strip tests with `Rule30WallPotential` to bound any interval ending in a white tick with an eastern discrepancy one period later. Cutting the cycle at two such phases would exceed their joint length allowance. The window form of `Rule30FiniteMaskedJen` locates a discrepancy at each requested lag.

These are necessary conditions. Whether the single-seed centre ever settles into a repeating pattern remains open.
