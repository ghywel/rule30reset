/* claudeCloud_echo_replay.c: an independent replay of gptIntel's six-tick echo certificate (I421-I422).
 *
 * Written from the physical rule and the definitions in echo-and-record.md, not from echo_bound.py or
 * verify_six.py. On the row before a first western arrival at site f (tick T-1): both copies are white at
 * f and differ at f+1; the "white copy" is the one white at f+1; its cells at f+2, f+3 are (a, b) and the
 * type is i = a + 2b. The window holds the common west f-7 .. f-1 (7 bits) and each copy's cells
 * f+2 .. f+8 (7 bits each). Both copies are run H ticks. The next arrival is the first tick T+L, L <= H,
 * at which the copies differ at f-1; its type j is read at tick T+L-1 from the copy white at f, cells
 * f+1, f+2. For every current type and every pair of eastern words, n_j counts the western words that
 * resolve to type j. Prints, per current type, the minimum over eastern pairs of 1507 n1 + 1566 n2 +
 * 1520 n3 (H = 6) and of the number of resolved nonzero next types (H = 3), and the register of
 * every per-type count it used, so that the totals can be compared.
 *
 *   gcc -O2 -o echo_replay claudeCloud_echo_replay.c && ./echo_replay
 */
#include <stdio.h>
#include <string.h>

#define LO 8   /* array index of site f-8 is 0; site f is index 8 */
#define N 17   /* sites f-8 .. f+8 */

static int rule(int l, int c, int r) { return l ^ (c | r); }

/* run both copies; return resolved type j (0..3) or -1 if no arrival within H ticks.
 * Index 0 (site f-8) and index 16 (site f+8) hold given values; after k updates the arrays are exact
 * on indices k .. 16-k. Rule 30 is left-permutive, so the difference at f-1 never depends on the
 * leftmost cell of its cone (it enters both copies by the same XOR); the index-0 value is therefore a
 * dummy, and the difference at f-1 on tick T-1+k is valid for k <= 7 (L <= 6). The type of an arrival at f-1
 * on tick T+L is read on tick T+L-1 at f+1, f+2, valid for L <= 6. */
static int run(const int *q0, const int *b0, int H) {
    int q[N], b[N], nq[N], nb[N];
    memcpy(q, q0, sizeof q); memcpy(b, b0, sizeof b);
    const int f = LO;
    int k = 0;                                   /* updates done: arrays hold tick T-1+k */
    #define STEP() do { for (int x = k + 1; x <= 15 - k; x++) { \
        nq[x] = rule(q[x-1], q[x], q[x+1]); nb[x] = rule(b[x-1], b[x], b[x+1]); } \
        for (int x = k + 1; x <= 15 - k; x++) { q[x] = nq[x]; b[x] = nb[x]; } k++; } while (0)
    STEP();                                      /* tick T: the first contact at f */
    if (q[f] == b[f] || q[f-1] != b[f-1]) { fprintf(stderr, "no first contact at f\n"); return -2; }
    for (int L = 1; L <= H; L++) {
        /* arrays hold tick T+L-1 */
        int typ = -1;
        if (q[f] == 0 && b[f] == 1) typ = q[f + 1] + 2 * q[f + 2];
        else if (b[f] == 0 && q[f] == 1) typ = b[f + 1] + 2 * b[f + 2];
        if (f + 2 > 16 - k) { fprintf(stderr, "window too small for the type\n"); return -2; }
        STEP();                                  /* tick T+L */
        if (f - 1 < k) { fprintf(stderr, "window too small for the arrival\n"); return -2; }
        if (q[f - 1] != b[f - 1]) {
            if (typ < 0) { fprintf(stderr, "arrival without a differing front\n"); return -2; }
            if (q[f - 1 - 1] != b[f - 1 - 1]) { fprintf(stderr, "arrival not first\n"); return -2; }
            return typ;
        }
    }
    return -1;
}

int main(void) {
    const long c[4] = {0, 1507, 1566, 1520};
    const long need[4] = {60696, 127628, 135180, 129292};
    int ok = 1;
    for (int H = 3; H <= 6; H += 3) {
        for (int i = 0; i < 4; i++) {
            int a = i & 1, bb = i >> 1;
            long best = -1, bestres = -1;
            long tot[5] = {0, 0, 0, 0, 0};
            for (int ew = 0; ew < 32; ew++)          /* white copy f+4..f+8 */
            for (int eb = 0; eb < 128; eb++) {       /* black copy f+2..f+8 */
                long n[4] = {0, 0, 0, 0};
                for (int w = 0; w < 128; w++) {      /* common f-7 .. f-1 */
                    int q[N], b[N];
                    q[0] = b[0] = 0;                 /* site f-8: outside the light cone of what is read */
                    for (int k = 0; k < 7; k++) q[1 + k] = b[1 + k] = (w >> k) & 1;
                    q[LO] = b[LO] = 0;               /* site f white in both */
                    q[LO + 1] = 0; b[LO + 1] = 1;    /* f+1: q is the white copy */
                    q[LO + 2] = a; q[LO + 3] = bb;
                    for (int k = 0; k < 5; k++) q[LO + 4 + k] = (ew >> k) & 1;
                    for (int k = 0; k < 7; k++) b[LO + 2 + k] = (eb >> k) & 1;
                    int j = run(q, b, H);
                    if (j == -2) return 2;
                    if (j >= 0) n[j]++; else tot[4]++;
                    if (j >= 0) tot[j]++;
                }
                long s = c[1] * n[1] + c[2] * n[2] + c[3] * n[3];
                long res = n[1] + n[2] + n[3];
                if (best < 0 || s < best) best = s;
                if (bestres < 0 || res < bestres) bestres = res;
            }
            if (H == 6) {
                printf("H=6 type %d%d: min 1507n1+1566n2+1520n3 = %ld, required %ld, %s\n", a, bb, best, need[i],
                       best == need[i] ? "equal" : (best > need[i] ? "above" : "BELOW"));
                if (best < need[i]) ok = 0;
            } else {
                printf("H=3 type %d%d: min resolved nonzero next types = %ld of 128 western words (%ld of 16 per 4-bit west)\n",
                       a, bb, bestres, bestres / 8);
            }
            printf("   totals over all windows: next type 00 %ld, 10 %ld, 01 %ld, 11 %ld, unresolved %ld\n",
                   tot[0], tot[1], tot[2], tot[3], tot[4]);
        }
    }
    printf(ok ? "CERTIFICATE REPRODUCED\n" : "CERTIFICATE FAILS\n");
    return ok ? 0 : 1;
}
