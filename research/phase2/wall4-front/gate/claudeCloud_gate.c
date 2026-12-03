/* claudeCloud_gate.c: who ends each stretch of alternation at the single seed's centre (ledger K117).
 *
 * Rule 30 from one black cell.  c(t) is the centre.  A change at t is c(t) != c(t+1).  For an onset T,
 *   L(T) = the number of consecutive changes from T: the centre alternates on ticks T .. T+L and repeats at T+L+1.
 *   Q(T) = the west's own lifetime.  Run the west half of row T (sites <= -1) beside a centre that alternates for ever
 *          from c(T).  The west alone evolves: new(j) = x(j-1) XOR (x(j) OR x(j+1)), with the hypothetical centre as
 *          the right neighbour of site -1.  The west fails at the first tick t = T+s where
 *            (i)  the centre is black and site -1 is white (the centre would stay black), or
 *            (ii) the centre is white, site -1 is white (a kick is demanded) and site -1 was also white at the
 *                 previous white tick t-2 >= T (no east can kick twice running: claudeCloud_gate_local.py (6)).
 *          Q(T) = s.  These are the checks of the kit's G word: black at black ticks, no two successive kicks.
 * Always L(T) <= Q(T).  A stretch with L = Q is ended by the west's own failure; one with L < Q is ended by the east:
 * at a white centre tick the east's bit equals the west's (triple 000, a missed kick, or 101, an unwanted kick).
 * The west window is 128 cells; Q is capped at 120, far beyond what occurs.
 *   usage: gate T        prints one JSON object */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
static int west_life(u128 y, int c0) {      /* y bit i = site -1-i; c0 = centre colour at the onset */
    int c = c0, prevDemand = 0, havePrev = 0;
    for (int s = 0; s <= 120; s++) {
        int w = (int)(y & 1);
        if (c) { if (!w) return s; }
        else { int d = !w; if (d && havePrev && prevDemand) return s; prevDemand = d; havePrev = 1; }
        y = (y >> 1) ^ (y | (y << 1) | (u128)c);
        c ^= 1;
    }
    return 121;
}
int main(int argc, char **argv) {
    long T = atol(argv[1]), N = 2 * T + 3, NW = N / 64 + 3, OFF = T + 1;
    u64 *A = calloc(NW, 8), *B = calloc(NW, 8);
    A[OFF >> 6] |= 1ULL << (OFF & 63);
    unsigned char *c = malloc(T), *w = malloc(T), *e = malloc(T), *v = malloc(T), *f = malloc(T), *Q = malloc(T);
    for (long t = 0; t < T; t++) {
#define CELL(x) ((int)((A[(OFF + (x)) >> 6] >> ((OFF + (x)) & 63)) & 1))
        c[t] = CELL(0); w[t] = CELL(-1); e[t] = CELL(1); v[t] = CELL(-2); f[t] = CELL(2);
        u128 y = 0; for (int i = 0; i < 128; i++) if (CELL(-1 - i)) y |= (u128)1 << i;
        Q[t] = west_life(y, c[t]);
        long reach = T - t + 140, lo = (OFF - reach) >> 6, hi = (OFF + reach) >> 6;
        if (lo < 1) lo = 1;
        if (hi > NW - 2) hi = NW - 2;
        for (long j = lo; j <= hi; j++) { u64 x = A[j], l = (x << 1) | (A[j - 1] >> 63), r = (x >> 1) | (A[j + 1] << 63); B[j] = l ^ (x | r); }
        u64 *s = A; A = B; B = s;
    }
    long M = T - 300;                                   /* onsets with a full future in the data */
    long viol = 0, capped = 0;
    /* the gate at change ticks */
    long rise = 0, risePersist = 0, fall = 0, fallPersist = 0, nor[2][2] = {{0}};
    for (long t = 0; t < M; t++) {
        if (c[t] == c[t + 1]) continue;
        int persist = c[t + 1] != c[t + 2];
        if (!c[t]) { rise++; risePersist += persist; }
        else { fall++; fallPersist += persist; nor[v[t]][!(e[t] | f[t])]++; }
    }
    /* maximal alternation stretches */
    long nstretch = 0, west = 0, eastMiss = 0, eastUnwanted = 0, westBlack = 0, westDouble = 0;
    long byL[64][2] = {{0}}, slack[130] = {0}, qhist[130] = {0};
    int recL = 0, recQ = -1;
    printf("{\"T\":%ld,\"L_records\":[", T);
    int f1 = 1;
    for (long t = 0; t < M; t++) {
        int L = 0; while (t + L + 1 < T && c[t + L] != c[t + L + 1]) L++;
        if (L > Q[t]) viol++;
        if (Q[t] > 120) capped++;
        qhist[Q[t] > 121 ? 121 : Q[t]]++;
        int maximal = (t == 0 || c[t - 1] == c[t]) && L >= 1;
        if (!maximal) continue;
        nstretch++;
        long d = t + L;                                 /* last alternating tick; c(d+1) == c(d) */
        int byWest = (L == Q[t]);
        if (byWest) { west++; if (c[d]) westBlack++; else westDouble++; }
        else { if (c[d]) viol++; if (!w[d] && !e[d]) eastMiss++; else if (w[d] && e[d]) eastUnwanted++; else viol++; slack[Q[t] - L]++; }
        byL[L > 63 ? 63 : L][byWest]++;
        if (L > recL) { recL = L; printf("%s[%ld,%d,%d,\"%s\"]", f1 ? "" : ",", t, L, Q[t], byWest ? "west" : "east"); f1 = 0; }
    }
    printf("],\"Q_records\":[");
    f1 = 1;
    for (long t = 0; t < M; t++) if (Q[t] > recQ) { recQ = Q[t]; int L = 0; while (c[t + L] != c[t + L + 1]) L++; printf("%s[%ld,%d,%d]", f1 ? "" : ",", t, Q[t], L); f1 = 0; }
    printf("],\"onsets\":%ld,\"L_gt_Q_or_inconsistent\":%ld,\"Q_capped\":%ld,", M, viol, capped);
    printf("\"rise\":[%ld,%ld],\"fall\":[%ld,%ld],\"fall_v_by_nor\":[[%ld,%ld],[%ld,%ld]],", rise, risePersist, fall, fallPersist, nor[0][0], nor[0][1], nor[1][0], nor[1][1]);
    printf("\"stretches\":%ld,\"ended_by_west\":%ld,\"west_black_repeat\":%ld,\"west_double_kick\":%ld,\"east_missed_kick\":%ld,\"east_unwanted_kick\":%ld,",
           nstretch, west, westBlack, westDouble, eastMiss, eastUnwanted);
    printf("\"by_length\":[");
    for (int L = 1; L < 40; L++) printf("%s[%d,%ld,%ld]", L > 1 ? "," : "", L, byL[L][1], byL[L][0]);
    printf("],\"slack\":[");
    for (int k = 1; k < 40; k++) printf("%s%ld", k > 1 ? "," : "", slack[k]);
    printf("],\"Q_hist\":[");
    for (int k = 0; k < 60; k++) printf("%s%ld", k ? "," : "", qhist[k]);
    printf("]}\n");
    return 0;
}
