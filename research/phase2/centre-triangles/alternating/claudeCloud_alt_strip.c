/* claudeCloud_alt_strip.c: two-sided free-exterior strips beside a periodic centre word (ledger K113).
 *
 * A strip of W cells, bit 0 the west end, the named centre column at offset A.  Both exterior cells are free at every
 * tick.  The centre column is forced to follow the cyclic word WORD (for period two, "01").  Rule 30:
 * new(j) = x(j-1) XOR (x(j) OR x(j+1)).  Nodes are (row, phase of the word); an edge exists when the new row's centre
 * bit equals the word at the next phase.  For each recurrent strongly connected component, with cyclic period d from
 * breadth-first levels, the component is PINNED if one of these readings is constant on every cyclic level:
 *   R1  a single column j != A                  (with the periodic centre, Jen's theorem: two eventually periodic columns)
 *   R2  x(A) OR x(A+1), when A+1 < W            (masked Jen at the centre: `orCol_not_eventuallyPeriodic`)
 * An infinite path ends in one component, so if every recurrent component is pinned the centre cannot follow WORD for
 * ever on the singleton.  Also reported for unpinned components: the midpoints (relative to the centre) of horizontal
 * 000 bases seen in their rows, split by the centre's colour on that row.
 *   usage: alt_strip WORD W A        prints one JSON line */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
static int W, A, L; static int word[64];
static u32 stepr(u32 s, int zw, int ze) { return (((s << 1) | zw) ^ (s | (s >> 1) | ((u32)ze << (W - 1)))) & ((1u << W) - 1); }
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a < 0 ? -a : a; }
int main(int argc, char **argv) {
    const char *wd = argv[1]; W = atoi(argv[2]); A = atoi(argv[3]); L = strlen(wd);
    for (int i = 0; i < L; i++) word[i] = wd[i] - '0';
    long R = 1L << W, N = R * L;
    /* successors: up to 4 per node */
    int *succ = malloc(sizeof(int) * N * 4); unsigned char *ns = calloc(N, 1);
    for (long v = 0; v < N; v++) {
        u32 s = v % R; int p = v / R;
        if (((s >> A) & 1) != word[p]) continue;          /* node must show the word */
        int q = (p + 1) % L;
        for (int zw = 0; zw < 2; zw++) for (int ze = 0; ze < 2; ze++) {
            u32 t = stepr(s, zw, ze);
            if (((t >> A) & 1) != word[q]) continue;
            long u = (long)q * R + t; int dup = 0;
            for (int k = 0; k < ns[v]; k++) if (succ[v * 4 + k] == u) dup = 1;
            if (!dup) succ[v * 4 + ns[v]++] = (int)u;
        }
    }
    /* reverse graph */
    int *rcnt = calloc(N + 1, sizeof(int));
    for (long v = 0; v < N; v++) for (int k = 0; k < ns[v]; k++) rcnt[succ[v * 4 + k] + 1]++;
    for (long v = 0; v < N; v++) rcnt[v + 1] += rcnt[v];
    int *radj = malloc(sizeof(int) * (rcnt[N] + 1)), *fill = calloc(N, sizeof(int));
    for (long v = 0; v < N; v++) for (int k = 0; k < ns[v]; k++) { int u = succ[v * 4 + k]; radj[rcnt[u] + fill[u]++] = (int)v; }
    /* Kosaraju, iterative */
    int *order = malloc(sizeof(int) * N), no = 0; unsigned char *vis = calloc(N, 1);
    int *stk = malloc(sizeof(int) * N), *it = calloc(N, sizeof(int));
    for (long r = 0; r < N; r++) {
        if (vis[r]) continue;
        int sp = 0; stk[sp++] = (int)r; vis[r] = 1;
        while (sp) { int v = stk[sp - 1];
            if (it[v] < ns[v]) { int u = succ[v * 4 + it[v]++]; if (!vis[u]) { vis[u] = 1; stk[sp++] = u; } }
            else { order[no++] = v; sp--; } }
    }
    int *comp = malloc(sizeof(int) * N); for (long v = 0; v < N; v++) comp[v] = -1; int nc = 0;
    for (int i = no - 1; i >= 0; i--) {
        int r = order[i]; if (comp[r] >= 0) continue; int sp = 0; stk[sp++] = r; comp[r] = nc;
        while (sp) { int v = stk[--sp]; for (int k = rcnt[v]; k < rcnt[v + 1]; k++) { int u = radj[k]; if (comp[u] < 0) { comp[u] = nc; stk[sp++] = u; } } }
        nc++;
    }
    /* per component: members, nontriviality, levels, period, readings */
    int *head = malloc(sizeof(int) * nc), *nxt = malloc(sizeof(int) * N), *csize = calloc(nc, sizeof(int));
    for (int c = 0; c < nc; c++) head[c] = -1;
    for (long v = 0; v < N; v++) { nxt[v] = head[comp[v]]; head[comp[v]] = (int)v; csize[comp[v]]++; }
    int *lev = malloc(sizeof(int) * N); for (long v = 0; v < N; v++) lev[v] = -1;
    int recurrent = 0, unpinned = 0, largest = 0, maxd = 0;
    unsigned long long baseWhite = 0, baseBlack = 0;   /* bit m+32: midpoint m relative to the centre */
    unsigned long long baseAll = 0;
    for (int c = 0; c < nc; c++) {
        int r = head[c]; int nontriv = csize[c] > 1;
        if (!nontriv) for (int k = 0; k < ns[r]; k++) if (succ[r * 4 + k] == r) nontriv = 1;
        if (!nontriv) continue;
        recurrent++;
        int sp = 0, qh = 0; stk[sp++] = r; lev[r] = 0; int d = 0;
        while (qh < sp) { int v = stk[qh++];
            for (int k = 0; k < ns[v]; k++) { int u = succ[v * 4 + k]; if (comp[u] != c) continue;
                if (lev[u] < 0) { lev[u] = lev[v] + 1; stk[sp++] = u; } else d = gcd(d, lev[v] + 1 - lev[u]); } }
        if (d > maxd) maxd = d;
        int pinned = 0;
        int *seen = malloc(sizeof(int) * d);
        for (int j = -1; j < W && !pinned; j++) {   /* j = -1 stands for R2 */
            if (j == A) continue;
            if (j == -1 && A + 1 >= W) continue;
            for (int k = 0; k < d; k++) seen[k] = -1;
            int ok = 1;
            for (int v = head[c]; v >= 0 && ok; v = nxt[v]) {
                u32 s = v % R; int rd = j < 0 ? (((s >> A) | (s >> (A + 1))) & 1) : ((s >> j) & 1);
                int k = lev[v] % d;
                if (seen[k] < 0) seen[k] = rd; else if (seen[k] != rd) ok = 0;
            }
            if (ok) pinned = 1;
        }
        free(seen);
        for (int v = head[c]; v >= 0; v = nxt[v]) {
            u32 s = v % R; int cen = (s >> A) & 1;
            for (int m = 1; m + 1 < W; m++) if (!((s >> (m - 1)) & 7)) {
                unsigned long long bit = 1ULL << (m - A + 32);
                baseAll |= bit;
                if (!pinned) { if (cen) baseBlack |= bit; else baseWhite |= bit; }
            }
        }
        if (!pinned) { unpinned++; if (csize[c] > largest) largest = csize[c]; }
    }
    printf("{\"word\":\"%s\",\"W\":%d,\"A\":%d,\"nodes\":%ld,\"recurrent\":%d,\"unpinned\":%d,\"largest_unpinned\":%d,\"max_period\":%d,",
           wd, W, A, N, recurrent, unpinned, largest, maxd);
    const char *nm[3] = {"bases_all_recurrent", "bases_unpinned_centre_white", "bases_unpinned_centre_black"};
    unsigned long long arr[3] = {baseAll, baseWhite, baseBlack};
    for (int k = 0; k < 3; k++) { printf("\"%s\":[", nm[k]); int f = 1;
        for (int m = -32; m < 32; m++) if (arr[k] >> (m + 32) & 1) { printf("%s%d", f ? "" : ",", m); f = 0; }
        printf("]%s", k < 2 ? "," : "}\n"); }
    return 0;
}
