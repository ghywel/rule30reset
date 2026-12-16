/* Ordered pairs of width-w rows with identical horizontal 101 masks.
   Bit zero is the western end. Boundaries draw arbitrary exterior cells.
   Test if two paths with common endpoints and identical observation
   histories can differ in any interior column. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { maxw = 13, maxv = 1 << maxw };
typedef struct { unsigned n, a[4]; } adj;
static adj fw[maxv], bw[maxv];
static unsigned label[maxv];
static unsigned char *seen;
static uint32_t *queue;
static unsigned w, mask;

static void add(adj *a, unsigned v) {
    for (unsigned i = 0; i < a->n; ++i) if (a->a[i] == v) return;
    assert(a->n < 4);
    a->a[a->n++] = v;
}

static unsigned visit(adj *edges, unsigned flag, unsigned *diff) {
    unsigned end = 0;
    for (unsigned a = 0; a <= mask; ++a) {
        unsigned z = (a << w) | a;
        queue[end++] = z;
        seen[z] |= flag;
    }
    for (unsigned pos = 0; pos < end; ++pos) {
        unsigned z = queue[pos], a = z >> w, b = z & mask;
        if (seen[z] == 3) *diff |= a ^ b;
        for (unsigned i = 0; i < edges[a].n; ++i) {
            unsigned x = edges[a].a[i];
            for (unsigned j = 0; j < edges[b].n; ++j) {
                unsigned y = edges[b].a[j], u = (x << w) | y;
                if (label[x] != label[y] || (seen[u] & flag)) continue;
                seen[u] |= flag;
                queue[end++] = u;
            }
        }
    }
    return end;
}

int main(void) {
    for (w = 9; w <= maxw; ++w) {
        mask = (1u << w) - 1;
        for (unsigned a = 0; a <= mask; ++a) {
            fw[a].n = bw[a].n = 0;
            label[a] = (a << 1) & ~a & (a >> 1);
        }
        for (unsigned a = 0; a <= mask; ++a) {
            for (unsigned k = 0; k < 4; ++k) {
                unsigned b = (((a << 1) | (k & 1)) ^
                    (a | (a >> 1) | ((k >> 1) << (w-1)))) & mask;
                add(&fw[a], b);
                add(&bw[b], a);
            }
        }
        size_t count = (size_t)1 << (2*w);
        seen = calloc(count, 1);
        queue = malloc(count * sizeof *queue);
        if (!seen || !queue) return 1;
        unsigned diff = 0;
        unsigned left = visit(fw, 1, &diff), right = visit(bw, 2, &diff);
        printf("width %u, from %u, to %u, forced positions (west first) ", w, left, right);
        for (unsigned i = 0; i < w; ++i) putchar((diff >> i) & 1 ? '-' : '+');
        putchar('\n');
        free(queue);
        free(seen);
    }
}
