/* Test a different condition: given only the LAST row and the 101 masks,
   are earlier interior columns forced? Enumerate unordered unequal pairs
   by growing equal-labelled predecessors of the diagonal.
   Bit 0 = west, two exterior bits arbitrary at each tick. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { maxw = 20, size = 1 << maxw, cap = 1 << 23 };
static uint64_t keys[cap*2], todo[cap];
static unsigned label[size], pred[size][4], end, changed, w, mask;
static unsigned char counts[size];

static int consider(unsigned a, unsigned b) {
    if (a == b || label[a] != label[b]) return 1;
    uint64_t key = (a < b ? ((uint64_t)a << w) | b : ((uint64_t)b << w) | a);
    unsigned index = (key*UINT64_C(11400714819323198485)) >> 40;
    while (keys[index]) {
        if (keys[index] == key) return 1;
        index = (index+1) & (cap*2 - 1);
    }
    if (end == cap) return 0;
    keys[index] = key;
    todo[end++] = key;
    changed |= a ^ b;
    return 1;
}

static int extend(unsigned a, unsigned b) {
    for (unsigned i = 0; i < counts[a]; ++i)
        for (unsigned j = 0; j < counts[b]; ++j)
            if (!consider(pred[a][i], pred[b][j])) return 0;
    return 1;
}

static int run(void) {
    end = changed = 0;
    mask = (1u << w) - 1;
    memset(keys, 0, sizeof keys);
    memset(counts, 0, sizeof counts);
    for (unsigned a = 0; a <= mask; ++a) {
        label[a] = (a << 1) & ~a & (a >> 1);
        for (unsigned k = 0; k < 4; ++k) {
            unsigned b = (((a << 1) | (k & 1)) ^
                (a | (a >> 1) | ((k >> 1) << (w-1)))) & mask;
            assert(counts[b] < 4);
            pred[b][counts[b]++] = a;
        }
    }
    for (unsigned b = 0; b <= mask; ++b) {
        assert(counts[b] == 4);
        if (!extend(b,b)) return 0;
    }
    for (unsigned p = 0; p < end; ++p)
        if (!extend(todo[p] >> w, todo[p] & mask)) return 0;
    return 1;
}

int main(void) {
    for (w = 11; w <= maxw; ++w) {
        if (!run()) { printf("width %u UNKNOWN at cap\n", w); continue; }
        printf("width %u, unequal %u, ordered incl diagonal %u, forced ", w,
               end, 2*end+mask+1);
        for (unsigned i = 0; i < w; ++i) putchar((changed >> i) & 1 ? '-' : '+');
        putchar('\n');
    }
}
