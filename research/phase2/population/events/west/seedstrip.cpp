// Simulate the single seed for N ticks and write, for every tick t, the colours of sites
// -K..+K (2K+1 bits, little-endian bytes, site -K first) to stdout.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: seedstrip N K\n"); return 2; }
    long N = atol(argv[1]);
    long K = atol(argv[2]);
    long width = 2 * N + 2 * K + 130;           // sites -(N+K+64) .. N+K+64
    long words = (width + 63) / 64 + 2;
    long off = N + K + 64;                      // bit index of site 0
    vector<uint64_t> a(words, 0), b(words, 0);
    a[off / 64] |= uint64_t(1) << (off % 64);
    long outbits = 2 * K + 1, outbytes = (outbits + 7) / 8;
    vector<unsigned char> buf(outbytes);
    for (long t = 0; t <= N; t++) {
        for (long j = 0; j < outbytes; j++) buf[j] = 0;
        for (long i = 0; i < outbits; i++) {
            long p = off - K + i;
            if ((a[p / 64] >> (p % 64)) & 1) buf[i / 8] |= 1 << (i % 8);
        }
        fwrite(buf.data(), 1, outbytes, stdout);
        if (t == N) break;
        // live bits lie in [off-t, off+t]; update words covering [off-t-1, off+t+1]
        long lo = (off - t - 2) / 64, hi = (off + t + 2) / 64;
        for (long w = lo; w <= hi; w++) {
            uint64_t m = a[w];
            uint64_t left = (m << 1) | (a[w - 1] >> 63);   // bit i gets site i-1
            uint64_t right = (m >> 1) | (a[w + 1] << 63);  // bit i gets site i+1
            b[w] = left ^ (m | right);
        }
        for (long w = lo; w <= hi; w++) a[w] = b[w];
    }
}
