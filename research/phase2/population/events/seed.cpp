// Emit ticks [0,N), one 64-bit little-endian record per tick, sites -32..31.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char** argv) {
    int n = argc == 2 ? std::atoi(argv[1]) : 0;
    if (n <= 0 || n > (1 << 25)) return 1;
    int mid = n / 64 + 3;
    std::vector<uint64_t> row(2 * mid + 2), next(row.size());
    row[mid] = uint64_t(1) << 32;
    for (int t = 0; t < n; ++t) {
        uint64_t v = row[mid];
        for (int j = 0; j < 8; ++j)
            if (std::putchar(int((v >> (8*j)) & 255)) == EOF) return 2;
        // Intersect the forward seed cone with the backward observation cone.
        int d = std::min((t+1+32)/64 + 1, (n-t+63)/64 + 1);
        for (int j = mid-d; j <= mid+d; ++j) {
            uint64_t l = (row[j] << 1) | (row[j-1] >> 63);
            uint64_t r = (row[j] >> 1) | (row[j+1] << 63);
            next[j] = l ^ (row[j] | r);
        }
        row.swap(next);
    }
    return std::fflush(stdout) != 0;
}
