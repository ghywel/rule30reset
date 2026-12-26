// Read one west-indexed saved row. Compute the exact prefix repeating at +32.
// Output transposed phase labels in tick order, phase zero is an absolute tick 0 mod 32.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Keep assertions enabled for the checks and binary input.
#endif
static_assert(std::endian::native == std::endian::little);
using U = uint64_t;
int main(int argc, char** argv) {
    assert(argc == 3);
    U t = strtoull(argv[1], nullptr, 10);
    assert(t % 32 == 0);
    auto file = fopen(argv[2], "rb");
    assert(file);
    std::array<U,32> carry{}, phases{};
    for (U j = 0; j <= 2*t; j += 64) {
        U bits;
        assert(fread(&bits, 8, 1, file) == 1);
        for (int i = 0; i < 32; ++i) {
            U prev = carry[i];
            carry[i] = phases[i] = bits;
            bits = ((bits << 2) | (prev >> 62)) ^ (bits | (bits << 1) | (prev >> 63));
        }
        int count = std::countr_zero(bits ^ phases[0]);
        uint32_t labels[64]{};
        for (int i = 0; i < 32; ++i)
            for (int r = 0; r < count; ++r)
                labels[r] |= uint32_t(phases[i] >> r & 1) << i;
        assert(fwrite(labels, 4, count, stdout) == size_t(count));
        if (count < 64) {
            fprintf(stderr, "tick %llu width %llu\n", (unsigned long long)t, (unsigned long long)(j+count));
            return 0;
        }
    }
    return 2;
}
