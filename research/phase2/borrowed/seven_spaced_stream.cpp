// Read two periodic lower lanes, then compute selected times of the higher
// lanes, 64 ticks at a time. Each output string is in increasing lane order.
// Input: binary concatenation of two equal-sized little-endian time words;
// the text on stdin is the number of upper lanes followed by sorted times.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#if defined(__PCLMUL__)
#include <wmmintrin.h>
#endif

using Word = std::uint64_t;

Word prefix_xor(Word driver) {
#if defined(__PCLMUL__)
    // Multiplication by 1+X+...+X^63 in F2[X], retaining the low half.
    const auto x = _mm_cvtsi64_si128(static_cast<long long>(driver));
    return _mm_cvtsi128_si64(_mm_clmulepi64_si128(x, _mm_set1_epi32(-1), 0));
#else
    for (auto s : {1, 2, 4, 8, 16, 32}) driver ^= driver << s;
    return driver;
#endif
}

int main(int argc, char **argv) {
    if (argc != 2 || std::endian::native != std::endian::little) return 1;
    std::ifstream in(argv[1], std::ios::binary | std::ios::ate);
    const std::streamoff bytes = in.tellg();
    if (bytes <= 0 || bytes % 16) return 2;
    in.seekg(0);
    std::vector<Word> lower(bytes / 8);
    if (!in.read(reinterpret_cast<char *>(lower.data()), bytes)) return 3;
    const auto half = lower.size() / 2;
    unsigned width;
    if (!(std::cin >> width) || width == 0) return 4;
    std::vector<Word> times;
    for (Word t; std::cin >> t;) times.push_back(t);
    if (times.empty() || !std::ranges::is_sorted(times)) return 5;

    // Upper lanes start white. carry[j] is 0 or a word of all ones.
    std::vector<Word> carry(width), slab(width);
    std::size_t cycle = 0;
    auto next = times.begin();
    for (Word base = 0; next != times.end(); base += 64) {
        Word a = lower[cycle], b = lower[cycle + half];
        if (++cycle == half) cycle = 0;
        for (unsigned j = 0; j < width; ++j) {
            const Word integral = prefix_xor(a | b);
            const Word value = (integral << 1) ^ carry[j];
            carry[j] ^= Word{0} - (integral >> 63);
            a = b;
            b = slab[j] = value;
        }
        while (next != times.end() && *next - base < 64) {
            std::cout << *next << ' ';
            for (auto value : slab) std::cout << ((value >> (*next % 64)) & 1);
            std::cout << '\n';
            ++next;
        }
    }
}
