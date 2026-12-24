"""Lead 4, Proposition 22(1): odd x whose carry mask K(x) has one bit.
Checks, for every odd x below 2^18: K(x) has the top bit of x; one bit in K(x) means no two adjacent
zeros below the top; then F(x) = (2^(w+1) - 1) xor (x >> 1), equivalently 3F(x) + 1 = 2^(w+2) +
(2^(w+2) - 1 - 3x)/2. Counts how often the lead's printed form (2^(w+1) in place of 2^(w+2)) holds."""
def F(x): return (x >> 1) ^ (x | (x << 1))
def K(x): return x ^ (x & ((x >> 1) | (x >> 2)))
n = lead = fixed = xorform = 0
for x in range(1, 1 << 18, 2):
    w = x.bit_length(); k = K(x)
    assert 2 * F(x) + x + 1 == 8 * k and k.bit_length() == w
    if bin(k).count('1') != 1: continue
    assert '00' not in format(x, 'b')
    n += 1
    lead += 2 * (3 * F(x) + 1) == 2 * 2 ** (w + 1) + (2 ** (w + 2) - 1 - 3 * x)
    fixed += 2 * (3 * F(x) + 1) == 2 * 2 ** (w + 2) + (2 ** (w + 2) - 1 - 3 * x)
    xorform += F(x) == ((1 << (w + 1)) - 1) ^ (x >> 1)
print("odd x < 2^18 with one carry cluster:", n)
print("lead's printed form holds for:", lead)
print("corrected form (2^(w+2)) holds for:", fixed)
print("F(x) = (2^(w+1) - 1) xor (x >> 1) holds for:", xorform)
