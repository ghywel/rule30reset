"""K143 exact check, written after the K142 registration: each window of Stoneham's alpha_{2,3} is
exactly three periods, with no carry from the later terms.

alpha = sum_{j>=1} 3^-j 2^-(3^j). Write P = 3^(k+1) and N_k = sum_{j<=k} 3^(k-j) 2^(3^k - 3^j), so
N_k = 1 (mod 3). The binary digits (3^k, 3^(k+1)] of alpha are the last 2*3^k bits of floor(2^P alpha).
The terms j <= k give the integer 2^(2*3^k) N_k / 3^k up to the fraction r/3^k, where
r = 2^(2*3^k) N_k mod 3^k lies in [1, 3^k - 1]. The terms j > k add 1/3^(k+1) plus less than 2^-(2P).
Since r/3^k + 1/3^(k+1) + 2^-(2P) < 1, nothing carries into the window: its bits are exactly the first
2*3^k bits of frac(N_k/3^k), whose period is the order 2*3^(k-1) of 2 modulo 3^k.

Run: python3 -B stoneham_windows.py [kmax]   (default kmax = 8; pure integer arithmetic)"""
import sys


def window_bits(k):
    """The digits (3^k, 3^(k+1)] of alpha, exactly, as an integer of 2*3^k bits."""
    p, top = 3 ** (k + 1), 3 ** (k + 2)
    den = 3 ** (k + 2) << (top - p)            # common denominator for the terms j <= k + 2
    num = sum((3 ** (k + 2 - j)) << (top - 3 ** j) for j in range(1, k + 3))
    # the terms j >= k + 3 add less than 2^-(2p) to 2^p alpha and cannot reach the floor (see above)
    return (num // den) & ((1 << (2 * 3 ** k)) - 1)


def fraction_bits(k):
    """The first 2*3^k bits of frac(N_k / 3^k)."""
    m = 3 ** k
    n_k = sum(3 ** (k - j) << (m - 3 ** j) for j in range(1, k + 1))
    assert n_k % 3 == 1
    return ((n_k % m) << (2 * m)) // m


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    ok = True
    for k in range(2, kmax + 1):
        length, per = 2 * 3 ** k, 2 * 3 ** (k - 1)
        w = window_bits(k)
        s = format(w, "0%db" % length)
        three = s == s[:per] * 3
        exact = w == fraction_bits(k)
        least = min(d for d in range(1, per + 1) if per % d == 0 and s[:per] == s[:d] * (per // d))
        print("k %d window %d bits, period %d: three identical periods %s, equal to frac(N_k/3^k) %s, "
              "least period of one block %d" % (k, length, per, three, exact, least))
        ok = ok and three and exact and least == per
    print("ALL WINDOWS EXACT" if ok else "MISMATCH")


if __name__ == "__main__":
    main()
