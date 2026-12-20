// fp QUAD MAXLEN
// For every primitive word u of length at most MAXLEN and every phase,
// put the proposed centre a(t) = u[(t + phase) mod |u|] through the
// one-row test of R303 on every tick of a quad file:
//   channel(b, t) = E(t) ? L(t) xor b : W(t)
//   pass(t)       = channel(a(t+2), t) == a(t) xor a(t+1).
// A false run starts at a tick t0 with C(t0) != a(t0) and continues
// while the test passes. Print, per word, the longest false run, the
// longest run of exact agreement C = a, and where each starts.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

static bool primitive_least(const std::string &u) {
  size_t n = u.size();
  for (size_t i = 1; i < n; ++i)
    if (!(u < u.substr(i) + u.substr(0, i))) return false;
  return true;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    std::fprintf(stderr, "usage: fp QUAD MAXLEN\n");
    return 2;
  }
  FILE *f = std::fopen(argv[1], "rb");
  if (!f) return 1;
  std::vector<unsigned char> q;
  int ch;
  while ((ch = std::fgetc(f)) != EOF) q.push_back((unsigned char)ch);
  std::fclose(f);
  const long N = (long)q.size();
  const int maxlen = std::atoi(argv[2]);
  std::vector<unsigned char> L(N), Wc(N), C(N), E(N);
  for (long t = 0; t < N; ++t) {
    L[t] = (q[t] >> 3) & 1;
    Wc[t] = (q[t] >> 2) & 1;
    C[t] = (q[t] >> 1) & 1;
    E[t] = q[t] & 1;
  }
  std::vector<int> run(N + 1);
  long words = 0;
  long globalFalse = 0;
  std::string globalWord;
  for (int n = 1; n <= maxlen; ++n) {
    for (long bits = 0; bits < (1L << n); ++bits) {
      std::string u;
      for (int i = n - 1; i >= 0; --i) u.push_back(((bits >> i) & 1) ? '1' : '0');
      if (!primitive_least(u)) continue;
      ++words;
      long bestFalse = 0, bestFalseAt = -1, bestAgree = 0, bestAgreeAt = -1;
      int bestFalsePhase = -1, bestAgreePhase = -1;
      for (int ph = 0; ph < n; ++ph) {
        auto a = [&](long t) { return (unsigned char)(u[(t + ph) % n] - '0'); };
        // run[t] = number of consecutive passes starting at t (ticks t < N - 2 only)
        run[N - 2] = 0;
        for (long t = N - 3; t >= 0; --t) {
          unsigned char b = a(t + 2);
          unsigned char chan = E[t] ? (unsigned char)(L[t] ^ b) : Wc[t];
          bool pass = chan == (unsigned char)(a(t) ^ a(t + 1));
          run[t] = pass ? run[t + 1] + 1 : 0;
        }
        long agree = 0;
        for (long t = N - 1; t >= 0; --t) {
          if (C[t] == a(t)) {
            ++agree;
            if (agree > bestAgree) { bestAgree = agree; bestAgreeAt = t; bestAgreePhase = ph; }
          } else {
            agree = 0;
            if (t <= N - 3 && run[t] > bestFalse) {
              bestFalse = run[t]; bestFalseAt = t; bestFalsePhase = ph;
            }
          }
        }
      }
      std::printf("%s false %ld at %ld phase %d agree %ld at %ld phase %d\n", u.c_str(),
                  bestFalse, bestFalseAt, bestFalsePhase, bestAgree, bestAgreeAt,
                  bestAgreePhase);
      if (bestFalse > globalFalse) { globalFalse = bestFalse; globalWord = u; }
    }
  }
  std::printf("words %ld longest_false %ld word %s\n", words, globalFalse, globalWord.c_str());
  return 0;
}
