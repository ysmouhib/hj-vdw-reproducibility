/* Exhaustive direct checks for W(4,6) > 255 606 (Remark 3.5 of the lower-bounds preprint).
   m    : Z_226 -> {0,1}, cyclic zipper of Kim (arXiv:2610.32000, Lemma 4.2), p = 113, k = 6.
   beta : {0..1130} -> {0,1}, linear zipper of the same lemma (multiples j*113 coloured by [j in {0,5}]).
   mode 1: chi(x) = 2 m(x mod 226) + beta(floor(x/226)) on {0..255605}; checks every 6-AP.
   mode 2: chi2(x) = 2 m(x mod 226) + m(floor(x/226) mod 226) on Z (period 226^2 = 51076);
           checks every 6-AP with gap 1..51075 from every start residue.
   Add any second argument to plant a monochromatic 6-AP first (negative control: must FAIL).
   Build: gcc -O2 -o kim_w46_check kim_w46_check.c      Run: ./kim_w46_check 1 ; ./kim_w46_check 2 */
#include <stdio.h>
#include <stdlib.h>
#define P 113
#define Q (2 * P)
#define K 6
static int qnr(long y) { long r = 1, b = y % P, e = (P - 1) / 2;
  while (e) { if (e & 1) r = r * b % P; b = b * b % P; e >>= 1; } return r == P - 1; }
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s 1|2 [plant]\n", argv[0]); return 2; }
  int mode = atoi(argv[1]), plant = argc > 2;
  int m[Q];
  for (int x = 0; x < Q; x++) m[x] = (x % P) ? (qnr(x) ^ (x & 1)) : 0;
  m[0] = 0; m[P] = 1;
  int n = 2 * (K - 1) * P + 1, *beta = malloc(sizeof(int) * n);
  for (int x = 0; x < n; x++) beta[x] = (x % P) ? (qnr(x) ^ (x & 1)) : (x / P == 0 || x / P == K - 1);
  long long checked = 0;
  if (mode == 1) {
    long N = (long)Q * n; unsigned char *c = malloc(N);
    for (long x = 0; x < N; x++) c[x] = 2 * m[x % Q] + beta[x / Q];
    if (plant) for (int i = 1; i < K; i++) c[1000 + i * 4321L] = c[1000];
    for (long d = 1; (K - 1) * d < N; d++)
      for (long a = 0; a + (K - 1) * d < N; a++) {
        unsigned char col = c[a]; int i = 1;
        while (i < K && c[a + i * d] == col) i++;
        checked++;
        if (i == K) { printf("FAIL: monochromatic 6-AP a=%ld d=%ld\n", a, d); return 1; }
      }
    printf("OK mode 1: %lld progressions in {0..%ld}, none monochromatic => W(4,6) > %ld\n", checked, N - 1, N);
  } else {
    long PER = (long)Q * Q; unsigned char *c = malloc(PER);
    for (long x = 0; x < PER; x++) c[x] = 2 * m[x % Q] + m[(x / Q) % Q];
    if (plant) for (int i = 1; i < K; i++) c[(5 + i * 1000L) % PER] = c[5];
    for (long D = 1; D < PER; D++)
      for (long a = 0; a < PER; a++) {
        unsigned char col = c[a]; int i = 1; long x = a;
        while (i < K) { x += D; if (x >= PER) x -= PER; if (c[x] != col) break; i++; }
        checked++;
        if (i == K) { printf("FAIL: monochromatic 6-AP start=%ld gap=%ld\n", a, D); return 1; }
      }
    printf("OK mode 2: %lld progressions (gaps 1..%ld, all starts), none monochromatic => kappa_sum(6,4) >= %ld\n",
           checked, PER - 1, PER - 1);
  }
  return 0;
}
