/* Period-mp variant of the m-fold zipper colouring (Remark 6.2; needs condition (G)) on [t]^n, n = mp:
   c(w) = Psi0(<W,type(w)> mod mp) for every word except the constant word 1^n (W_1 = 0),
   which receives colour sigma.  Psi0(x) = chi(x mod p) + (r/m)(x mod m) if p does not divide x,
   and (r/m)((x/p) mod m) if p | x.
   Exact check in dimension n = mp:
   (1) every scale k in [1, mp-1] and every base level b in Z_{mp} under Psi0 (superset of all lines
       not through 1^n), and
   (2) every line through 1^n: fixed part all 1s, any k in [1, mp]; its point for letter 1 is 1^n.
   Also prints which sigma in [1, r-1] are admissible. */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int main(int argc, char **argv) {
  int t = atoi(argv[1]), r = atoi(argv[2]), m = atoi(argv[3]);
  ll p = atoll(argv[4]), g = atoll(argv[5]);
  ll w[32], e[32], W[32];
  for (int a = 0; a < t; a++) { w[a] = atoll(argv[6 + a]) % p; e[a] = atoll(argv[6 + t + a]) % m; }
  if ((p - 1) % r || r % m) { fprintf(stderr, "bad r,m\n"); return 2; }
  int *ind = malloc(sizeof(int) * p);
  for (ll i = 0; i < p; i++) ind[i] = -1;
  ll x = 1;
  for (ll i = 0; i < p - 1; i++) { if (ind[x] != -1) { fprintf(stderr, "g not primitive\n"); return 2; } ind[x] = (int)i; x = x * g % p; }
  for (ll i = 2; i < p; i++) if (p % i == 0) { fprintf(stderr, "p not prime\n"); return 2; } else if (i * i > p) break;
  ll mp = (ll)m * p;
  for (int a = 0; a < t; a++) { W[a] = -1; for (ll c = 0; c < m; c++) { ll cand = w[a] + c * p; if (cand % m == e[a]) { W[a] = cand; break; } } }
  if (W[0] != 0) { fprintf(stderr, "need W_1 = 0\n"); return 2; }
  for (int a = 0; a < t; a++) for (int c = a + 1; c < t; c++) if (w[a] == w[c]) { fprintf(stderr, "weights not distinct mod p\n"); return 2; }
  int rm = r / m;
  unsigned char *psi = malloc(mp);
  for (ll y = 0; y < mp; y++)
    psi[y] = (y % p) ? (unsigned char)((ind[y % p] % r + rm * (y % m)) % r) : (unsigned char)((rm * ((y / p) % m)) % r);
  ll bad = 0;
  for (ll k = 1; k < mp; k++) {
    ll off[32]; for (int a = 0; a < t; a++) off[a] = (k * W[a]) % mp;
    for (ll b = 0; b < mp; b++) {
      ll y0 = b + off[0]; if (y0 >= mp) y0 -= mp; unsigned char c0 = psi[y0]; int mono = 1;
      for (int a = 1; a < t; a++) { ll y = b + off[a]; if (y >= mp) y -= mp; if (psi[y] != c0) { mono = 0; break; } }
      if (mono) { bad++; if (bad < 5) printf("Psi0-mono k=%lld b=%lld\n", k, b); }
    }
  }
  /* lines through 1^n: levels (n-k)W_1 + k W_c = k W_c; point c=1 gets sigma */
  int okcount = 0; printf("admissible sigma:");
  for (int sigma = 1; sigma < r; sigma++) {
    int ok = 1;
    for (ll k = 1; k <= mp && ok; k++) {
      int c0 = -1, mono = 1;
      for (int c = 1; c < t; c++) { int col = psi[(k * W[c]) % mp]; if (c0 < 0) c0 = col; else if (col != c0) mono = 0; }
      if (mono && c0 == sigma) ok = 0;
    }
    /* diagonal: points c != 1 have level mp*W_c = 0 mod mp, colour psi[0] = 0 != sigma: fine */
    if (ok) { printf(" %d", sigma); okcount++; }
  }
  printf("\n");
  printf("t=%d r=%d m=%d p=%lld n=%lld: Psi0-monochromatic (k<mp,b): %lld; admissible recolourings: %d => %s\n",
         t, r, m, p, mp, bad, okcount, (bad == 0 && okcount > 0) ? "VALID, HJ >= mp+1, kappa_ow >= mp-1" : "FAIL");
  return (bad == 0 && okcount > 0) ? 0 : 1;
}
