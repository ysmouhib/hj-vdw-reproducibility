/* Direct check of the palette of Theorem 6.1 for one zipper certificate (independent of the search).
   f(0) = 0 and f(x) = chi(u mod p) + (r/m)(u mod m) mod r, where x = p^nu * u with p not dividing u
   (residues taken in [0,p) and [0,m), so f is defined on all of Z).
   Levels of a line with k active coordinates and base level B are B + k W_a.
   Checked: (1) every k in [1, mp-1] and every B in [0, p^2 m) when (mp)(p^2 m) <= 2e9;
            (2) 10^6 random pairs (k, B) with |B| < 10^15, B a random multiple of p^e, e in 0..3;
            (3) the diagonal of [t]^{mp} (k = mp, B = 0).
   Usage: zipper_check t r m p g s_1..s_t eps_1..eps_t                                            */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int t, r, m; static ll p; static int *chi; static ll W[32];
static int colour(ll x) {
    if (x == 0) return 0;
    while (x % p == 0) x /= p;
    ll up = ((x % p) + p) % p, um = ((x % m) + m) % m;
    return (int)((chi[up] + (r / m) * um) % r);
}
static int mono(ll B, ll k) {
    int c0 = colour(B + k * W[0]);
    for (int a = 1; a < t; a++) if (colour(B + k * W[a]) != c0) return 0;
    return 1;
}
static unsigned long long s = 88172645463325252ULL;
static ll rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (ll)(s >> 1); }
int main(int argc, char **argv) {
    t = atoi(argv[1]); r = atoi(argv[2]); m = atoi(argv[3]); p = atoll(argv[4]); ll g = atoll(argv[5]);
    ll S[32], E[32];
    for (int a = 0; a < t; a++) { S[a] = atoll(argv[6 + a]) % p; E[a] = atoll(argv[6 + t + a]) % m; }
    if ((p - 1) % r || r % m) { printf("bad r, m\n"); return 2; }
    chi = malloc(sizeof(int) * p);
    for (ll i = 0; i < p; i++) chi[i] = -1;
    ll x = 1;
    for (ll i = 0; i < p - 1; i++) { if (chi[x] != -1) { printf("g not primitive\n"); return 2; } chi[x] = (int)(i % r); x = x * g % p; }
    chi[0] = 0;
    for (int a = 0; a < t; a++) {             /* CRT lift W_a in [0, mp) */
        W[a] = -1;
        for (ll c = 0; c < m; c++) if ((S[a] + c * p) % m == E[a]) { W[a] = S[a] + c * p; break; }
    }
    ll mp = (ll)m * p, span = p * p * m, bad = 0, pairs = 0;
    int full = (double)mp * (double)span <= 2e9;
    if (full)
        for (ll k = 1; k < mp; k++)
            for (ll B = 0; B < span; B++) { bad += mono(B, k); pairs++; }
    ll rbad = 0;
    for (int i = 0; i < 1000000; i++) {
        ll k = 1 + rnd() % (mp - 1), B = rnd() % 1000000000LL, e = rnd() % 4;
        for (ll j = 0; j < e && B < 1000000000000000LL / p; j++) B *= p;
        if (rnd() & 1) B = -B;
        rbad += mono(B, k);
    }
    int diag = mono(0, mp);
    printf("(t,r)=(%d,%d) m=%d p=%lld: %s%lld pairs (k,B) exhaustive, %lld random, diagonal %s; monochromatic: %lld => %s\n",
           t, r, m, p, full ? "" : "no exhaustive range; ", pairs, 1000000LL, diag ? "MONOCHROMATIC" : "ok",
           bad + rbad + diag, (bad + rbad + diag) ? "FAIL" : "VALID, HJ >= mp+1, kappa_ow >= mp-1");
    return (bad + rbad + diag) ? 1 : 0;
}
