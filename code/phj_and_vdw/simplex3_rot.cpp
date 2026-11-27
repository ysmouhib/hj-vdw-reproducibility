// simplex3_rot.cpp -- local search for corner-free r-colourings of T_n^(3) that are equivariant under the rotation
// rho(a,b,c) = (b,c,a):  col(rho v) = pi(col(v)) for a fixed colour permutation pi with pi^3 = id.
// Variables are rho-orbits of cells; corners are taken up to rotation.  Same move rule as simplex3_chain.
// Usage: simplex3_rot r n seconds seed out pi_0,pi_1,...  [start_file (T_{n-3} solution, shifted by (1,1,1))]
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static uint64_t rs;
static inline uint64_t rnd() { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline uint32_t rndu(uint32_t m) { return (uint32_t)(((rnd() >> 32) * (uint64_t)m) >> 32); }
int r, n, N, M, E;                               // cells, orbits, corner representatives
vector<int> A, B, orb, pw;                       // cell -> orbit, power j with col(cell) = pi^j(x[orbit])
vector<vector<uint8_t>> P;                       // P[j][x] = pi^j(x), j = 0,1,2
vector<uint8_t> allowedMask;                     // per orbit
vector<int> cpts;                                // corner reps: 3 cells each
vector<vector<int>> ocor;                        // orbit -> corner reps touching it (deduped)
vector<vector<int8_t>> oq;                        // position of the orbit's unique cell in that corner, or -1
vector<vector<uint8_t>> PI;                       // inverse powers
int id(int a, int b) { return a * (n + 1) - a * (a - 1) / 2 + b; }
int rot(int i) { int a = A[i], b = B[i], c = n - a - b; return id(b, c); }   // (a,b,c) -> (b,c,a)
inline int colour(const vector<uint8_t>& x, int cell) { return P[pw[cell]][x[orb[cell]]]; }
int corner_bad_with(const vector<uint8_t>& x, int e, int o, int b) {   // is corner e monochromatic if x[o] := b
    int c[3]; for (int q = 0; q < 3; ++q) { int w = cpts[3 * e + q]; int xv = (orb[w] == o) ? b : x[orb[w]]; c[q] = P[pw[w]][xv]; }
    return c[0] == c[1] && c[1] == c[2];
}
int main(int argc, char** argv) {
    if (argc < 7) { fprintf(stderr, "usage: r n seconds seed out pi [start]\n"); return 2; }
    r = atoi(argv[1]); n = atoi(argv[2]); double secs = atof(argv[3]); ll seed = atoll(argv[4]); string out = argv[5];
    vector<int> pi; { stringstream ss(argv[6]); string tok; while (getline(ss, tok, ',')) pi.push_back(atoi(tok.c_str())); }
    if ((int)pi.size() != r) { fprintf(stderr, "pi needs r entries\n"); return 2; }
    P.assign(3, vector<uint8_t>(r)); for (int x = 0; x < r; ++x) { P[0][x] = x; P[1][x] = pi[x]; P[2][x] = pi[pi[x]]; if (pi[pi[pi[x]]] != x) { fprintf(stderr, "pi^3 != id\n"); return 2; } }
    rs = 0x9E3779B97F4A7C15ULL ^ (uint64_t)(seed * 0x2545F4914F6CDD1DULL + 99); for (int i = 0; i < 20; ++i) rnd();
    N = (n + 1) * (n + 2) / 2; A.resize(N); B.resize(N);
    for (int a = 0; a <= n; ++a) for (int b = 0; b <= n - a; ++b) { A[id(a, b)] = a; B[id(a, b)] = b; }
    orb.assign(N, -1); pw.assign(N, 0); M = 0;
    for (int i = 0; i < N; ++i) if (orb[i] < 0) { int o = M++; int w = i; for (int j = 0; j < 3; ++j) { if (orb[w] < 0) { orb[w] = o; pw[w] = j; } w = rot(w); }
        allowedMask.push_back(0); }
    for (int i = 0; i < N; ++i) if (rot(i) == i) { int o = orb[i]; uint8_t m = 0; for (int x = 0; x < r; ++x) if (pi[x] == x) m |= 1 << x; allowedMask[o] = m; }
    for (int o = 0; o < M; ++o) if (!allowedMask[o]) allowedMask[o] = (1 << r) - 1;   // orbits of size 3
    for (int o = 0; o < M; ++o) if (allowedMask[o] == 0) { fprintf(stderr, "no allowed colour for fixed cell\n"); return 3; }
    // corners up to rotation: corner (base (x,y,z), k) -> rotated base; keep the one with smallest key
    for (int k = 1; k <= n; ++k) for (int x = 0; x <= n - k; ++x) for (int y = 0; y <= n - k - x; ++y) {
        int z = n - k - x - y; int b0[3] = {x, y, z};
        // rotations of base: (x,y,z) -> (y,z,x) -> (z,x,y); keep if (x,y,z) is lexicographically smallest
        int b1[3] = {y, z, x}, b2[3] = {z, x, y};
        auto lt = [](int* p, int* q) { return lexicographical_compare(p, p + 3, q, q + 3); };
        if (lt(b1, b0) || lt(b2, b0)) continue;
        cpts.push_back(id(x + k, y)); cpts.push_back(id(x, y + k)); cpts.push_back(id(x, y)); }
    E = cpts.size() / 3; ocor.assign(M, {}); oq.assign(M, {});
    for (int e = 0; e < E; ++e) { int os[3] = {orb[cpts[3*e]], orb[cpts[3*e+1]], orb[cpts[3*e+2]]};
        for (int q = 0; q < 3; ++q) { bool first = true; for (int s = 0; s < q; ++s) if (os[s] == os[q]) first = false; if (!first) continue;
            int cntq = (os[0] == os[q]) + (os[1] == os[q]) + (os[2] == os[q]); ocor[os[q]].push_back(e); oq[os[q]].push_back(cntq == 1 ? q : -1); } }
    PI.assign(3, vector<uint8_t>(r)); for (int j = 0; j < 3; ++j) for (int c = 0; c < r; ++c) PI[j][P[j][c]] = c;
    vector<uint8_t> x(M);
    auto randAllowed = [&](int o) { int c; do c = rndu(r); while (!((allowedMask[o] >> c) & 1)); return c; };
    for (int o = 0; o < M; ++o) x[o] = randAllowed(o);
    if (argc > 7) {   // start from T_{n-3} solution shifted by (1,1,1); boundary cells random
        ifstream f(argv[7]); string line; map<pair<int,int>,int> old; int m = -1;
        while (getline(f, line)) { if (line.empty() || line[0] == '#') continue; istringstream is(line); int a, b, c, cc; is >> a >> b >> c >> cc; old[{a, b}] = cc; m = a + b + c; }
        if (m != n - 3) { fprintf(stderr, "start must be T_{n-3}\n"); return 2; }
        for (int o = 0; o < M; ++o) { // find the cell of orbit o with power 0
            for (int i = 0; i < N; ++i) if (orb[i] == o && pw[i] == 0) { int a = A[i], b = B[i], c = n - a - b;
                if (a >= 1 && b >= 1 && c >= 1) { auto it = old.find({a - 1, b - 1}); if (it != old.end() && ((allowedMask[o] >> it->second) & 1)) x[o] = it->second; } break; } }
    }
    vector<int> where(E, -1), bad; vector<int> w(E, 1); vector<ll> tabu((ll)M * r, 0);
    auto addb = [&](int e) { if (where[e] < 0) { where[e] = bad.size(); bad.push_back(e); } };
    auto remb = [&](int e) { if (where[e] >= 0) { int j = where[e], z = bad.back(); bad[j] = z; where[z] = j; bad.pop_back(); where[e] = -1; } };
    auto rebuild = [&]() { fill(where.begin(), where.end(), -1); bad.clear(); for (int e = 0; e < E; ++e) { int o = orb[cpts[3*e]]; if (corner_bad_with(x, e, o, x[o])) addb(e); } };
    rebuild();
    fprintf(stderr, "r=%d n=%d: %d cells, %d orbits, %d corner reps, start bad=%zu\n", r, n, N, M, E, bad.size());
    vector<uint8_t> best = x; int bestbad = INT_MAX; ll steps = 0, stale = 0; auto T0 = chrono::steady_clock::now(); double lastp = 0;
    vector<long> dW(r);
    while (true) {
        ++steps; ++stale;
        if ((int)bad.size() < bestbad) { bestbad = bad.size(); best = x; stale = 0; if (bestbad == 0) break; }
        if ((steps & 0x3FFF) == 0) { double el = chrono::duration<double>(chrono::steady_clock::now() - T0).count(); if (el > secs) break;
            if (el - lastp > 60) { lastp = el; fprintf(stderr, "  %.0fs steps=%lld bad=%zu best=%d\n", el, steps, bad.size(), bestbad); } }
        if (stale > 2000000) { x = best; int pert = 1 + rndu(max(2, M / 100)); for (int q = 0; q < pert; ++q) { int o = rndu(M); x[o] = randAllowed(o); }
            fill(w.begin(), w.end(), 1); rebuild(); stale = 0; continue; }
        int e = bad[rndu(bad.size())]; for (int q = 0; q < 8; ++q) { int z = bad[rndu(bad.size())]; if (w[z] > w[e]) e = z; }
        int cvo = -1, cc = -1; long bestGain = LONG_MAX; int seen[3] = {-1, -1, -1};
        for (int q = 0; q < 3; ++q) { int o = orb[cpts[3*e+q]]; if (o == seen[0] || o == seen[1]) continue; seen[q] = o;
            for (int b = 0; b < r; ++b) dW[b] = 0; long cur = 0;
            const vector<int>& L = ocor[o]; const vector<int8_t>& Q = oq[o];
            for (size_t t = 0; t < L.size(); ++t) { int z = L[t]; int q0 = Q[t];
                if (q0 >= 0) { int w1 = cpts[3*z + (q0 + 1) % 3], w2 = cpts[3*z + (q0 + 2) % 3]; int c1 = P[pw[w1]][x[orb[w1]]];
                    if (c1 == P[pw[w2]][x[orb[w2]]]) dW[PI[pw[cpts[3*z + q0]]][c1]] += w[z]; }
                else { for (int b = 0; b < r; ++b) if (corner_bad_with(x, z, o, b)) dW[b] += w[z]; } }
            cur = dW[x[o]];
            for (int b = 0; b < r; ++b) { if (b == x[o] || !((allowedMask[o] >> b) & 1)) continue; long g = dW[b] - cur;
                bool tb = tabu[(ll)o * r + b] > steps; if (tb && (long)bad.size() + g >= bestbad) continue;
                if (g < bestGain || (g == bestGain && (rnd() & 1))) { bestGain = g; cvo = o; cc = b; } } }
        if (bestGain >= 0 && rndu(1000) < 250) { for (int z : bad) w[z] = min(w[z] + 1, 1000000); continue; }
        if (cvo < 0 || (bestGain > 0 && rndu(1000) < 10)) { cvo = orb[cpts[3*e + rndu(3)]]; cc = randAllowed(cvo); if (cc == x[cvo]) continue; }
        int old = x[cvo];
        for (int z : ocor[cvo]) { bool was = where[z] >= 0; bool now = corner_bad_with(x, z, cvo, cc); if (was && !now) remb(z); else if (!was && now) addb(z); }
        x[cvo] = cc; tabu[(ll)cvo * r + old] = steps + 12 + rndu(29);
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - T0).count();
    // expand and check every corner directly
    vector<int> col(N); for (int i = 0; i < N; ++i) col[i] = colour(best, i);
    int db = 0; for (int k = 1; k <= n; ++k) for (int a = 0; a <= n - k; ++a) for (int b = 0; b <= n - k - a; ++b) {
        int c1 = col[id(a + k, b)], c2 = col[id(a, b + k)], c3 = col[id(a, b)]; db += (c1 == c2 && c2 == c3); }
    fprintf(stderr, "%s r=%d n=%d steps=%lld time=%.1fs best=%d direct_bad=%d\n", bestbad == 0 ? "SOLVED" : "FAILED", r, n, steps, el, bestbad, db);
    ofstream f(bestbad == 0 && db == 0 ? out : out + ".best"); f << "# simplex colouring t=3 r=" << r << " n=" << n << " rotation-equivariant pi=" << argv[6] << " seed=" << seed << " bad=" << db << "\n";
    for (int i = 0; i < N; ++i) f << A[i] << ' ' << B[i] << ' ' << n - A[i] - B[i] << ' ' << col[i] << '\n';
    return (bestbad == 0 && db == 0) ? 0 : 1;
}
