// Companion verification suite for:
// "Multi-Guess Proper Hat Guessing on Trees, Paths, Complete Bipartite, and Multipartite Graphs"
// Compile & run: g++ -O3 -std=c++20 -Wall -Wextra verify_claims.cpp -o verify_claims && ./verify_claims

#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <cmath>

using namespace std;

// 1. Exhaustive verification of Theorem 1.3(c): Exact Golden-Ratio Sturmian Strategy on P_3
//    HG_{P,s}(P_3) = floor((3s + 2 + sqrt(5s^2 + 4s)) / 2) across ALL s = 1..25
void verify_P3_golden_sturmian() {
    long long total_checked = 0;
    for (int s = 1; s <= 25; ++s) {
        int q = (int)floor((3.0 * s + 2.0 + sqrt(5.0 * s * s + 4.0 * s)) / 2.0 + 1e-9);
        int k = q - 1 - s;
        assert(k >= s + 1 && k < q);
        assert(1LL * k * k <= 1LL * s * q);
        assert(1LL * (k + 1) * (k + 1) > 1LL * s * (q + 1)); // q+1 strictly violates upper bound!

        vector<int> x_ind(q, 0);
        int e2_sz = 0;
        for (int i = 0; i < q; ++i) {
            x_ind[i] = ((i + 1) * k) / q - (i * k) / q;
            e2_sz += x_ind[i];
        }
        assert(x_ind[0] == 0 && e2_sz == k);

        // Verify leaf guess set sizes = s and surviving center colors <= s for every (b0, b2) in [q]^2
        vector<vector<bool>> miss0(q, vector<bool>(q, false)), miss2(q, vector<bool>(q, false));
        for (int a = 0; a < q; ++a) {
            int g0 = 0, g2 = 0;
            for (int b = 0; b < q; ++b) if (b != a) {
                int d0 = (b - a + q) % q;
                if (1 <= d0 && d0 <= k) miss0[a][b] = true; else g0++;
                int d2 = (a - b + q) % q;
                if (x_ind[d2]) miss2[a][b] = true; else g2++;
            }
            assert(g0 == s && g2 == s);
        }
        for (int b0 = 0; b0 < q; ++b0) {
            for (int b2 = 0; b2 < q; ++b2) {
                int surv = 0;
                for (int a = 0; a < q; ++a) {
                    if (a == b0 || a == b2) continue;
                    total_checked++;
                    if (miss0[a][b0] && miss2[a][b2]) surv++;
                }
                assert(surv <= s);
            }
        }
    }
    cout << "[PASS] Theorem 1.2(a): Exact Sturmian golden-ratio strategy on P_3 verified for all s=1..25 ("
         << total_checked << " proper colorings)." << endl;
}

// 1b. Exhaustive verification of Theorem 1.2(b): Exact Sturmian Strategy on P_4
//     HG_{P,s}(P_4) = 3s + 1 across ALL s = 1..12 (exhaustive over all q(q-1)^3 proper colorings)
void verify_P4_sturmian_3s_plus_1() {
    for (int s = 1; s <= 1000; ++s) {
        int q1 = 3 * s + 1, k1 = q1 - 1 - s;
        assert(q1 - 1 <= 2 * ((q1 * s) / k1));
        int q2 = 3 * s + 2, k2 = q2 - 1 - s;
        assert(q2 - 1 > 2 * ((q2 * s) / k2)); // q = 3s + 2 strictly violates the upper bound!
    }
    long long total_checked = 0;
    for (int s = 1; s <= 12; ++s) {
        int q = 3 * s + 1;
        int k = 2 * s;
        int m = q / 2;
        vector<int> x_ind(q, 0);
        int u_sz = 0;
        for (int i = 0; i < q; ++i) {
            x_ind[i] = ((i + 1) * k) / q - (i * k) / q;
            u_sz += x_ind[i];
        }
        assert(x_ind[0] == 0 && u_sz == k);

        vector<vector<bool>> G0(q, vector<bool>(q, false)), G3(q, vector<bool>(q, false));
        for (int c = 0; c < q; ++c) {
            int cnt0 = 0, cnt3 = 0;
            for (int d = 1; d < q; ++d) {
                if (!x_ind[d]) {
                    G0[c][(c + d) % q] = true; cnt0++;
                    G3[c][(c + d) % q] = true; cnt3++;
                }
            }
            assert(cnt0 == s && cnt3 == s);
        }

        vector<vector<vector<bool>>> G1(q, vector<vector<bool>>(q, vector<bool>(q, false)));
        vector<vector<vector<bool>>> G2(q, vector<vector<bool>>(q, vector<bool>(q, false)));
        for (int c0 = 0; c0 < q; ++c0) {
            for (int c2 = 0; c2 < q; ++c2) {
                int cnt1 = 0;
                for (int c1 = 0; c1 < q; ++c1) {
                    int diff = (c2 - c1 + q) % q;
                    if (1 <= diff && diff <= m && x_ind[(c0 - c1 + q) % q]) {
                        G1[c0][c2][c1] = true;
                        cnt1++;
                    }
                }
                assert(cnt1 <= s);
            }
        }
        for (int c1 = 0; c1 < q; ++c1) {
            for (int c3 = 0; c3 < q; ++c3) {
                int cnt2 = 0;
                for (int c2 = 0; c2 < q; ++c2) {
                    int diff = (c2 - c1 + q) % q;
                    if (m + 1 <= diff && diff <= q - 1 && x_ind[(c3 - c2 + q) % q]) {
                        G2[c1][c3][c2] = true;
                        cnt2++;
                    }
                }
                assert(cnt2 <= s);
            }
        }

        for (int c0 = 0; c0 < q; ++c0)
            for (int c1 = 0; c1 < q; ++c1) if (c1 != c0)
                for (int c2 = 0; c2 < q; ++c2) if (c2 != c1)
                    for (int c3 = 0; c3 < q; ++c3) if (c3 != c2) {
                        total_checked++;
                        bool win = G0[c1][c0] || G1[c0][c2][c1] || G2[c1][c3][c2] || G3[c2][c3];
                        assert(win);
                    }
    }
    cout << "[PASS] Theorem 1.2(b): Exact Sturmian strategy HG_{P,s}(P_4) = 3s + 1 verified for all s=1..12 ("
         << total_checked << " proper colorings)." << endl;
}

// 2. Exhaustive verification of Theorem 1.4(b): F_2 = K_1 v 2K_2 at q = 6 (Table 1) across all 2400 proper 6-colorings
void verify_F2_q6() {
    int cyc6[6] = {1, 2, 0, 4, 5, 3};
    int tau6[6] = {3, 4, 5, 0, 1, 2};
    int b1_gu[6][6] = {}, b1_gw[6][6] = {};
    int b2_gu[6][6] = {}, b2_gw[6][6] = {};

    int u0_b1[6] = {-1, 5, 1, 5, 5, 2}, w0_b1[6] = {-1, 4, 1, 2, 5, 2};
    int u3_b1[6] = {5, 4, 4, -1, 5, 0}, w3_b1[6] = {4, 5, 4, -1, 5, 2};
    int u0_b2[6] = {-1, 3, 3, 1, 3, 4}, w0_b2[6] = {-1, 4, 3, 5, 1, 4};

    for (int z = 1; z < 6; ++z) {
        b1_gu[0][z] = u0_b1[z]; b1_gw[0][z] = w0_b1[z];
        b2_gu[0][z] = u0_b2[z]; b2_gw[0][z] = w0_b2[z];
    }
    for (int z = 0; z < 6; ++z) if (z != 3) {
        b1_gu[3][z] = u3_b1[z]; b1_gw[3][z] = w3_b1[z];
        b2_gu[3][z] = tau6[b2_gu[0][tau6[z]]];
        b2_gw[3][z] = tau6[b2_gw[0][tau6[z]]];
    }
    for (int step = 0; step < 2; ++step) {
        int s1 = step, d1 = cyc6[s1], s2 = 3 + step, d2 = cyc6[s2];
        for (int z = 0; z < 6; ++z) {
            if (z != s1) {
                b1_gu[d1][cyc6[z]] = cyc6[b1_gu[s1][z]]; b1_gw[d1][cyc6[z]] = cyc6[b1_gw[s1][z]];
                b2_gu[d1][cyc6[z]] = cyc6[b2_gu[s1][z]]; b2_gw[d1][cyc6[z]] = cyc6[b2_gw[s1][z]];
            }
            if (z != s2) {
                b1_gu[d2][cyc6[z]] = cyc6[b1_gu[s2][z]]; b1_gw[d2][cyc6[z]] = cyc6[b1_gw[s2][z]];
                b2_gu[d2][cyc6[z]] = cyc6[b2_gu[s2][z]]; b2_gw[d2][cyc6[z]] = cyc6[b2_gw[s2][z]];
            }
        }
    }

    int proper = 0;
    for (int a = 0; a < 6; ++a)
    for (int x1 = 0; x1 < 6; ++x1) if (x1 != a)
    for (int y1 = 0; y1 < 6; ++y1) if (y1 != a && y1 != x1)
    for (int x2 = 0; x2 < 6; ++x2) if (x2 != a)
    for (int y2 = 0; y2 < 6; ++y2) if (y2 != a && y2 != x2) {
        proper++;
        int hub_guess = 0;
        for (int c = 0; c < 6; ++c) {
            if (c == x1 || c == y1 || c == x2 || c == y2) continue;
            if (b1_gu[c][y1] != x1 && b1_gw[c][x1] != y1 && b2_gu[c][y2] != x2 && b2_gw[c][x2] != y2) {
                hub_guess = c; break;
            }
        }
        bool win = (hub_guess == a) || (b1_gu[a][y1] == x1) || (b1_gw[a][x1] == y1)
                                    || (b2_gu[a][y2] == x2) || (b2_gw[a][x2] == y2);
        assert(win);
    }
    assert(proper == 2400);
    cout << "[PASS] Theorem 1.4(b): F_2 (q=6, Table 1) covers all " << proper << " proper 6-colorings." << endl;
}

// 3. Exhaustive verification of Theorem 1.4(b): F_3 = K_1 v 3K_2 at q = 7 across ALL 189,000 proper 7-colorings
void verify_F3_q7() {
    int base_d[7] = {-1, 3, 3, 5, 5, 2, 2};
    int mult[3] = {1, 2, 3}, inv_m[3] = {1, 4, 5};
    int bg[3][7][7] = {};
    for (int j = 0; j < 3; ++j)
        for (int a = 0; a < 7; ++a)
            for (int z = 0; z < 7; ++z) if (z != a) {
                int d = (inv_m[j] * (z - a + 7)) % 7;
                int res = (inv_m[j] * a + base_d[d]) % 7;
                bg[j][a][z] = (mult[j] * res) % 7;
                assert(bg[j][a][z] != a && bg[j][a][z] != z);
            }

    int proper = 0;
    for (int x1 = 0; x1 < 7; ++x1) for (int y1 = 0; y1 < 7; ++y1) if (x1 != y1)
    for (int x2 = 0; x2 < 7; ++x2) for (int y2 = 0; y2 < 7; ++y2) if (x2 != y2)
    for (int x3 = 0; x3 < 7; ++x3) for (int y3 = 0; y3 < 7; ++y3) if (x3 != y3) {
        int surv = 0;
        for (int c = 0; c < 7; ++c) {
            if (c == x1 || c == y1 || c == x2 || c == y2 || c == x3 || c == y3) continue;
            proper++;
            if (bg[0][c][y1] != x1 && bg[0][c][x1] != y1 &&
                bg[1][c][y2] != x2 && bg[1][c][x2] != y2 &&
                bg[2][c][y3] != x3 && bg[2][c][x3] != y3)
                surv++;
        }
        assert(surv <= 1);
    }
    assert(proper == 189000);
    cout << "[PASS] Theorem 1.4(b): F_3 (q=7, F_7-coset Bull-graph C_7 decomposition) covers all "
         << proper << " proper 7-colorings." << endl;
}

// 4. Exhaustive verification of Lemma 6.3 (Block-Partition Extremal Bound (s+1)^m)
void verify_block_lemma() {
    vector<int> triples;
    for (int m = 0; m < 64; ++m) if (__builtin_popcount(m) == 3) triples.push_back(m);
    int d[6], max_t1 = 0;
    auto gen1 = [&](auto& self, int idx) -> void {
        if (idx == 6) {
            int cnt = 0;
            for (int T : triples) {
                int img = T;
                for (int x = 0; x < 6; ++x) if (T & (1 << x)) img |= (1 << d[x]);
                if (img == 63) cnt++;
            }
            max_t1 = max(max_t1, cnt);
            return;
        }
        for (int v = 0; v < 6; ++v) if (v != idx) { d[idx] = v; self(self, idx + 1); }
    };
    gen1(gen1, 0);
    assert(max_t1 == 8);

    vector<int> pairs6[6];
    for (int x = 0; x < 6; ++x)
        for (int m = 0; m < 64; ++m)
            if (__builtin_popcount(m) == 2 && !(m & (1 << x))) pairs6[x].push_back(m);
    int F[6], max_t2 = 0;
    auto gen2 = [&](auto& self, int x) -> void {
        if (x == 6) {
            int cnt = 0;
            for (int i = 0; i < 6; ++i)
                for (int j = i + 1; j < 6; ++j)
                    if (((1 << i) | (1 << j) | F[i] | F[j]) == 63) cnt++;
            max_t2 = max(max_t2, cnt);
            return;
        }
        for (int m : pairs6[x]) { F[x] = m; self(self, x + 1); }
    };
    gen2(gen2, 0);
    assert(max_t2 == 9);
    cout << "[PASS] Lemma 6.3: Exact maximum (s+1)^m verified across all 15,625 (s=1,m=3 -> 8) and 1,000,000 (s=2,m=2 -> 9) maps." << endl;
}

// 5. Exhaustive verification of Theorem 1.5(b)-(c):
//    - K_{2,3} at q = 5 across all 860 proper 5-colorings
//    - Explicit D_6-covariant 6x6 matrix f_0 (Table 2) winning on K_{2,12} at q = 6 across all 8,925 minimal sets
//    - Exact cubic formula 4s^3 + s^2 + 4s + 2 for two-spine book graphs K_{1,1,m} across s = 1..20
void verify_K2b_and_books() {
    int v[3][5] = {{1, 2, 1, 1, 1}, {1, 2, 1, 2, 3}, {3, 2, 3, 2, 2}};
    int f5[3][5][5];
    for (int j = 0; j < 3; ++j)
        for (int x = 0; x < 5; ++x)
            for (int d = 0; d < 5; ++d)
                f5[j][x][(x + d) % 5] = (x + v[j][d]) % 5;

    int g1[5][5][5], g2[5][5][5];
    for (int y0 = 0; y0 < 5; ++y0)
    for (int y1 = 0; y1 < 5; ++y1)
    for (int y2 = 0; y2 < 5; ++y2) {
        vector<pair<int,int>> surv;
        for (int x1 = 0; x1 < 5; ++x1) if (x1 != y0 && x1 != y1 && x1 != y2)
        for (int x2 = 0; x2 < 5; ++x2) if (x2 != y0 && x2 != y1 && x2 != y2)
            if (f5[0][x1][x2] != y0 && f5[1][x1][x2] != y1 && f5[2][x1][x2] != y2)
                surv.push_back({x1, x2});
        bool found = false;
        for (int r = 0; r < 5 && !found; ++r)
        for (int c = 0; c < 5 && !found; ++c) {
            bool ok = true;
            for (auto [x1, x2] : surv) if (x1 != r && x2 != c) { ok = false; break; }
            if (ok) { g1[y0][y1][y2] = r; g2[y0][y1][y2] = c; found = true; }
        }
        assert(found);
    }
    int proper = 0;
    for (int x1 = 0; x1 < 5; ++x1)
    for (int x2 = 0; x2 < 5; ++x2)
    for (int y0 = 0; y0 < 5; ++y0) if (y0 != x1 && y0 != x2)
    for (int y1 = 0; y1 < 5; ++y1) if (y1 != x1 && y1 != x2)
    for (int y2 = 0; y2 < 5; ++y2) if (y2 != x1 && y2 != x2) {
        proper++;
        assert(g1[y0][y1][y2] == x1 || g2[y0][y1][y2] == x2 ||
               f5[0][x1][x2] == y0 || f5[1][x1][x2] == y1 || f5[2][x1][x2] == y2);
    }
    assert(proper == 860);
    cout << "[PASS] Theorem 1.5(b): K_{2,3} (q=5) covers all " << proper << " proper 5-colorings." << endl;

    // Verify explicit Table 2 D_6-covariant base matrix f_0 on K_{2,12} at q = 6
    const int f0[6][6] = {
        {3, 3, 5, 1, 3, 4},
        {2, 2, 5, 5, 0, 4},
        {3, 4, 1, 1, 5, 0},
        {4, 2, 0, 0, 2, 4},
        {5, 2, 1, 1, 5, 1},
        {2, 0, 4, 0, 1, 3}
    };
    for (int r = 0; r < 6; ++r)
        for (int c = 0; c < 6; ++c)
            assert(f0[r][c] != r && f0[r][c] != c);

    vector<array<int,6>> D6;
    for (int t = 0; t < 6; ++t) {
        array<int,6> p1{}, p2{};
        for (int x = 0; x < 6; ++x) { p1[x] = (x + t) % 6; p2[x] = (t - x + 6) % 6; }
        D6.push_back(p1); D6.push_back(p2);
    }
    int fs[12][36];
    for (int j = 0; j < 12; ++j)
        for (int r = 0; r < 6; ++r)
            for (int c = 0; c < 6; ++c)
                fs[j][D6[j][r] * 6 + D6[j][c]] = D6[j][f0[r][c]];

    auto cov6 = [](uint64_t m36) -> bool {
        for (int r = 0; r < 6; ++r) {
            uint64_t rem = m36 & ~(0x3FULL << (r * 6));
            if (!rem) return true;
            uint64_t cols = 0;
            for (int rr = 0; rr < 6; ++rr) cols |= ((rem >> (rr * 6)) & 0x3FULL);
            if (__builtin_popcountll(cols) <= 1) return true;
        }
        return false;
    };
    vector<uint64_t> min_uncov;
    for (int a = 0; a < 36; ++a)
        for (int b = a + 1; b < 36; ++b)
            for (int c = b + 1; c < 36; ++c)
                if (!cov6((1ULL << a) | (1ULL << b) | (1ULL << c)))
                    min_uncov.push_back((1ULL << a) | (1ULL << b) | (1ULL << c));
    for (int a = 0; a < 36; ++a)
        for (int b = a + 1; b < 36; ++b)
            for (int c = b + 1; c < 36; ++c) {
                if (!cov6((1ULL << a) | (1ULL << b) | (1ULL << c))) continue;
                for (int d = c + 1; d < 36; ++d) {
                    uint64_t m = (1ULL << a) | (1ULL << b) | (1ULL << c) | (1ULL << d);
                    if (cov6(m)) continue;
                    if (!cov6((1ULL << a) | (1ULL << b) | (1ULL << d))) continue;
                    if (!cov6((1ULL << a) | (1ULL << c) | (1ULL << d))) continue;
                    if (!cov6((1ULL << b) | (1ULL << c) | (1ULL << d))) continue;
                    min_uncov.push_back(m);
                }
            }
    assert(min_uncov.size() == 8925);

    for (uint64_t m : min_uncov) {
        int csupp = 0;
        vector<int> pts;
        uint64_t tmp = m;
        while (tmp) {
            int p = __builtin_ctzll(tmp);
            pts.push_back(p);
            csupp |= (1 << (p / 6)) | (1 << (p % 6));
            tmp ^= (1ULL << p);
        }
        bool blocked = false;
        for (int j = 0; j < 12; ++j) {
            int mask = csupp;
            for (int p : pts) mask |= (1 << fs[j][p]);
            if (mask == 63) { blocked = true; break; }
        }
        assert(blocked);
    }
    cout << "[PASS] Theorem 1.5(b): Explicit D_6-covariant matrix (Table 2, b=12) blocks all 8,925 minimal uncoverable sets of [6]^2." << endl;

    // Verify exact optimization 4s^3 + s^2 + 4s + 2 for two-spine book graphs across s = 1..20
    for (int s = 1; s <= 20; ++s) {
        int best = 1e9;
        for (int k = 2 * s + 2; k <= 12 * s + 10; ++k)
            for (int a = 1; a <= k; ++a)
                for (int b = a; b <= k; ++b)
                    if (a * b - max(0, a + b - k) >= s * (a + b) + 1)
                        best = min(best, s * (s * (a + b) + 1) + k);
        assert(best == 4 * s * s * s + s * s + 4 * s + 2);
    }
    cout << "[PASS] Theorem 1.5(c): Exact cubic formula 4s^3 + s^2 + 4s + 2 verified for all s=1..20." << endl;
}

int main() {
    verify_P3_golden_sturmian();
    verify_P4_sturmian_3s_plus_1();
    verify_F2_q6();
    verify_F3_q7();
    verify_block_lemma();
    verify_K2b_and_books();
    cout << "\nALL VERIFICATION CHECKS COMPLETED SUCCESSFULLY." << endl;
    return 0;
}
