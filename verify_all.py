#!/usr/bin/env python3
"""Independent pure-stdlib verifier for ORB-PHYS-62 (Pauling residual entropy).

Runs exact combinatorial, algebraic, switching-encoding, and asymptotic checks
supporting the unconditional proof of Conjecture 1.1 of arXiv:2509.20671.
"""

import math
import random
from fractions import Fraction


def pauling_rho(d: int) -> float:
    return math.log(math.comb(d, d // 2)) - (d / 2) * math.log(2)


def all_perfect_matchings(items):
    """Yield all perfect matchings (list of pairs) of an even-length list."""
    if not items:
        yield []
        return
    first = items[0]
    for idx in range(1, len(items)):
        partner = items[idx]
        rest = items[1:idx] + items[idx + 1:]
        for sub in all_perfect_matchings(rest):
            yield [(first, partner)] + sub


def extract_trails(n, edges, partner):
    m = len(edges)
    visited = [False] * m
    trails = []
    for e0 in range(m):
        if visited[e0]:
            continue
        trail = []
        curr_e = e0
        u0, _ = edges[e0]
        curr_v = u0
        while True:
            visited[curr_e] = True
            a, b = edges[curr_e]
            nxt_v = b if a == curr_v else a
            trail.append((curr_v, curr_e, nxt_v))
            nxt_e = partner[nxt_v][curr_e]
            if nxt_e == e0 and nxt_v == u0:
                break
            if visited[nxt_e]:
                break
            curr_v = nxt_v
            curr_e = nxt_e
        trails.append(trail)
    return trails


# ============================================================================
# TEST 1: Exact Double-Counting Identity on Small Simple Regular Graphs
# ============================================================================

def test_exact_double_counting():
    print("[Test 1] Exact EO(G) vs Eulerian-partition double-counting...")
    graphs = [
        ("C_4 (n=4, d=2)", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("K_3 (n=3, d=2)", 3, [(0, 1), (1, 2), (2, 0)]),
        ("K_5 (n=5, d=4)", 5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        ("Octahedron K_{2,2,2} (n=6, d=4)", 6,
         [(i, j) for i in range(6) for j in range(i + 1, 6) if i // 2 != j // 2]),
    ]
    total_checks = 0
    for name, n, edges in graphs:
        m = len(edges)
        inc = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            inc[u].append(idx)
            inc[v].append(idx)
        d = len(inc[0])
        assert all(len(inc[v]) == d for v in range(n))

        # Brute-force all 2^m orientations
        eo_count = 0
        for mask in range(1 << m):
            bal = [0] * n
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    bal[u] += 1
                    bal[v] -= 1
                else:
                    bal[u] -= 1
                    bal[v] += 1
            if all(b == 0 for b in bal):
                eo_count += 1

        # Brute-force all ((d-1)!!)^n pairings
        per_v_matchings = [list(all_perfect_matchings(inc[v])) for v in range(n)]
        expected_v_match = 1
        for k in range(1, d, 2):
            expected_v_match *= k
        assert all(len(pm) == expected_v_match for pm in per_v_matchings)

        def iter_all_pairings(v_idx):
            if v_idx == n:
                yield []
                return
            for pm in per_v_matchings[v_idx]:
                for rest in iter_all_pairings(v_idx + 1):
                    yield [pm] + rest

        sum_2T = 0
        num_pairings = 0
        for pairing_lists in iter_all_pairings(0):
            num_pairings += 1
            partner = [{} for _ in range(n)]
            for v in range(n):
                for a, b in pairing_lists[v]:
                    partner[v][a] = b
                    partner[v][b] = a
            trails = extract_trails(n, edges, partner)
            # Every trail in a simple graph has length >= 3
            assert all(len(tr) >= 3 for tr in trails)
            sum_2T += 1 << len(trails)

        lhs = eo_count * (math.factorial(d // 2) ** n)
        assert lhs == sum_2T, f"{name}: {lhs} != {sum_2T}"
        gap = math.log(eo_count) / n - pauling_rho(d)
        assert gap >= -1e-12
        print(f"  {name}: EO={eo_count}, |P|={num_pairings}, sum(2^|T|)={sum_2T}, gap={gap:.6f} [OK]")
        total_checks += 1
    return total_checks


# ============================================================================
# TEST 2: Exact Excursion-Tracing Distribution X(m) = sum Be(1/(2j-1))
# ============================================================================

def test_excursion_distribution():
    print("[Test 2] Exact excursion-tracing distribution X(m)...")
    checks = 0
    for m in [2, 4, 6, 8]:
        items = list(range(m))
        # Arbitrary external excursion involution tau1 (pair 2i with 2i+1)
        tau1 = {i: (i ^ 1) for i in items}
        matchings = list(all_perfect_matchings(items))
        hist = {}
        for pm in matchings:
            tau2 = {}
            for a, b in pm:
                tau2[a] = b
                tau2[b] = a
            # Count closed trails = half the cycles of alternating tau1, tau2
            visited = set()
            trails = 0
            for start in items:
                if start in visited:
                    continue
                trails += 1
                curr = start
                while curr not in visited:
                    visited.add(curr)
                    curr = tau1[curr]
                    visited.add(curr)
                    curr = tau2[curr]
            hist[trails] = hist.get(trails, 0) + 1

        # Expected generating polynomial: prod_{j=1}^{m/2} (2j - 2 + x)
        poly = [1]  # coeffs of x^0, x^1, ...
        for j in range(1, m // 2 + 1):
            c0 = 2 * j - 2
            new_poly = [0] * (len(poly) + 1)
            for deg_i, coef in enumerate(poly):
                new_poly[deg_i] += coef * c0
                new_poly[deg_i + 1] += coef
            poly = new_poly
        for k, coef in enumerate(poly):
            assert hist.get(k, 0) == coef, f"m={m}, k={k}: {hist.get(k, 0)} != {coef}"
        # Also verify MGF bound E[e^{lam X(m)}] <= prod (1 + (e^lam - 1)/(2j-1))
        lam = 3.5 * math.log(2)
        mgf_exact = sum(cnt * math.exp(lam * k) for k, cnt in hist.items()) / len(matchings)
        mgf_prod = 1.0
        for j in range(1, m // 2 + 1):
            mgf_prod *= (1.0 + (math.exp(lam) - 1.0) / (2 * j - 1))
        assert abs(mgf_exact - mgf_prod) < 1e-9
        print(f"  m={m}: exact matchings={len(matchings)}, hist={dict(sorted(hist.items()))}, E[2^(7/2 X)]={mgf_exact:.4f} [OK]")
        checks += 1
    return checks


# ============================================================================
# TEST 3: H_rem Non-Self-Loop, Forest Bound, and Lossless Trail Reconstruction
# ============================================================================

def perform_T_switching(n, edges, partner, T_trail, rng):
    ell = len(T_trail)
    visits_at_v = [[] for _ in range(n)]
    for i in range(ell):
        _, e_in, v = T_trail[i]
        _, e_out, _ = T_trail[(i + 1) % ell]
        visits_at_v[v].append((e_in, e_out))
    new_partner = [dict(p) for p in partner]
    for v in range(n):
        t = len(visits_at_v[v])
        if t == 0:
            continue
        T_edges_v = {a for a, _ in visits_at_v[v]} | {b for _, b in visits_at_v[v]}
        rem_pairs = []
        seen = set()
        for e, pe in partner[v].items():
            if e not in T_edges_v and e not in seen:
                seen.add(e)
                seen.add(pe)
                rem_pairs.append((e, pe))
        if len(rem_pairs) < t:
            return None
        rng.shuffle(rem_pairs)
        for idx in range(t):
            e1, e1p = visits_at_v[v][idx]
            e2, e2p = rem_pairs[idx]
            if rng.random() < 0.5:
                e2, e2p = e2p, e2
            new_partner[v][e1] = e2
            new_partner[v][e2] = e1
            new_partner[v][e1p] = e2p
            new_partner[v][e2p] = e1p
    return new_partner


def verify_switching_encoding_and_forest(n, edges, P_partner, P_prime_partner, T_trail, k):
    ell = len(T_trail)
    L = k * (k - 1) // 2
    trails_P = extract_trails(n, edges, P_partner)
    trails_Pp = extract_trails(n, edges, P_prime_partner)
    short_P = [tr for tr in trails_P if len({u for u, _, _ in tr}) <= k]
    short_Pp = [tr for tr in trails_Pp if len({u for u, _, _ in tr}) <= k]

    edge_to_tid = {}
    for tid, tr in enumerate(trails_P):
        for _, e, _ in tr:
            edge_to_tid[e] = tid

    # Verify each destroyed short trail R_j produces a non-self-loop edge in H_rem
    destroyed_short_tids = set()
    half_edge_to_node = {}
    for i in range(ell):
        u, e_i, v_i = T_trail[i]
        half_edge_to_node[(e_i, u)] = (i, 0)
        half_edge_to_node[(e_i, v_i)] = (i, 1)
        f_in = P_prime_partner[v_i][e_i]
        tid = edge_to_tid[f_in]
        if len({x for x, _, _ in trails_P[tid]}) <= k:
            destroyed_short_tids.add(tid)

    s = len(destroyed_short_tids)
    # Build H_rem edges from P' segments of length <= L
    adj_H = {i: [] for i in range(ell)}
    H_edges_per_tid = {tid: 0 for tid in destroyed_short_tids}
    deg_H = [0] * ell
    for i in range(ell):
        u, e_i, v_i = T_trail[i]
        for side_i, w in [(0, u), (1, v_i)]:
            f0 = P_prime_partner[w][e_i]
            tid_start = edge_to_tid[f0]
            curr_e, curr_w = f0, w
            for step in range(1, L + 1):
                a, b = edges[curr_e]
                nxt_w = b if a == curr_w else a
                nxt_e = P_prime_partner[nxt_w][curr_e]
                if (nxt_e, nxt_w) in half_edge_to_node:
                    j, _ = half_edge_to_node[(nxt_e, nxt_w)]
                    if j != i:
                        adj_H[i].append((j, side_i, step))
                        deg_H[i] += 1
                        if tid_start in H_edges_per_tid:
                            H_edges_per_tid[tid_start] += 1
                    break
                curr_w, curr_e = nxt_w, nxt_e

    assert all(dv <= 2 for dv in deg_H), f"Max deg > 2: {deg_H}"
    if s >= 2:
        for tid, cnt in H_edges_per_tid.items():
            assert cnt >= 1, f"Destroyed trail {tid} had 0 non-loop edges!"

    # Extract greedy forest on {0..ell-2} (vertex ell-1 deleted)
    visited = [False] * (ell - 1)
    trees = []
    for root in range(ell - 1):
        if visited[root]:
            continue
        visited[root] = True
        q = [root]
        tedges = []
        while q:
            c = q.pop(0)
            for nxt, side_p, step in adj_H[c]:
                if nxt < ell - 1 and not visited[nxt]:
                    visited[nxt] = True
                    q.append(nxt)
                    tedges.append((c, nxt, side_p, step))
        if tedges:
            trees.append((root, tedges))

    F = sum(len(te) for _, te in trees)
    r_net = len(short_P) - len(short_Pp)
    assert F >= math.ceil(s / 2) - 2, f"F={F} < ceil({s}/2) - 2"
    assert F >= (r_net - 5) / 2, f"F={F} < ({r_net}-5)/2"

    # Encode and decode purely from (P_prime_partner, code_roots, non_forest_choices)
    code_roots = {}
    predicted = set()
    for root, tedges in trees:
        enc = []
        for p, c, side_p, step in tedges:
            u_c, e_c, _ = T_trail[c]
            a_c, _ = edges[e_c]
            dir_bit = 0 if u_c == a_c else 1
            enc.append((p, c, side_p, step, dir_bit))
            predicted.add(c)
        code_roots[root] = enc
    non_forest = {i: T_trail[i] for i in range(ell - 1) if i not in predicted}

    dec = {}
    for i in range(ell - 1):
        if i in dec:
            continue
        dec[i] = non_forest[i]
        if i in code_roots:
            for p, c, side_p, step, dir_bit in code_roots[i]:
                u_p, e_p, v_p = dec[p]
                w_p = u_p if side_p == 0 else v_p
                curr_e = P_prime_partner[w_p][e_p]
                curr_w = w_p
                for _ in range(step):
                    a, b = edges[curr_e]
                    nxt_w = b if a == curr_w else a
                    curr_e = P_prime_partner[nxt_w][curr_e]
                    curr_w = nxt_w
                a_c, b_c = edges[curr_e]
                u_c, v_c = (a_c, b_c) if dir_bit == 0 else (b_c, a_c)
                dec[c] = (u_c, curr_e, v_c)

    v_last = dec[ell - 2][2]
    v_first = dec[0][0]
    closing = [idx for idx, (a, b) in enumerate(edges)
               if (a == v_last and b == v_first) or (a == v_first and b == v_last)]
    assert len(closing) == 1
    dec[ell - 1] = (v_last, closing[0], v_first)
    assert [dec[i] for i in range(ell)] == T_trail
    return s, r_net, F


def test_switching_and_linked_cliques():
    print("[Test 3] Lossless trail encoding & H_rem forest bound on multi-cluster & dense graphs...")
    rng = random.Random(314159)
    # Build 4 linked copies of K_19 (n=76, d=18), violating all 4 hypotheses of arXiv:2509.20671!
    m_cliques, sz = 4, 19
    n_linked = m_cliques * sz
    edges_linked = []
    for c in range(m_cliques):
        base = c * sz
        for i in range(sz):
            for j in range(i + 1, sz):
                if i == 0 and j == 1:
                    continue
                edges_linked.append((base + i, base + j))
        nxt = ((c + 1) % m_cliques) * sz
        edges_linked.append((base + 1, nxt))

    # Also build K_33 (n=33, d=32) and K_{20,20} (n=40, d=20)
    graphs = [
        ("4xK_19 linked (n=76, d=18)", n_linked, edges_linked, 10),
        ("K_33 (n=33, d=32)", 33, [(i, j) for i in range(33) for j in range(i + 1, 33)], 12),
        ("K_{20,20} (n=40, d=20)", 40, [(i, 20 + j) for i in range(20) for j in range(20)], 10),
    ]
    total_tests = 0
    for name, n, edges, k_val in graphs:
        inc = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            inc[u].append(idx)
            inc[v].append(idx)
        d = len(inc[0])
        assert all(len(inc[v]) == d for v in range(n))
        # Build pairing and run 2-opt splitting to create many short trails
        partner = [{} for _ in range(n)]
        for v in range(n):
            lst = inc[v][:]
            rng.shuffle(lst)
            for i in range(0, d, 2):
                a, b = lst[i], lst[i + 1]
                partner[v][a] = b
                partner[v][b] = a
        for _ in range(1200):
            trails = extract_trails(n, edges, partner)
            rng.shuffle(trails)
            done = False
            for tr in trails:
                if len(tr) < 6:
                    continue
                vis = {}
                for idx, (_, e_in, v) in enumerate(tr):
                    e_out = tr[(idx + 1) % len(tr)][1]
                    vis.setdefault(v, []).append((e_in, e_out))
                multi = [v for v, lst in vis.items() if len(lst) >= 2]
                if multi:
                    v = rng.choice(multi)
                    (e1, e1p), (e2, e2p) = rng.sample(vis[v], 2)
                    p_try = [dict(p) for p in partner]
                    p_try[v][e1], p_try[v][e2] = e2, e1
                    p_try[v][e1p], p_try[v][e2p] = e2p, e1p
                    if len(extract_trails(n, edges, p_try)) > len(trails):
                        partner = p_try
                        done = True
                        break
                    p_try = [dict(p) for p in partner]
                    p_try[v][e1], p_try[v][e2p] = e2p, e1
                    p_try[v][e1p], p_try[v][e2] = e2, e1p
                    if len(extract_trails(n, edges, p_try)) > len(trails):
                        partner = p_try
                        done = True
                        break
            if not done:
                break

        tested = 0
        for _ in range(40):
            trails = extract_trails(n, edges, partner)
            cands = [tr for tr in trails if len({u for u, _, _ in tr}) <= k_val]
            if not cands:
                break
            T = rng.choice(cands)
            P_next = perform_T_switching(n, edges, partner, T, rng)
            if P_next is None:
                continue
            s, r_net, F = verify_switching_encoding_and_forest(n, edges, partner, P_next, T, k_val)
            partner = P_next
            tested += 1
            total_tests += 1
        print(f"  {name}: {tested} random T-switchings decoded & forest-bounded [OK]")
        assert tested >= 10
    return total_tests


# ============================================================================
# TEST 4: Quantitative Ratio Bounds, Tail-to-Moment & Asymptotic Verification
# ============================================================================

def test_quantitative_bounds():
    print("[Test 4] Quantitative switching bounds, Bernoulli, and tail-to-moment...")
    checks = 0
    # 4a: Exact rational 2^(7/5) < 27/10 and geometric constant 23
    assert 2 ** 7 * 10 ** 5 < 27 ** 5
    w = Fraction(27, 10)
    q = Fraction(1, 4)
    wq = w * q
    assert wq == Fraction(27, 40) < 1
    C = Fraction(4, 1)
    assert 1 + wq * C <= C
    assert 1 + 2 * w * C <= Fraction(23, 1)
    checks += 1

    # 4b: Asymptotic regime with k = floor(d^(1/14)), L = k*(k-1)//2
    for exp_d in [16, 26, 30]:
        d = 10 ** exp_d
        k = int(d ** (1 / 14))
        L = k * (k - 1) // 2
        assert k >= 3 and L >= 3
        assert 128 * (L ** 6) <= d
        assert 4 * L * L <= d
        n = d + 1
        M0 = (2 ** 45) * n * (L ** 3) // d + 1
        m = M0 + 1
        ell = L
        # Bernoulli bound: (d - 2*L)^ell >= d^ell / 2
        assert (d - 2 * L) ** ell * 2 >= d ** ell
        a_ell = m * ((d - 2 * L) ** ell) // (2 * L)
        # Range 1: r <= 20
        b1 = n * (d ** (ell - 1))
        hat1 = Fraction(4 * L * L * b1, a_ell)
        assert hat1 <= Fraction(1, 4 ** 20)
        # Range 2: r in [21, ell + 1]
        r_vals = sorted({r for r in [21, min(50, ell + 1), ell + 1] if 21 <= r <= ell + 1})
        assert len(r_vals) >= 2
        for r in r_vals:
            F = math.ceil((r - 5) / 2)
            assert F >= 8 and r <= 2 * F + 5 and F + 1 <= ell
            b2 = 2 * n * (d ** (ell - 1 - F)) * (L ** 2) * ((16 * L ** 3) ** F)
            hat2 = Fraction(4 * L * L * b2, a_ell)
            assert hat2 <= Fraction(1, 4 ** r)
        rate_big = math.log(d) / k
        rate_small = M0 / n
        if exp_d >= 26:
            assert rate_small < 1.0
        if exp_d >= 30:
            assert rate_small < 1e-2
        checks += 1
        print(f"  d=10^{exp_d}: k={k}, L={L}, M0/n={rate_small:.2e}, log(d)/k={rate_big:.4f}, Range2_tested={len(r_vals)} [OK]")
    return checks


# ============================================================================
# TEST 5: Adversarial Self-Tests (Why Regularity & Simplicity Are Essential)
# ============================================================================

def test_adversarial_counterexamples():
    print("[Test 5] Adversarial checks on non-regular and multigraph counterexamples...")
    checks = 0
    # 5a: Irregular simple graph K_{n/2} + (n/6) K_3 has gap -> (1/6)*log(2)
    # Using RT(m) asymptotics: log(RT(m))/m - pauling(m-1) -> 0
    for m_k in [301, 601]:
        # Regular tournament EO(K_m) ~ m^(1/2) * (2^(d+2)/(pi*m))^(d/2) * e^(-1/2)
        d = m_k - 1
        rho_Km = (0.5 * math.log(d) + (d / 2) * ((d + 2) * math.log(2) - math.log(math.pi * m_k)) - 0.5) / m_k
        assert abs(rho_Km - pauling_rho(d)) < 0.02
        # Disjoint union of K_{m_k} and (m_k // 3) triangles (so n = m_k + 3*(m_k//3) = 2 * m_k vertices):
        # K_3 has EO=2, Pauling(2)=0 => gap per K_3 vertex is (log 2)/3; half the vertices are in K_3!
        gap_disjoint = (m_k * (rho_Km - pauling_rho(d)) + (m_k / 3) * math.log(2)) / (2 * m_k)
        assert abs(gap_disjoint - math.log(2) / 6) < 0.01
        checks += 1

    # 5b: Regular multigraph counterexample: 2-vertex d-regular multigraph (d parallel edges)
    # EO = binom(d, d/2), Pauling = (binom(d, d/2) * 2^(-d/2))^2
    # => rho - pauling = (1/2) * (d * log 2 - log binom(d, d/2)) ~ (1/4) * log(pi*d/2) -> +inf
    for d in [10, 100, 1000]:
        eo_multi = math.comb(d, d // 2)
        rho_multi = math.log(eo_multi) / 2
        gap_multi = rho_multi - pauling_rho(d)
        expected = 0.25 * math.log(math.pi * d / 2)
        assert abs(gap_multi - expected) < 0.05
        assert gap_multi > 0.5
        checks += 1
    print(f"  Irregular & multigraph gap behavior confirmed ({checks} checks) [OK]")
    return checks


def test_switching_lp_exact():
    print("[Test 6] Exact Fraction check of potential-drop Switching Theorem...")
    rng = random.Random(999)
    checks = 0
    for trial in range(10):
        n = 6
        C = 3
        M0, M = 2, 6
        pot = [0, 2, 3, 5, 7, 9]
        q = Fraction(1, 4)
        B_Y = Fraction(1, 4)
        lam = [[Fraction(1, 3) for _ in range(C)] for _ in range(n)]
        # Build random valid edges with pot[src] > M0 satisfying hatAlpha <= min(B_Y, q^max(0, pot[src]-pot[dst]))
        edges = []
        for u in range(n):
            if pot[u] <= M0:
                continue
            for c in range(C):
                v = rng.randrange(n)
                drop = max(0, pot[u] - pot[v])
                hat_a = min(B_Y, q ** drop)
                alpha = hat_a * lam[v][c]
                flow = Fraction(rng.randint(1, 5), 2)
                edges.append((u, v, c, alpha, flow))
        # Define N[v] >= max(in_flow_c, out_alpha_flow_c) so both constraints hold!
        N = [Fraction(1, 1) for _ in range(n)]
        for w in range(n):
            for c in range(C):
                s_in = sum(fl for (u, v, col, al, fl) in edges if v == w and col == c)
                if s_in > N[w]:
                    N[w] = s_in
        for u in range(n):
            if pot[u] > M0:
                best_out = max(
                    sum(al * fl for (src, v, col, al, fl) in edges if src == u and col == c)
                    for c in range(C)
                )
                # Ensure N[u] <= best_out AND >= in_bounds? No, in_bounds only needs N[w] >= s_in!
                # Wait: if best_out < N[u], scale up flow on outgoing edges? Simpler: pick N[u] = min(best_out, ...)?
                # Better: scale flows or choose N[u] = best_out while checking in_bounds on edges NOT exceeding N[w]!
                pass
        # Construct N first, then assign flow <= N[w] on incoming edges and alpha large? No: alpha <= hat_a * lam is capped!
        # So to satisfy N[v] <= sum alpha*flow with alpha <= 1/12, we just make flow on edges out of v = 20 * N[v],
        # which only requires dst w to have N[w] >= sum flow! That works cleanly if edges go strictly DOWN in pot (DAG),
        # or on general graphs by choosing small N[v] on Y and large N[w] on Z!
        # Let's construct an exact feasible instance by setting N[v] = (1/4)^(M - pot[v]) * 100? Wait:
        # Take a DAG + one upward edge in Mid with tiny flow!
        edges = []
        N = [Fraction(100, 1) for _ in range(n)]
        # Make Z nodes (pot <= M0) have huge N[w] = 10000
        for w in range(n):
            if pot[w] <= M0:
                N[w] = Fraction(10000, 1)
        for u in range(n):
            if pot[u] <= M0:
                continue
            for c in range(C):
                # Send edge to Z node 0 (pot=0) with flow = N[u] / (alpha_u0) / 3?
                # Wait: pot[u] - 0 >= 3 => q^3 = 1/64, so flow would be 64*3*N[u] = 19200 -> make N[0]=10^6!
                v = 0 if c == 0 else rng.randrange(n)
                if c == 0:
                    drop = max(0, pot[u] - pot[0])
                    hat_a = min(B_Y, q ** drop)
                    alpha = hat_a * lam[0][c]
                    flow = N[u] / alpha
                else:
                    drop = max(0, pot[u] - pot[v])
                    hat_a = min(B_Y, q ** drop)
                    alpha = hat_a * lam[v][c]
                    flow = Fraction(1, 2)
                edges.append((u, v, c, alpha, flow))
        # Adjust N[w] for Z nodes so in_bound holds
        for w in range(n):
            if pot[w] <= M0:
                N[w] = max([N[w]] + [sum(fl for (u, v, col, al, fl) in edges if v == w and col == c) for c in range(C)])
        # Verify h_in and h_out hold
        for w in range(n):
            for c in range(C):
                assert sum(fl for (u, v, col, al, fl) in edges if v == w and col == c) <= N[w]
        for u in range(n):
            if pot[u] > M0:
                assert any(sum(al * fl for (src, v, col, al, fl) in edges if src == u and col == c) >= N[u] for c in range(C))
        sumY = sum(N[v] for v in range(n) if pot[v] > M)
        sumZ = sum(N[v] for v in range(n) if pot[v] <= M0)
        assert sumY <= B_Y * sumY + (q ** (M - M0)) * sumZ
        checks += 1
    print(f"  Verified {checks} exact Fraction switching instances [OK]")
    return checks


def main():
    c1 = test_exact_double_counting()
    c2 = test_excursion_distribution()
    c3 = test_switching_and_linked_cliques()
    c4 = test_quantitative_bounds()
    c5 = test_adversarial_counterexamples()
    c6 = test_switching_lp_exact()
    total = c1 + c2 + c3 + c4 + c5 + c6
    print(f"\nALL VERIFICATION SUITES PASSED ({total} checks).")


if __name__ == "__main__":
    main()
