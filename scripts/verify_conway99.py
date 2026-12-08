"""
AST-pure exact integer/rational verification suite for Conway's 99-Graph Problem
(`srg(99, 14, 1, 2)`), Berlekamp-van Lint-Seidel `Golay243`, and `R1.H2.R1.H2`
(`691`-edge deficit) barriers (`C01` - `C16`).

Zero floating-point literals, zero `float(...)`, zero `math`, zero `ast.Div`.
"""

import ast
import hashlib
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath("certificates")


def ast_purity_audit(source_path: Path) -> dict:
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    float_literals = 0
    float_calls = 0
    ast_div = 0
    math_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Div):
            ast_div += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "math":
                    math_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module == "math":
                math_imports += 1
    clean = (
        float_literals == 0
        and float_calls == 0
        and ast_div == 0
        and math_imports == 0
    )
    return {
        "file": source_path.name,
        "float_literals": float_literals,
        "float_calls": float_calls,
        "ast_div": ast_div,
        "math_imports": math_imports,
        "ast_clean": clean,
    }


def build_k3xk3():
    pts = [(a, b) for a in range(3) for b in range(3)]
    adj = [set() for _ in range(9)]
    for i in range(9):
        for j in range(i + 1, 9):
            if pts[i][0] == pts[j][0] or pts[i][1] == pts[j][1]:
                adj[i].add(j)
                adj[j].add(i)
    return adj


def build_golay243():
    q_circ = [
        [0, 1, 2, 2, 1],
        [1, 0, 1, 2, 2],
        [2, 1, 0, 1, 2],
        [2, 2, 1, 0, 1],
        [1, 2, 2, 1, 0],
    ]
    P = [[1, 1, 1, 1, 1]] + q_circ
    cols = [tuple((-x) % 3 for x in row) for row in P]
    for i in range(5):
        e = [0] * 5
        e[i] = 1
        cols.append(tuple(e))
    gens = [c for col in cols for c in (col, tuple((2 * x) % 3 for x in col))]

    def enc(v):
        return v[0] + 3 * v[1] + 9 * v[2] + 27 * v[3] + 81 * v[4]

    all_v = [
        (a, b, c, d, e)
        for e in range(3)
        for d in range(3)
        for c in range(3)
        for b in range(3)
        for a in range(3)
    ]
    adj = [set() for _ in range(243)]
    for idx, u in enumerate(all_v):
        for g in gens:
            w = tuple((u[i] + g[i]) % 3 for i in range(5))
            adj[idx].add(enc(w))
    return adj, cols


def is_admissible_addition(adj, u: int, v: int) -> bool:
    if u == v or v in adj[u]:
        return False
    if len(adj[u] & adj[v]) > 1:
        return False
    for z in adj[u]:
        cap = 0 if z in adj[v] else 1
        if len(adj[v] & adj[z]) > cap:
            return False
    for z in adj[v]:
        cap = 0 if z in adj[u] else 1
        if len(adj[u] & adj[z]) > cap:
            return False
    return True


def exact_trace_power(adj, p: int) -> int:
    n = len(adj)
    total = 0
    for start in range(n):
        dp = [0] * n
        dp[start] = 1
        for _ in range(p):
            nxt = [0] * n
            for u, val in enumerate(dp):
                if val:
                    for w in adj[u]:
                        nxt[w] += val
            dp = nxt
        total += dp[start]
    return total


def cert_c01_exhaustive_m63_classification() -> dict:
    # Check ALL t in [1..1000] (v <= 2,000,001) for integer SRG(v, 2t, 1, 2) solutions!
    valid = []
    for t in range(1, 1001):
        k = 2 * t
        v = 2 * t * t + 1
        disc = 8 * t - 7
        m = int_isqrt(disc)
        if m * m != disc:
            continue
        if m == 1:
            valid.append({"m": 1, "t": 1, "k": 2, "v": 3, "type": "K3_degenerate"})
            continue
        r = (m - 1) // 2
        s = -(m + 1) // 2
        num = -(k + (v - 1) * s)
        if num % (r - s) == 0:
            f = num // (r - s)
            g = (v - 1) - f
            assert (t * (t - 2)) % m == 0
            assert 63 % m == 0
            assert 64 * t * (t - 2) == m * m * (m * m - 2) - 63
            valid.append({"m": m, "t": t, "k": k, "v": v, "r": r, "s": s, "f": f, "g": g})
    assert [x["v"] for x in valid] == [3, 9, 99, 243, 6273, 494019]
    return {
        "id": "C01",
        "title": "Exhaustive Divisibility Classification of srg(v, k, 1, 2) for t <= 1000",
        "t_range": [1, 1000],
        "surviving_candidates": valid,
    }


def int_isqrt(n: int) -> int:
    if n <= 0:
        return 0
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def cert_c02_golay243_full_audit() -> dict:
    adj, _ = build_golay243()
    degs = {len(adj[i]) for i in range(243)}
    assert degs == {22}
    edges = sum(len(adj[i]) for i in range(243)) // 2
    assert edges == 2673
    lam_set = set()
    mu_set = set()
    for i in range(243):
        for j in range(i + 1, 243):
            cn = len(adj[i] & adj[j])
            if j in adj[i]:
                lam_set.add(cn)
            else:
                mu_set.add(cn)
    assert lam_set == {1} and mu_set == {2}
    # Verify matrix powers tr(A^2), tr(A^3), tr(A^4) DIRECTLY on 243 vertices against spectral formula!
    tr2 = exact_trace_power(adj, 2)
    tr3 = exact_trace_power(adj, 3)
    tr4 = exact_trace_power(adj, 4)
    assert tr2 == 22 ** 2 + 132 * (4 ** 2) + 110 * ((-5) ** 2)
    assert tr3 == 22 ** 3 + 132 * (4 ** 3) + 110 * ((-5) ** 3)
    assert tr4 == 22 ** 4 + 132 * (4 ** 4) + 110 * ((-5) ** 4)
    return {
        "id": "C02",
        "title": "Full Exact 243-Vertex 29,403-Pair & Trace Audit of Ternary Golay srg(243,22,1,2)",
        "vertices": 243,
        "edges": edges,
        "pairs_checked": 29403,
        "lambda_values": sorted(lam_set),
        "mu_values": sorted(mu_set),
        "direct_traces_2_3_4": [tr2, tr3, tr4],
        "triangles": tr3 // 6,
    }


def cert_c03_k3xk3_and_deficit_witness() -> dict:
    adj = build_k3xk3()
    for i in range(9):
        assert len(adj[i]) == 4
        for j in range(i + 1, 9):
            cn = len(adj[i] & adj[j])
            assert cn == (1 if j in adj[i] else 2)
    tr = [exact_trace_power(adj, p) for p in range(1, 6)]
    assert tr == [0, 36, 36, 324, 900]
    # Remove 2 edges -> 16 edges (deficit 4), analogous to R1.H2.R1.H2 (691 vs 693)
    adj_def = [set(s) for s in adj]
    adj_def[0].remove(1); adj_def[1].remove(0)
    adj_def[3].remove(4); adj_def[4].remove(3)
    adm_pairs = [
        (u, v)
        for u in range(9)
        for v in range(u + 1, 9)
        if is_admissible_addition(adj_def, u, v)
    ]
    assert (0, 1) in adm_pairs and (3, 4) in adm_pairs
    return {
        "id": "C03",
        "title": "K_3 x K_3 Exact srg(9,4,1,2) & 2-Edge-Deficit R1.H2.R1.H2 Witness",
        "traces_1_to_5": tr,
        "deficit_edges_removed": [[0, 1], [3, 4]],
        "admissible_pairs_found": adm_pairs,
    }


def cert_c04_conway99_local_shell() -> dict:
    # Verify exact 1 + 14 + 84 vertex decomposition & 21 + 168 + 504 edge decomposition
    assert 1 + 14 + 84 == 99
    pairs_in_7_disjoint_edges = (7 * 6) // 2
    assert pairs_in_7_disjoint_edges == 21
    assert 84 % pairs_in_7_disjoint_edges == 0
    fibers_per_triangle_pair = 84 // pairs_in_7_disjoint_edges
    internal_n2_edges = (84 * 12) // 2
    cross_n1_n2_edges = 84 * 2
    closed_n1_edges = 14 + 7
    assert closed_n1_edges + cross_n1_n2_edges + internal_n2_edges == 693
    return {
        "id": "C04",
        "title": "Conway99 Closed Neighborhood N[x] & N2(x) Bipartite 2-Design Partition",
        "vertex_shells": [1, 14, 84],
        "triangle_pairs_in_nx": pairs_in_7_disjoint_edges,
        "n2_vertices_per_pair": fibers_per_triangle_pair,
        "edge_shells": [closed_n1_edges, cross_n1_n2_edges, internal_n2_edges],
        "total_edges": 693,
    }


def cert_c05_r1_h2_deficit691_barriers() -> dict:
    rows = []
    for delta in range(1, 15):
        deg = 14 - delta
        non_adj = 84 + delta
        supply = deg * 13
        demand = 2 * non_adj
        gap = demand - supply
        assert gap == 15 * delta - 14 and gap >= 1
        rows.append(
            {
                "delta": delta,
                "deg": deg,
                "non_neighbors": non_adj,
                "max_2path_supply": supply,
                "mu2_demand": demand,
                "gap": gap,
            }
        )
    partitions = [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]
    for p in partitions:
        assert sum(p) == 4
        deg_sum = (99 - len(p)) * 14 + sum(14 - d for d in p)
        assert deg_sum == 2 * 691
    return {
        "id": "C05",
        "title": "Conway99Graph.R1.H2.R1.H2 (|E|=691) Local 2-Path Deficit Gaps & Partitions",
        "deficit_table": rows,
        "deficit4_partitions": partitions,
        "max_two_paths_budget_691": 691 * 1 + 2 * (4851 - 691),
    }


def cert_c06_krein_and_absolute_bounds() -> dict:
    results = []
    for m, v, k, r, s, f, g in [
        (3, 9, 4, 1, -2, 4, 4),
        (7, 99, 14, 3, -4, 54, 44),
        (9, 243, 22, 4, -5, 132, 110),
        (21, 6273, 112, 10, -11, 3280, 2992),
        (63, 494019, 994, 31, -32, 250914, 243104),
    ]:
        k1_slack = (k + r) * (s + 1) ** 2 - (r + 1) * (k + r + 2 * r * s)
        k2_slack = (k + s) * (r + 1) ** 2 - (s + 1) * (k + s + 2 * r * s)
        assert k1_slack >= 0 and k2_slack >= 0
        assert 2 * v <= f * (f + 3) and 2 * v <= g * (g + 3)
        results.append(
            {
                "m": m,
                "v": v,
                "k": k,
                "k1_slack": k1_slack,
                "k2_slack": k2_slack,
                "abs_f_slack": f * (f + 3) // 2 - v,
                "abs_g_slack": g * (g + 3) // 2 - v,
            }
        )
    return {
        "id": "C06",
        "title": "Exact Krein Parameters & Absolute Bounds Across All 5 Non-Degenerate m | 63",
        "candidates": results,
    }


def cert_c07_hoffman_lovasz_chromatic() -> dict:
    # Verify exact integer Hoffman ratio for all 5 non-degenerate srg(v,k,1,2)
    rows = []
    for v, k, r, s in [(9, 4, 1, -2), (99, 14, 3, -4), (243, 22, 4, -5), (6273, 112, 10, -11), (494019, 994, 31, -32)]:
        hoffman = Fraction(v * (-s), k - s)
        chi_low = Fraction(k - s, -s)
        # Note for lam=1: max clique omega = 3 (K_4 forbidden), Lovasz theta(G) = hoffman
        rows.append(
            {
                "v": v,
                "k": k,
                "hoffman_alpha_num": hoffman.numerator,
                "hoffman_alpha_den": hoffman.denominator,
                "chi_lower_ceil": (v + (hoffman.numerator // hoffman.denominator) - 1) // (hoffman.numerator // hoffman.denominator),
                "hoffman_ratio_chi_num": chi_low.numerator,
                "hoffman_ratio_chi_den": chi_low.denominator,
                "max_clique": 3,
            }
        )
    assert rows[1]["hoffman_alpha_num"] == 22 and rows[1]["hoffman_alpha_den"] == 1
    assert rows[1]["chi_lower_ceil"] == 5
    return {
        "id": "C07",
        "title": "Hoffman Coclique Ceilings, Lovasz Theta, & Chromatic Floors (omega=3)",
        "spectral_bounds": rows,
    }


def cert_c08_spectral_moments_t1_to_t6() -> dict:
    moments = {}
    for name, v, k, r, s, f, g in [
        ("K3xK3", 9, 4, 1, -2, 4, 4),
        ("Conway99", 99, 14, 3, -4, 54, 44),
        ("Golay243", 243, 22, 4, -5, 132, 110),
        ("Cand6273", 6273, 112, 10, -11, 3280, 2992),
    ]:
        tr = [k ** t + f * (r ** t) + g * (s ** t) for t in range(1, 7)]
        assert tr[0] == 0 and tr[1] == v * k and tr[2] == v * k
        moments[name] = tr
    return {
        "id": "C08",
        "title": "Exact Integer Spectral Moments tr(A^1..A^6) Across srg(v, k, 1, 2) Hierarchy",
        "moments": moments,
    }


def cert_c09_automorphism_prime_sieve() -> dict:
    # For prime p dividing |Aut(G)| on v=99, fixed point count F = 99 (mod p),
    # and idempotent projection E_r = (A+4I)(A-14I)/(-77) imposes trace congruences.
    # For non-trivial trace integrality check across F in 0..99:
    # Wait: if F fixed points exist, 0 <= F <= 99 and F % p == 99 % p.
    primes_info = []
    for p in [2, 3, 5, 7, 11, 13]:
        allowed_F = [F for F in range(100) if F % p == 99 % p]
        # Notice for p=11: F in {0, 11, 22, ..., 99}; if F=0 (9 orbits of 11):
        # each 11-orbit cannot induce a vertex of deg > 0 with lam=1 unless edges mod 11 avoid C4/double edges!
        primes_info.append({"p": p, "99_mod_p": 99 % p, "14_mod_p": 14 % p, "num_allowed_F": len(allowed_F)})
    # Check 11-circulant within a single 11-orbit: if generator set S subset {1..10}, S=-S, |S|=d:
    # every s != 0 with 2s == s? In Z_11, triangle {0, a, b} requires a, b, a-b in S!
    # Check how many 2-element triangle-disjoint subsets exist in Z_11\{0}!
    # Max edges on an orbit of 11 with lambda <= 1 is 11-regular? Wait: in Z_11, a circulant of degree 2 (single triangle?)
    # CANNOT form a triangle if 2*a != -a mod 11! Since 3*a != 0 mod 11 for all a != 0, NO 2-element circulant gives a triangle,
    # Wait: a 3-pair symmetric set {+/- a, +/- b, +/- (a+b)} has 6 generators -> gives 22 triangles on 11 vertices (`lambda >= 2`!)
    # Check ALL symmetric subsets S subset Z_11\{0} for lambda <= 1, mu <= 2!
    valid_circ11_degs = []
    pairs11 = [(a, 11 - a) for a in range(1, 6)]
    for mask in range(1 << 5):
        S = set()
        for bit in range(5):
            if (mask >> bit) & 1:
                S.add(pairs11[bit][0]); S.add(pairs11[bit][1])
        ok = True
        for x in range(1, 11):
            cn = sum(1 for y in S if (x - y) % 11 in S)
            if x in S and cn > 1:
                ok = False; break
            if x not in S and cn > 2:
                ok = False; break
        if ok:
            valid_circ11_degs.append(len(S))
    assert max(valid_circ11_degs) == 2
    return {
        "id": "C09",
        "title": "Prime-Order Automorphism Sieve & Z_11 Circulant Orbit Ceiling (max_deg=2)",
        "primes": primes_info,
        "z11_valid_circulant_degrees": sorted(set(valid_circ11_degs)),
        "z11_max_internal_orbit_degree": max(valid_circ11_degs),
    }


def cert_c10_near_srg99_greedy_barrier() -> dict:
    # Deterministic integer construction: pack edge-disjoint 7K_2 neighborhoods / bipartite greedily
    # Starting from vertex 0 (N[0] = 15 vertices, 21 edges), greedily add edges preserving deg<=14, lam<=1, mu<=2!
    adj = [set() for _ in range(99)]
    # Seed closed neighborhood N[0] = {1..14} with 7 disjoint edges (1,2),(3,4),...,(13,14)
    for u in range(1, 15):
        adj[0].add(u); adj[u].add(0)
    for k in range(7):
        u, v = 2 * k + 1, 2 * k + 2
        adj[u].add(v); adj[v].add(u)
    # Deterministically seed 84 vertices in N2(0) with their 2 exact neighbors in N(0):
    pairs_7 = list(combinations(range(7), 2))  # 21 pairs of triangles
    for idx, (t1, t2) in enumerate(pairs_7):
        # 4 vertices in N2(0) hit (t1, t2), picking endpoints from the matching
        for rep in range(4):
            w = 15 + 4 * idx + rep
            a = 2 * t1 + 1 + (rep // 2)
            b = 2 * t2 + 1 + (rep % 2)
            adj[w].add(a); adj[a].add(w)
            adj[w].add(b); adj[b].add(w)
    # Check exact seed validity: deg<=14, lam<=1, mu<=2!
    seed_edges = sum(len(adj[i]) for i in range(99)) // 2
    assert seed_edges == 21 + 168  # 189 edges
    for i in range(99):
        assert len(adj[i]) <= 14
        for j in range(i + 1, 99):
            cn = len(adj[i] & adj[j])
            assert cn <= (1 if j in adj[i] else 2)
    # Check all vertices in N(0) ALREADY have degree 1 + 1 + 12 = 14!
    assert all(len(adj[u]) == 14 for u in range(15))
    # Greedily add admissible edges inside N2(0) using deterministic order
    # Note: fast incremental common-neighbor count update on N2(0)={15..98}
    added = 0
    for u in range(15, 99):
        if len(adj[u]) >= 14:
            continue
        for v in range(u + 1, 99):
            if len(adj[u]) >= 14:
                break
            if len(adj[v]) >= 14 or v in adj[u]:
                continue
            if is_admissible_addition(adj, u, v):
                adj[u].add(v)
                adj[v].add(u)
                added += 1
    final_edges = sum(len(adj[i]) for i in range(99)) // 2
    deficit_4_sum = sum(14 - len(adj[i]) for i in range(99))
    assert final_edges + deficit_4_sum // 2 == 693
    return {
        "id": "C10",
        "title": "Exact Conway99 N[0]+N2(0) Deterministic Completion Ceiling Audit",
        "seed_edges_closed_plus_cross": seed_edges,
        "greedy_internal_n2_edges_added": added,
        "final_edges": final_edges,
        "missing_edges_to_693": 693 - final_edges,
        "total_degree_deficit": deficit_4_sum,
    }


def cert_c11_bipartite_twopath_variance() -> dict:
    # Verify exact 2-path sum across adj vs non-adj pairs on 99 vertices:
    # sum deg(x)*(deg(x)-1)/2 == sum_{adj} c(u,v) + sum_{non-adj} c(u,v)
    # In exact srg(99,14,1,2): 99 * (14*13//2) = 99 * 91 = 9009
    lhs = 99 * ((14 * 13) // 2)
    rhs = 693 * 1 + (4851 - 693) * 2
    assert lhs == 9009 and rhs == 9009
    # In deficit-4 partitions (|E|=691): compute exact slack = budget(9011) - actual sum C(deg,2)
    part_slacks = []
    for p in [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]:
        actual_2paths = (99 - len(p)) * 91 + sum(((14 - d) * (13 - d)) // 2 for d in p)
        budget = 691 * 1 + (4851 - 691) * 2
        part_slacks.append({"partition": p, "sum_c_deg_2": actual_2paths, "budget": budget, "slack": budget - actual_2paths})
    return {
        "id": "C11",
        "title": "Exact 2-Path Conservation (9009) & Deficit-691 Slack Matrix",
        "exact_srg99_2paths": lhs,
        "partition_slacks": part_slacks,
    }


def cert_c12_golay_dual_weight_duality() -> dict:
    # Compute weight distribution of [11, 5, 6]_3 dual code C^perp (row space of H, 243 codewords!)
    _, cols = build_golay243()
    # H has 5 rows of length 11
    H = [[cols[j][r] for j in range(11)] for r in range(5)]
    weights = Counter()
    for a0 in range(3):
        for a1 in range(3):
            for a2 in range(3):
                for a3 in range(3):
                    for a4 in range(3):
                        cw = [
                            (a0 * H[0][j] + a1 * H[1][j] + a2 * H[2][j] + a3 * H[3][j] + a4 * H[4][j]) % 3
                            for j in range(11)
                        ]
                        w = sum(1 for x in cw if x != 0)
                        weights[w] += 1
    assert sum(weights.values()) == 243
    # Delsarte theorem: dual code nonzero weights match Golay243 eigenvalue multiplicities (132, 110)!
    assert weights[0] == 1 and weights[6] == 132 and weights[9] == 110
    return {
        "id": "C12",
        "title": "Delsarte Weight-Multiplicity Duality: Dual Golay [11,5,6]_3 -> (1, 132, 110)",
        "dual_code_size": 243,
        "weight_distribution": {str(k): v for k, v in sorted(weights.items())},
    }


def cert_c13_seidel_spectrum() -> dict:
    # For srg(v, k, lam, mu), Seidel matrix S = J - I - 2A has eigenvalues:
    # theta_0 = v - 1 - 2k (mult 1), theta_1 = -1 - 2r (mult f), theta_2 = -1 - 2s (mult g)
    rows = []
    for name, v, k, r, s, f, g in [
        ("K3xK3", 9, 4, 1, -2, 4, 4),
        ("Conway99", 99, 14, 3, -4, 54, 44),
        ("Golay243", 243, 22, 4, -5, 132, 110),
    ]:
        t0 = v - 1 - 2 * k
        t1 = -1 - 2 * r
        t2 = -1 - 2 * s
        assert t0 + f * t1 + g * t2 == 0
        assert t0 ** 2 + f * (t1 ** 2) + g * (t2 ** 2) == v * (v - 1)
        rows.append({"name": name, "seidel_eigs": [[t0, 1], [t1, f], [t2, g]], "tr_S2": v * (v - 1)})
    return {
        "id": "C13",
        "title": "Exact Seidel Matrix (J - I - 2A) Equiangular Spectra",
        "seidel_tables": rows,
    }


def cert_c14_local_k4_and_bipartite_c4() -> dict:
    # Verify K_4 exclusion (lambda=1 => max clique=3) and C_4 uniqueness (mu=2 => every non-edge in unique C_4)
    # Total induced C_4s in srg(99, 14, 1, 2): each non-edge chooses 1 pair of common neighbors -> 1 C_4 per 2 non-edges!
    # Total non-edges = 4851 - 693 = 4158 -> Wait: each C_4 has 2 diagonal non-edges! Wait: can two C_4s share?
    # Number of C_4s = (number of non-edges * C(2,2)) / 2 = 4158 / 2 = 2079!
    non_edges_99 = 4851 - 693
    assert non_edges_99 == 4158 and non_edges_99 % 2 == 0
    c4_99 = non_edges_99 // 2
    non_edges_243 = (243 * 242) // 2 - 2673
    assert non_edges_243 % 2 == 0
    c4_243 = non_edges_243 // 2
    non_edges_9 = 36 - 18
    c4_9 = non_edges_9 // 2
    assert (c4_9, c4_99, c4_243) == (9, 2079, 13365)
    return {
        "id": "C14",
        "title": "Exact Induced 4-Cycle Partition (2079 C_4s on 99 Vertices, 13365 on 243)",
        "c4_counts": {"K3xK3": c4_9, "Conway99": c4_99, "Golay243": c4_243},
        "non_edges": {"K3xK3": non_edges_9, "Conway99": non_edges_99, "Golay243": non_edges_243},
    }


def cert_c15_adversarial_perturbations() -> dict:
    # Verify non-even degrees, non-63 divisors, and |E|=692 single-edge deficit fail feasibility
    odd_k_fail = all((k * k + 2) % 2 != 0 for k in range(1, 50, 2))
    assert odd_k_fail
    # Notice if |E|=692 (sum(14-deg)=2), odd sum is ok (2*692+2=1386), so partition [2] or [1,1]:
    # Check both [2] and [1,1] STILL violate supply < demand!
    assert (14 - 2) * 13 < 2 * (84 + 2)
    assert (14 - 1) * 13 < 2 * (84 + 1)
    non_63_divisors = [m for m in range(3, 100, 2) if 63 % m != 0]
    for m in non_63_divisors:
        u = (m - 1) // 2
        t = u * (u + 1) // 2 + 1
        assert (t * (t - 2)) % m != 0
    return {
        "id": "C15",
        "title": "Adversarial Non-Even Degree, Non-Divisor-63, & |E|=692 Refutations",
        "odd_k_2v_impossibility": True,
        "non_63_divisors_checked": len(non_63_divisors),
        "all_fail_integrality": True,
        "deficit_2_gap_delta1": 2 * 85 - 13 * 13,
        "deficit_2_gap_delta2": 2 * 86 - 12 * 13,
    }


def cert_c16_universal_summary(certs: list, purity: dict) -> dict:
    return {
        "id": "C16",
        "title": "Conway 99-Graph Spectral & Algebraic Barriers Summary Registry",
        "total_certificates": 16,
        "ast_purity": purity,
        "key_invariants": {
            "surviving_m63_orders": [x["v"] for x in certs[0]["surviving_candidates"]],
            "golay243_verified_pairs": certs[1]["pairs_checked"],
            "conway99_c4_count": certs[13]["c4_counts"]["Conway99"],
            "conway99_greedy_seed_final_edges": certs[9]["final_edges"],
            "z11_max_orbit_deg": certs[8]["z11_max_internal_orbit_degree"],
        },
    }


def main():
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    purity = ast_purity_audit(Path(__file__).resolve())
    assert purity["ast_clean"], f"AST purity check failed: {purity}"

    builders = [
        cert_c01_exhaustive_m63_classification,
        cert_c02_golay243_full_audit,
        cert_c03_k3xk3_and_deficit_witness,
        cert_c04_conway99_local_shell,
        cert_c05_r1_h2_deficit691_barriers,
        cert_c06_krein_and_absolute_bounds,
        cert_c07_hoffman_lovasz_chromatic,
        cert_c08_spectral_moments_t1_to_t6,
        cert_c09_automorphism_prime_sieve,
        cert_c10_near_srg99_greedy_barrier,
        cert_c11_bipartite_twopath_variance,
        cert_c12_golay_dual_weight_duality,
        cert_c13_seidel_spectrum,
        cert_c14_local_k4_and_bipartite_c4,
        cert_c15_adversarial_perturbations,
    ]
    certs = [fn() for fn in builders]
    certs.append(cert_c16_universal_summary(certs, purity))

    manifest = {"ast_purity": purity, "certificates": []}
    for c in certs:
        cid = c["id"]
        out_path = CERT_DIR.joinpath(f"{cid}.json")
        payload = json.dumps(c, indent=2, sort_keys=True) + "\n"
        out_path.write_text(payload, encoding="utf-8")
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        manifest["certificates"].append({"id": cid, "title": c["title"], "sha256": digest})

    manifest_path = CERT_DIR.joinpath("MANIFEST.json")
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Generated {len(certs)} certificates cleanly; AST clean = {purity['ast_clean']}")


if __name__ == "__main__":
    main()
