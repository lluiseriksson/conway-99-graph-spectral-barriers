import hashlib
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_conway99 as vc99  # noqa: E402


def test_ast_purity_self_audit():
    purity = vc99.ast_purity_audit(ROOT.joinpath("scripts", "verify_conway99.py"))
    assert purity["float_literals"] == 0
    assert purity["float_calls"] == 0
    assert purity["ast_div"] == 0
    assert purity["math_imports"] == 0
    assert purity["ast_clean"] is True


def test_manifest_and_16_sha256():
    manifest = json.loads(ROOT.joinpath("certificates", "MANIFEST.json").read_text(encoding="utf-8"))
    assert len(manifest["certificates"]) == 16
    assert manifest["ast_purity"]["ast_clean"] is True
    for entry in manifest["certificates"]:
        cid = entry["id"]
        fpath = ROOT.joinpath("certificates", f"{cid}.json")
        assert fpath.exists()
        raw = fpath.read_text(encoding="utf-8").encode("utf-8")
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_nonempty(cid):
    data = json.loads(ROOT.joinpath("certificates", f"{cid}.json").read_text(encoding="utf-8"))
    assert data["id"] == cid
    assert "title" in data


@pytest.mark.parametrize("m", [1, 3, 7, 9, 21, 63])
def test_63_divisors_satisfy_integrality(m):
    u = (m - 1) // 2
    t = u * (u + 1) // 2 + 1
    assert 8 * t == m * m + 7
    assert (t * (t - 2)) % m == 0
    assert 64 * t * (t - 2) == m * m * (m * m - 2) - 63


@pytest.mark.parametrize("m", [5, 11, 13, 15, 17, 19, 23, 25, 27, 29])
def test_non_divisors_fail_integrality(m):
    u = (m - 1) // 2
    t = u * (u + 1) // 2 + 1
    assert (t * (t - 2)) % m != 0


@pytest.mark.parametrize("delta", range(1, 15))
def test_r1_h2_deficit_supply_lt_demand(delta):
    supply = (14 - delta) * 13
    demand = 2 * (84 + delta)
    assert supply < demand
    assert demand - supply == 15 * delta - 14


def test_golay243_c02_full_audit():
    c02 = json.loads(ROOT.joinpath("certificates", "C02.json").read_text(encoding="utf-8"))
    assert c02["vertices"] == 243
    assert c02["edges"] == 2673
    assert c02["pairs_checked"] == 29403
    assert c02["lambda_values"] == [1]
    assert c02["mu_values"] == [2]
    assert c02["triangles"] == 891


def test_golay_dual_code_weights_c12():
    c12 = json.loads(ROOT.joinpath("certificates", "C12.json").read_text(encoding="utf-8"))
    assert c12["dual_code_size"] == 243
    assert c12["weight_distribution"] == {"0": 1, "6": 132, "9": 110}


def test_k3xk3_c03_srg_and_deficit_witness():
    c03 = json.loads(ROOT.joinpath("certificates", "C03.json").read_text(encoding="utf-8"))
    assert c03["traces_1_to_5"] == [0, 36, 36, 324, 900]
    assert [0, 1] in c03["admissible_pairs_found"]
    assert [3, 4] in c03["admissible_pairs_found"]


def test_conway99_c04_c07_c14_identities():
    c04 = json.loads(ROOT.joinpath("certificates", "C04.json").read_text(encoding="utf-8"))
    c07 = json.loads(ROOT.joinpath("certificates", "C07.json").read_text(encoding="utf-8"))
    c14 = json.loads(ROOT.joinpath("certificates", "C14.json").read_text(encoding="utf-8"))
    assert sum(c04["vertex_shells"]) == 99
    assert sum(c04["edge_shells"]) == 693
    assert c07["spectral_bounds"][1]["hoffman_alpha_num"] == 22
    assert c14["c4_counts"]["Conway99"] == 2079


def test_z11_circulant_orbit_ceiling_c09():
    c09 = json.loads(ROOT.joinpath("certificates", "C09.json").read_text(encoding="utf-8"))
    assert c09["z11_max_internal_orbit_degree"] == 2


def test_greedy_n2_completion_deficit_c10():
    c10 = json.loads(ROOT.joinpath("certificates", "C10.json").read_text(encoding="utf-8"))
    assert c10["seed_edges_closed_plus_cross"] == 189
    assert c10["final_edges"] + c10["missing_edges_to_693"] == 693
    assert c10["total_degree_deficit"] == 2 * c10["missing_edges_to_693"]


def test_seidel_eigs_c13():
    c13 = json.loads(ROOT.joinpath("certificates", "C13.json").read_text(encoding="utf-8"))
    c99 = c13["seidel_tables"][1]
    assert c99["name"] == "Conway99"
    assert c99["seidel_eigs"] == [[70, 1], [-7, 54], [7, 44]]
    assert c99["tr_S2"] == 99 * 98


def test_adversarial_odd_k_impossibility():
    for k in range(1, 30, 2):
        assert (k * k + 2) % 2 == 1


@pytest.mark.parametrize("idx,v,k,r,s", [
    (0, 9, 4, 1, -2),
    (1, 99, 14, 3, -4),
    (2, 243, 22, 4, -5),
    (3, 6273, 112, 10, -11),
    (4, 494019, 994, 31, -32),
])
def test_krein_and_abs_bounds_c06(idx, v, k, r, s):
    c06 = json.loads(ROOT.joinpath("certificates", "C06.json").read_text(encoding="utf-8"))
    cand = c06["candidates"][idx]
    assert cand["v"] == v and cand["k"] == k
    assert cand["k1_slack"] >= 0 and cand["k2_slack"] >= 0
    assert cand["abs_f_slack"] >= 0 and cand["abs_g_slack"] >= 0


@pytest.mark.parametrize("name,tr2,tr3", [
    ("K3xK3", 36, 36),
    ("Conway99", 1386, 1386),
    ("Golay243", 5346, 5346),
])
def test_spectral_trace_triangle_counts_c08(name, tr2, tr3):
    c08 = json.loads(ROOT.joinpath("certificates", "C08.json").read_text(encoding="utf-8"))
    row = c08["moments"][name]
    assert row[0] == 0 and row[1] == tr2 and row[2] == tr3

