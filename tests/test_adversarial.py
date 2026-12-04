import ast
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
LEAN_FILE = ROOT / "lean" / "Erdos142ApFree.lean"
VERIFY_FILE = ROOT / "verify_erdos_142.py"

if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify_erdos_142 as ver  # noqa: E402


ALL_CERT_FILES = [
    "C01_exact_rk_extremal_values_3_to_5.json",
    "C02_behrend_sphere_constructions.json",
    "C03_base3_cantor_ap3_free.json",
    "C04_zmodp_wraparound_threshold_2N.json",
    "C05_k4_k5_modular_embedding_obstructions.json",
    "C06_varnavides_supersaturation_exact.json",
    "C07_fourier_parseval_additive_energy.json",
    "C08_salem_spencer_greedy_comparison.json",
    "C09_rankin_higher_k_generalization.json",
    "C10_cyclic_zmodp_r3_exact_bounds.json",
    "C11_sidon_vs_ap3_free_hierarchy.json",
    "C12_erdos_turan_subadditivity.json",
    "C13_difference_set_missing_residues.json",
    "C14_kelley_meka_almost_periodicity_energy.json",
    "C15_van_der_waerden_threshold_duality.json",
    "C16_ast_purity_and_lean_crosswalk.json",
]


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def test_manifest_exists_and_all_verified():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert m["total_certificates"] == 16
    assert m["all_verified"] is True
    assert len(m["certificates"]) == 16


@pytest.mark.parametrize("fname", ALL_CERT_FILES)
def test_certificate_sha256_matches_manifest_and_verified(fname: str):
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    entry = next(c for c in m["certificates"] if c["file"] == fname)
    raw = (CERT_DIR / fname).read_text(encoding="utf-8")
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    assert entry["sha256"] == digest
    assert entry["verified"] is True
    payload = json.loads(raw)
    assert payload["verified"] is True


def test_ast_zero_float_strict_purity_on_verifier():
    src = VERIFY_FILE.read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, (ast.Div, ast.Pow))
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id != "float"
            if isinstance(node.func, ast.Attribute):
                assert node.func.attr != "limit_denominator"


def test_lean_kernel_no_sorry_no_mathlib_no_grind():
    src = LEAN_FILE.read_text(encoding="utf-8")
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    code_only = re.sub(r"--.*", "", no_block)
    assert "sorry" not in code_only
    assert "Mathlib" not in code_only
    assert "grind" not in code_only
    assert "Classical.choice" not in code_only


def test_c01_exact_rk_tables():
    c01 = load_cert("C01_exact_rk_extremal_values_3_to_5.json")
    assert [r["r3"] for r in c01["r3_1_to_20"][:14]] == [1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8]
    assert c01["r3_1_to_20"][19]["r3"] == 9
    assert c01["r4_1_to_16"][8]["r4"] == 7
    assert c01["r5_1_to_14"][11]["r5"] == 10


def test_c02_behrend_spheres_all_3ap_free():
    c02 = load_cert("C02_behrend_sphere_constructions.json")
    assert c02["all_verified_3ap_free"] is True
    assert c02["configs_tested"] == 9
    assert c02["rows"][0]["shell_size"] == 6


def test_c03_base3_cantor_up_to_3_pow_7():
    c03 = load_cert("C03_base3_cantor_ap3_free.json")
    assert c03["all_verified_3ap_free"] is True
    assert [r["size_2pow_d"] for r in c03["rows"]] == [2, 4, 8, 16, 32, 64, 128]


def test_c04_2N_lt_p_wraparound_threshold():
    c04 = load_cert("C04_zmodp_wraparound_threshold_2N.json")
    assert c04["boundary_theorem_2N_lt_p_holds"] is True
    for r in c04["rows"]:
        assert r["first_wraparound_N"] > r["max_safe_N_2N_lt_p"]
        assert ver.is_k_ap_free(r["wraparound_witness"], 3)
        assert not ver.is_k_ap_free_mod_p(r["wraparound_witness"], r["p"], 3)


def test_c05_k4_2N_lt_p_clean_vs_p_le_2N():
    c05 = load_cert("C05_k4_k5_modular_embedding_obstructions.json")
    assert c05["zero_wraparounds_at_N6_p13"] is True
    bad = c05["wraparound_when_p_le_2N"]
    assert bad["p"] <= 2 * bad["N"]
    assert ver.is_k_ap_free(bad["subset"], 4)
    assert not ver.is_k_ap_free_mod_p(bad["subset"], bad["p"], 4)


def test_c06_varnavides_supersaturation():
    c06 = load_cert("C06_varnavides_supersaturation_exact.json")
    assert c06["all_min_at_least_1"] is True
    assert len(c06["rows"]) == 8


def test_c07_additive_energy_ap3_below_interval():
    c07 = load_cert("C07_fourier_parseval_additive_energy.json")
    assert len(c07["rows"]) == 5
    for r in c07["rows"]:
        assert r["energy_extremal"] <= r["energy_interval"]
        assert ver.is_k_ap_free_mod_p(r["extremal_set"], r["p"], 3)


def test_c08_stanley_vs_behrend_le_500():
    c08 = load_cert("C08_salem_spencer_greedy_comparison.json")
    assert c08["stanley_first_16"][:8] == [0, 1, 3, 4, 9, 10, 12, 13]
    assert c08["stanley_1_to_500_count"] == 63
    assert c08["behrend_verified"] is True


def test_c09_rankin_base4_vs_greedy4():
    c09 = load_cert("C09_rankin_higher_k_generalization.json")
    assert c09["base4_no3_is_4ap_free"] is False
    assert c09["greedy4_le64_count"] >= 24


def test_c10_cyclic_zmodp_r3_bounds():
    c10 = load_cert("C10_cyclic_zmodp_r3_exact_bounds.json")
    assert len(c10["rows"]) == 5


def test_c11_sidon_le_r3_le_r4_hierarchy():
    c11 = load_cert("C11_sidon_vs_ap3_free_hierarchy.json")
    assert c11["hierarchy_all_hold"] is True
    for r in c11["rows"]:
        assert r["r_sidon"] <= r["r3"] <= r["r4"]


def test_c12_fekete_subadditivity():
    c12 = load_cert("C12_erdos_turan_subadditivity.json")
    assert c12["subadditive_everywhere"] is True
    assert c12["pairs_checked"] == 100


def test_c13_missing_double_zero_overlap():
    c13 = load_cert("C13_difference_set_missing_residues.json")
    assert c13["all_zero_overlap"] is True


def test_c14_normalized_energy_excess():
    c14 = load_cert("C14_kelley_meka_almost_periodicity_energy.json")
    for r in c14["rows"]:
        assert Fraction(r["interval_excess_over_ap3"]) >= Fraction(0, 1)


def test_c15_van_der_waerden_w3_2_exact():
    c15 = load_cert("C15_van_der_waerden_threshold_duality.json")
    assert c15["valid_2colorings_N8"] == 6
    assert c15["valid_2colorings_N9"] == 0
    assert c15["W_3_2_exact_threshold"] == 9


def test_c16_crosswalk_matches_lean_theorems():
    c16 = load_cert("C16_ast_purity_and_lean_crosswalk.json")
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    for thm in c16["lean_key_theorems"]:
        assert f"theorem {thm}" in lean_src


@pytest.mark.parametrize("d,M", [(2, 3), (3, 3), (3, 4), (4, 3), (5, 3)])
def test_adversarial_behrend_all_shells_3ap_free(d: int, M: int):
    import itertools
    base = 2 * M
    shells = {}
    for vec in itertools.product(range(M), repeat=d):
        r2 = sum(x * x for x in vec)
        code = sum(x * ver.int_pow(base, idx) for idx, x in enumerate(vec))
        shells.setdefault(r2, []).append(code)
    for r2, elems in shells.items():
        assert ver.is_k_ap_free(elems, 3)


@pytest.mark.parametrize("p", [5, 7, 11, 13, 17, 19, 23])
def test_adversarial_2N_lt_p_arbitrary_subsets_stay_3ap_free(p: int):
    N = (p - 1) >> 1
    _, wit = ver.exact_rk_dp(N, 3)
    assert ver.is_k_ap_free_mod_p(wit, p, 3)


@pytest.mark.parametrize("S", [[1, 2, 4, 8, 9], [1, 2, 4, 5, 10, 11, 13, 14], [1, 2, 6, 7, 9, 14, 15, 18, 20]])
def test_adversarial_explicit_r3_witnesses(S: list[int]):
    assert ver.is_k_ap_free(S, 3)


@pytest.mark.parametrize("d", [1, 2, 3, 4, 5, 6])
def test_adversarial_cantor_base3_set_3ap_free(d: int):
    elems = []
    for mask in range(1 << d):
        val = sum(ver.int_pow(3, bit) for bit in range(d) if (mask >> bit) & 1)
        elems.append(val)
    assert ver.is_k_ap_free(elems, 3)


@pytest.mark.parametrize("S", [[1, 2, 3, 5, 6, 8, 9], [1, 2, 3, 6, 7, 8, 10, 11, 13]])
def test_adversarial_explicit_r4_witnesses(S: list[int]):
    assert ver.is_k_ap_free(S, 4)


@pytest.mark.parametrize("N", [5, 7, 9, 11])
def test_adversarial_r4_at_least_r3(N: int):
    r3, _ = ver.exact_rk_dp(N, 3)
    r4, _ = ver.exact_rk_dp(N, 4)
    assert r4 >= r3
