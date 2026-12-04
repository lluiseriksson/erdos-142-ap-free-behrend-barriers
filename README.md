# Erdős Problem 142: Behrend Sphere Geometry, Base-3 Digit Isolation & $2N < p$ Cyclic Embedding Barriers

Synthesized from the active reduction tree `Erdos142.erdos_142.variants.lower` ($r_k(N) = o_k(N / \log N)$) in `lefttosolve-knowledge-hub`.

## Highlights
- **24 constructive theorems in pure Lean 4.36.0** ([`lean/Erdos142ApFree.lean`](lean/Erdos142ApFree.lean)): compiles under `-DwarningAsError=true` with `0 sorry`, `0 Mathlib`, `0 grind`, and `0 Classical.choice`.
  - Universal Euclidean sphere parallelogram identity & 3-AP-free proof (`behrend_sphere_ap3_free`) in arbitrary dimension $d$.
  - Universal carry-free base-$2M$ extraction & Behrend sphere theorem in $\mathbb{N}$ (`behrend_base_sphere_is_ap3_free`).
  - Universal Cantor--Stanley base-$3$ no-digit-$2$ lower bound proved by strong induction (`base3_no2_universal_ap3_free`).
  - Universal $2N < p$ wrap-around free modular embedding theorem (`zmodp_no_wraparound_2N_lt_p`) plus sharp counterexample at $p=5, N=4$, exact $r_3/r_4/r_5$ witnesses, Van der Waerden $W(3,2)=9$ partition, and Sidon-implies-3AP-free bridge (`sidon_implies_3ap_free`).
- **AST-pure zero-float exact-$\mathbb{Q}$ verifier** (`verify_erdos_142.py`): `0` float literals, `0 /`, `0 **`, `0 float()`, `0 limit_denominator`; emits `16/16` SHA-256 certificates (`C01–C16`) + `MANIFEST.json`.
- **Adversarial verification suite**: full `pytest` coverage across `tests/test_adversarial.py`.
- **Manuscript & Figures**: `paper/main.pdf` compiled cleanly via Tectonic with 3 inspected 300-DPI figures (`figures/`).

## Author & Licensing
- **Author:** Lluis Eriksson (`editor@airr.science`), with computational formalization assistance from Google Antigravity AI.
- **Licenses:** Code, Lean proofs, and certificates under MIT (`LICENSE`); manuscript and figures under CC-BY-4.0.
