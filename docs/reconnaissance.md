# Reconnaissance (Numerical Evidence)

This guide summarizes the numerical sweeps, Arb-certified rigidity campaigns, log-mass Fourier certificate tests, and exact Fincke–Pohst / Sage genus surveys under `recon/` covering higher-rank thermodynamic curvature, CND/PSD phase crossings, two-grid rigidity, and theta-equal lattice separation.

> **Scope warning:** Everything in this document and under `recon/` is **numerical evidence, falsification testing, or unformalized computation — never Lean proof**. `lake build` and `math-verify` remain the sole proof bar for formal mathematics. Except for the Arb-certified two-grid rigidity campaign (`recon/rigidity.py`) and exact integer lattice enumerations (`recon/q3*.py`), cutoffs are documented heuristics rather than applications of `Theaetetus.Certification` / `Theaetetus.Tails`.

## Conventions and Running

All scripts use PEP 723 inline metadata (`mpmath==1.4.1`, `python-flint==0.9.0`) or Sage/PARI from the development shell, and write deterministic JSON summaries under `recon/data/` (numbers stored as strings to preserve precision):

```nu
nu tasks.nu recon                                  # full self-test + committed sweeps
uv run recon/harness.py selftest                   # Lean-backed rank-1 + Poisson anchors
uv run recon/q4.py all                             # CND/PSD sweeps and star-rate check
uv run recon/rigidity.py record --write            # Arb-certified two-grid rigidity sweep
uv run recon/logfourier.py structure               # exact rank <= 3 decomposability audit
uv run recon/logfourier.py sweep --write           # ~16 min Fourier certificate gate
uv run recon/q3.py selftest                        # Fincke-Pohst mod-q coset checks
sage -python recon/q3genus.py --rank 4 --max-det 2000 --write
```

Conventions enforced by `recon/harness.py selftest` (anchored against `thetaDeriv_pi`, `theta_logDeriv_dual`, `hasDerivAt_thetaDeriv`, and `gramTheta_dual`):

- Every Gram matrix is scaled to `det M = 1` before profiling (so the self-dual center sits at `β = π`, `u = log β = log π`).
- Reported curvature statistic is the scale-free ratio `r(u) = β Var(E) / ⟨E⟩` (strict log-convexity is `r(u) > 1` everywhere). By `gramCurvature_pos_of_ge_pi`, sweeping `u ≥ log π` on both `L` and `L*` covers the entire line. At rank 2 every det-1 form is integrally isodual (`JᵀMJ = M⁻¹`), so genuinely distinct dual pairs first appear at rank 3.
- Reported kernel statistics (`recon/q4.py`) are the largest zero-sum eigenvalue of `pairing` (CND iff `≤ 0`) and the smallest ordinary eigenvalue of `deficit` (PSD iff `≥ 0`), anchored against `pairing_pos`, `pairing_lt_base`, `pairing_cnd_large`, and `quadFormOn_pairing_eq`.

## Higher-Rank Curvature Sweeps (`recon/harness.py`)

Committed data: `hexagonal.json`, `square2.json`, `family_unit_circle_arc.json`, `family_shear_half.json`, `finescan_shear_half_y0.05.json`, `family_rank3_baselines.json`, `family_cubic_to_fcc.json`, `family_fcc_squash.json`, `finescan_fcc_squash_y0.07.json`, `finescan_fcc_squash_y0.10.json`.

- **Rank 2 baselines and unit-circle arc.** `H″ > 0` at every sampled point (50 dps, 401 points `u − log π ∈ [0, 4]`): hexagonal min `r = 3.1438` (`λ₁λ₁* = 1.1547`), square `ℤ²` min `r = 2.8946` (matching rank one identically), both attained at `u = log π`. Along the arc `τ = e^{iφ}`, min `r` decreases monotonically `3.1438 → 2.8946`.
- **Rank 2 shear ray `τ = 1/2 + iy`.** Toward degeneracy (`y → 0`), min `r` collapses toward `1` with no sign change: `2.4345` (`y = 0.18`), `1.4151` (`0.12`), `1.0377` (`0.08`), `1.000279` (`0.05`, fine-scanned at step `0.0005`). This indicates asymptotic sharpness (no uniform positive margin exists for higher-rank log-convexity).
- **Rank 3 baselines and FCC squash.** Cubic `ℤ³` reproduces `2.894634`; FCC/BCC achieves the largest sampled margin `3.2972` (`λ₁λ₁* = 1.2247`). Under `diag(1, 1, y)` squashing of FCC, `min(r − 1)` falls from `2.5e-1` (`y = 0.35`) to `2.3e-13` (`y = 0.07`, resolved above the `1e-22` energy-stability tolerance) while the minimum **leaves the duality center** (`u − log π ≈ 0.80` on `L`, asymmetric against `L*`). No sampled point violates `H″ > 0`.

## Prime-Pairing Phase Geometry and Star Rate (`recon/q4.py`)

Committed data: `q4_sweep_{3,5,7,10,15}primes.json`, `q4_witness.json`, `q4_star_rate.json`.

- **First `k` primes (`s ∈ [0.02, 1.5]`, 30 dps, crossings bisected):**

  | `k` | CND crossing | PSD crossing | sign changes (CND / PSD) |
  |---|---|---|---|
  | 3 | `0.0803` | `0.0846` | 1 / 1 |
  | 5 | `0.1079` | `0.1692` | 1 / 1 |
  | 7 | `0.1268` | `0.2797` | 1 / 1 |
  | 10 | `0.1448` | `0.3850` | 1 / 1 |
  | 15 | `0.1608` | `0.4845` | 1 / 1 |

  At `s = 0.12` on 5 primes (`q4_witness.json`), CND holds (`-0.0374`) while deficit-PSD fails (`-0.1284`). Every sampled set exhibits one detected crossing per statistic (consistent with intervality, unproven).

- **Star-obstruction rate (`q4_star_rate.json`).** On `{2} ∪ (n primes ≥ 100)` (`n = 4, 8, 16, 32, 64, 96`), measured PSD crossings match the limiting star model `log θ(s) = √n · log θ(4s)` to all printed digits (`0.19636` at `n = 4` through `0.83925` at `n = 96`), with pre-asymptotic expansion `s = (log n)/6 + n^{-1/6}/3 + O(n^{-1/3})` and minimal eigenvector mean projection matching `(n − √n) / √(2n(n + 1))`.

## Arb-Certified Two-Grid Rigidity Campaign (`recon/rigidity.py`)

Committed data: `rigidity_two_grid.json` (deterministic; exact rational Gram matrices, Sylvester-certified `λ_min`, exact shift canonicalization into `[-1/2, 1/2]^d`, infinite geometric tail majorants, and Arb ball arithmetic via `python-flint` at ≥ 96 bits escalating until signs are decided).

- **Samples (`(3, 2)` and `(5, 2)`, ranks 2–3, `s / s* ∈ {1, 4, 16, 32, 64}`):** Every slack `−D_s(a, b)` has a certified positive lower bound (e.g. `1.31507` for `square2`, `1.33496` for `hexagonal`, `1.97260` for `cubic3`, `2.01608` for `fcc` at `s*`, down to `1.1187e-14 ± 7.9e-27` at `64s*`).
- **Certified symmetry crossover:** At `s*`, denser forms carry larger slack (`hexagonal − square2 = +0.0198909`, `fcc − cubic3 = +0.0434768`); by `4s*`, both signs reverse (`-0.00940326`, `-0.0202102`), all four certified as ball differences.
- **Unformalized exact argument ruling out isometry-induced CRT invariance:** If a finite-order `S ∈ GL_d(ℤ)` (`d ≥ 1`) satisfies `S ≡ uI (mod 2ab)` with `u ≡ 1 (mod 2b)` and `u ≡ −1 (mod a)` (`a > 1` odd, `b > 1`), then `S² ≡ I (mod 2ab)` forces `S² = I` by Minkowski's lemma; hence `P = (I − S)/2` is an integral idempotent divisible by `b > 1`, forcing `P = 0`, `S = I`, and `a ∣ 2`, contradiction. Thus any zero-defect witness in positive rank would have to be an analytic coincidence with no symmetry behind it.

## Log-Mass Fourier Certificate Gate (`recon/logfourier.py`)

Committed data: `log_fourier.json` (**uncertified**: 30-digit mpmath trapezoidal quadrature, aliasing estimated by grid doubling, checked against `q/(1 − q²)` at rank 1, exact recharted diagonal references, and an independent Poisson evaluation agreeing to `1.6e-30`).

- Across 52 sampled rows in ranks 1–3, paired with an exact rational search for orthogonal rank-1 summands (`structure`), all 32 rows on indecomposable forms resolve nonzero at every frequency in `{e_i} ∪ {e_i + e_j : i < j}`, while all 20 rows on decomposable forms have an unresolved frequency at the exact chart-predicted location.
- Along `hexagonal` at small coupling (`α / α* = 1/4`), `ℓ_{(1,1)} ≈ -ℓ_{(1,0)} · ℓ_{(0,1)}` (`-2.49133e-13` vs `-2.4913e-13`), motivating the second-order cluster expansion formalized in `Theaetetus.ClusterCoefficient`.

## Coset, Root, and Genus Surveys (`recon/q3*.py`)

Committed data: `q3_e8e8_d16plus_q{2,3}_n*.json`, `q3_field_e8e8_d16plus.json`, `q3_as1_as2_q*.json`, `q3_root_configurations.json`, `q3_odd_e8e8_d16plus_q3_n8.json`, `q3_survey_conway_sloane.json`, `q3_genus_*.json`.

- **`E8 ⊕ E8` vs `D16⁺`:** Exact Fincke–Pohst norm-4 counts give matching falling moments for `k = 1, 2, 3` (`61920`, `237600`, `1252800`) and a split at `k = 4` (`12139200` vs `6978240`, `ΔN₄ = 5160960`). Root-configuration counts agree on `A1`, `A2`, `A3` and split by `+ΔN₄` on `D4` (`7257600` vs `2096640`) and `−ΔN₄` on `A4` (`11612160` vs `16773120`). Mod-3 at norm 8 isolates `r(A4)` directly (`q3odd.py`). Summed mod-2 classwise defects match `(2¹⁶ / 4) ΔN₄ e^{-8t}` to `3e-5` at `t = 8` (`q3field.py`).
- **Schiemann's pair (`AS1`, `AS2`, `det = 1729`):** Theta series agree through energy 60; mod-`q` second falling moments separate them at every tried modulus (`q = 2` at energy `12`: `10` vs `18`, formalized as `schiemann_not_isometric`; `q = 3, 5, 7, 13, 19` at energies `16, 32, 56, 176, 368`: `4` vs `0`).
- **Conway–Sloane family (`q3survey.py`):** All 104 non-isometric theta-equal pairs `L∓(a, b, c, d)` (`d ≤ 50`) are separated at every `q ∈ {2, 3, 4, 5, 7, 11, 13}`, always by degree-2 data at `q = 2` (79 equal-energy, 25 mixed-energy).
- **Genus surveys (`q3genus.py`, Sage/PARI):** Even rank-4 genera (`d ≤ 2000`, 1 theta-equal pair: Schiemann `d = 1729`), odd rank-4 (`d ≤ 1000`, 1 pair at `d = 961`), and even rank-5 (`d ≤ 1000`, 10 pairs from `d = 128`) yield 12 theta-equal pairs in total — every one already splits in Siegel degree 2.
