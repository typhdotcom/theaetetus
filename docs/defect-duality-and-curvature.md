# Defect, Duality, and Thermodynamic Curvature

This guide covers the four-term logarithmic cross-ratio law on graph cohomology and positive-definite lattices, weight-zero Poisson reflection onto dual lattices, orthogonal-sum additivity, global rank-one log-convexity (Faulhuber–Steinerberger), diagonal higher-rank extensions, and thermodynamic curvature duality.

## Cross-Ratio Law and Poisson Reflection

<!-- finding:defect_and_duality -->

On any finite multigraph's cohomology lattice `H¹(G; ℤ)`, the residue-complexity
defect equals the four-term logarithmic cross-ratio of scaled Boltzmann sums
while CRT identifies the `lcm`-resolution with the fiber product. At rank one,
the defect is strictly negative off divisibility chains and zero on chains, and
in every rank multivariate Poisson summation annihilates affine log weights to
reflect `D_{L,s}(q, q′)` onto `D_{L*, π²/(lcm²·s)}(q/g, q′/g)` while orthogonal
sums add defects.

<!-- /finding -->

For a positive-definite quadratic form on a finite-rank lattice `L` with Boltzmann sum `Z_L(β)` (at rank one, `θ(α) = ∑_{k ∈ ℤ} exp(-α k²)`), the **defect** of resolutions `q, q′ ≥ 1` at scale `s > 0` is the four-term cross-ratio on the divisibility lattice:

```
D_{L,s}(q, q′) := [log Z_L(q²s) + log Z_L(q′²s)] − [log Z_L(gcd(q, q′)²s) + log Z_L(lcm(q, q′)²s)].
```

- **Graph carriers and coupling.** On the cohomology lattice `H¹(G; ℤ)` of any finite multigraph with harmonic energy, [`IncidenceGraph.crossRatio_law`](../Theaetetus/CrossRatio.lean#L160-L165 "lean:Theaetetus.IncidenceGraph.crossRatio_law") identifies the residue-complexity defect `[K(lcm) + K(gcd)] − [K(q) + K(q′)]` with the analytic cross-ratio, while [`IncidenceGraph.h1ReductionCRT`](../Theaetetus/CrossRatio.lean#L215-L219 "lean:Theaetetus.IncidenceGraph.h1ReductionCRT") identifies the `lcm`-resolution with the fiber product over the `gcd`. At rank one, `resProb_eq_event_mass` and [`neg_defect_eq_log_assoc`](../Theaetetus/Factorization.lean#L130-L135 "lean:Theaetetus.neg_defect_eq_log_assoc") read `-D` as the log conditional association ratio of divisibility events `q ∣ X` and `q′ ∣ X`.

- **Rank-one sign and submodularity.** [`defect_neg_of_incomparable`](../Theaetetus/Submodular.lean#L347-L348 "lean:Theaetetus.defect_neg_of_incomparable") and [`defect_eq_zero_iff`](../Theaetetus/Submodular.lean#L393-L394 "lean:Theaetetus.defect_eq_zero_iff") prove `D_s(q, q′) < 0` off divisibility chains and `= 0` on chains, making residue complexity strictly submodular (`resComplexity_strictSubmodular`).

- **Weight-zero duality.** Because `gcd · lcm = q · q′`, the four-term cross-ratio annihilates affine functions of `log α` ([`fieldDefect_dual_of_log_reflect`](../Theaetetus/FieldDefect.lean#L180-L187 "lean:Theaetetus.fieldDefect_dual_of_log_reflect")). Multivariate Gaussian Poisson summation ([`gramTheta_dual`](../Theaetetus/GramDuality.lean#L85-L88 "lean:Theaetetus.gramTheta_dual")) therefore reflects the defect onto the dual lattice with no prefactor:

  ```
  D_{L,s}(q, q′) = D_{L*, π² / (lcm(q, q′)² · s)}(q / g, q′ / g),   g := gcd(q, q′)
  ```

  proved at the Gram-chart level ([`gramDefect_dual`](../Theaetetus/GramDuality.lean#L205-L210 "lean:Theaetetus.gramDefect_dual")), intrinsically on `QuadLatticeAction` ([`QuadLatticeAction.defect_dual`](../Theaetetus/LatticeDuality.lean#L260-L264 "lean:Theaetetus.QuadLatticeAction.defect_dual")), and at rank one (`defect_dual`, `defect_scale_even`). In Arakelov terms, `log Z_L(π)` plays the role of `h⁰`, covolume prefactors are valuations erased by the cross-ratio, and `D` lives purely in the Poisson corrections.

- **Orthogonal sums and rank-two witness.** Orthogonal sums multiply partition functions and add defects (`QuadLatticeAction.orthSum_scaledPartFn`, [`QuadLatticeAction.orthSum_defect`](../Theaetetus/OrthogonalSum.lean#L272-L275 "lean:Theaetetus.QuadLatticeAction.orthSum_defect")), so vanishing descends to every summand (`QuadLatticeAction.orthSum_defect_eq_zero_iff`). On the theta graph, the harmonic Gram is the hexagonal form `(a² − ab + b²)/3` and [`thetaGraph_towerDefect_neg`](../Theaetetus/RankTwo.lean#L282 "lean:Theaetetus.thetaGraph_towerDefect_neg") establishes `D(2, 3) < 0` even though its Epstein zeta has an Euler product.

## Refined Log-Convexity and Higher-Rank Curvature

<!-- finding:log_convexity_and_curvature -->

At rank one, the Gibbs derivative bridge, functional equation, and large-coupling
fluctuation inequality `α·Var(E) > ⟨E⟩` (`α ≥ π`) give global strict monotonicity
of `α·θ′(α)/θ(α)` and the Faulhuber–Steinerberger strict rectangle inequality
`θ(a²t)·θ(b²t) < θ(t)·θ((ab)²t)` for all `a, b > 1`. Positive diagonal forms
inherit strict log-convexity in every rank, and in general rank thermodynamic
curvature reflects as `H_L″(u) = H_{L*}″(2 log π − u)`, reducing strict
log-convexity to `β ≥ π` on `(L, L*)`.

<!-- /finding -->

Write `H_L(u) := log Z_L(eᵘ)`. Then `H_L′(u) = −β⟨E⟩_β` and `H_L″(u) = β² Var_β(E) − β⟨E⟩_β` (with `β = eᵘ`), which vanishes identically for a continuum Gaussian and isolates the discrete Poisson fluctuation.

- **Rank one closed (Faulhuber–Steinerberger).** `hasDerivAt_theta` and `hasDerivAt_thetaDeriv` establish the Gibbs moments; [`theta_logDeriv_dual`](../Theaetetus/FunctionalEquation.lean#L44-L48 "lean:Theaetetus.theta_logDeriv_dual") and [`thetaDeriv_pi`](../Theaetetus/FunctionalEquation.lean#L111-L112 "lean:Theaetetus.thetaDeriv_pi") differentiate the Jacobi functional equation; [`theta_fluctuation_large`](../Theaetetus/Fluctuation.lean#L207-L209 "lean:Theaetetus.theta_fluctuation_large") proves `α Var(E) > ⟨E⟩` for `α ≥ π`; reflection extends this to global strict monotonicity ([`theta_logDeriv_strictMonoOn`](../Theaetetus/LogConvexity.lean#L53-L55 "lean:Theaetetus.theta_logDeriv_strictMonoOn")), yielding the strict rectangle and midpoint inequalities [`theta_rect_strict`](../Theaetetus/LogConvexity.lean#L113-L116 "lean:Theaetetus.theta_rect_strict") and [`theta_sq_lt`](../Theaetetus/LogConvexity.lean#L191-L192 "lean:Theaetetus.theta_sq_lt") for all `a, b > 1`.
- **Diagonal forms, every rank.** Positive diagonal forms inherit strict log-convexity axis by axis ([`diagTheta_rect_strict`](../Theaetetus/DiagonalCurvature.lean#L38-L41 "lean:Theaetetus.diagTheta_rect_strict"), `diagTheta_sq_lt`, `diagDefect_neg_of_incomparable`), and strict rectangle inequalities descend past orthogonal sums (`QuadLatticeAction.rect_strict_descend`).
- **Higher-rank curvature duality.** Termwise differentiation (`hasDerivAt_log_gramTheta`, `hasDerivAt_gramMeanEnergy`) and Poisson summation yield [`gramMeanEnergy_dual`](../Theaetetus/GramCurvature.lean#L248-L250 "lean:Theaetetus.gramMeanEnergy_dual") and [`gramCurvature_dual`](../Theaetetus/GramCurvature.lean#L279-L280 "lean:Theaetetus.gramCurvature_dual") (`H_L″(u) = H_{L*}″(2 log π − u)`), reducing strict log-convexity for `L` to checking `β ≥ π` on both `L` and `L*` (`gramCurvature_pos_of_ge_pi`, [`QuadLatticeAction.logCurvature_pos_of_ge_pi`](../Theaetetus/GramCurvature.lean#L381-L384 "lean:Theaetetus.QuadLatticeAction.logCurvature_pos_of_ge_pi")).

The strict rectangle law, rank-one divisibility detection, and all-rank Gram duality and nonpositivity are independently verified via [`Headline.theta_log_convex_and_gram_defect`](../comparator/Solution.lean#L123-L137 "lean:Headline.theta_log_convex_and_gram_defect"), while diagonal higher-rank strict log-convexity and all-rank curvature duality are independently verified via [`Headline.curvature_duality_and_two_grid_rigidity`](../comparator/Solution.lean#L148-L164 "lean:Headline.curvature_duality_and_two_grid_rigidity").

### Open Frontier: Higher-Rank Log-Convexity

Whether `u ↦ log Z_L(eᵘ)` is strictly convex (`β² Var_β(E) > β⟨E⟩_β`) for every positive-definite lattice `L` of positive rank remains open beyond rank one and diagonal forms. Strict higher-rank log-convexity would imply the full equality classification (`D_L(q, q′) < 0` off divisibility chains) for arbitrary real ratios. Numerical half-profile sweeps on rank-2 and rank-3 families find no counterexample while showing the margin `r − 1` collapsing toward zero along degenerate boundaries and drifting off the duality center once `L ≠ L*`; see [reconnaissance.md](reconnaissance.md).
