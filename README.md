# Theaetetus

A Lean 4 formalization of the **defect** of a positive-definite quadratic form on a finite-rank lattice — an invariant measuring the failure of its Boltzmann sum to factor over the primes — together with its Poisson duality, thermodynamic curvature, positive correlation, spectral peeling, prime-pairing chambers, sublattice higher interaction (via [`Descent`](https://github.com/typhdotcom/descent)), and mod-2 coset separation.

For a lattice `L` with Boltzmann sum `Z_L(β)` (at rank one, `θ(α) = ∑_{k ∈ ℤ} exp(-α k²)`), the defect of resolutions `q, q′ ≥ 1` at scale `s > 0` is the four-term cross-ratio on the divisibility lattice:

```
D_{L,s}(q, q′) := [log Z_L(q²s) + log Z_L(q′²s)] − [log Z_L(gcd(q, q′)²s) + log Z_L(lcm(q, q′)²s)].
```

## Headline Results

The six headline results below are restated without importing `Theaetetus` in [comparator/Challenge.lean](comparator/Challenge.lean), proved from the library in [comparator/Solution.lean](comparator/Solution.lean), and independently checked with `comparator` and `nanoda`.

| Result | Summary | Challenge | Solution |
|---|---|---|---|
| Refined log-convexity & Gram defect | Faulhuber–Steinerberger strict rectangle `θ(a²t) θ(b²t) < θ(t) θ((ab)²t)`, rank-one divisibility detection, all-rank Poisson duality `D_{M,s}(q, q′) = D_{M⁻¹, π²/(lcm² s)}(q/g, q′/g)`, and all-rank Regev–Stephens-Davidowitz nonpositivity `D_{M,s} ≤ 0`. | [Challenge](comparator/Challenge.lean#L166-L180 "lean:Headline.theta_log_convex_and_gram_defect") | [Solution](comparator/Solution.lean#L123-L137 "lean:Headline.theta_log_convex_and_gram_defect") |
| Curvature duality & two-grid rigidity | Diagonal higher-rank strict log-convexity, all-rank thermodynamic curvature duality `gramCurv M α = gramCurv M⁻¹ (π² / α)`, coprime equality characterization by two-grid parity reflection, and the shifted Gaussian mass maximum principle. | [Challenge](comparator/Challenge.lean#L183-L199 "lean:Headline.curvature_duality_and_two_grid_rigidity") | [Solution](comparator/Solution.lean#L148-L164 "lean:Headline.curvature_duality_and_two_grid_rigidity") |
| Prime-pairing chambers & star obstruction | Rank-one pairing `⟨p, q⟩ = −D_s(p, q)` is dimension-free CND for all `s ≥ 1`, fails CND at small `s` on any 3+ primes, and fails deficit-PSD on a prime set at every `s ≥ 1` (`sup_P s_PSD(P) = ∞`, refuting CND ⇒ PSD). | [Challenge](comparator/Challenge.lean#L202-L214 "lean:Headline.kernel_chambers_and_star_obstruction") | [Solution](comparator/Solution.lean#L175-L187 "lean:Headline.kernel_chambers_and_star_obstruction") |
| Spectral peeling & sublattice index law | Any abstract `PartitionTower` has `D ≡ 0` iff only the modal sector exists, recovers `log Z(m²)` from one defect matrix, and peels exhaustively (`∑ Nₙ e^{-β λₙ} = Z(β) − 1`); on finite-index subgroups `A, B, C ≤ ℤᵈ`, pairwise defects vanish as `s → 0⁺` while `D₃ → log [(A + B) ∩ C : (A ∩ C) + (B ∩ C)]`. | [Challenge](comparator/Challenge.lean#L217-L235 "lean:Headline.spectral_peeling_and_sublattice_index") | [Solution](comparator/Solution.lean#L205-L223 "lean:Headline.spectral_peeling_and_sublattice_index") |
| Higher interaction, diamond, & coset sign | Coprime higher-order defects are strictly negative on `Descent.Arith`; the Gaussian `M₃` diamond has `D₃ = 2 log(θ(2s)/θ(4s)) > 0` outside `Descent`'s finite Gibbs class (for both signs); and the odd mod-2 coset has positive `(2, 3)` defect at `s = 1`. | [Challenge](comparator/Challenge.lean#L238-L253 "lean:Headline.higher_interaction_diamond_and_coset_sign") | [Solution](comparator/Solution.lean#L263-L278 "lean:Headline.higher_interaction_diamond_and_coset_sign") |
| Mod-2 coset & Siegel separation | Schiemann's quaternary pair (`det = 1729`) is non-isometric and separates in Siegel degree `2`; `E8 ⊕ E8` and `D16⁺` are non-isometric and separate by energy-4 frame capacity and in Siegel degree `17`. | [Challenge](comparator/Challenge.lean#L256-L266 "lean:Headline.coset_and_frame_separation") | [Solution](comparator/Solution.lean#L313-L323 "lean:Headline.coset_and_frame_separation") |

## What Is Established

- **Cross-ratio law, CRT, and Poisson duality.** On any finite multigraph's cohomology lattice `H¹(G; ℤ)`, the residue-complexity defect equals the analytic cross-ratio (`IncidenceGraph.crossRatio_law`) while `IncidenceGraph.h1ReductionCRT` realizes the `lcm`-resolution as a fiber product. Multivariate Poisson summation reflects the defect onto `L*` with no prefactor (`gramDefect_dual`, `QuadLatticeAction.defect_dual`), orthogonal sums add defects (`QuadLatticeAction.orthSum_defect`), and the theta graph supplies a strict rank-2 witness (`thetaGraph_towerDefect_neg`).
- **Refined log-convexity and higher-rank curvature.** At rank one, `u ↦ log θ(eᵘ)` is strictly convex (`theta_rect_strict`, `theta_sq_lt`), lifting to all positive diagonal forms (`diagTheta_rect_strict`). In arbitrary rank, curvature reflects as `H_L″(u) = H_{L*}″(2 log π − u)` (`gramCurvature_dual`), reducing strict log-convexity to `β ≥ π` on `(L, L*)` (`QuadLatticeAction.logCurvature_pos_of_ge_pi`).
- **All-rank correlation and the equality chain.** The parity feature vector yields `D_{L,s}(q, q′) ≤ 0` for every positive-definite lattice action (`QuadLatticeAction.defect_nonpos`). Coprime equality is characterized by `TwoGridReflection` (`gramDefect_eq_zero_iff_twoGridReflection`) and CRT alias invariance (`twoGridReflection_iff_alias`), ruled out by `ParitySeparating`, `EvenPartSeparating`, or nonvanishing of the finite torus Fourier certificate `{e_i} ∪ {e_i + e_j}` of `log gramMass` (`gramDefect_neg_of_finiteCertificate`), whose sparse-dual cluster truncation error is bounded in `norm_logMassCoeff_sub_clusterPartial_le`.
- **Spectral peeling and certification.** Abstract `PartitionTower` classification (`PartitionTower.defect_forall_eq_zero_iff`), fixed-matrix recovery (`PartitionTower.tendsto_defect_row_sub_succ`), and full peeling exhaustion (`PartitionTower.hasSum_peel_layers`) sit alongside certified coercivity, geometric tails, and shell counts (`Theaetetus.Certification`, `Theaetetus.Tails`, `Theaetetus.Shells`).
- **Chambers, metric, and higher interaction.** Via [`Descent`](https://github.com/typhdotcom/descent), the normalized field `−log Z(q²s)` yields a resolution `MetricSpace` (`resMetricSpace`), coprime higher-order defects telescope on the distributive divisibility lattice (`defectFam_logField_eq_telescope`), the index-two Gaussian `M₃` diamond realizes positive `D₃ = 2 log(θ(2s)/θ(4s))` outside `Descent`'s finite Gibbs class (`defect3_diamond_pos`, `not_realizable_diamondHom`), and general finite-index subgroups of `ℤᵈ` obey `D₃ → log [U : V]` (`tendsto_defect3_subField`).
- **Coset duality and separation below theta-equivalence.** Mod-2 coset defects reflect onto character-twisted dual sums (`cosetDefect_dual`) and lose sign definiteness off the zero class (`cosetDefect_odd_pos`). Mod-2 invariants separate Schiemann's pair (`schiemann_not_isometric`, `schiemann_siegelSet_ne`) and `E8 ⊕ E8` vs `D16⁺` (`e8sq_not_isometric_d16plus`, `e8sq_d16plus_siegel_ne`), and even quadruples are formalized as degree-4 Siegel data (`evenQuadsEquivOfSiegel`).

## Open Frontier & Scope Notes

- **Open problems:** higher-rank thermodynamic log-convexity (`H_L″ > 0` beyond diagonal forms); coprime equality classification (`D_L = 0 ↔ q ∣ q′ ∨ q′ ∣ q`) via analytic nonvanishing of `FiniteCertificate`; sparse spectral rigidity from a single prime row; whether coset-mass data determines lattices up to isometry; prime-pairing CND/PSD intervality and explicit star-rate bounds; sublattice `D₃` beyond the euclidean form on `ℤᵈ`; and realizability of defect remainders by lattice theta functions.
- **Explicit nonclaims:** Equality of the degree-1 theta series of Schiemann's pair (`AS1`, `AS2`) and of `E8 ⊕ E8` vs `D16⁺` (`E₄²`) is not formalized in Lean. All scripts and datasets under `recon/` are numerical evidence (see [docs/reconnaissance.md](docs/reconnaissance.md)), never proof.
- **Zero `sorry`, zero custom axioms:** Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, pinned [`Descent`](https://github.com/typhdotcom/descent). `Theaetetus/Status.lean` restates the public API as compiler-checked `example`s.

## Repository Layout

- [Theaetetus.lean](Theaetetus.lean) — root module and compiled index of all Lean modules under `Theaetetus/`.
- [comparator/Challenge.lean](comparator/Challenge.lean), [comparator/Solution.lean](comparator/Solution.lean), [comparator/formalization.yaml](comparator/formalization.yaml) — standalone Comparator challenge, proofs, and metadata.
- [docs/Blueprint.lean](docs/Blueprint.lean) — canonical VersoBlueprint finding graph (`docs/findings.json`).
- [docs/defect-duality-and-curvature.md](docs/defect-duality-and-curvature.md) — cross-ratio law, Poisson duality, Faulhuber–Steinerberger log-convexity, and higher-rank curvature duality.
- [docs/correlation-and-rigidity.md](docs/correlation-and-rigidity.md) — Regev–Stephens-Davidowitz correlation, two-grid reflection, finite Fourier certificate, cluster expansion, and equality rigidity.
- [docs/peeling-and-certification.md](docs/peeling-and-certification.md) — `PartitionTower`, recovery formula, spectral peeling, certification chain, and sparse rigidity.
- [docs/chambers-and-sublattices.md](docs/chambers-and-sublattices.md) — prime-pairing CND/PSD chambers, star obstruction, resolution metric, Gaussian diamond, and sublattice distributivity-index law.
- [docs/coset-and-siegel-separation.md](docs/coset-and-siegel-separation.md) — coset duality, Schiemann and `E8 ⊕ E8` / `D16⁺` separation, and Siegel degree hierarchy.
- [docs/reconnaissance.md](docs/reconnaissance.md) — numerical sweeps, Arb-certified rigidity campaign, Fourier falsification gate, and coset/genus surveys (evidence, not proof).
- `recon/` — Python/Sage numerical scripts and committed JSON summaries under `recon/data/`.

## Building and Verification

```nu
nix develop -c lake exe cache get
nix develop -c lake build Theaetetus comparator.Solution --wfail
nix develop -c lake build comparator.Challenge
nix develop -c lake env lean --trust=0 comparator/axiom-audit.lean
nix develop -c math-docs check --built
nix develop -c math-verify
nix flake check
```

Without Nix (with `elan` installed): `lake exe cache get`, then `lake build Theaetetus comparator.Solution --wfail`.

Licensed under the [Apache License 2.0](LICENSE). [Formalization metadata](comparator/formalization.yaml).
