# Positive Correlation and Two-Grid Rigidity

This guide covers the all-rank nonpositivity of the lattice defect via the parity feature vector (porting Regev–Stephens-Davidowitz correlation), the full biconditional equality chain through two-grid parity reflection and CRT alias invariance, real-locus separation by a finite torus Fourier certificate on `log gramMass`, and the sparse-dual cluster expansion.

<!-- finding:correlation_and_rigidity -->

The parity feature vector ports the Regev–Stephens-Davidowitz correlation
inequality into `D_L(q, q′) ≤ 0` for every positive-definite lattice action.
Equality at a coprime pair is equivalent to two-grid parity reflection
(`TwoGridReflection`), to CRT alias-sum invariance, and is ruled out by
`ParitySeparating`, `EvenPartSeparating`, or nonvanishing of the finite torus
Fourier certificate `{e_i} ∪ {e_i + e_j}` of `log gramMass`, whose coefficients
are approximated to `O(W^{K+1}/(1 - W))` by the sparse-dual cluster expansion.

<!-- /finding -->

## All-Rank Nonpositivity (Regev–Stephens-Davidowitz)

In [`Theaetetus/ShiftedMass.lean`](../Theaetetus/ShiftedMass.lean) and [`Theaetetus/Correlation.lean`](../Theaetetus/Correlation.lean), the shifted Gaussian mass `gramMass M α x = ∑_{k ∈ ℤᵈ} exp(-α Q(x + k))` decomposes over residue classes (`gramMass_coset`) and parity shifts (`gramMass_mul_gramMass`). Defining the positive `2ᵈ`-component **parity feature vector** `parityVector M α z` turns products of shifted masses into inner products ([`gramMass_mul_eq_inner`](../Theaetetus/Correlation.lean#L61-L65 "lean:Theaetetus.gramMass_mul_eq_inner")) and squared norms into mass products ([`sum_sq_parityVector`](../Theaetetus/Correlation.lean#L71-L74 "lean:Theaetetus.sum_sq_parityVector")).

Applying Cauchy–Schwarz ([`gramMass_sq_mul_sq_le`](../Theaetetus/Correlation.lean#L89-L93 "lean:Theaetetus.gramMass_sq_mul_sq_le")), AM–GM, dilation monotonicity (`gramMass_dilate_mul_le`), coprime resummation (`gramMass_coprime_mul_le`), and gcd reduction (`fieldDefect_div_gcd`) yields the all-rank sign theorem:

- [`gramDefect_nonpos`](../Theaetetus/Correlation.lean#L430-L432 "lean:Theaetetus.gramDefect_nonpos"): `D_{M,s}(q, q′) ≤ 0` for every positive-definite Gram matrix `M`, `s > 0`, and `q, q′ > 0`.
- [`QuadLatticeAction.defect_nonpos`](../Theaetetus/Correlation.lean#L473-L475 "lean:Theaetetus.QuadLatticeAction.defect_nonpos"): the same inequality intrinsically on any `QuadLatticeAction`.

## The Equality Chain and Two-Grid Reflection

In [`Theaetetus/CorrelationEquality.lean`](../Theaetetus/CorrelationEquality.lean), every inequality in the correlation proof is upgraded to a biconditional:

- Cauchy–Schwarz saturates iff the parity vectors are positively collinear (`gramMass_sq_mul_sq_eq_iff`), and the averaged bound saturates iff `parityVector M α (x + y) = parityVector M α (x − y)` (`gramMass_mul_eq_avg_iff_parityVector_eq`).
- Summing over residue classes yields [`gramDefect_eq_zero_iff_twoGridReflection`](../Theaetetus/CorrelationEquality.lean#L426-L429 "lean:Theaetetus.gramDefect_eq_zero_iff_twoGridReflection") (and intrinsically `QuadLatticeAction.defect_eq_zero_iff_twoGridReflection`): for coprime `a, b > 0`, `D_{M,s}(a, b) = 0` iff `TwoGridReflection M s a b` holds — every `b`-grid point reflects the `a`-grid on `parityVector`.
- `gramMass_chain_eq` shows that chaining reflections modulo `ℤᵈ` closes only trivially by periodicity, so composition alone cannot force rigidity.

In [`Theaetetus/ReflectionFourier.lean`](../Theaetetus/ReflectionFourier.lean), `TwoGridReflection` is translated into:

- **Cosine/sine Fourier vanishing** (`twoGridReflection_iff_fourier`),
- **CRT involution invariance** on the `2ab`-grid (`twoGridReflection_iff_crt`), and
- **Alias-sum invariance** `A_ν = A_{Uν}` ([`twoGridReflection_iff_alias`](../Theaetetus/ReflectionFourier.lean#L1024-L1032 "lean:Theaetetus.twoGridReflection_iff_alias")).

However, `aliasSum_eq_dual` and `aliasSum_invariant_iff_dual` show that alias invariance is literally the dual `TwoGridReflection` for `M⁻¹` at the reflected scale `π² / (a²b²s)`, closing a self-dual loop rather than breaking symmetry.

## Real Separation, Finite Fourier Certificate, and Cluster Expansion

To break the two-grid symmetry without building Siegel theta machinery:

- **Maximum principle ([`Theaetetus/MassMaximum.lean`](../Theaetetus/MassMaximum.lean)).** [`gramMass_eq_gramMass_zero_iff`](../Theaetetus/MassMaximum.lean#L150-L152 "lean:Theaetetus.gramMass_eq_gramMass_zero_iff") proves `gramMass M α x = gramMass M α 0 ↔ IsLatticeShift x`, and `twoGridReflection_lt_max` shows every nonzero-displacement equality in `TwoGridReflection` occurs strictly below the maximum.
- **Kummer / real-locus separation ([`Theaetetus/ParitySeparation.lean`](../Theaetetus/ParitySeparation.lean), [`Theaetetus/EvenPartSeparation.lean`](../Theaetetus/EvenPartSeparation.lean)).** Taking real-locus Kummer injectivity (`ParitySeparating`) as a hypothesis kills `TwoGridReflection` outright ([`gramDefect_neg_of_paritySeparating`](../Theaetetus/ParitySeparation.lean#L124-L128 "lean:Theaetetus.gramDefect_neg_of_paritySeparating")). Pairing against an arbitrary displacement and taking logs reduces `ParitySeparating` to `EvenPartSeparating` (that the even part of `logMass` determines the center up to sign modulo `ℤᵈ`, `paritySeparating_of_evenPartSeparating`, [`gramDefect_neg_of_evenPartSeparating`](../Theaetetus/EvenPartSeparation.lean#L200-L204 "lean:Theaetetus.gramDefect_neg_of_evenPartSeparating")). Any proper coordinate block splitting destroys both predicates (`not_paritySeparating_of_split`, `not_evenPartSeparating_of_split`).
- **Finite torus Fourier certificate ([`Theaetetus/LogMassFourier.lean`](../Theaetetus/LogMassFourier.lean)).** `logMassCoeff_cos_eq` and the pure arithmetic lemma `isLatticeShift_or_of_pairwise` reduce `EvenPartSeparating` to nonvanishing of the real Fourier coefficients `logMassRe M α ν` on the finite family `{e_i} ∪ {e_i + e_j : i ≠ j}` (`FiniteCertificate`), giving [`gramDefect_neg_of_finiteCertificate`](../Theaetetus/LogMassFourier.lean#L433-L437 "lean:Theaetetus.gramDefect_neg_of_finiteCertificate") and the block-splitting obstruction [`not_finiteCertificate_of_split`](../Theaetetus/LogMassFourier.lean#L425-L428 "lean:Theaetetus.not_finiteCertificate_of_split").
- **Cluster expansion ([`Theaetetus/ClusterExpansion.lean`](../Theaetetus/ClusterExpansion.lean), [`Theaetetus/ClusterCoefficient.lean`](../Theaetetus/ClusterCoefficient.lean)).** Factoring out the zero dual mode gives `gramMass = zeroMode · (1 + residual)` with `|residual| ≤ totalWeight → 0` as `α → 0⁺` (`tendsto_totalWeight_nhdsGT_zero`). When `totalWeight < 1`, the `K`-term truncated logarithm gives an explicit coefficient error bound `‖logMassCoeff M α ν − clusterPartial M α K ν‖ ≤ W^{K+1} / (1 − W)` ([`norm_logMassCoeff_sub_clusterPartial_le`](../Theaetetus/ClusterCoefficient.lean#L473-L477 "lean:Theaetetus.norm_logMassCoeff_sub_clusterPartial_le"), second-order form `norm_logMassCoeff_sub_second_order_le`).

Coprime two-grid equality characterization and the shifted Gaussian mass maximum principle (together with diagonal log-convexity and all-rank curvature duality) are independently verified via [`Headline.curvature_duality_and_two_grid_rigidity`](../comparator/Solution.lean#L148-L164 "lean:Headline.curvature_duality_and_two_grid_rigidity").

### Open Frontier: Coprime Equality Classification

Open is the **equality classification** for arbitrary positive-rank lattices: whether `D_{L,s}(q, q′) = 0` iff `q ∣ q′ ∨ q′ ∣ q` for scalar dilations (note that on arbitrary non-scalar sublattices, orthogonal splitting can produce zero defect off chains, as in `defect_evenFst_evenSnd`). Completing this equality route independent of higher-rank log-convexity requires proving analytic nonvanishing of `FiniteCertificate` (or `TwoGridReflection` impossibility) on orthogonally indecomposable forms, then descending split forms via `QuadLatticeAction.orthSum_defect_eq_zero_iff`. Empirical Arb-certified rigidity checks and the log-mass Fourier falsification gate are recorded in [reconnaissance.md](reconnaissance.md).
