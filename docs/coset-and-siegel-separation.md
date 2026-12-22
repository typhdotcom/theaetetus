# Coset Duality and Siegel-Degree Separation

This guide covers character-twisted Poisson reflection of shifted and mod-2 coset defects, the loss of sign definiteness off the zero coset, and formal mod-2 separation of theta-equivalent lattice pairs invisible to scalar defects — Schiemann's quaternary pair (`det = 1729`) in Siegel degree 2 and `E8 ⊕ E8` vs `D16⁺` in Siegel degree 17 — together with the degree-4 characterization of even quadruples.

<!-- finding:coset_and_siegel_separation -->

Shifted and mod-2 coset defects reflect class by class onto character-twisted
dual Boltzmann sums while losing sign definiteness off the zero class
(`cosetDefect_odd_pos`). Mod-2 residue invariants separate theta-equivalent
pairs invisible to scalar defects: Schiemann's quaternary pair (`det = 1729`)
splits by class-pair count (`10` vs `18` at energy `12`, hence distinct degree-2
Siegel representation sets), and `E8 ⊕ E8` vs `D16⁺` splits by energy-4 frame
capacity (`≤ 16` vs `32`, hence distinct degree-17 Siegel representation sets),
while even quadruples are formalized as degree-4 Siegel data.

<!-- /finding -->

Scalar defect data cannot distinguish theta-equivalent lattices: by the recovery and spectral peeling theorems, the all-scale scalar defect field has exact theta-equivalence as its kernel. Refining the Boltzmann sum to residue classes in `L ⧸ qL` reaches strictly deeper — into higher-degree Siegel theta data.

## Coset Duality and Loss of Classwise Sign

- **Character-twisted Poisson reflection ([`Theaetetus/CosetDuality.lean`](../Theaetetus/CosetDuality.lean)).** Poisson summation sends `gramMass M α y` to the character-twisted dual sum `twistTheta M⁻¹ y (π² / α) = ∑_m cos(2π⟨m, y⟩) exp(-(π² / α) mᵀ M⁻¹ m)` with the standard affine log weight ([`gramMass_dual`](../Theaetetus/CosetDuality.lean#L56-L60 "lean:Theaetetus.gramMass_dual"), `twistTheta_pos`). Consequently, shifted defects reflect shift for shift (`shiftDefect_dual`) and mod-2 coset defects reflect class by class onto the twisted dual field at scale `π² / (4 lcm² s)` ([`cosetDefect_dual`](../Theaetetus/CosetDuality.lean#L175-L180 "lean:Theaetetus.cosetDefect_dual")). Adelically, `cosetMass` is the local `S = {∞, 2}` theta function and `cosetDefect_dual` is the Tate functional equation read through the cross-ratio.
- **No sign off the zero class ([`Theaetetus/CosetSign.lean`](../Theaetetus/CosetSign.lean)).** While the full lattice defect is always nonpositive (`gramDefect_nonpos`), a class lacking the zero vector need not be: for the odd class `1 + 2ℤ` at rank one, `two_exp_le_oddMass` and `oddMass_le_four_exp` yield [`cosetDefect_odd_pos`](../Theaetetus/CosetSign.lean#L115-L116 "lean:Theaetetus.cosetDefect_odd_pos"), proving the `(2, 3)` defect at `s = 1` is strictly positive.

## Formal Separation of Theta-Equivalent Pairs

- **Schiemann's quaternary pair ([`Theaetetus/CosetSeparation.lean`](../Theaetetus/CosetSeparation.lean), [`Theaetetus/SiegelDegree.lean`](../Theaetetus/SiegelDegree.lean)).** For any integral Gram matrix `G`, the count of **class pairs** at energy `m` (ordered pairs of distinct energy-`m` vectors congruent mod `2`) is an integral isometry invariant ([`classPairs_ncard_eq_of_isometry`](../Theaetetus/CosetSeparation.lean#L59-L63 "lean:Theaetetus.classPairs_ncard_eq_of_isometry")). On Schiemann's determinant-`1729` matrices `schiemannA` and `schiemannB`, certified box checks over `[-3, 3]⁴` give ten energy-`12` vectors each (`schiemannA_shell`, `schiemannB_shell`) with `10` vs `18` class pairs (`schiemannA_classPairs_ncard`, `schiemannB_classPairs_ncard`), proving [`schiemann_not_isometric`](../Theaetetus/CosetSeparation.lean#L289-L291 "lean:Theaetetus.schiemann_not_isometric"). Identifying class pairs with the disjoint union over `t ≠ 0` of representation sets of `!![m, -t; -t, t]` (`classPairsEquivSigma`) shows equal degree-2 representation numbers force equal class-pair counts (`classPairs_ncard_eq_of_siegelSet`), proving [`schiemann_siegelSet_ne`](../Theaetetus/SiegelDegree.lean#L213-L214 "lean:Theaetetus.schiemann_siegelSet_ne").
- **`E8 ⊕ E8` vs `D16⁺` ([`Theaetetus/FrameSeparation.lean`](../Theaetetus/FrameSeparation.lean), [`Theaetetus/SiegelTuples.lean`](../Theaetetus/SiegelTuples.lean)).** In any even positive integral form, energy-`4` vectors congruent mod `2` are equal, opposite, or orthogonal (`pairing_of_congr_four`), capping any mod-2 class at `2n` vectors ([`frame_card_le`](../Theaetetus/FrameSeparation.lean#L162-L165 "lean:Theaetetus.frame_card_le")). On `E8 ⊕ E8` (certified positive via an `LDLᵀ` sum-of-squares identity `energyE8_sos`), block splitting sharpens the cap to `16` ([`e8sq_class_card_le`](../Theaetetus/FrameSeparation.lean#L413-L414 "lean:Theaetetus.e8sq_class_card_le")), whereas `D16⁺` exhibits the 32-vector frame `±2e_i` in one class ([`d16plus_frame`](../Theaetetus/FrameSeparation.lean#L548-L550 "lean:Theaetetus.d16plus_frame")), proving [`e8sq_not_isometric_d16plus`](../Theaetetus/FrameSeparation.lean#L558-L560 "lean:Theaetetus.e8sq_not_isometric_d16plus"). In general degree `k + 1`, injective `(k + 1)`-tuples in one class are determined by a Gram predicate (`classTuplesEquivPred`, `classTuplesEquivOfSiegel`), giving [`e8sq_d16plus_siegel_ne`](../Theaetetus/SiegelTuples.lean#L395-L396 "lean:Theaetetus.e8sq_d16plus_siegel_ne") in degree `17`.
- **Degree-four even quadruples ([`Theaetetus/EvenSums.lean`](../Theaetetus/EvenSums.lean)).** Quadruples of energy-`m` vectors summing into `2ℤⁿ` correspond to a Gram predicate on `(u₀, u₁, u₂, w)` with `u₃ = 2w − u₀ − u₁ − u₂` (`evenQuadsEquivPred`), so equal degree-4 representation numbers induce a bijection on even quadruples ([`evenQuadsEquivOfSiegel`](../Theaetetus/EvenSums.lean#L114-L117 "lean:Theaetetus.evenQuadsEquivOfSiegel")).

Both non-isometry and Siegel-degree separations are independently verified via [`Headline.coset_and_frame_separation`](../comparator/Solution.lean#L313-L323 "lean:Headline.coset_and_frame_separation"), and the positive odd-coset defect is verified via [`Headline.higher_interaction_diamond_and_coset_sign`](../comparator/Solution.lean#L263-L278 "lean:Headline.higher_interaction_diamond_and_coset_sign").

## Explicit Nonclaims and Open Frontier

- **Not formalized in Lean:** Equality of the degree-1 theta series of Schiemann's pair (`AS1`, `AS2`) and of `E8 ⊕ E8` vs `D16⁺` (`E₄²`) is classical / verified numerically in [reconnaissance.md](reconnaissance.md), not proved in Lean.
- **Open (coset rigidity):** Does the full coset-mass family on `L ⧸ qL` (or a smaller family of characters) determine a positive-definite quadratic lattice up to integral isometry — or what equivalence relation does it determine on graph carriers? Numerically, `E8 ⊕ E8` and `D16⁺` already split at degree 4 (both via mod-2 `D4` / even-quadruple counts and mod-3 `A4` counts), and 104 Conway–Sloane pairs plus all 12 theta-equal pairs found in rank-4/5 genus surveys split at degree 2; see [reconnaissance.md](reconnaissance.md).
