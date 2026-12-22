# Kernel Chambers, Resolution Metric, and Sublattice Interaction

This guide covers the rank-one prime pairing CND chambers and star obstruction, the [`Descent`](https://github.com/typhdotcom/descent)-bridged resolution metric `resMetricSpace`, coprime telescoping on distributive divisibility carriers, and irreducible order-three interaction on non-distributive sublattice lattices via the Gaussian `M₃` diamond and distributivity-index limit.

## Prime Pairing Chambers and the Star Obstruction

<!-- finding:kernel_chambers_and_metric -->

The rank-one prime pairing `⟨p, q⟩ = −D_s(p, q)` is dimension-free CND for every
`s ≥ 1` and fails CND at small `s` on every set of three or more primes, while
the star obstruction shows `sup_P s_PSD(P) = ∞` and refutes CND ⇒ deficit-PSD at
every `s ≥ 1`. Via `Descent`, the normalized field `−log Z(q²s)` equips positive
resolutions with a metric space `resMetricSpace` whose base-span difference
recovers the prime pairing.

<!-- /finding -->

At rank one, set `⟨p, q⟩_s := −D_s(p, q)` (`pairing s p q`) and define the saturation deficit `B_s(p, q) := log θ(s) − ⟨p, q⟩_s` (`deficit s p q`).

- **Bounds and saturation.** [`pairing_pos`](../Theaetetus/Pairing.lean#L60-L61 "lean:Theaetetus.pairing_pos") proves `⟨p, q⟩_s > 0` for distinct primes, `pairing_lt_base` bounds it strictly below `log θ(s)`, and [`tendsto_pairing`](../Theaetetus/Pairing.lean#L166-L169 "lean:Theaetetus.tendsto_pairing") shows saturation at `log θ(s)` along coprime pairs at infinity. At deep small scales, `tendsto_exp_mul_pairing` establishes `exp(t) · ⟨p, q⟩_t → 2`.
- **Two CND chambers.** On zero-sum weights, `quadFormOn_pairing_eq` isolates the Hankel second difference minus diagonal thermodynamic curvature. [`pairing_cnd_large`](../Theaetetus/Flattening.lean#L236-L238 "lean:Theaetetus.pairing_cnd_large") proves `IsCNDOn (pairing s) P` for every finite prime set `P` whenever `s ≥ 1` (dimension-free), whereas [`pairing_not_cnd_small`](../Theaetetus/SmallScale.lean#L165-L168 "lean:Theaetetus.pairing_not_cnd_small") proves CND fails as `s → 0⁺` for every set of three or more primes (via `pairing_dominates_small`).
- **Star obstruction and CND ⇏ PSD.** On zero-sum weights `quadFormOn_deficit_eq_neg` yields [`deficit_psd_implies_cnd`](../Theaetetus/StarObstruction.lean#L72-L73 "lean:Theaetetus.deficit_psd_implies_cnd"). In the converse direction, `{2, q₁, …, qₙ}` with large satellites approaches a star matrix whose smallest eigenvalue turns negative once `n > (log θ(s) / log θ(4s))²`, proving [`deficit_not_psd`](../Theaetetus/StarObstruction.lean#L165-L167 "lean:Theaetetus.deficit_not_psd") for every `s > 0` (`sup_P s_PSD(P) = ∞`) and [`cnd_not_psd`](../Theaetetus/StarObstruction.lean#L387-L389 "lean:Theaetetus.cnd_not_psd") at every `s ≥ 1`. Both CND chambers and the star obstruction are independently verified via [`Headline.kernel_chambers_and_star_obstruction`](../comparator/Solution.lean#L175-L187 "lean:Headline.kernel_chambers_and_star_obstruction").
- **Bridge to `Descent` and the resolution metric.** [`Theaetetus/DefinitenessBridge.lean`](../Theaetetus/DefinitenessBridge.lean) identifies `pairing` on any positive sample with `Descent.defectMatrix` of `resField theta s` (`pairingMatrix_eq_defectMatrix`, [`isCNDOn_pairing_iff`](../Theaetetus/DefinitenessBridge.lean#L65-L69 "lean:Theaetetus.isCNDOn_pairing_iff")). Including `1` forces a divisibility chain ([`isCNDOn_pairing_iff_chain_of_one_mem`](../Theaetetus/DefinitenessBridge.lean#L101-L103 "lean:Theaetetus.isCNDOn_pairing_iff_chain_of_one_mem")), so `{1, p, q}` is never CND (`not_isCNDOn_pairing_one_prime_prime`). In [`Theaetetus/ResolutionMetric.lean`](../Theaetetus/ResolutionMetric.lean), `QuadLatticeAction.defect_nonpos` places `resField` in `Descent`'s submodular chamber (`submodular_resField`), making the join kernel `d_s(q, q′) = log(Z(q²s) Z(q′²s) / Z(lcm²s)²)` a `MetricSpace` on `Descent.Arith` for every nontrivial lattice action ([`resMetricSpace`](../Theaetetus/ResolutionMetric.lean#L281-L282 "lean:Theaetetus.resMetricSpace")), with `⟨p, q⟩_s = d_s(1, pq) − d_s(p, q)` ([`pairing_eq_resDist_sub`](../Theaetetus/ResolutionMetric.lean#L296-L300 "lean:Theaetetus.pairing_eq_resDist_sub")).

## Higher Interaction and the Sublattice Distributivity-Index Law

<!-- finding:higher_interaction_and_sublattices -->

Over the distributive divisibility carrier, `Descent`'s corrected higher-order
defect telescopes into pairwise defects on coprime families (explaining the raw
`(2, 3, 5)` sign change while keeping `D₃ < 0`). On the non-distributive lattice
of finite-index subgroups of `ℤᵈ`, pairwise defects vanish as `s → 0⁺` while
`D₃,s(A, B, C) → log [(A + B) ∩ C : (A ∩ C) + (B ∩ C)]`, witnessed at positive
scale by the index-two `M₃` diamond (`D₃ = 2 log(θ(2s)/θ(4s)) > 0`, outside
`Descent`'s finite Gibbs realizable class).

<!-- /finding -->

[`Theaetetus/HigherInteraction.lean`](../Theaetetus/HigherInteraction.lean) connects `fieldDefect` to `Descent.defect` ([`fieldDefect_eq_defect`](../Theaetetus/HigherInteraction.lean#L84-L87 "lean:Theaetetus.fieldDefect_eq_defect")) on the distributive divisibility carrier `Descent.Arith`:

- **Coprime telescope.** Because divisibility is distributive and coprimality is disjointness, `Descent`'s inclusion–exclusion higher-order defect telescopes to pairwise defects ([`defectFam_logField_eq_telescope`](../Theaetetus/HigherInteraction.lean#L231-L235 "lean:Theaetetus.defectFam_logField_eq_telescope"), permutation-invariant by `telescope_eq_of_perm`). Hence every corrected order `k ≥ 2` is strictly negative at rank one ([`defectFam_theta_neg`](../Theaetetus/HigherInteraction.lean#L272-L276 "lean:Theaetetus.defectFam_theta_neg")) and nonpositive for every `QuadLatticeAction` ([`QuadLatticeAction.defectFam_nonpos`](../Theaetetus/HigherInteraction.lean#L313-L317 "lean:Theaetetus.QuadLatticeAction.defectFam_nonpos")).
- **Raw cube decomposition.** `mixedDiff_triple_of_pairwiseCoprime` proves `raw(a, b, c) = D(a, c) + D(b, c) − D(ab, c)`, specializing at `(2, 3, 5)` to [`mixedDiff_two_three_five`](../Theaetetus/HigherInteraction.lean#L404-L408 "lean:Theaetetus.mixedDiff_two_three_five"): the observed sign change of the raw `(2, 3, 5)` difference is a balance of three negative pairwise defects, whereas the corrected observable satisfies [`defect3_theta_235_neg`](../Theaetetus/HigherInteraction.lean#L417-L419 "lean:Theaetetus.defect3_theta_235_neg") (`D₃ < 0` at every scale).

Irreducible order-three interaction appears on non-distributive carriers:

- **The Gaussian `M₃` diamond ([`Theaetetus/SublatticeDiamond.lean`](../Theaetetus/SublatticeDiamond.lean)).** The five sublattices `2ℤ² ≤ {a even}, {b even}, {a + b even} ≤ ℤ²` embed `Descent.Diamond` faithfully into `AddSubgroup (ℤ × ℤ)` (`diamondHom`, `diamondSub_injective`). Every pairwise defect is nonpositive (`defect_diamondHom_nonpos`; the coordinate pair has defect `0`, the other two share the strict midpoint defect), while the order-three defect is strictly positive at every scale:

  ```
  D₃ = 2 log(θ(2s) / θ(4s)) > 0,   D₃ → log 2 as s → 0⁺
  ```

  (`defect3_diamond_eq`, [`defect3_diamond_pos`](../Theaetetus/SublatticeDiamond.lean#L630-L631 "lean:Theaetetus.defect3_diamond_pos"), `tendsto_defect3_diamond`). This places the Gaussian diamond outside `Descent`'s finite Gibbs realizable class (`not_canonicalDatumRealizable_diamondHom`, [`not_realizable_diamondHom`](../Theaetetus/SublatticeDiamond.lean#L823-L824 "lean:Theaetetus.not_realizable_diamondHom"), `not_realizable_neg_diamondHom`).

- **General distributivity-index law ([`Theaetetus/GramAsymptotics.lean`](../Theaetetus/GramAsymptotics.lean), [`Theaetetus/FiniteIndex.lean`](../Theaetetus/FiniteIndex.lean), [`Theaetetus/SublatticeAsymptotics.lean`](../Theaetetus/SublatticeAsymptotics.lean)).** For any finite-index subgroups `A, B, C ≤ ℤᵈ` priced by `subField s H = log(∑_{v ∈ H} exp(-s ‖v‖²))`, covolume multiplicativity forces every pairwise defect to vanish at the small-scale boundary ([`tendsto_defect_subField`](../Theaetetus/SublatticeAsymptotics.lean#L100-L103 "lean:Theaetetus.tendsto_defect_subField")), while `defect3_recurrence` leaves the Gaussian mass gap across the distributivity-defect interval `[V, U]` (`V = (A ∩ C) + (B ∩ C)`, `U = (A + B) ∩ C`):

  ```
  D₃,s(A, B, C) → log [U : V]   as s → 0⁺
  ```

  ([`tendsto_defect3_subField`](../Theaetetus/SublatticeAsymptotics.lean#L143-L147 "lean:Theaetetus.tendsto_defect3_subField")).

Coprime higher-order negativity and the Gaussian `M₃` diamond's positive `D₃` and non-realizability (together with the odd-coset sign flip) are independently verified via [`Headline.higher_interaction_diamond_and_coset_sign`](../comparator/Solution.lean#L263-L278 "lean:Headline.higher_interaction_diamond_and_coset_sign"), while the general sublattice boundary limits are verified via [`Headline.spectral_peeling_and_sublattice_index`](../comparator/Solution.lean#L205-L223 "lean:Headline.spectral_peeling_and_sublattice_index").

### Open Frontier: Phase Geometry, Sublattice Carriers, and Realizability

- **Phase geometry:** For a fixed finite prime set `P`, are `{s : pairing s CND on P}` and `{s : deficit s PSD on P}` single upper intervals? Promoting the measured star-obstruction rate `s_PSD ≈ (log n)/6 + n^{-1/6}/3` (see [reconnaissance.md](reconnaissance.md)) to explicit bounds is open.
- **Sublattice carrier boundary:** Extending `tendsto_defect3_subField` from the euclidean form on `ℤᵈ` to arbitrary positive-definite ambient forms, rank loss / infinite index, positive-scale equality mechanisms, and lattice duality remains open.
- **Realizability:** Which abstract defect hierarchies, mixed Hessians, and deficit remainders `F(min(p, q)) − F(pq)` (after subtracting the canonical survival-vector PSD component `F(max(p, q))`) are realizable by lattice theta functions under the saturation normalization `K(q) → 0`?
