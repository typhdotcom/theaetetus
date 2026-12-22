import Theaetetus
import comparator.Solution
import VersoBlueprint.Informal.Block
import VersoBlueprint.Realizations.Authoring
import VersoBlueprint.Realizations.Capture

open Lean Elab Command Informal
open Verso.Genre Verso.Genre.Manual

set_option verso.blueprint.project "theaetetus"
set_option verso.blueprint.policies "[{\"kind\":\"formalization\",\"sourceOrigin\":\"theaetetus\",\"targetOrigin\":\"theaetetus\",\"sourceFormat\":\"verso\",\"targetFormat\":\"lean\"}]"
set_option maxHeartbeats 8000000

run_cmd liftCoreM do
  Realizations.Authoring.configureProject `theaetetus

#docs (Manual) theaetetusDoc "The arithmetic of coupled resolutions" :=
:::::::
:::theorem "defect_and_duality" (lean := "Theaetetus.IncidenceGraph.crossRatio_law, Theaetetus.IncidenceGraph.h1ReductionCRT, Theaetetus.neg_defect_eq_log_assoc, Theaetetus.defect_neg_of_incomparable, Theaetetus.defect_eq_zero_iff, Theaetetus.fieldDefect_dual_of_log_reflect, Theaetetus.gramTheta_dual, Theaetetus.gramDefect_dual, Theaetetus.QuadLatticeAction.defect_dual, Theaetetus.QuadLatticeAction.orthSum_defect, Theaetetus.thetaGraph_towerDefect_neg")
On any finite multigraph's cohomology lattice `H¹(G; ℤ)`, the residue-complexity
defect equals the four-term logarithmic cross-ratio of scaled Boltzmann sums
while CRT identifies the `lcm`-resolution with the fiber product. At rank one,
the defect is strictly negative off divisibility chains and zero on chains, and
in every rank multivariate Poisson summation annihilates affine log weights to
reflect `D_{L,s}(q, q′)` onto `D_{L*, π²/(lcm²·s)}(q/g, q′/g)` while orthogonal
sums add defects.
:::

:::theorem "log_convexity_and_curvature" (lean := "Theaetetus.theta_logDeriv_dual, Theaetetus.thetaDeriv_pi, Theaetetus.theta_fluctuation_large, Theaetetus.theta_logDeriv_strictMonoOn, Theaetetus.theta_rect_strict, Theaetetus.theta_sq_lt, Theaetetus.diagTheta_rect_strict, Theaetetus.gramMeanEnergy_dual, Theaetetus.gramCurvature_dual, Theaetetus.QuadLatticeAction.logCurvature_pos_of_ge_pi, Headline.theta_log_convex_and_gram_defect") (uses := "defect_and_duality")
At rank one, the Gibbs derivative bridge, functional equation, and large-coupling
fluctuation inequality `α·Var(E) > ⟨E⟩` (`α ≥ π`) give global strict monotonicity
of `α·θ′(α)/θ(α)` and the Faulhuber–Steinerberger strict rectangle inequality
`θ(a²t)·θ(b²t) < θ(t)·θ((ab)²t)` for all `a, b > 1`. Positive diagonal forms
inherit strict log-convexity in every rank, and in general rank thermodynamic
curvature reflects as `H_L″(u) = H_{L*}″(2 log π − u)`, reducing strict
log-convexity to `β ≥ π` on `(L, L*)`.
:::

:::theorem "correlation_and_rigidity" (lean := "Theaetetus.gramMass_mul_eq_inner, Theaetetus.sum_sq_parityVector, Theaetetus.gramMass_sq_mul_sq_le, Theaetetus.gramDefect_nonpos, Theaetetus.QuadLatticeAction.defect_nonpos, Theaetetus.gramDefect_eq_zero_iff_twoGridReflection, Theaetetus.twoGridReflection_iff_alias, Theaetetus.gramMass_eq_gramMass_zero_iff, Theaetetus.gramDefect_neg_of_paritySeparating, Theaetetus.gramDefect_neg_of_evenPartSeparating, Theaetetus.gramDefect_neg_of_finiteCertificate, Theaetetus.not_finiteCertificate_of_split, Theaetetus.norm_logMassCoeff_sub_clusterPartial_le, Headline.curvature_duality_and_two_grid_rigidity") (uses := "defect_and_duality")
The parity feature vector ports the Regev–Stephens-Davidowitz correlation
inequality into `D_L(q, q′) ≤ 0` for every positive-definite lattice action.
Equality at a coprime pair is equivalent to two-grid parity reflection
(`TwoGridReflection`), to CRT alias-sum invariance, and is ruled out by
`ParitySeparating`, `EvenPartSeparating`, or nonvanishing of the finite torus
Fourier certificate `{e_i} ∪ {e_i + e_j}` of `log gramMass`, whose coefficients
are approximated to `O(W^{K+1}/(1 - W))` by the sparse-dual cluster expansion.
:::

:::theorem "partition_tower_and_peeling" (lean := "Theaetetus.PartitionTower.defect_forall_eq_zero_iff, Theaetetus.PartitionTower.tendsto_defect_row_sub_succ, Theaetetus.PartitionTower.hasSum_peel_layers, Theaetetus.PartitionTower.tendsto_peel_Z, Theaetetus.PartitionTower.iInter_range_peelEmbed, Theaetetus.IncidenceGraph.towerDefect_forall_eq_zero_iff, Theaetetus.posDef_of_dominant, Theaetetus.QuadraticAction.partFn_mem_box_Icc, Theaetetus.QuadraticAction.energy_shell_ncard_le, Headline.spectral_peeling_and_sublattice_index") (uses := "defect_and_duality")
On any abstract `PartitionTower`, the defect matrix vanishes identically iff
only the modal sector exists, a single fixed-scale defect matrix recovers
`log Z(m²)` via `D(m, km + 1) − D(k + 1, k + 2)`, and recursive spectral
peeling extracts every energy level and multiplicity exhaustively
(`∑ Nₙ e^{-β λₙ} = Z(β) − 1` for `β ≥ 1`). For Gram forms, row dominance,
geometric tails, and box confinements certify coercivity, truncation error,
and shell counts.
:::

:::theorem "kernel_chambers_and_metric" (lean := "Theaetetus.pairing_pos, Theaetetus.tendsto_pairing, Theaetetus.pairing_cnd_large, Theaetetus.pairing_not_cnd_small, Theaetetus.deficit_psd_implies_cnd, Theaetetus.deficit_not_psd, Theaetetus.cnd_not_psd, Theaetetus.isCNDOn_pairing_iff, Theaetetus.isCNDOn_pairing_iff_chain_of_one_mem, Theaetetus.resMetricSpace, Theaetetus.pairing_eq_resDist_sub, Headline.kernel_chambers_and_star_obstruction") (uses := "defect_and_duality, correlation_and_rigidity")
The rank-one prime pairing `⟨p, q⟩ = −D_s(p, q)` is dimension-free CND for every
`s ≥ 1` and fails CND at small `s` on every set of three or more primes, while
the star obstruction shows `sup_P s_PSD(P) = ∞` and refutes CND ⇒ deficit-PSD at
every `s ≥ 1`. Via `Descent`, the normalized field `−log Z(q²s)` equips positive
resolutions with a metric space `resMetricSpace` whose base-span difference
recovers the prime pairing.
:::

:::theorem "higher_interaction_and_sublattices" (lean := "Theaetetus.fieldDefect_eq_defect, Theaetetus.defectFam_logField_eq_telescope, Theaetetus.defectFam_theta_neg, Theaetetus.QuadLatticeAction.defectFam_nonpos, Theaetetus.mixedDiff_two_three_five, Theaetetus.defect3_theta_235_neg, Theaetetus.defect3_diamond_pos, Theaetetus.not_realizable_diamondHom, Theaetetus.tendsto_defect_subField, Theaetetus.tendsto_defect3_subField, Headline.higher_interaction_diamond_and_coset_sign") (uses := "defect_and_duality, correlation_and_rigidity")
Over the distributive divisibility carrier, `Descent`'s corrected higher-order
defect telescopes into pairwise defects on coprime families (explaining the raw
`(2, 3, 5)` sign change while keeping `D₃ < 0`). On the non-distributive lattice
of finite-index subgroups of `ℤᵈ`, pairwise defects vanish as `s → 0⁺` while
`D₃,s(A, B, C) → log [(A + B) ∩ C : (A ∩ C) + (B ∩ C)]`, witnessed at positive
scale by the index-two `M₃` diamond (`D₃ = 2 log(θ(2s)/θ(4s)) > 0`, outside
`Descent`'s finite Gibbs realizable class).
:::

:::theorem "coset_and_siegel_separation" (lean := "Theaetetus.gramMass_dual, Theaetetus.cosetDefect_dual, Theaetetus.cosetDefect_odd_pos, Theaetetus.classPairs_ncard_eq_of_isometry, Theaetetus.schiemann_not_isometric, Theaetetus.schiemann_siegelSet_ne, Theaetetus.frame_card_le, Theaetetus.e8sq_class_card_le, Theaetetus.d16plus_frame, Theaetetus.e8sq_not_isometric_d16plus, Theaetetus.e8sq_d16plus_siegel_ne, Theaetetus.evenQuadsEquivOfSiegel, Headline.coset_and_frame_separation") (uses := "defect_and_duality")
Shifted and mod-2 coset defects reflect class by class onto character-twisted
dual Boltzmann sums while losing sign definiteness off the zero class
(`cosetDefect_odd_pos`). Mod-2 residue invariants separate theta-equivalent
pairs invisible to scalar defects: Schiemann's quaternary pair (`det = 1729`)
splits by class-pair count (`10` vs `18` at energy `12`, hence distinct degree-2
Siegel representation sets), and `E8 ⊕ E8` vs `D16⁺` splits by energy-4 frame
capacity (`≤ 16` vs `32`, hence distinct degree-17 Siegel representation sets),
while even quadruples are formalized as degree-4 Siegel data.
:::
:::::::
