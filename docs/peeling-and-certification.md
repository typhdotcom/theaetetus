# Partition Towers, Spectral Peeling, and Certification

This guide covers the abstract `PartitionTower` interface behind zero-defect classification, the fixed-scale defect recovery formula, exhaustive recursive spectral peeling of every energy level and multiplicity from recovered partition samples, and the coercivity, geometric tail, and shell-count certification chain for explicit Gram matrices.

<!-- finding:partition_tower_and_peeling -->

On any abstract `PartitionTower`, the defect matrix vanishes identically iff
only the modal sector exists, a single fixed-scale defect matrix recovers
`log Z(m²)` via `D(m, km + 1) − D(k + 1, k + 2)`, and recursive spectral
peeling extracts every energy level and multiplicity exhaustively
(`∑ Nₙ e^{-β λₙ} = Z(β) − 1` for `β ≥ 1`). For Gram forms, row dominance,
geometric tails, and box confinements certify coercivity, truncation error,
and shell counts.

<!-- /finding -->

## Abstract Partition Towers and Recovery

[`Theaetetus/PartitionTower.lean`](../Theaetetus/PartitionTower.lean) isolates the minimal three-field structure behind zero-defect classification and spectral recovery: a sector type `Λ` with a modal sector `modal : Λ` of energy `0`, strictly positive energy `E k > 0` for `k ≠ modal`, and summable Boltzmann weight `∑' k, exp(-E k)`. Rank-one theta (`thetaTower`), graph carriers (`IncidenceGraph.toPartitionTower`), and all positive-definite lattice actions (`QuadLatticeAction.toPartitionTower`) instantiate this interface.

- **Zero-defect classification.** `PartitionTower.tendsto_Z_atTop` shows `Z(β) → 1` as `β → ∞`, so `D(n + 1, n + 2) → −log Z(1)` (`PartitionTower.tendsto_defect_succ`) and a nontrivial tower is eventually strictly negative (`PartitionTower.eventually_defect_neg`). Hence [`PartitionTower.defect_forall_eq_zero_iff`](../Theaetetus/PartitionTower.lean#L319-L321 "lean:Theaetetus.PartitionTower.defect_forall_eq_zero_iff") proves `D ≡ 0` iff `∀ k, k = modal` (on graphs, iff `H¹(G; ℤ)` is trivial: [`IncidenceGraph.towerDefect_forall_eq_zero_iff`](../Theaetetus/Classification.lean#L208-L210 "lean:Theaetetus.IncidenceGraph.towerDefect_forall_eq_zero_iff")).

- **Fixed-matrix recovery formula.** From a single fixed-scale defect matrix,

  ```
  D(m, km + 1) − D(k + 1, k + 2) → log Z(m²)   as k → ∞
  ```

  ([`PartitionTower.tendsto_defect_row_sub_succ`](../Theaetetus/PartitionTower.lean#L295-L298 "lean:Theaetetus.PartitionTower.tendsto_defect_row_sub_succ"); rank one: `tendsto_defect_recovery`).

## Spectral Peeling and Exhaustion

[`Theaetetus/Peeling.lean`](../Theaetetus/Peeling.lean) proves that the sample sequence `(Z(m²))_{m ≥ 1}` recovered from one fixed-scale defect matrix determines the entire positive spectrum with multiplicities:

- **First layer.** Summability implies local finiteness (`PartitionTower.finite_energy_le`), so the least positive energy `λ₁` and its multiplicity `N₁` are attained and extracted from `Z(m²)` (`PartitionTower.tendsto_leastEnergy_sample`, `PartitionTower.tendsto_leastEnergyMult_sample`).

- **Recursive peeling.** Removing the `λ₁` shell yields `T.residual` with `T.residual.Z β = T.Z β − N₁ exp(-β λ₁)` (`PartitionTower.residual_Z`) and strictly larger least energy (`PartitionTower.leastEnergy_lt_residual`). Iterating gives `T.peel n` with strictly increasing energies (`PartitionTower.peel_leastEnergy_strictMono`) recoverable sequentially from the original `Z(m²)` samples (`PartitionTower.tendsto_peel_leastEnergy_sample`, `PartitionTower.tendsto_peel_leastEnergyMult_sample`).

- **Exhaustion.** Every nonmodal sector is eventually peeled (`PartitionTower.exists_notMem_range_peelEmbed`), only the modal sector remains in `⋂ n, range (peelEmbed n)` ([`PartitionTower.iInter_range_peelEmbed`](../Theaetetus/Peeling.lean#L528-L529 "lean:Theaetetus.PartitionTower.iInter_range_peelEmbed")), the residual tail vanishes ([`PartitionTower.tendsto_peel_Z`](../Theaetetus/Peeling.lean#L545-L546 "lean:Theaetetus.PartitionTower.tendsto_peel_Z")), and the layers sum to the full excess:

  ```
  ∑' n, Nₙ exp(-β λₙ) = Z(β) − 1   for all β ≥ 1
  ```

  ([`PartitionTower.hasSum_peel_layers`](../Theaetetus/Peeling.lean#L585-L588 "lean:Theaetetus.PartitionTower.hasSum_peel_layers"), `PartitionTower.tsum_peel_layers`).

The partition-tower classification, recovery formula, and spectral peeling exhaustion (together with the sublattice boundary laws) are independently verified via [`Headline.spectral_peeling_and_sublattice_index`](../comparator/Solution.lean#L205-L223 "lean:Headline.spectral_peeling_and_sublattice_index").

## Certified Coercivity, Tails, and Shell Counts

For explicit Gram calculations ([`Theaetetus/Certification.lean`](../Theaetetus/Certification.lean), [`Theaetetus/Tails.lean`](../Theaetetus/Tails.lean), [`Theaetetus/Shells.lean`](../Theaetetus/Shells.lean)):

- **Spectral bounds.** Coercivity constants match extremal eigenvalues (`Matrix.IsHermitian.mul_sum_sq_le_quadForm_iff`, `Matrix.IsHermitian.quadForm_le_mul_sum_sq_iff`), row dominance certifies positive definiteness and eigenvalue brackets ([`posDef_of_dominant`](../Theaetetus/Certification.lean#L376-L378 "lean:Theaetetus.posDef_of_dominant"), `le_eigenvalues_of_dominant`, `eigenvalues_le_of_dominant`), and single vector evaluations witness strict bounds (`Matrix.IsHermitian.exists_eigenvalues_lt`, `Matrix.IsHermitian.exists_lt_eigenvalues`).
- **Boltzmann and moment tails.** Product weights factorize (`QuadraticAction.tsum_finPi_prod`), scalar tails are geometrically dominated (`theta_tail_le`), box truncation errors are enclosed explicitly (`QuadraticAction.tail_le`, [`QuadraticAction.partFn_mem_box_Icc`](../Theaetetus/Tails.lean#L373-L383 "lean:Theaetetus.QuadraticAction.partFn_mem_box_Icc")), and polynomial energy moments are bounded at half coupling (`QuadraticAction.moment_tail_le`).
- **Shell counts.** Coercivity confines energy sublevels `E(k) ≤ R` to finite boxes `|k_i| ≤ N` with at most `(2N + 1)^r` points (`QuadraticAction.abs_le_of_energy_le`, `QuadraticAction.energy_sublevel_ncard_le`, [`QuadraticAction.energy_shell_ncard_le`](../Theaetetus/Shells.lean#L92-L96 "lean:Theaetetus.QuadraticAction.energy_shell_ncard_le")).

### Open Frontier: Sparse Spectral Rigidity

Because the fixed-scale recovery formula plus spectral peeling determine `Z(β)` for all `β ≥ 1` (hence the full theta series, whose kernel is exact theta-equivalence), both the all-scale defect field and a single fixed-`s` defect matrix are settled at the scalar level. What remains open is **sparse rigidity**: whether a single infinite prime row of a fixed-`s` defect matrix already determines the spectrum, and what minimal finite entry sets suffice inside a fixed-rank normalized model class.
