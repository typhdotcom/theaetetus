import Descent.Core.Higher
import Descent.Core.Hierarchy
import Descent.Models.Arithmetic
import Descent.Models.Diamond
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Basic

/-!
# Comparator Challenge — Theaetetus

Six headline theorems of `Theaetetus` stated using only Mathlib and `Descent`,
with zero imports from `Theaetetus`:

1. `theta_log_convex_and_gram_defect`: strict refined log-convexity of `θ`
   (Faulhuber–Steinerberger), higher-rank Poisson duality of the Gram defect,
   all-rank nonpositivity (Regev–Stephens-Davidowitz), and rank-one divisibility
   detection.
2. `curvature_duality_and_two_grid_rigidity`: diagonal higher-rank strict
   log-convexity, all-rank thermodynamic curvature duality, coprime equality
   characterization by two-grid parity reflection, and the shifted Gaussian mass
   maximum principle.
3. `kernel_chambers_and_star_obstruction`: dimension-free large-scale CND
   (`s ≥ 1`), small-scale CND failure for any three primes, and the star
   obstruction separating CND from deficit-PSD at every `s ≥ 1`.
4. `spectral_peeling_and_sublattice_index`: abstract partition-tower zero-defect
   classification, recovery formula, and full spectral peeling exhaustion; plus
   the sublattice pairwise boundary vanishing and third-order distributivity-index
   law `D₃ → log [(A + B) ∩ C : (A ∩ C) + (B ∩ C)]`.
5. `higher_interaction_diamond_and_coset_sign`: strict negativity of coprime
   higher-order defects on the distributive divisibility lattice, positive
   order-three interaction and non-realizability of the Gaussian `M₃` diamond
   in `Descent`'s finite Gibbs class, and loss of sign definiteness off the zero
   mod-2 coset.
6. `coset_and_frame_separation`: non-isometry and degree-2 Siegel separation of
   Schiemann's quaternary pair (`det = 1729`), and non-isometry and degree-17
   Siegel separation of `E8 ⊕ E8` and `D16⁺`.
-/

namespace Headline

open Filter Topology Matrix

noncomputable def thetaSum (α : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-α * (k : ℝ) ^ 2)

noncomputable def gramSum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ,
    Real.exp (-α * ∑ i, ∑ j, M i j * (k i : ℝ) * (k j : ℝ))

noncomputable def shiftedGramSum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑' k : Fin d → ℤ,
    Real.exp (-α * ((x + fun i => (k i : ℝ)) ⬝ᵥ M.mulVec (x + fun i => (k i : ℝ))))

noncomputable def parityVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (z : Fin d → ℝ) (c : Fin d → ZMod 2) : ℝ :=
  shiftedGramSum M (2 * α) ((2 : ℝ)⁻¹ • (z + fun i => ((c i).val : ℝ)))

noncomputable def resShift {d : ℕ} (n : ℕ) (c : Fin d → ZMod n) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • (fun i => ((c i).val : ℝ))

noncomputable def gramMom {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (α : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ,
    (∑ i, ∑ j, M i j * (k i : ℝ) * (k j : ℝ)) ^ m *
      Real.exp (-α * ∑ i, ∑ j, M i j * (k i : ℝ) * (k j : ℝ))

noncomputable def gramCurv {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : ℝ :=
  let mean := gramMom M 1 α / gramSum M α
  let var := gramMom M 2 α / gramSum M α - mean ^ 2
  α ^ 2 * var - α * mean

noncomputable def fieldCrossRatio (Z : ℝ → ℝ) (s : ℝ) (q q' : ℕ) : ℝ :=
  (Real.log (Z ((q : ℝ) ^ 2 * s)) + Real.log (Z ((q' : ℝ) ^ 2 * s)))
    - (Real.log (Z ((Nat.gcd q q' : ℝ) ^ 2 * s))
      + Real.log (Z ((Nat.lcm q q' : ℝ) ^ 2 * s)))

noncomputable def primePairing (s : ℝ) (p q : ℕ) : ℝ :=
  -fieldCrossRatio thetaSum s p q

noncomputable def satDeficit (s : ℝ) (p q : ℕ) : ℝ :=
  Real.log (thetaSum s) - primePairing s p q

noncomputable def subLogMass {d : ℕ} (s : ℝ) :
    Descent.ContextField (AddSubgroup (Fin d → ℤ)) ℝ :=
  fun H => Real.log (∑' v : H, Real.exp (-s * ∑ k, (((v : Fin d → ℤ) k : ℤ) : ℝ) ^ 2))

noncomputable def thetaLogField (s : ℝ) : Descent.ContextField Descent.Arith ℝ :=
  fun a => Real.log (thetaSum (((Descent.Arith.num a : ℕ) : ℝ) ^ 2 * s))

def evenFstSub : AddSubgroup (ℤ × ℤ) where
  carrier := {v | Even v.1}
  zero_mem' := Even.zero
  add_mem' ha hb := Even.add ha hb
  neg_mem' ha := Even.neg ha

def evenSndSub : AddSubgroup (ℤ × ℤ) where
  carrier := {v | Even v.2}
  zero_mem' := Even.zero
  add_mem' ha hb := Even.add ha hb
  neg_mem' ha := Even.neg ha

def evenSumSub : AddSubgroup (ℤ × ℤ) where
  carrier := {v | Even (v.1 + v.2)}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    have h := Even.add ha hb
    show Even (a.1 + b.1 + (a.2 + b.2))
    rw [show a.1 + b.1 + (a.2 + b.2) = a.1 + a.2 + (b.1 + b.2) by ring]
    exact h
  neg_mem' := fun {a} ha => by
    have h := Even.neg ha
    show Even (-a.1 + -a.2)
    rw [show -a.1 + -a.2 = -(a.1 + a.2) by ring]
    exact h

noncomputable def latLogMass (s : ℝ) : Descent.ContextField (AddSubgroup (ℤ × ℤ)) ℝ :=
  fun H =>
    Real.log (∑' v : H, Real.exp (-s * (((v : ℤ × ℤ).1 : ℝ) ^ 2 + ((v : ℤ × ℤ).2 : ℝ) ^ 2)))

noncomputable def oddCosetSum (β : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(β * (2 * (k : ℝ) + 1) ^ 2))

def schiemannA : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 2, 0, 1; 2, 8, 3, 1; 0, 3, 10, 5; 1, 1, 5, 10]

def schiemannB : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 0, 1, 1; 0, 8, 1, -4; 1, 1, 8, 2; 1, -4, 2, 10]

def e8Cartan : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

def e8SumGram : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks e8Cartan 0 0 e8Cartan)

def d16PlusGram : Matrix (Fin 16) (Fin 16) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4]

def repSet {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin k) (Fin k) ℤ) :
    Set (Fin k → Fin n → ℤ) :=
  {X | ∀ i j, X i ⬝ᵥ G *ᵥ X j = T i j}

theorem theta_log_convex_and_gram_defect :
    (∀ {t a b : ℝ}, 0 < t → 1 < a → 1 < b →
      thetaSum (a ^ 2 * t) * thetaSum (b ^ 2 * t)
        < thetaSum t * thetaSum ((a * b) ^ 2 * t)) ∧
    (∀ {s : ℝ}, 0 < s → ∀ {q q' : ℕ},
      fieldCrossRatio thetaSum s q q' = 0 ↔ q ∣ q' ∨ q' ∣ q) ∧
    (∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, M.PosDef →
      ∀ {s : ℝ}, 0 < s → ∀ {q q' : ℕ}, 0 < q → 0 < q' →
        fieldCrossRatio (gramSum M) s q q'
          = fieldCrossRatio (gramSum M⁻¹)
              (Real.pi ^ 2 / ((Nat.lcm q q' : ℝ) ^ 2 * s))
              (q / Nat.gcd q q') (q' / Nat.gcd q q')) ∧
    (∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, M.PosDef →
      ∀ {s : ℝ}, 0 < s → ∀ {q q' : ℕ}, 0 < q → 0 < q' →
        fieldCrossRatio (gramSum M) s q q' ≤ 0) := by
  sorry

theorem curvature_duality_and_two_grid_rigidity :
    (∀ {r : ℕ}, r ≠ 0 → ∀ {c : Fin r → ℝ}, (∀ i, 0 < c i) →
      ∀ {t a b : ℝ}, 0 < t → 1 < a → 1 < b →
        (∏ i, thetaSum (c i * (a ^ 2 * t))) * (∏ i, thetaSum (c i * (b ^ 2 * t)))
          < (∏ i, thetaSum (c i * t)) * (∏ i, thetaSum (c i * ((a * b) ^ 2 * t)))) ∧
    (∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, M.PosDef →
      ∀ {α : ℝ}, 0 < α →
        gramCurv M α = gramCurv M⁻¹ (Real.pi ^ 2 / α)) ∧
    (∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, M.PosDef →
      ∀ {s : ℝ}, 0 < s → ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
        (fieldCrossRatio (gramSum M) s a b = 0 ↔
          ∀ (r : Fin d → ZMod b) (c : Fin d → ZMod a),
            parityVec M ((a : ℝ) ^ 2 * ((b : ℝ) ^ 2 * s)) (resShift b r + resShift a c)
              = parityVec M ((a : ℝ) ^ 2 * ((b : ℝ) ^ 2 * s)) (resShift b r - resShift a c))) ∧
    (∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, M.PosDef →
      ∀ {α : ℝ}, 0 < α → ∀ x : Fin d → ℝ,
        shiftedGramSum M α x = shiftedGramSum M α 0 ↔ ∃ k : Fin d → ℤ, x = fun i => (k i : ℝ)) := by
  sorry

theorem kernel_chambers_and_star_obstruction :
    (∀ {s : ℝ}, 1 ≤ s → ∀ {P : Finset ℕ}, (∀ p ∈ P, Nat.Prime p) →
      ∀ c : ℕ → ℝ, (∑ p ∈ P, c p) = 0 →
        ∑ p ∈ P, ∑ q ∈ P, c p * c q * primePairing s p q ≤ 0) ∧
    (∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → 3 ≤ P.card →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
        ∃ c : ℕ → ℝ, (∑ p ∈ P, c p) = 0 ∧
          0 < ∑ p ∈ P, ∑ q ∈ P, c p * c q * primePairing s p q) ∧
    (∀ {s : ℝ}, 1 ≤ s →
      ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
        (∀ c : ℕ → ℝ, (∑ p ∈ P, c p) = 0 →
          ∑ p ∈ P, ∑ q ∈ P, c p * c q * primePairing s p q ≤ 0) ∧
        ∃ c : ℕ → ℝ, ∑ p ∈ P, ∑ q ∈ P, c p * c q * satDeficit s p q < 0) := by
  sorry

theorem spectral_peeling_and_sublattice_index :
    (∀ (Λ : Type) (modal : Λ) (E : Λ → ℝ),
      E modal = 0 → (∀ k, k ≠ modal → 0 < E k) →
      Summable (fun k => Real.exp (-E k)) →
      let Z : ℝ → ℝ := fun β => ∑' k : Λ, Real.exp (-(β * E k))
      ((∀ q q' : ℕ, q ≠ 0 → q' ≠ 0 → fieldCrossRatio Z 1 q q' = 0) ↔
        ∀ k : Λ, k = modal) ∧
      (∀ m : ℕ, m ≠ 0 →
        Tendsto (fun k : ℕ =>
            fieldCrossRatio Z 1 m (k * m + 1) - fieldCrossRatio Z 1 (k + 1) (k + 2))
          atTop (𝓝 (Real.log (Z ((m : ℝ) ^ 2))))) ∧
      (∃ (lam : ℕ → ℝ) (mult : ℕ → ℕ),
        ∀ {β : ℝ}, 1 ≤ β →
          HasSum (fun n : ℕ => (mult n : ℝ) * Real.exp (-(β * lam n))) (Z β - 1))) ∧
    (∀ {d : ℕ} {A B C : AddSubgroup (Fin d → ℤ)},
      A.index ≠ 0 → B.index ≠ 0 → C.index ≠ 0 →
      Tendsto (fun s => Descent.defect (subLogMass s) A B) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun s => Descent.defect3 (subLogMass s) A B C) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log ((((A ⊓ C) ⊔ (B ⊓ C)).relIndex ((A ⊔ B) ⊓ C) : ℕ) : ℝ)))) := by
  sorry

theorem higher_interaction_diamond_and_coset_sign :
    (∀ {s : ℝ}, 0 < s → ∀ {d : ℕ+} {l : List ℕ+},
      l ≠ [] →
      (d :: l).Pairwise (fun x y : ℕ+ => Nat.Coprime (x : ℕ) (y : ℕ)) →
      (∀ x ∈ d :: l, 1 < (x : ℕ)) →
      Descent.defectFam (thetaLogField s) (Descent.Arith.of d)
        (l.map Descent.Arith.of) < 0) ∧
    (∀ {s : ℝ}, 0 < s →
      Descent.defect3 (latLogMass s) evenFstSub evenSndSub evenSumSub
        = 2 * Real.log (thetaSum (2 * s) / thetaSum (4 * s)) ∧
      0 < Descent.defect3 (latLogMass s) evenFstSub evenSndSub evenSumSub ∧
      (∀ φ : LatticeHom Descent.Diamond (AddSubgroup (ℤ × ℤ)),
        φ .x = evenSndSub → φ .y = evenFstSub → φ .z = evenSumSub →
        ¬ Descent.Realizable (latLogMass s ∘ φ) ∧
        ¬ Descent.Realizable (-(latLogMass s ∘ φ)))) ∧
    (0 < fieldCrossRatio oddCosetSum 1 2 3) := by
  sorry

theorem coset_and_frame_separation :
    (¬ ∃ U : GL (Fin 4) ℤ,
      (U : Matrix (Fin 4) (Fin 4) ℤ)ᵀ * schiemannA * (U : Matrix (Fin 4) (Fin 4) ℤ)
        = schiemannB) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℤ,
      IsEmpty (repSet schiemannA T ≃ repSet schiemannB T)) ∧
    (¬ ∃ U : GL (Fin 16) ℤ,
      (U : Matrix (Fin 16) (Fin 16) ℤ)ᵀ * e8SumGram * (U : Matrix (Fin 16) (Fin 16) ℤ)
        = d16PlusGram) ∧
    (∃ T : Matrix (Fin 17) (Fin 17) ℤ,
      IsEmpty (repSet e8SumGram T ≃ repSet d16PlusGram T)) := by
  sorry

end Headline
