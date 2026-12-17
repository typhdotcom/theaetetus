import Descent.Core.Higher
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Basic

/-!
# Comparator Challenge — Theaetetus

Four flagship theorems of `Theaetetus` stated using only Mathlib and
`Descent.Core.Higher`, with zero imports from `Theaetetus`:

1. `theta_log_convex_and_gram_defect`: strict refined log-convexity of `θ`
   (Faulhuber–Steinerberger), higher-rank Poisson duality of the Gram defect,
   all-rank nonpositivity (Regev–Stephens-Davidowitz), and rank-one divisibility
   detection.
2. `kernel_chambers_and_star_obstruction`: dimension-free large-scale CND
   (`s ≥ 1`), small-scale CND failure for any three primes, and the star
   obstruction separating CND from deficit-PSD at every `s ≥ 1`.
3. `spectral_peeling_and_sublattice_index`: abstract partition-tower zero-defect
   classification, recovery formula, and full spectral peeling exhaustion; plus
   the sublattice pairwise boundary vanishing and third-order distributivity-index
   law `D₃ → log [(A + B) ∩ C : (A ∩ C) + (B ∩ C)]`.
4. `coset_and_frame_separation`: non-isometry and degree-2 Siegel separation of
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
