import Theaetetus

namespace Headline

open Filter Topology Matrix Theaetetus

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t a b ht ha hb
    exact Theaetetus.theta_rect_strict ht ha hb
  · intro s hs q q'
    exact Theaetetus.defect_eq_zero_iff hs
  · intro d M hM s hs q q' hq hq'
    exact Theaetetus.gramDefect_dual hM hs hq hq'
  · intro d M hM s hs q q' hq hq'
    exact Theaetetus.gramDefect_nonpos hM hs hq hq'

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr c hc t a b ht ha hb
    exact Theaetetus.diagTheta_rect_strict hr hc ht ha hb
  · intro d M hM α hα
    exact Theaetetus.gramCurvature_dual hM hα
  · intro d M hM s hs a b ha hb hco
    exact Theaetetus.gramDefect_eq_zero_iff_twoGridReflection hM hs ha hb hco
  · intro d M hM α hα x
    exact Theaetetus.gramMass_eq_gramMass_zero_iff hM hα x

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
  refine ⟨?_, ?_, ?_⟩
  · intro s hs P hprime c hc
    exact Theaetetus.pairing_cnd_large hs hprime c hc
  · intro P hprime hcard
    obtain ⟨ε, hε, hnot⟩ := Theaetetus.pairing_not_cnd_small P hprime hcard
    refine ⟨ε, hε, fun s hs0 hsε => ?_⟩
    have hn := hnot s hs0 hsε
    unfold Theaetetus.IsCNDOn Theaetetus.quadFormOn at hn
    push Not at hn
    exact hn
  · intro s hs
    obtain ⟨P, hprime, hcnd, hnpsd⟩ := Theaetetus.cnd_not_psd hs
    refine ⟨P, hprime, fun c hc => hcnd c hc, ?_⟩
    unfold Theaetetus.IsPSDOn Theaetetus.quadFormOn at hnpsd
    push Not at hnpsd
    exact hnpsd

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
  refine ⟨?_, ?_⟩
  · intro Λ modal E hE0 hEpos hsum
    let T : Theaetetus.PartitionTower :=
      { Λ := Λ
        E := E
        E_zero := ⟨modal, hE0⟩
        E_nonneg := fun k => by
          by_cases hk : k = modal
          · rw [hk, hE0]
          · exact (hEpos k hk).le
        summable := hsum
        modal := modal
        E_modal := hE0
        E_pos := hEpos }
    have hdef : ∀ q q' : ℕ, fieldCrossRatio T.Z 1 q q' = T.defect q q' := fun q q' => by
      rw [T.defect_eq_fieldDefect]
      rfl
    have h1 : (∀ q q' : ℕ, q ≠ 0 → q' ≠ 0 → fieldCrossRatio T.Z 1 q q' = 0) ↔
        ∀ k : Λ, k = modal := by
      have := T.defect_forall_eq_zero_iff
      simpa only [← hdef] using this
    have h2 : ∀ m : ℕ, m ≠ 0 →
        Tendsto (fun k : ℕ =>
            fieldCrossRatio T.Z 1 m (k * m + 1) - fieldCrossRatio T.Z 1 (k + 1) (k + 2))
          atTop (𝓝 (Real.log (T.Z ((m : ℝ) ^ 2)))) := fun m hm => by
      have := T.tendsto_defect_row_sub_succ m hm
      simpa only [← hdef] using this
    have h3 : ∃ (lam : ℕ → ℝ) (mult : ℕ → ℕ),
        ∀ {β : ℝ}, 1 ≤ β →
          HasSum (fun n : ℕ => (mult n : ℝ) * Real.exp (-(β * lam n))) (T.Z β - 1) :=
      ⟨fun n => (T.peel n).leastEnergy, fun n => (T.peel n).leastEnergyMult,
        fun hβ => T.hasSum_peel_layers hβ⟩
    exact ⟨h1, h2, h3⟩
  · intro d A B C hA hB hC
    have hsub : ∀ s : ℝ, subLogMass (d := d) s = Theaetetus.subField s := fun _ => rfl
    simp only [hsub]
    exact ⟨Theaetetus.tendsto_defect_subField hA hB,
      Theaetetus.tendsto_defect3_subField hA hB hC⟩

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
  refine ⟨?_, ?_, ?_⟩
  · intro s hs d l hne hco hnt
    exact Theaetetus.defectFam_theta_neg hs hne hco hnt
  · intro s hs
    have he1 : evenFstSub = Theaetetus.evenFst := by ext v; rfl
    have he2 : evenSndSub = Theaetetus.evenSnd := by ext v; rfl
    have he3 : evenSumSub = Theaetetus.evenSum := by ext v; rfl
    have hlat : latLogMass s = Theaetetus.latField s := rfl
    rw [he1, he2, he3, hlat]
    refine ⟨Theaetetus.defect3_diamond_eq hs, Theaetetus.defect3_diamond_pos hs, ?_⟩
    intro φ hx hy hz
    have hφ : φ = Theaetetus.diamondHom := by
      ext p : 1
      cases p with
      | bot =>
        have hbot : (Descent.Diamond.bot : Descent.Diamond) = .x ⊓ .y := rfl
        rw [hbot, InfHomClass.map_inf, InfHomClass.map_inf, hx, hy]
        rfl
      | x => exact hx
      | y => exact hy
      | z => exact hz
      | top =>
        have htop : (Descent.Diamond.top : Descent.Diamond) = .x ⊔ .y := rfl
        rw [htop, SupHomClass.map_sup, SupHomClass.map_sup, hx, hy]
        rfl
    rw [hφ]
    exact ⟨Theaetetus.not_realizable_diamondHom hs,
      (Theaetetus.not_realizable_neg_diamondHom hs).2⟩
  · have hodd : Theaetetus.cosetMass (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![1] = oddCosetSum :=
      funext Theaetetus.cosetMass_one_one
    have hpos := Theaetetus.cosetDefect_odd_pos
    rw [hodd] at hpos
    exact hpos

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
  refine ⟨Theaetetus.schiemann_not_isometric, ?_, Theaetetus.e8sq_not_isometric_d16plus, ?_⟩
  · exact Theaetetus.schiemann_siegelSet_ne
  · obtain ⟨T, hT⟩ := Theaetetus.e8sq_d16plus_siegel_ne
    refine ⟨T, ?_⟩
    have he8 : e8SumGram = Theaetetus.e8sq := rfl
    have hd16 : d16PlusGram = Theaetetus.d16plus := rfl
    have heq : ∀ (G : Matrix (Fin 16) (Fin 16) ℤ),
        repSet G T = Theaetetus.siegelSetK G T := fun G => by
      ext X
      constructor
      · intro h
        ext i j
        exact h i j
      · intro h i j
        exact congrFun (congrFun h i) j
    simpa only [heq, he8, hd16] using hT

end Headline
