module

public import Separatrix.Borel.Algebra
public import Separatrix.Borel.Regularity

/-!
# The series `Ŷ` in the ring `CZ`

* `YZ M = Σ_j z^j Σ_n Ŷ^{[n]}_{(j)} e^{inθ}`: the series `Ŷ` of (12.2) as an element of `CZ`.
* `coeff_coeff_DZ_YZ`, `coeff_coeff_DZ_DZ_YZ`: `D` multiplies the mode `n` by `n - s`.
* `QZ M = ½ (D²Ŷ Ŷ - 2 (DŶ)² + Ŷ D²Ŷ)` and `QZ_apply`: on `(0, 1]` its coefficients are the
  functions `Q̂^{[n]}_{(j)}` of (1.10).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

/-! ## Coefficients in `CU` and `CM` -/

theorem intCast_CU (n : ℤ) : (n : CU) = Unitization.inl (n : ℝ) := by
  rw [← map_intCast (algebraMap ℝ CU) n, Unitization.algebraMap_eq_inl]

theorem mulLin_zero (n : ℝ) : mulLin n 0 = 0 := by
  ext s
  simp [mulLin_apply]

theorem dU_inr (n : ℤ) (F : ConvFn) : dU n (F : CU) = ((mulLin (n : ℝ) F : ConvFn) : CU) := by
  rw [dU, intCast_CU, Unitization.inl_mul_inr, sU, Unitization.snd_inr, ← Unitization.inr_sub]
  rfl

theorem snd_sub' (x y : CU) : (x - y).snd = x.snd - y.snd := rfl

theorem finsupp_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ℤ →₀ CU) (n : ℤ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n :=
  map_sum (Finsupp.applyAddHom n) f S

theorem snd_finset_sum {ι : Type*} (S : Finset ι) (f : ι → CU) :
    (∑ i ∈ S, f i).snd = ∑ i ∈ S, (f i).snd := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Unitization.snd_add, ih]

theorem coeff_dM (x : CM) (n : ℤ) : (dM x).coeff n = dU n (x.coeff n) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [dM_zero, dU_zero]
  | add x y hx hy =>
    rw [dM_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, dU_add]
  | single m c =>
    rw [dM_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rfl
    · rw [dU_zero]

/-- The coefficient of the mode `n` of a product, when the modes of the first factor lie in
`S`. -/
theorem coeff_mul_of_support (x y : CM) (n : ℤ) (S : Finset ℤ)
    (hS : ∀ m ∉ S, x.coeff m = 0) :
    (x * y).coeff n = ∑ m ∈ S, x.coeff m * y.coeff (n - m) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ (m₁ : ℤ) (r₁ : CU),
      (y.coeff.sum fun m₂ r₂ => if m₁ + m₂ = n then r₁ * r₂ else 0) = r₁ * y.coeff (n - m₁) := by
    intro m₁ r₁
    rw [Finsupp.sum, Finset.sum_eq_single (n - m₁)]
    · simp
    · intro b _ hb
      simp only [show ¬(m₁ + b = n) by omega, ↓reduceIte]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h]
      simp
  simp only [hinner]
  refine Finsupp.sum_of_support_subset x.coeff (fun m hm => ?_) _ (fun m _ => by simp)
  by_contra h
  exact (Finsupp.mem_support_iff.mp hm) (hS m h)

/-- The coefficient of `z^j e^{inθ}` of a product, when the modes of the first factor up to the
order `j` lie in `S`. -/
theorem coeff_coeff_mul (A B : CZ) (j : ℕ) (n : ℤ) (S : Finset ℤ)
    (hA : ∀ i ≤ j, ∀ m ∉ S, (coeff i A).coeff m = 0) :
    (coeff j (A * B)).coeff n
      = ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ S,
          (coeff p.1 A).coeff m * (coeff p.2 B).coeff (n - m) := by
  classical
  rw [coeff_mul, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  exact coeff_mul_of_support _ _ n S (hA p.1 (by omega))

/-! ## The series `Ŷ` -/

theorem evens_mono {a b : ℕ} (h : a ≤ b) : evens a ⊆ evens b := by
  intro n hn
  simp only [evens, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  have h' : (a : ℤ) ≤ b := by exact_mod_cast h
  exact ⟨⟨by linarith [hn.1.1], by linarith [hn.1.2]⟩, hn.2⟩

theorem YF_eq_zero_of_notMem (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : n ∉ evens (j * M.deg)) :
    YF M j n = 0 := by
  by_cases he : Even n
  · have hlt : ((j * M.deg : ℕ) : ℤ) < |n| := by
      by_contra h
      apply hn
      simp only [evens, Finset.mem_filter, Finset.mem_Icc]
      rw [not_lt, abs_le] at h
      exact ⟨h, he⟩
    ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [YF_apply M j he hs, coe_zero, Pi.zero_apply, Yhat_eq_zero_of_deg_lt M j n hlt s]
    · rw [(YF M j n).eq_zero hs, coe_zero, Pi.zero_apply]
  · exact YF_odd M j he

theorem YF_zero_order (M : TrigPoly) (n : ℤ) : YF M 0 n = 0 := by
  by_cases he : Even n
  · ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [YF_apply M 0 he hs, Yhat_zero, coe_zero, Pi.zero_apply]
    · rw [(YF M 0 n).eq_zero hs, coe_zero, Pi.zero_apply]
  · exact YF_odd M 0 he

/-- The coefficient of `z^j` of `Ŷ`: `Σ_n Ŷ^{[n]}_{(j)} e^{inθ}` over even `n` with `|n| ≤ j d`. -/
def YM (M : TrigPoly) (j : ℕ) : CM :=
  ∑ n ∈ evens (j * M.deg), AddMonoidAlgebra.single n ((YF M j n : ConvFn) : CU)

/-- The series `Ŷ = Σ_j z^j Σ_n Ŷ^{[n]}_{(j)} e^{inθ}` of (12.2), as an element of `CZ`. -/
def YZ (M : TrigPoly) : CZ := PowerSeries.mk (YM M)

theorem coeff_YM (M : TrigPoly) (j : ℕ) (n : ℤ) :
    (YM M j).coeff n = ((YF M j n : ConvFn) : CU) := by
  classical
  rw [YM, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [YF_eq_zero_of_notMem M j h, Unitization.inr_zero]

theorem coeff_coeff_YZ (M : TrigPoly) (j : ℕ) (n : ℤ) :
    (coeff j (YZ M)).coeff n = ((YF M j n : ConvFn) : CU) := by
  rw [YZ, coeff_mk, coeff_YM]

theorem YM_zero (M : TrigPoly) : YM M 0 = 0 := by
  simp [YM, YF_zero_order]

theorem constantCoeff_YZ (M : TrigPoly) : constantCoeff (YZ M) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, YZ, coeff_mk, YM_zero]

theorem coeff_DZ (F : CZ) (j : ℕ) : coeff j (DZ F) = dM (coeff j F) := coeff_derivPS DM F j

theorem coeff_coeff_DZ_YZ (M : TrigPoly) (j : ℕ) (n : ℤ) :
    (coeff j (DZ (YZ M))).coeff n = ((mulLin (n : ℝ) (YF M j n) : ConvFn) : CU) := by
  rw [coeff_DZ, coeff_dM, coeff_coeff_YZ, dU_inr]

theorem coeff_coeff_DZ_DZ_YZ (M : TrigPoly) (j : ℕ) (n : ℤ) :
    (coeff j (DZ (DZ (YZ M)))).coeff n
      = ((mulLin (n : ℝ) (mulLin (n : ℝ) (YF M j n)) : ConvFn) : CU) := by
  rw [coeff_DZ, coeff_dM, coeff_coeff_DZ_YZ, dU_inr]

theorem YF_eq_zero_of_le (M : TrigPoly) {i j : ℕ} (hij : i ≤ j) {m : ℤ}
    (hm : m ∉ evens (j * M.deg)) : YF M i m = 0 :=
  YF_eq_zero_of_notMem M i fun h => hm (evens_mono (Nat.mul_le_mul_right _ hij) h)

/-! ## The function `Q̂` -/

/-- `Q̂ = ½ (D²Ŷ Ŷ - 2 (DŶ)² + Ŷ D²Ŷ)`. By `QZ_apply` its coefficients are the functions (1.10). -/
def QZ (M : TrigPoly) : CZ :=
  (1 / 2 : ℝ) • (DZ (DZ (YZ M)) * YZ M - (2 : ℝ) • (DZ (YZ M) * DZ (YZ M))
    + YZ M * DZ (DZ (YZ M)))

/-- The function of the mode `n` of the coefficient of `z^j` of `Q̂`, written through `kernelCombo`.
-/
theorem snd_coeff_coeff_QZ (M : TrigPoly) (j : ℕ) (n : ℤ) :
    ((coeff j (QZ M)).coeff n).snd = (1 / 2 : ℝ) • ∑ p ∈ Finset.antidiagonal j,
      ∑ m ∈ evens (j * M.deg),
        kernelCombo (m : ℝ) ((n - m : ℤ) : ℝ) (YF M p.1 m) (YF M p.2 (n - m)) := by
  classical
  set S := evens (j * M.deg)
  have hY : ∀ i ≤ j, ∀ m ∉ S, (coeff i (YZ M)).coeff m = 0 := by
    intro i hi m hm
    rw [coeff_coeff_YZ, YF_eq_zero_of_le M hi hm, Unitization.inr_zero]
  have hDY : ∀ i ≤ j, ∀ m ∉ S, (coeff i (DZ (YZ M))).coeff m = 0 := by
    intro i hi m hm
    rw [coeff_coeff_DZ_YZ, YF_eq_zero_of_le M hi hm, mulLin_zero, Unitization.inr_zero]
  have hDDY : ∀ i ≤ j, ∀ m ∉ S, (coeff i (DZ (DZ (YZ M)))).coeff m = 0 := by
    intro i hi m hm
    rw [coeff_coeff_DZ_DZ_YZ, YF_eq_zero_of_le M hi hm, mulLin_zero, mulLin_zero,
      Unitization.inr_zero]
  simp only [QZ, coeff_smul, map_add, map_sub, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.sub_apply, Unitization.snd_smul, Unitization.snd_add,
    snd_sub']
  rw [coeff_coeff_mul _ _ j n S hDDY, coeff_coeff_mul _ _ j n S hDY,
    coeff_coeff_mul _ _ j n S hY]
  simp only [coeff_coeff_YZ, coeff_coeff_DZ_YZ, coeff_coeff_DZ_DZ_YZ, ← Unitization.inr_mul,
    snd_finset_sum, Unitization.snd_inr, kernelCombo, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.smul_sum]

/-- On `(0, 1]` the coefficients of `QZ` are the functions `Q̂^{[n]}_{(j)}` of (1.10). -/
theorem QZ_apply (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : Even n) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : ((coeff j (QZ M)).coeff n).snd t = Qhat M j n t := by
  classical
  rw [snd_coeff_coeff_QZ, coe_smul, Pi.smul_apply, smul_eq_mul, ConvFn.sum_apply, Qhat_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (∑ m ∈ evens (j * M.deg),
      kernelCombo (m : ℝ) ((n - m : ℤ) : ℝ) (YF M a m) (YF M b (n - m))) t)]
  congr 1
  -- the terms with `j₁ = 0` and `j₁ = j` vanish
  rw [← Finset.sum_subset (s₁ := Finset.Ioo 0 j) (s₂ := Finset.range j.succ)
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hk; omega))
    (fun k hk hk' => ?_)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ConvFn.sum_apply]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hme : Even m := (Finset.mem_filter.mp hm).2
    exact (kernel_integral (fun s hs => YF_apply M k hme hs)
      (fun s hs => YF_apply M (j - k) (hn.sub hme) hs) (m : ℝ) ((n - m : ℤ) : ℝ) ht).symm
  · have hk0 : k = 0 ∨ k = j := by
      have h1 := Finset.mem_range.mp hk
      have h2 : ¬(0 < k ∧ k < j) := fun h => hk' (Finset.mem_Ioo.mpr h)
      omega
    rw [ConvFn.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases hk0 with rfl | rfl
    · simp [kernelCombo, YF_zero_order, mulLin_zero]
    · simp [kernelCombo, YF_zero_order, mulLin_zero]

end Separatrix.Borel
