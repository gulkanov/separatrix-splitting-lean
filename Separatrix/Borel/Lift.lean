module

public import Separatrix.Borel.Newton

/-!
# The integrated equation in the ring `CZ`

`newton_CZ`: `D²Ŷ = z M e₀ + e₀ (2 DŶ + Q̂)` in `CZ`. Here `e₀` (`e0Z`) is the constant function
`1` on `(0, 1]` in the mode `0` and the order `0`, and `M = Σ_n M̂_n e^{inθ}` (`MZ`; its
coefficients multiply `δ`). Coefficient by coefficient this is `Yhat_integrated`
(`newton_convFn`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

theorem fst_sub' (x y : CU) : (x - y).fst = x.fst - y.fst := rfl

theorem fst_finset_sum {ι : Type*} (S : Finset ι) (f : ι → CU) :
    (∑ i ∈ S, f i).fst = ∑ i ∈ S, (f i).fst := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Unitization.fst_add, ih]

theorem coeff_coeff_YZ_eq_zero (M : TrigPoly) {i j : ℕ} (hi : i ≤ j) {m : ℤ}
    (hm : m ∉ evens (j * M.deg)) : (coeff i (YZ M)).coeff m = 0 := by
  rw [coeff_coeff_YZ, YF_eq_zero_of_le M hi hm, Unitization.inr_zero]

theorem coeff_coeff_DZ_YZ_eq_zero (M : TrigPoly) {i j : ℕ} (hi : i ≤ j) {m : ℤ}
    (hm : m ∉ evens (j * M.deg)) : (coeff i (DZ (YZ M))).coeff m = 0 := by
  rw [coeff_coeff_DZ_YZ, YF_eq_zero_of_le M hi hm, mulLin_zero, Unitization.inr_zero]

theorem coeff_coeff_DZ_DZ_YZ_eq_zero (M : TrigPoly) {i j : ℕ} (hi : i ≤ j) {m : ℤ}
    (hm : m ∉ evens (j * M.deg)) : (coeff i (DZ (DZ (YZ M)))).coeff m = 0 := by
  rw [coeff_coeff_DZ_DZ_YZ, YF_eq_zero_of_le M hi hm, mulLin_zero, mulLin_zero,
    Unitization.inr_zero]

/-- The coefficients of `QZ` have no `δ`-part. -/
theorem fst_coeff_coeff_QZ (M : TrigPoly) (j : ℕ) (n : ℤ) : ((coeff j (QZ M)).coeff n).fst = 0 := by
  classical
  simp only [QZ, coeff_smul, map_add, map_sub, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.sub_apply, Unitization.fst_smul, Unitization.fst_add, fst_sub']
  rw [coeff_coeff_mul _ _ j n (evens (j * M.deg)) fun i hi m hm =>
      coeff_coeff_DZ_DZ_YZ_eq_zero M hi hm,
    coeff_coeff_mul _ _ j n (evens (j * M.deg)) fun i hi m hm =>
      coeff_coeff_DZ_YZ_eq_zero M hi hm,
    coeff_coeff_mul _ _ j n (evens (j * M.deg)) fun i hi m hm =>
      coeff_coeff_YZ_eq_zero M hi hm]
  simp [coeff_coeff_YZ, coeff_coeff_DZ_YZ, coeff_coeff_DZ_DZ_YZ, fst_finset_sum]

theorem coeff_coeff_QZ (M : TrigPoly) (j : ℕ) (n : ℤ) :
    (coeff j (QZ M)).coeff n = (((coeff j (QZ M)).coeff n).snd : CU) := by
  ext
  · rw [fst_coeff_coeff_QZ, Unitization.fst_inr]
  · rw [Unitization.snd_inr]

/-- In odd modes the coefficients of `QZ` vanish. -/
theorem snd_coeff_coeff_QZ_odd (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : ¬Even n) :
    ((coeff j (QZ M)).coeff n).snd = 0 := by
  rw [snd_coeff_coeff_QZ]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun m hm => ?_)
  have hme : Even m := (Finset.mem_filter.mp hm).2
  have hnm : ¬Even (n - m) := fun h => hn (by simpa using h.add hme)
  rw [YF_odd M p.2 hnm]
  simp [kernelCombo, mulLin_zero]

/-- In the order `0` the coefficients of `QZ` vanish. -/
theorem snd_coeff_coeff_QZ_zero (M : TrigPoly) (n : ℤ) : ((coeff 0 (QZ M)).coeff n).snd = 0 := by
  rw [snd_coeff_coeff_QZ]
  simp [kernelCombo, YF_zero_order, mulLin_zero]

/-! ## The constant `e₀` and the background `M` -/

/-- The constant function `1` on `(0, 1]`, in the mode `0` and the order `0`. -/
def e0Z : CZ := PowerSeries.C (AddMonoidAlgebra.single 0 ((powF 0 : ConvFn) : CU))

/-- `M = Σ_n M̂_n e^{inθ}` as an element of `CM`; the coefficients multiply `δ`. -/
def MZ (M : TrigPoly) : CM :=
  ∑ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg, AddMonoidAlgebra.single n (algebraMap ℝ CU (M.coeff n))

theorem coeff_MZ (M : TrigPoly) (n : ℤ) : (MZ M).coeff n = algebraMap ℝ CU (M.coeff n) := by
  classical
  rw [MZ, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have hlt : (M.deg : ℤ) < |n| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · rw [abs_of_neg (by omega)]
        omega
      · rw [abs_of_pos (by omega)]
        omega
    rw [M.coeff_eq_zero n hlt, map_zero]

theorem powF_zero_mul_apply (G : ConvFn) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (powF 0 * G) s = ∫ t in (0 : ℝ)..s, G t := by
  rw [mul_comm, mul_apply_eq_conv (φ := G) (ψ := fun _ => 1) (fun t _ => rfl)
    (fun t ht => by rw [powF_apply_of_mem 0 ht, pow_zero]) hs, conv]
  simp only [mul_one]

/-! ## The equation -/

/-- The integrated equation in `ConvFn`, for the coefficient of `z^j e^{inθ}`. -/
theorem newton_convFn (M : TrigPoly) (hM0 : M.MeanZero) (hMπ : M.PeriodPi) (j : ℕ) (n : ℤ) :
    mulLin (n : ℝ) (mulLin (n : ℝ) (YF M j n))
      = (if j = 1 then M.coeff n • powF 0 else 0)
        + powF 0 * ((2 : ℝ) • mulLin (n : ℝ) (YF M j n) + ((coeff j (QZ M)).coeff n).snd) := by
  ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · by_cases he : Even n
    · rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [snd_coeff_coeff_QZ_zero]
        simp [YF_zero_order, mulLin_zero]
      · rw [mulLin_apply, mulLin_apply, YF_apply M j he hs, coe_add, Pi.add_apply,
          powF_zero_mul_apply _ hs]
        rw [← mul_assoc, ← sq, Yhat_integrated M hM0 hj he hs]
        congr 1
        · split_ifs
          · rw [coe_smul, Pi.smul_apply, powF_apply_of_mem 0 hs, pow_zero, smul_eq_mul, mul_one]
          · rfl
        · refine intervalIntegral.integral_congr_ae
            (Filter.Eventually.of_forall fun t ht => ?_)
          rw [uIoc_of_le hs.1.le] at ht
          have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs.2⟩
          rw [coe_add, Pi.add_apply, coe_smul, Pi.smul_apply, smul_eq_mul, mulLin_apply,
            YF_apply M j he ht1, QZ_apply M j he ht1]
          ring
    · have hodd : M.coeff n = 0 := hMπ n (Int.not_even_iff_odd.mp he)
      simp [YF_odd M j he, mulLin_zero, snd_coeff_coeff_QZ_odd M j he, hodd]
  · rw [(mulLin (n : ℝ) (mulLin (n : ℝ) (YF M j n))).eq_zero hs]
    exact ((((if j = 1 then M.coeff n • powF 0 else 0)
      + powF 0 * ((2 : ℝ) • mulLin (n : ℝ) (YF M j n) + ((coeff j (QZ M)).coeff n).snd)) :
        ConvFn).eq_zero hs).symm

/-- **The integrated equation** `D²Ŷ = z M e₀ + e₀ (2 DŶ + Q̂)` in `CZ`. -/
theorem newton_CZ (M : TrigPoly) (hM0 : M.MeanZero) (hMπ : M.PeriodPi) :
    DZ (DZ (YZ M)) = X * C (MZ M) * e0Z + e0Z * ((2 : ℝ) • DZ (YZ M) + QZ M) := by
  ext j : 1
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  rw [coeff_coeff_DZ_DZ_YZ, newton_convFn M hM0 hMπ j n, e0Z, mul_assoc, ← map_mul,
    map_add, coeff_C_mul]
  -- the term with `X`
  have hX : (coeff j (X * C (MZ M * AddMonoidAlgebra.single 0 ((powF 0 : ConvFn) : CU)))).coeff n
      = ((if j = 1 then M.coeff n • powF 0 else 0 : ConvFn) : CU) := by
    rcases j with _ | j
    · simp
    · rw [coeff_succ_X_mul, coeff_C]
      split_ifs with h1 h2 h2
      · rw [mul_comm, AddMonoidAlgebra.coeff_single_zero_mul, coeff_MZ,
          Unitization.algebraMap_eq_inl, Unitization.inr_mul_inl]
      · omega
      · omega
      · simp
  -- the term with `e₀`
  have hE : (AddMonoidAlgebra.single 0 ((powF 0 : ConvFn) : CU)
        * coeff j ((2 : ℝ) • DZ (YZ M) + QZ M)).coeff n
      = ((powF 0 * ((2 : ℝ) • mulLin (n : ℝ) (YF M j n) + ((coeff j (QZ M)).coeff n).snd) :
          ConvFn) : CU) := by
    rw [AddMonoidAlgebra.coeff_single_zero_mul, map_add, coeff_smul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_coeff_DZ_YZ]
    ext
    · simp [Unitization.fst_mul, fst_coeff_coeff_QZ]
    · simp [Unitization.snd_mul, fst_coeff_coeff_QZ]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hX, hE, Unitization.inr_add]

end Separatrix.Borel
