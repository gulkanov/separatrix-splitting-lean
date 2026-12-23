module

public import Separatrix.Dynamics.CylOperatorA

/-!
# S4b. The modes of the solution operator

The Fourier coefficients `g_ℓ(y)` (`Gmode`) of the solution of `-i∂_y g + h⁻¹∂_θ g = f` on
`|y| ≤ Y`. Only the coefficients `f_ℓ(v) = c_ℓ(f(v, ·))`, `|v| ≤ Y`, enter.

* `s4_Gmode_eq`: the modes through one primitive.
* `s4_hasDerivWithinAt_Gmode`: **the equation of the modes** `g_ℓ' = (ℓ/h) g_ℓ + i f_ℓ` on the
  closed segment.
* `s4_norm_Gmode_le`: `|g_ℓ(y)| ≤ 2Y sup|f_ℓ|`.
* `s4_Gmode_congr`, `s4_Gmode_neg`: dependence on `f`, the reflection `(y, ℓ) ↦ (-y, -ℓ)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- A continuous factor times the coefficient `f_ℓ(v)` is integrable between any two points of the
segment. -/
theorem s4_intervalIntegrable {Y : ℝ} {f : ℝ → ℂ → ℂ} {ℓ : ℤ}
    (ha : ContinuousOn (fun v => fcoeff (f v) ℓ) (Icc (-Y) Y)) {k : ℝ → ℂ} (hk : Continuous k)
    {a b : ℝ} (hav : a ∈ Icc (-Y) Y) (hbv : b ∈ Icc (-Y) Y) :
    IntervalIntegrable (fun v => k v * fcoeff (f v) ℓ) volume a b :=
  ((hk.continuousOn.mul ha).mono (uIcc_subset_Icc hav hbv)).intervalIntegrable

/-- The modes through one primitive: `g_ℓ(y) = i e^{ℓy/h} (∫_0^y e^{-ℓv/h} f_ℓ(v) dv + C_ℓ)`. -/
theorem s4_Gmode_eq {h Y : ℝ} (hY : 0 < Y) {f : ℝ → ℂ → ℂ} {ℓ : ℤ}
    (ha : ContinuousOn (fun v => fcoeff (f v) ℓ) (Icc (-Y) Y)) :
    ∃ C : ℂ, ∀ y ∈ Icc (-Y) Y, Gmode h Y f ℓ y = I * cexp (ℓ * y / h)
      * ((∫ v in (0 : ℝ)..y, cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ) + C) := by
  have h0 : (0 : ℝ) ∈ Icc (-Y) Y := ⟨by linarith, hY.le⟩
  have hYm : Y ∈ Icc (-Y) Y := ⟨by linarith, le_rfl⟩
  have hYm' : -Y ∈ Icc (-Y) Y := ⟨le_rfl, by linarith⟩
  have hk : Continuous fun v : ℝ => cexp (-(ℓ * v / h)) := by fun_prop
  rcases lt_trichotomy ℓ 0 with hℓ | hℓ | hℓ
  · refine ⟨-∫ v in (0 : ℝ)..(-Y), cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ, fun y hy => ?_⟩
    rw [← sub_eq_add_neg, intervalIntegral.integral_interval_sub_left
      (s4_intervalIntegrable ha hk h0 hy) (s4_intervalIntegrable ha hk h0 hYm'), Gmode]
    simp only [hℓ.ne, not_lt.mpr hℓ.le, ite_false]
    rw [mul_assoc I (cexp _)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · refine ⟨0, fun y _ => ?_⟩
    subst hℓ
    simp [Gmode]
  · refine ⟨-∫ v in (0 : ℝ)..Y, cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ, fun y hy => ?_⟩
    have h1 := intervalIntegral.integral_interval_sub_left
      (s4_intervalIntegrable ha hk h0 hYm) (s4_intervalIntegrable ha hk h0 hy)
    have h2 : (∫ v in (0 : ℝ)..y, cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ)
        + -∫ v in (0 : ℝ)..Y, cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ
          = -∫ v in y..Y, cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ := by
      rw [← h1]
      ring
    rw [h2, Gmode]
    simp only [hℓ.ne', hℓ, ite_false, ite_true]
    rw [mul_neg, mul_assoc I (cexp _)]
    congr 2
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-- **The equation of the modes**: `g_ℓ' = (ℓ/h) g_ℓ + i f_ℓ` on the closed segment. -/
theorem s4_hasDerivWithinAt_Gmode {h Y : ℝ} (hY : 0 < Y) {f : ℝ → ℂ → ℂ} {ℓ : ℤ}
    (ha : ContinuousOn (fun v => fcoeff (f v) ℓ) (Icc (-Y) Y)) {y : ℝ} (hy : y ∈ Icc (-Y) Y) :
    HasDerivWithinAt (Gmode h Y f ℓ) (ℓ / h * Gmode h Y f ℓ y + I * fcoeff (f y) ℓ)
      (Icc (-Y) Y) y := by
  obtain ⟨C, hC⟩ := s4_Gmode_eq (h := h) hY ha
  have h0 : (0 : ℝ) ∈ Icc (-Y) Y := ⟨by linarith, hY.le⟩
  have hk : Continuous fun v : ℝ => cexp (-(ℓ * v / h)) := by fun_prop
  have hp : ContinuousOn (fun v : ℝ => cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ) (Icc (-Y) Y) :=
    hk.continuousOn.mul ha
  have : Fact (y ∈ Icc (-Y) Y) := ⟨hy⟩
  have h1 : HasDerivWithinAt (fun y => ∫ v in (0 : ℝ)..y, cexp (-(ℓ * v / h)) * fcoeff (f v) ℓ)
      (cexp (-(ℓ * y / h)) * fcoeff (f y) ℓ) (Icc (-Y) Y) y :=
    intervalIntegral.integral_hasDerivWithinAt_right (s4_intervalIntegrable ha hk h0 hy)
      (hp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y) (hp y hy)
  have h2 : HasDerivAt (fun y : ℝ => cexp (ℓ * y / h)) (cexp (ℓ * y / h) * (ℓ / h)) y := by
    have h3 : HasDerivAt (fun y : ℝ => (ℓ : ℂ) * y / h) (ℓ / h) y := by
      have h4 := ((hasDerivAt_id (y : ℂ)).const_mul (ℓ : ℂ)).div_const (h : ℂ)
      rw [mul_one] at h4
      exact h4.comp_ofReal
    exact h3.cexp
  have h5 := (h2.hasDerivWithinAt.const_mul I).mul (h1.add_const C)
  rw [hC y hy]
  refine (h5.congr_deriv ?_).congr hC (hC y hy)
  have h6 : cexp (ℓ * y / h) * cexp (-(ℓ * y / h)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (I * fcoeff (f y) ℓ) * h6

theorem s4_norm_cexp_le_one {ℓ : ℤ} {h y v : ℝ} (hh : 0 < h) (hℓ : 0 ≤ ℓ * (v - y)) :
    ‖cexp (-(ℓ * (v - y) / h))‖ ≤ 1 := by
  have h1 : -((ℓ : ℂ) * (v - y) / h) = ((-(ℓ * (v - y) / h) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  have h2 : 0 ≤ (ℓ : ℝ) * (v - y) / h := div_nonneg hℓ hh.le
  linarith

/-- `|g_ℓ(y)| ≤ 2Y sup|f_ℓ|`. -/
theorem s4_norm_Gmode_le {h Y M : ℝ} (hh : 0 < h) {f : ℝ → ℂ → ℂ} {ℓ : ℤ}
    (hM : ∀ v : ℝ, |v| ≤ Y → ‖fcoeff (f v) ℓ‖ ≤ M) {y : ℝ} (hy : |y| ≤ Y) :
    ‖Gmode h Y f ℓ y‖ ≤ 2 * Y * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans hy
  have hy' := abs_le.mp hy
  rcases lt_trichotomy ℓ 0 with hℓ | hℓ | hℓ
  · rw [Gmode]
    simp only [hℓ.ne, not_lt.mpr hℓ.le, ite_false]
    rw [norm_mul, Complex.norm_I, one_mul]
    have h1 : ∀ v ∈ uIoc (-Y) y, ‖cexp (ℓ * (y - v) / h) * fcoeff (f v) ℓ‖ ≤ M := by
      intro v hv
      rw [uIoc_of_le hy'.1] at hv
      have h2 : 0 ≤ (ℓ : ℝ) * (v - y) :=
        mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast hℓ.le) (by linarith [hv.2])
      have h3 : (ℓ : ℂ) * (y - v) / h = -(ℓ * (v - y) / h) := by ring
      rw [norm_mul, h3]
      calc _ ≤ 1 * M := mul_le_mul (s4_norm_cexp_le_one hh h2)
            (hM v (abs_le.mpr ⟨hv.1.le, hv.2.trans hy'.2⟩)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · subst hℓ
    rw [Gmode]
    simp only [ite_true]
    rw [norm_mul, Complex.norm_I, one_mul]
    have h1 : ∀ v ∈ uIoc 0 y, ‖fcoeff (f v) 0‖ ≤ M := by
      intro v hv
      refine hM v ?_
      have h2 := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hv)
      rw [sub_zero, sub_zero] at h2
      exact h2.trans hy
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
    rw [sub_zero]
    nlinarith
  · rw [Gmode]
    simp only [hℓ.ne', hℓ, ite_false, ite_true]
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    have h1 : ∀ v ∈ uIoc y Y, ‖cexp (-(ℓ * (v - y) / h)) * fcoeff (f v) ℓ‖ ≤ M := by
      intro v hv
      rw [uIoc_of_le hy'.2] at hv
      have h2 : 0 ≤ (ℓ : ℝ) * (v - y) :=
        mul_nonneg (by exact_mod_cast hℓ.le) (by linarith [hv.1])
      rw [norm_mul]
      calc _ ≤ 1 * M := mul_le_mul (s4_norm_cexp_le_one hh h2)
            (hM v (abs_le.mpr ⟨hy'.1.trans hv.1.le, hv.2⟩)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- The modes depend only on the coefficients on the segment. -/
theorem s4_Gmode_congr {h Y : ℝ} {f f' : ℝ → ℂ → ℂ} {ℓ : ℤ}
    (hff : ∀ v : ℝ, |v| ≤ Y → fcoeff (f v) ℓ = fcoeff (f' v) ℓ) {y : ℝ} (hy : |y| ≤ Y) :
    Gmode h Y f ℓ y = Gmode h Y f' ℓ y := by
  have hy' := abs_le.mp hy
  unfold Gmode
  split_ifs with h1 h2
  · subst h1
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    have h4 := abs_sub_left_of_mem_uIcc hv
    rw [sub_zero, sub_zero] at h4
    exact hff v (h4.trans hy)
  · congr 2
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hy'.2] at hv
    rw [hff v (abs_le.mpr ⟨hy'.1.trans hv.1, hv.2⟩)]
  · congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hy'.1] at hv
    rw [hff v (abs_le.mpr ⟨hv.1, hv.2.trans hy'.2⟩)]

/-- **The reflection of the modes**: if `f'_{-ℓ}(-v) = f_ℓ(v)`, then `g'_{-ℓ}(-y) = -g_ℓ(y)`. -/
theorem s4_Gmode_neg {h Y : ℝ} {f f' : ℝ → ℂ → ℂ} {ℓ : ℤ}
    (hff : ∀ v : ℝ, |v| ≤ Y → fcoeff (f' (-v)) (-ℓ) = fcoeff (f v) ℓ) {y : ℝ} (hy : |y| ≤ Y) :
    Gmode h Y f' (-ℓ) (-y) = -Gmode h Y f ℓ y := by
  have hy' := abs_le.mp hy
  rcases lt_trichotomy ℓ 0 with hℓ | hℓ | hℓ
  · have h1 : -ℓ ≠ 0 := by lia
    have h2 : 0 < -ℓ := by lia
    unfold Gmode
    simp only [h1, h2, hℓ.ne, not_lt.mpr hℓ.le, ite_false, ite_true]
    congr 2
    have h3 := intervalIntegral.integral_comp_neg (a := -Y) (b := y)
      (fun v : ℝ => cexp (-(((-ℓ : ℤ) : ℂ) * (v - (-y : ℝ)) / h)) * fcoeff (f' v) (-ℓ))
    rw [neg_neg] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hy'.1] at hv
    rw [hff v (abs_le.mpr ⟨hv.1, hv.2.trans hy'.2⟩)]
    congr 2
    push_cast
    ring
  · subst hℓ
    unfold Gmode
    simp only [neg_zero, ite_true]
    have h3 := intervalIntegral.integral_comp_neg (a := y) (b := 0)
      (fun v : ℝ => fcoeff (f' v) 0)
    rw [neg_zero] at h3
    rw [← h3, intervalIntegral.integral_symm, mul_neg]
    congr 2
    refine intervalIntegral.integral_congr fun v hv => ?_
    have h4 := abs_sub_left_of_mem_uIcc hv
    rw [sub_zero, sub_zero] at h4
    have h5 := hff v (h4.trans hy)
    rwa [neg_zero] at h5
  · have h1 : -ℓ ≠ 0 := by lia
    have h2 : ¬ 0 < -ℓ := by lia
    unfold Gmode
    simp only [h1, h2, hℓ.ne', hℓ, ite_false, ite_true, neg_neg]
    congr 1
    have h3 := intervalIntegral.integral_comp_neg (a := y) (b := Y)
      (fun v : ℝ => cexp (((-ℓ : ℤ) : ℂ) * ((-y : ℝ) - v) / h) * fcoeff (f' v) (-ℓ))
    rw [← h3]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hy'.2] at hv
    rw [hff v (abs_le.mpr ⟨hy'.1.trans hv.1, hv.2⟩)]
    congr 2
    push_cast
    ring

end Separatrix.Dynamics.Cyl
