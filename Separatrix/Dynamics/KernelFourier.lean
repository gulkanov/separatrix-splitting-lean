module

public import Separatrix.Dynamics.Lemma101Paper

/-!
# The Fourier transform of the kernel `2 cosh^{-2} t`

Step 3 of Section 10.1. The paper writes
`∫ f_E(α + ωt) 2 cosh^{-2} t dt = Σ f̂_{j,ℓ} e^{i(jx + ℓθ)} K̂(jν + ℓ/h)` with
`K̂(s) = 2πs/sinh(πs/2)` and uses `K̂(s) = 4 + O(s²)` for small `s` and
`0 < K̂(s) ≤ 4.2 π |s| e^{-π|s|/2}` for `|s| ≥ 1`. Here the closed formula is not needed: two
bounds suffice for formula (10.5) with the remainder `O(h)`.

* `kerC`, `Khat`: `k(t) = 2 cosh^{-2} t` and `K̂(s) = ∫ e^{ist} k(t) dt`.
* `hasDerivAt_kerC`, `hasDerivAt_kerC1`: `k' = -4 sinh t / cosh³ t`,
  `k'' = -4 (cosh² t - 3 sinh² t)/cosh⁴ t`, with `|k'| ≤ 2k`, `|k''| ≤ 8k`.
* `integral_mul_cexp_ibp`: integration by parts, `∫ u e^{ist} = -(is)^{-1} ∫ u' e^{ist}`.
* `norm_Khat_sub_four`: `|K̂(s) - 4| ≤ 16 s²` (the sine part vanishes by oddness).
* `norm_Khat_le`: `|K̂(s)| ≤ 32/s²` for `s ≠ 0` (integration by parts twice).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory

/-! ## The kernel and its derivatives -/

/-- The kernel `k(t) = 2 cosh^{-2} t`. -/
def kerC (t : ℝ) : ℂ := 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2

/-- The Fourier transform `K̂(s) = ∫ e^{ist} 2 cosh^{-2} t dt`. -/
def Khat (s : ℝ) : ℂ := ∫ t : ℝ, cexp (I * s * t) * kerC t

/-- `k'(t) = -4 sinh t / cosh³ t`. -/
def kerC1 (t : ℝ) : ℂ := ((-4 * Real.sinh t / Real.cosh t ^ 3 : ℝ) : ℂ)

/-- `k''(t) = -4 (cosh² t - 3 sinh² t)/cosh⁴ t`. -/
def kerC2 (t : ℝ) : ℂ :=
  ((-4 * (Real.cosh t ^ 2 - 3 * Real.sinh t ^ 2) / Real.cosh t ^ 4 : ℝ) : ℂ)

theorem kerC_eq (t : ℝ) : kerC t = ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) :=
  two_cosh_inv_sq_ofReal t

theorem kerC_neg (t : ℝ) : kerC (-t) = kerC t := by
  rw [kerC_eq, kerC_eq, Real.cosh_neg]

theorem continuous_kerC : Continuous kerC := continuous_two_cosh_inv_sq

theorem integrable_kerC : Integrable kerC := integrable_two_cosh_inv_sq

theorem norm_kerC (t : ℝ) : ‖kerC t‖ = 2 / Real.cosh t ^ 2 := norm_two_cosh_inv_sq t

theorem hasDerivAt_kerC (t : ℝ) : HasDerivAt kerC (kerC1 t) t := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hp : HasDerivAt (fun x => Real.cosh x ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
    have h := (Real.hasDerivAt_cosh t).pow 2
    convert h using 1
    norm_num
  have h1 : HasDerivAt (fun t : ℝ => 2 / Real.cosh t ^ 2)
      (-4 * Real.sinh t / Real.cosh t ^ 3) t := by
    have h := (hasDerivAt_const t (2 : ℝ)).div hp (by positivity)
    refine h.congr_deriv ?_
    field_simp
    ring
  have h2 := h1.ofReal_comp
  have e : kerC = fun t : ℝ => ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := funext kerC_eq
  rw [e]
  exact h2

theorem hasDerivAt_kerC1 (t : ℝ) : HasDerivAt kerC1 (kerC2 t) t := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hp : HasDerivAt (fun x => Real.cosh x ^ 3) (3 * Real.cosh t ^ 2 * Real.sinh t) t := by
    have h := (Real.hasDerivAt_cosh t).pow 3
    convert h using 1
  have hs : HasDerivAt (fun x => -4 * Real.sinh x) (-4 * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul (-4 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => -4 * Real.sinh t / Real.cosh t ^ 3)
      (-4 * (Real.cosh t ^ 2 - 3 * Real.sinh t ^ 2) / Real.cosh t ^ 4) t := by
    have h := hs.div hp (by positivity)
    refine h.congr_deriv ?_
    field_simp
    ring
  exact h1.ofReal_comp

/-- `|k'| ≤ 2 · 2 cosh^{-2}`. -/
theorem norm_kerC1_le (t : ℝ) : ‖kerC1 t‖ ≤ 2 * (2 / Real.cosh t ^ 2) := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hs : |Real.sinh t| ≤ Real.cosh t := by
    rw [abs_le]
    constructor <;> nlinarith [Real.cosh_sq t, Real.sinh_sq t, Real.cosh_sq_sub_sinh_sq t]
  rw [kerC1, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < Real.cosh t ^ 3)]
  rw [div_le_iff₀ (by positivity)]
  calc |(4 : ℝ)| * |Real.sinh t| ≤ 4 * Real.cosh t := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
    _ = 2 * (2 / Real.cosh t ^ 2) * Real.cosh t ^ 3 := by
        field_simp
        norm_num

/-- `|k''| ≤ 8 · 2 cosh^{-2}`. -/
theorem norm_kerC2_le (t : ℝ) : ‖kerC2 t‖ ≤ 8 * (2 / Real.cosh t ^ 2) := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hsc : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hs0 : 0 ≤ Real.sinh t ^ 2 := sq_nonneg _
  rw [kerC2, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < Real.cosh t ^ 4)]
  rw [div_le_iff₀ (by positivity)]
  have hab : |-4 * (Real.cosh t ^ 2 - 3 * Real.sinh t ^ 2)| ≤ 16 * Real.cosh t ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  calc |-4 * (Real.cosh t ^ 2 - 3 * Real.sinh t ^ 2)| ≤ 16 * Real.cosh t ^ 2 := hab
    _ = 8 * (2 / Real.cosh t ^ 2) * Real.cosh t ^ 4 := by
        field_simp
        ring

theorem continuous_kerC1 : Continuous kerC1 := by
  unfold kerC1
  refine Complex.continuous_ofReal.comp ?_
  exact (continuous_const.mul Real.continuous_sinh).div (Real.continuous_cosh.pow 3)
    (fun t => by positivity)

theorem continuous_kerC2 : Continuous kerC2 := by
  unfold kerC2
  refine Complex.continuous_ofReal.comp ?_
  exact (continuous_const.mul ((Real.continuous_cosh.pow 2).sub
    (continuous_const.mul (Real.continuous_sinh.pow 2)))).div (Real.continuous_cosh.pow 4)
    (fun t => by positivity)

theorem integrable_kerC1 : Integrable kerC1 :=
  (integrable_two_div_cosh_sq.const_mul 2).mono' continuous_kerC1.aestronglyMeasurable
    (Eventually.of_forall norm_kerC1_le)

theorem integrable_kerC2 : Integrable kerC2 :=
  (integrable_two_div_cosh_sq.const_mul 8).mono' continuous_kerC2.aestronglyMeasurable
    (Eventually.of_forall norm_kerC2_le)

/-- `∫ 2 cosh^{-2} t dt = 4`. -/
theorem integral_two_div_cosh_sq : ∫ t : ℝ, 2 / Real.cosh t ^ 2 = 4 := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) integrable_two_div_cosh_sq.integrableOn
    integrable_two_div_cosh_sq.integrableOn, integral_Iic_two_div_cosh_sq,
    integral_Ioi_two_div_cosh_sq]
  norm_num

/-! ## Integration by parts against `e^{ist}` -/

theorem norm_cexp_I_mul (s t : ℝ) : ‖cexp (I * s * t)‖ = 1 := by
  rw [show I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem hasDerivAt_cexp_I_mul (s t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (I * s * t)) (cexp (I * s * t) * (I * s)) t := by
  have h1 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul (I * (s : ℂ))).cexp
  simpa using h2

theorem continuous_cexp_I_mul (s : ℝ) : Continuous fun t : ℝ => cexp (I * s * t) := by
  fun_prop

/-- **Integration by parts against `e^{ist}`**: if `u' = u'` everywhere and `u`, `u'` are
continuous and integrable, then `∫ u e^{ist} = -(is)^{-1} ∫ u' e^{ist}` for `s ≠ 0`. -/
theorem integral_mul_cexp_ibp {u u' : ℝ → ℂ} {s : ℝ} (hs : s ≠ 0)
    (hu : ∀ t, HasDerivAt u (u' t) t) (huc : Continuous u) (hu'c : Continuous u')
    (hui : Integrable u) (hu'i : Integrable u') :
    ∫ t : ℝ, u t * cexp (I * s * t) = -(1 / (I * s)) * ∫ t : ℝ, u' t * cexp (I * s * t) := by
  have hIs : I * (s : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hs)
  set v : ℝ → ℂ := fun t => cexp (I * s * t) / (I * s) with hv
  have hvd : ∀ t : ℝ, HasDerivAt v (cexp (I * s * t)) t := by
    intro t
    have h := (hasDerivAt_cexp_I_mul s t).div_const (I * s)
    refine h.congr_deriv ?_
    field_simp
  have hnv : ∀ t : ℝ, ‖v t‖ = 1 / ‖I * (s : ℂ)‖ := by
    intro t
    rw [hv, norm_div, norm_cexp_I_mul]
  have hb1 : Integrable fun t => u t * cexp (I * s * t) :=
    hui.norm.mono' (huc.mul (continuous_cexp_I_mul s)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_mul, norm_cexp_I_mul, mul_one])
  have hb2 : Integrable fun t => u' t * v t :=
    (hu'i.norm.mul_const (1 / ‖I * (s : ℂ)‖)).mono'
      (hu'c.mul ((continuous_cexp_I_mul s).div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_mul, hnv])
  have hb3 : Integrable fun t => u t * v t :=
    (hui.norm.mul_const (1 / ‖I * (s : ℂ)‖)).mono'
      (huc.mul ((continuous_cexp_I_mul s).div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_mul, hnv])
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := v) (u' := u')
    (v' := fun t => cexp (I * s * t)) (fun t _ => hu t) (fun t _ => hvd t) hb1 hb2 hb3
  rw [h]
  have e : (fun t => u' t * v t) = fun t => (1 / (I * s)) * (u' t * cexp (I * s * t)) := by
    funext t
    rw [hv]
    field_simp
  rw [e, integral_const_mul]
  ring

/-! ## The bounds for `K̂` -/

/-- `K̂(s) = -s^{-2} ∫ k''(t) e^{ist} dt` for `s ≠ 0`. -/
theorem Khat_eq_second (s : ℝ) (hs : s ≠ 0) :
    Khat s = -(1 / (s : ℂ) ^ 2) * ∫ t : ℝ, kerC2 t * cexp (I * s * t) := by
  have h1 := integral_mul_cexp_ibp hs hasDerivAt_kerC continuous_kerC continuous_kerC1
    integrable_kerC integrable_kerC1
  have h2 := integral_mul_cexp_ibp hs hasDerivAt_kerC1 continuous_kerC1 continuous_kerC2
    integrable_kerC1 integrable_kerC2
  have e : Khat s = ∫ t : ℝ, kerC t * cexp (I * s * t) := by
    unfold Khat
    congr 1
    funext t
    ring
  rw [e, h1, h2]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  field_simp
  rw [show I ^ 2 = -1 from I_sq]
  ring

/-- **`|K̂(s)| ≤ 32/s²`** for `s ≠ 0`. -/
theorem norm_Khat_le (s : ℝ) (hs : s ≠ 0) : ‖Khat s‖ ≤ 32 / s ^ 2 := by
  rw [Khat_eq_second s hs, norm_mul, norm_neg, norm_div, norm_one, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs2 : 0 < s ^ 2 := by positivity
  have hb : ‖∫ t : ℝ, kerC2 t * cexp (I * s * t)‖ ≤ 32 := by
    have hG : Integrable fun t : ℝ => 8 * (2 / Real.cosh t ^ 2) :=
      integrable_two_div_cosh_sq.const_mul 8
    calc ‖∫ t : ℝ, kerC2 t * cexp (I * s * t)‖ ≤ ∫ t : ℝ, 8 * (2 / Real.cosh t ^ 2) :=
          norm_integral_le_of_norm_le hG (Eventually.of_forall fun t => by
            rw [norm_mul, norm_cexp_I_mul, mul_one]
            exact norm_kerC2_le t)
      _ = 32 := by
          rw [integral_const_mul, integral_two_div_cosh_sq]
          norm_num
  calc 1 / s ^ 2 * ‖∫ t : ℝ, kerC2 t * cexp (I * s * t)‖ ≤ 1 / s ^ 2 * 32 := by gcongr
    _ = 32 / s ^ 2 := by ring

/-- The sine part of `K̂` vanishes: `∫ sin(st) k(t) dt = 0`. -/
theorem integral_sin_mul_kerC (s : ℝ) : ∫ t : ℝ, (Real.sin (s * t) : ℂ) * kerC t = 0 := by
  set g : ℝ → ℂ := fun t => (Real.sin (s * t) : ℂ) * kerC t with hg
  have hgc : Continuous g := by
    rw [hg]
    exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).mul continuous_kerC
  have hgi : Integrable g :=
    integrable_kerC.norm.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |Real.sin (s * t)| * ‖kerC t‖ ≤ 1 * ‖kerC t‖ := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = ‖kerC t‖ := one_mul _)
  have hodd : ∀ t, g (-t) = -g t := by
    intro t
    rw [hg]
    simp only [mul_neg, Real.sin_neg, kerC_neg, Complex.ofReal_neg, neg_mul]
  have h1 : ∫ t in Ioi (0 : ℝ), g t = -∫ t in Iic (0 : ℝ), g t := by
    have h := integral_comp_neg_Ioi (0 : ℝ) g
    rw [neg_zero] at h
    rw [← h, ← integral_neg]
    congr 1
    funext t
    rw [hodd, neg_neg]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hgi.integrableOn hgi.integrableOn, h1]
  ring

/-- **`|K̂(s) - 4| ≤ 16 s²`**. -/
theorem norm_Khat_sub_four (s : ℝ) : ‖Khat s - 4‖ ≤ 16 * s ^ 2 := by
  have hcos : Integrable fun t : ℝ => (Real.cos (s * t) : ℂ) * kerC t :=
    integrable_mul_two_cosh_inv_sq (CΨ := 1) (by fun_prop) (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
  have hsin : Integrable fun t : ℝ => (Real.sin (s * t) : ℂ) * kerC t :=
    integrable_mul_two_cosh_inv_sq (CΨ := 1) (by fun_prop) (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)
  have e : Khat s = (∫ t : ℝ, (Real.cos (s * t) : ℂ) * kerC t)
      + I * ∫ t : ℝ, (Real.sin (s * t) : ℂ) * kerC t := by
    rw [← integral_const_mul, ← integral_add hcos (hsin.const_mul I)]
    unfold Khat
    congr 1
    funext t
    rw [show I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [e, integral_sin_mul_kerC, mul_zero, add_zero]
  exact norm_integral_cos_two_cosh_sub_four s

end Separatrix.Dynamics
