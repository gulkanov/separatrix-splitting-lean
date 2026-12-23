module

public import Separatrix.Dynamics.HalfTraj
public import Separatrix.Dynamics.Section9
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Formula (10.1) in the form of the paper and `𝒦_h(0) = 4 + O(h)`

In `HalfTraj.lean` formula (10.1) is proved as a bound for
`∫_{-∞}^0 Ψ (1 - cos q^u_B - 2 cosh^{-2} t) dt + ∫_0^∞ Ψ (1 - cos q^s_B - 2 cosh^{-2} t) dt`.
The paper subtracts `∫_ℝ Ψ(t) 2 cosh^{-2} t dt` from the two integrals of `Ψ (1 - cos q)`. For
a continuous bounded `Ψ` the two forms agree once all the integrals involved converge, which is
proved here. The paper then uses (10.1) in Step 2 of Section 10.2 with `Ψ(t) = cos νt`:
`𝒦_h(0) = 4 + O(h)`, since `cos νt = 1 + O(ν² t²)` and `∫_ℝ 2 cosh^{-2} t dt = 4`.

* `hasDerivAt_two_div_cosh_sq_prim`, `integral_Iic_two_div_cosh_sq`,
  `integral_Ioi_two_div_cosh_sq`: `-4/(1 + e^{2t})` is a primitive of `2 cosh^{-2} t`, and
  `∫_{-∞}^0 2 cosh^{-2} t dt = ∫_0^∞ 2 cosh^{-2} t dt = 2`.
* `norm_cos_sub_one_mul_le`, `norm_integral_cos_two_cosh_sub_four`:
  `|∫_ℝ cos(νt) 2 cosh^{-2} t dt - 4| ≤ 16 ν²`.
* `label_pos`, `norm_remainder_le`, `integrableOn_remainder_Iic`,
  `integrableOn_remainder_Ioi`: the integrands of (10.1) converge absolutely.
* `lemma_10_1_paper_of_label`, `lemma_10_1_paper_TSol`: **formula (10.1) in the form of the
  paper**, with `∫_ℝ Ψ 2 cosh^{-2}`, for continuous bounded `Ψ`.
* `Kh_zero_TSol`, `Kh_zero_le_TSol`: **`𝒦_h(0) = 4 + O(h)`** (Step 2 of Section 10.2):
  `|𝒦_h(0) - 4| ≤ C h` for `|ν| ≤ ν₀ h`, with `𝒦_h(0)` of formula (10.9) at `r = 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory Separatrix.Borel Separatrix.Laplace

/-! ## The integral of `2 cosh^{-2} t` -/

/-- `-4/(1 + e^{2t})` is a primitive of `2 cosh^{-2} t`. -/
theorem hasDerivAt_two_div_cosh_sq_prim (t : ℝ) :
    HasDerivAt (fun t : ℝ => -4 / (1 + Real.exp (2 * t))) (2 / Real.cosh t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * t) * 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hpos : 0 < 1 + Real.exp (2 * t) := by positivity
  have h2 := (hasDerivAt_const t (-4 : ℝ)).div (h1.const_add 1) hpos.ne'
  refine h2.congr_deriv ?_
  have he : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [two_mul, Real.exp_add]
    ring
  have hE : 0 < Real.exp t := Real.exp_pos t
  have hE' : Real.exp t ≠ 0 := hE.ne'
  rw [Real.cosh_eq, Real.exp_neg, he]
  field_simp
  ring

/-- `∫_{-∞}^0 2 cosh^{-2} t dt = 2`. -/
theorem integral_Iic_two_div_cosh_sq : ∫ t in Iic (0 : ℝ), 2 / Real.cosh t ^ 2 = 2 := by
  have hlim : Tendsto (fun t : ℝ => -4 / (1 + Real.exp (2 * t))) atBot (𝓝 (-4)) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun t : ℝ => (-4 : ℝ) / (1 + Real.exp (2 * t))) atBot
        (𝓝 ((-4) / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by norm_num)
    rwa [add_zero, div_one] at h2
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_two_div_cosh_sq_prim t)
    integrable_two_div_cosh_sq.integrableOn hlim]
  norm_num

/-- `∫_0^∞ 2 cosh^{-2} t dt = 2`. -/
theorem integral_Ioi_two_div_cosh_sq : ∫ t in Ioi (0 : ℝ), 2 / Real.cosh t ^ 2 = 2 := by
  have hlim : Tendsto (fun t : ℝ => -4 / (1 + Real.exp (2 * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (2 * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun t : ℝ => 1 + Real.exp (2 * t)) atTop atTop :=
      tendsto_atTop_mono (fun t => by linarith) h1
    exact tendsto_const_nhds.div_atTop h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_two_div_cosh_sq_prim t)
    integrable_two_div_cosh_sq.integrableOn hlim]
  norm_num

/-- `2 cosh^{-2} t` for real `t` as a complex number. -/
theorem two_cosh_inv_sq_ofReal (t : ℝ) :
    2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2 = ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cosh]
  push_cast
  ring

theorem norm_two_cosh_inv_sq (t : ℝ) :
    ‖2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2‖ = 2 / Real.cosh t ^ 2 := by
  rw [two_cosh_inv_sq_ofReal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem continuous_two_cosh_inv_sq :
    Continuous fun t : ℝ => 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2 := by
  have h : (fun t : ℝ => 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
      = fun t => ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := funext two_cosh_inv_sq_ofReal
  rw [h]
  exact Complex.continuous_ofReal.comp
    (continuous_const.div (Real.continuous_cosh.pow 2) (fun t => by positivity))

theorem integrable_two_cosh_inv_sq :
    Integrable fun t : ℝ => 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2 := by
  have h : (fun t : ℝ => 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
      = fun t => ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := funext two_cosh_inv_sq_ofReal
  rw [h]
  exact integrable_two_div_cosh_sq.ofReal

theorem integral_Iic_two_cosh_inv_sq :
    ∫ t in Iic (0 : ℝ), 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2 = 2 := by
  simp_rw [two_cosh_inv_sq_ofReal]
  rw [integral_complex_ofReal, integral_Iic_two_div_cosh_sq]
  norm_num

theorem integral_Ioi_two_cosh_inv_sq :
    ∫ t in Ioi (0 : ℝ), 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2 = 2 := by
  simp_rw [two_cosh_inv_sq_ofReal]
  rw [integral_complex_ofReal, integral_Ioi_two_div_cosh_sq]
  norm_num

/-- `Ψ(t) 2 cosh^{-2} t` is integrable for a continuous bounded `Ψ`. -/
theorem integrable_mul_two_cosh_inv_sq {Ψ : ℝ → ℂ} {CΨ : ℝ} (hΨc : Continuous Ψ)
    (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ) :
    Integrable fun t : ℝ => Ψ t * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := by
  refine (integrable_two_div_cosh_sq.const_mul CΨ).mono'
    (hΨc.mul continuous_two_cosh_inv_sq).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_two_cosh_inv_sq]
  exact mul_le_mul_of_nonneg_right (hΨ t) (by positivity)

/-! ## `∫_ℝ cos(νt) 2 cosh^{-2} t dt = 4 + O(ν²)` -/

/-- `|(cos νt - 1) 2 cosh^{-2} t| ≤ 8 ν² e^{-|t|}`. -/
theorem norm_cos_sub_one_mul_le (ν t : ℝ) :
    ‖((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      ≤ 8 * ν ^ 2 * Real.exp (-|t|) := by
  have hc1 : 1 - (ν * t) ^ 2 / 2 ≤ Real.cos (ν * t) := Real.one_sub_sq_div_two_le_cos
  have hc2 : Real.cos (ν * t) ≤ 1 := Real.cos_le_one _
  have hn1 : ‖(Real.cos (ν * t) : ℂ) - 1‖ ≤ (ν * t) ^ 2 / 2 := by
    rw [show (Real.cos (ν * t) : ℂ) - 1 = ((Real.cos (ν * t) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hn2 : ‖2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2‖ ≤ 8 * Real.exp (-(2 * |t|)) := by
    rw [norm_two_cosh_inv_sq]
    exact two_div_cosh_sq_le t
  have hq : t ^ 2 ≤ 2 * Real.exp |t| := by
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t]
  have hexp : 2 * Real.exp |t| * Real.exp (-(2 * |t|)) = 2 * Real.exp (-|t|) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc ‖((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      = ‖(Real.cos (ν * t) : ℂ) - 1‖ * ‖2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2‖ := norm_mul _ _
    _ ≤ (ν * t) ^ 2 / 2 * (8 * Real.exp (-(2 * |t|))) :=
        mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
    _ = 4 * ν ^ 2 * (t ^ 2 * Real.exp (-(2 * |t|))) := by ring
    _ ≤ 4 * ν ^ 2 * (2 * Real.exp |t| * Real.exp (-(2 * |t|))) := by gcongr
    _ = 8 * ν ^ 2 * Real.exp (-|t|) := by
        rw [hexp]
        ring

/-- `|∫_{-∞}^0 (cos νt - 1) 2 cosh^{-2} t dt| ≤ 8 ν²`. -/
theorem norm_integral_Iic_cos_sub_le (ν : ℝ) :
    ‖∫ t in Iic (0 : ℝ), ((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      ≤ 8 * ν ^ 2 := by
  have hG : IntegrableOn (fun t : ℝ => 8 * ν ^ 2 * Real.exp t) (Iic 0) :=
    (integrableOn_exp_Iic 0).const_mul _
  have hb : ∀ t ∈ Iic (0 : ℝ),
      ‖((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
        ≤ 8 * ν ^ 2 * Real.exp t := by
    intro t ht
    have h := norm_cos_sub_one_mul_le ν t
    rwa [abs_of_nonpos (show t ≤ 0 from ht), neg_neg] at h
  calc _ ≤ ∫ t in Iic (0 : ℝ), 8 * ν ^ 2 * Real.exp t :=
        norm_integral_le_of_norm_le hG
          ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hb))
    _ = 8 * ν ^ 2 := by rw [integral_const_mul, integral_exp_Iic_zero, mul_one]

/-- `|∫_0^∞ (cos νt - 1) 2 cosh^{-2} t dt| ≤ 8 ν²`. -/
theorem norm_integral_Ioi_cos_sub_le (ν : ℝ) :
    ‖∫ t in Ioi (0 : ℝ), ((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      ≤ 8 * ν ^ 2 := by
  have hG : IntegrableOn (fun t : ℝ => 8 * ν ^ 2 * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hb : ∀ t ∈ Ioi (0 : ℝ),
      ‖((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
        ≤ 8 * ν ^ 2 * Real.exp (-t) := by
    intro t ht
    have h := norm_cos_sub_one_mul_le ν t
    rwa [abs_of_pos (show (0 : ℝ) < t from ht)] at h
  calc _ ≤ ∫ t in Ioi (0 : ℝ), 8 * ν ^ 2 * Real.exp (-t) :=
        norm_integral_le_of_norm_le hG
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hb))
    _ = 8 * ν ^ 2 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- **`∫_ℝ cos(νt) 2 cosh^{-2} t dt = 4 + O(ν²)`**: the difference is at most `16 ν²`. -/
theorem norm_integral_cos_two_cosh_sub_four (ν : ℝ) :
    ‖(∫ t : ℝ, (Real.cos (ν * t) : ℂ) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)) - 4‖
      ≤ 16 * ν ^ 2 := by
  have hΨc : Continuous fun t : ℝ => (Real.cos (ν * t) : ℂ) := by fun_prop
  have hΨ : ∀ t : ℝ, ‖(Real.cos (ν * t) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hK := integrable_mul_two_cosh_inv_sq hΨc hΨ
  have hc := integrable_two_cosh_inv_sq
  have hD : Integrable fun t : ℝ =>
      ((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := by
    have e : (fun t : ℝ => ((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
        = fun t => (Real.cos (ν * t) : ℂ) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
          - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2 := by
      funext t
      ring
    rw [e]
    exact hK.sub hc
  have e1 : ∫ t in Iic (0 : ℝ), (Real.cos (ν * t) : ℂ) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
      = (∫ t in Iic (0 : ℝ), ((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
        + 2 := by
    have h := integral_add (hD.integrableOn (s := Iic (0 : ℝ))) (hc.integrableOn (s := Iic (0 : ℝ)))
    rw [integral_Iic_two_cosh_inv_sq] at h
    rw [← h]
    congr 1
    funext t
    ring
  have e2 : ∫ t in Ioi (0 : ℝ), (Real.cos (ν * t) : ℂ) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
      = (∫ t in Ioi (0 : ℝ), ((Real.cos (ν * t) : ℂ) - 1) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
        + 2 := by
    have h := integral_add (hD.integrableOn (s := Ioi (0 : ℝ))) (hc.integrableOn (s := Ioi (0 : ℝ)))
    rw [integral_Ioi_two_cosh_inv_sq] at h
    rw [← h]
    congr 1
    funext t
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hK.integrableOn hK.integrableOn, e1, e2]
  have e : ∀ a b : ℂ, a + 2 + (b + 2) - 4 = a + b := fun a b => by ring
  rw [e]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 8 * ν ^ 2 + 8 * ν ^ 2 :=
        add_le_add (norm_integral_Iic_cos_sub_le ν) (norm_integral_Ioi_cos_sub_le ν)
    _ = 16 * ν ^ 2 := by ring

/-! ## Absolute convergence of the integrals of (10.1) -/

/-- With the label bound `|U(t) - t| ≤ ε (1 + |t|)`, `ε ≤ 1/10`, the label lies in
`Re U < 0` or in the strip `|Im U| < π/2`, where `1 - cos q⁰(U) = 2 cosh^{-2} U`. -/
theorem label_pos {U : ℝ → ℂ} {ε : ℝ} (hε : ε ≤ 1 / 10)
    (hU : ∀ t : ℝ, t ≤ 0 → ‖U t - t‖ ≤ ε * (1 + |t|)) {t : ℝ} (ht : t ≤ 0) :
    (U t).re < 0 ∨ |(U t).im| < Real.pi / 2 := by
  have h1 := hU t ht
  have h3 : ε * (1 + |t|) ≤ 1 / 10 * (1 + |t|) := mul_le_mul_of_nonneg_right hε (by positivity)
  have hb := h1.trans h3
  rw [abs_of_nonpos ht] at hb
  have hre1 := Complex.abs_re_le_norm (U t - t)
  have him1 := Complex.abs_im_le_norm (U t - t)
  have e1 : (U t - (t : ℂ)).re = (U t).re - t := by simp
  have e2 : (U t - (t : ℂ)).im = (U t).im := by simp
  rw [e1] at hre1
  rw [e2] at him1
  have hreb := abs_le.mp (hre1.trans hb)
  rcases lt_or_ge (U t).re 0 with h | h
  · exact Or.inl h
  · right
    have := Real.pi_gt_three
    have hti : -(1 / 9) ≤ t := by linarith [hreb.2]
    linarith [him1.trans hb]

/-- The pointwise bound of the remainder of (10.1):
`|Ψ (2 cosh^{-2} V - 2 cosh^{-2} t)| ≤ 400 C_Ψ ε e^{-4|t|/5}` for `|V - t| ≤ ε (1 + |t|)`. -/
theorem norm_remainder_le {V ψ : ℂ} {t ε CΨ : ℝ} (hε : ε ≤ 1 / 10) (hψ : ‖ψ‖ ≤ CΨ)
    (hV : ‖V - t‖ ≤ ε * (1 + |t|)) :
    ‖ψ * (2 * (Complex.cosh V)⁻¹ ^ 2 - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      ≤ 400 * CΨ * ε * Real.exp (-(4 / 5 * |t|)) := by
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have hneg' : ε < 0 := not_le.mp hneg
    have : ε * (1 + |t|) < 0 := mul_neg_of_neg_of_pos hneg' (by positivity)
    linarith [norm_nonneg (V - t)]
  have hC0 : 0 ≤ CΨ := (norm_nonneg _).trans hψ
  have hw' : ‖V - t‖ ≤ (1 + |t|) / 10 := by
    have : ε * (1 + |t|) ≤ 1 / 10 * (1 + |t|) := by gcongr
    linarith
  have hpt := lemma_10_1_pointwise (t := t) (w := V - t) hw'
  rw [show (t : ℂ) + (V - t) = V by ring] at hpt
  have hpt' : ‖(Complex.cosh V)⁻¹ ^ 2 - (Complex.cosh (t : ℂ))⁻¹ ^ 2‖
      ≤ 200 * Real.exp (-(9 / 5 * |t|)) * (ε * (1 + |t|)) :=
    hpt.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  have hexp := one_add_mul_exp_le |t|
  calc ‖ψ * (2 * (Complex.cosh V)⁻¹ ^ 2 - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      = ‖ψ‖ * (2 * ‖(Complex.cosh V)⁻¹ ^ 2 - (Complex.cosh (t : ℂ))⁻¹ ^ 2‖) := by
        rw [norm_mul, ← mul_sub, norm_mul, Complex.norm_ofNat]
    _ ≤ CΨ * (2 * (200 * Real.exp (-(9 / 5 * |t|)) * (ε * (1 + |t|)))) :=
        mul_le_mul hψ (by linarith) (by positivity) hC0
    _ = 400 * CΨ * ε * ((1 + |t|) * Real.exp (-(9 / 5 * |t|))) := by ring
    _ ≤ 400 * CΨ * ε * Real.exp (-(4 / 5 * |t|)) := by gcongr

/-- The unstable integrand of (10.1) converges absolutely on `(-∞, 0]`. -/
theorem integrableOn_remainder_Iic {U Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨc : Continuous Ψ) (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ)
    (hU : ∀ t : ℝ, t ≤ 0 → ‖U t - t‖ ≤ ε * (1 + |t|))
    (hq : ∀ t : ℝ, t ≤ 0 → ContinuousAt (fun s => q0C (U s)) t) :
    IntegrableOn (fun t : ℝ => Ψ t * ((1 - Complex.cos (q0C (U t)))
      - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)) (Iic 0) := by
  have hG : IntegrableOn (fun t : ℝ => 400 * CΨ * ε * Real.exp (4 / 5 * t)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (a := 4 / 5) (by norm_num) 0).const_mul (400 * CΨ * ε)
  have hcont : ContinuousOn (fun t : ℝ => Ψ t * ((1 - Complex.cos (q0C (U t)))
      - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)) (Iic 0) := by
    have h1 : ContinuousOn (fun t : ℝ => Complex.cos (q0C (U t))) (Iic 0) := fun t ht =>
      (Complex.continuous_cos.continuousAt.comp (hq t ht)).continuousWithinAt
    exact hΨc.continuousOn.mul
      ((continuousOn_const.sub h1).sub continuous_two_cosh_inv_sq.continuousOn)
  refine Integrable.mono' hG (hcont.aestronglyMeasurable measurableSet_Iic) ?_
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : t ≤ 0 := ht
  change ‖Ψ t * ((1 - Complex.cos (q0C (U t))) - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
    ≤ 400 * CΨ * ε * Real.exp (4 / 5 * t)
  rw [one_sub_cos_q0C (label_pos hε hU ht0)]
  have h := norm_remainder_le hε (hΨ t) (hU t ht0)
  rwa [abs_of_nonpos ht0, mul_neg, neg_neg] at h

/-- The stable integrand of (10.1) converges absolutely on `(0, ∞)`. -/
theorem integrableOn_remainder_Ioi {U Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨc : Continuous Ψ) (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ)
    (hU : ∀ t : ℝ, t ≤ 0 → ‖U t - t‖ ≤ ε * (1 + |t|))
    (hq : ∀ t : ℝ, t ≤ 0 → ContinuousAt (fun s => q0C (U s)) t) :
    IntegrableOn (fun t : ℝ => Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (U (-t))))
      - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)) (Ioi 0) := by
  have hG : IntegrableOn (fun t : ℝ => 400 * CΨ * ε * Real.exp (-(4 / 5) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (b := 4 / 5) (by norm_num)).const_mul (400 * CΨ * ε)
  have hcont : ContinuousOn (fun t : ℝ => Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ)
      - q0C (U (-t)))) - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)) (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => Complex.cos (2 * (Real.pi : ℂ) - q0C (U (-t))))
        (Ioi 0) := by
      intro t ht
      have ht' : -t ≤ 0 := by linarith [show (0 : ℝ) < t from ht]
      have hc : ContinuousAt (fun s : ℝ => q0C (U (-s))) t :=
        ContinuousAt.comp (g := fun s => q0C (U s)) (f := fun s : ℝ => -s) (hq (-t) ht')
          continuous_neg.continuousAt
      exact (Complex.continuous_cos.continuousAt.comp
        (continuousAt_const.sub hc)).continuousWithinAt
    exact hΨc.continuousOn.mul
      ((continuousOn_const.sub h1).sub continuous_two_cosh_inv_sq.continuousOn)
  refine Integrable.mono' hG (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  have ht' : -t ≤ 0 := by linarith
  change ‖Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (U (-t))))
    - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 400 * CΨ * ε * Real.exp (-(4 / 5) * t)
  have hc : Complex.cos (2 * (Real.pi : ℂ) - q0C (U (-t))) = Complex.cos (q0C (U (-t))) := by
    rw [Complex.cos_sub, Complex.cos_two_pi, Complex.sin_two_pi]
    ring
  rw [hc, one_sub_cos_q0C (label_pos hε hU ht'), ← Complex.cosh_neg (U (-t))]
  have hV : ‖-U (-t) - t‖ ≤ ε * (1 + |t|) := by
    have h1 := hU (-t) ht'
    rw [abs_neg] at h1
    calc ‖-U (-t) - t‖ = ‖U (-t) - ((-t : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          push_cast
          ring
      _ ≤ ε * (1 + |t|) := h1
  have h := norm_remainder_le hε (hΨ t) hV
  rwa [abs_of_pos ht0, show -(4 / 5 * t) = -(4 / 5) * t by ring] at h

/-! ## Formula (10.1) in the form of the paper -/

/-- **Formula (10.1) in the form of the paper, from the label bounds**: for a continuous `Ψ` with
`|Ψ| ≤ C_Ψ`, label trajectories with `|U(t) - t| ≤ ε (1 + |t|)`, `ε ≤ 1/10`, and continuous
`q⁰(U)`, `q^u(t) = q⁰(U^u(t))`, `q^s(t) = 2π - q⁰(U^m(-t))`:
`|∫_{-∞}^0 Ψ (1 - cos q^u) dt + ∫_0^∞ Ψ (1 - cos q^s) dt - ∫_ℝ Ψ 2 cosh^{-2} t dt|
≤ 1000 C_Ψ ε`. -/
theorem lemma_10_1_paper_of_label {Uu Um Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨc : Continuous Ψ) (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ)
    (hUu : ∀ t : ℝ, t ≤ 0 → ‖Uu t - t‖ ≤ ε * (1 + |t|))
    (hUm : ∀ t : ℝ, t ≤ 0 → ‖Um t - t‖ ≤ ε * (1 + |t|))
    (hqu : ∀ t : ℝ, t ≤ 0 → ContinuousAt (fun s => q0C (Uu s)) t)
    (hqm : ∀ t : ℝ, t ≤ 0 → ContinuousAt (fun s => q0C (Um s)) t) :
    ‖(∫ t in Iic (0 : ℝ), Ψ t * (1 - Complex.cos (q0C (Uu t))))
      + (∫ t in Ioi (0 : ℝ), Ψ t * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t)))))
      - ∫ t : ℝ, Ψ t * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * ε := by
  have hK := integrable_mul_two_cosh_inv_sq hΨc hΨ
  have hRu := integrableOn_remainder_Iic hε hΨc hΨ hUu hqu
  have hRs := integrableOn_remainder_Ioi hε hΨc hΨ hUm hqm
  have eu : ∫ t in Iic (0 : ℝ), Ψ t * (1 - Complex.cos (q0C (Uu t)))
      = (∫ t in Iic (0 : ℝ), Ψ t * ((1 - Complex.cos (q0C (Uu t)))
          - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
        + ∫ t in Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := by
    rw [← integral_add hRu hK.integrableOn]
    congr 1
    funext t
    ring
  have es : ∫ t in Ioi (0 : ℝ), Ψ t * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))
      = (∫ t in Ioi (0 : ℝ), Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))
          - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
        + ∫ t in Ioi (0 : ℝ), Ψ t * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := by
    rw [← integral_add hRs hK.integrableOn]
    congr 1
    funext t
    ring
  rw [eu, es, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hK.integrableOn hK.integrableOn]
  have e : ∀ a b c d : ℂ, a + c + (b + d) - (c + d) = a + b := fun a b c d => by ring
  rw [e]
  exact lemma_10_1_q_of_label hε hΨ hUu hUm

/-- **Lemma 10.1 in the form of the paper for the solution of (E1)**: as
`lemma_10_1_halfTraj_TSol`, with
`|∫_{-∞}^0 Ψ (1 - cos q^u_B) dt + ∫_0^∞ Ψ (1 - cos q^s_B) dt - ∫_ℝ Ψ 2 cosh^{-2} t dt|
≤ 1000 C_Ψ C h` for every continuous `Ψ` with `|Ψ| ≤ C_Ψ`; the constant does not depend on `h`,
`z`, `θ` and `Ψ`. -/
theorem lemma_10_1_paper_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∃ Uu Um : ℝ → ℂ, IsHalfTraj g h θ z Uu ∧ IsHalfTraj g h (-θ) z Um ∧
        ∀ (Ψ : ℝ → ℂ) (CΨ : ℝ), Continuous Ψ → (∀ t, ‖Ψ t‖ ≤ CΨ) →
          ‖(∫ t in Iic (0 : ℝ), Ψ t * (1 - Complex.cos (q0C (Uu t))))
            + (∫ t in Ioi (0 : ℝ), Ψ t * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t)))))
            - ∫ t : ℝ, Ψ t * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * (C * h) := by
  obtain ⟨h₃, C, hh₃, hC, hht⟩ := halfTraj_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨h₃, C, hh₃, hC, fun h hh hlt θ hθ z hz => ?_⟩
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨Uu, hUu, hε, hUub⟩ := hht h hh hlt θ hθ z hz
  obtain ⟨Um, hUm, -, hUmb⟩ := hht h hh hlt (-θ) hθ' z hz
  exact ⟨Uu, Um, hUu, hUm, fun Ψ CΨ hΨc hΨ => lemma_10_1_paper_of_label hε hΨc hΨ hUub hUmb
    (fun t ht => (hUu.eqA_q t ht).continuousAt) (fun t ht => (hUm.eqA_q t ht).continuousAt)⟩

/-! ## `𝒦_h(0) = 4 + O(h)` -/

/-- **`𝒦_h(0)` for the solution of (E1)** (Step 2 of Section 10.2): with the half-trajectories
`q^u_B`, `q^s_B` for the phase `θ = 0`,
`𝒦_h(0) = ∫_{-∞}^0 cos(νt)(1 - cos q^u_B) dt + ∫_0^∞ cos(νt)(1 - cos q^s_B) dt` (formula (10.9)
at `r = 0`) satisfies `|𝒦_h(0) - 4| ≤ 1000 C h + 16 ν²`. -/
theorem Kh_zero_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uu Um : ℝ → ℂ, IsHalfTraj g h 0 z Uu ∧ IsHalfTraj g h 0 z Um ∧ ∀ ν : ℝ,
        ‖(∫ t in Iic (0 : ℝ), (Real.cos (ν * t) : ℂ) * (1 - Complex.cos (q0C (Uu t))))
          + (∫ t in Ioi (0 : ℝ), (Real.cos (ν * t) : ℂ)
              * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))) - 4‖
          ≤ 1000 * (C * h) + 16 * ν ^ 2 := by
  obtain ⟨h₃, C, hh₃, hC, hb⟩ := lemma_10_1_paper_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨h₃, C, hh₃, hC, fun h hh hlt z hz => ?_⟩
  have h0 : (0 : ℂ) ∈ strip σ := by
    change |(0 : ℂ).im| < σ
    simpa using hσ
  obtain ⟨Uu, Um, hUu, hUm, hbd⟩ := hb h hh hlt 0 h0 z hz
  rw [neg_zero] at hUm
  refine ⟨Uu, Um, hUu, hUm, fun ν => ?_⟩
  have hΨc : Continuous fun t : ℝ => (Real.cos (ν * t) : ℂ) := by fun_prop
  have hΨ : ∀ t : ℝ, ‖(Real.cos (ν * t) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have h1 := hbd (fun t => (Real.cos (ν * t) : ℂ)) 1 hΨc hΨ
  beta_reduce at h1
  have h2 := norm_integral_cos_two_cosh_sub_four ν
  have e : ∀ x y : ℂ, x - 4 = (x - y) + (y - 4) := fun x y => by ring
  rw [e _ (∫ t : ℝ, (Real.cos (ν * t) : ℂ) * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **`𝒦_h(0) = 4 + O(h)` uniformly in `|ν| ≤ ν₀ h`** (Step 2 of Section 10.2, from Lemma 10.1
with `Ψ(t) = cos νt`): for every `ν₀ > 0` there are `h₃ > 0` and `C` such that
`|𝒦_h(0) - 4| ≤ C h` for `0 < h < h₃`, `|z| ≤ R₀` and `|ν| ≤ ν₀ h`. -/
theorem Kh_zero_le_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uu Um : ℝ → ℂ, IsHalfTraj g h 0 z Uu ∧ IsHalfTraj g h 0 z Um ∧ ∀ ν : ℝ,
        |ν| ≤ ν₀ * h →
        ‖(∫ t in Iic (0 : ℝ), (Real.cos (ν * t) : ℂ) * (1 - Complex.cos (q0C (Uu t))))
          + (∫ t in Ioi (0 : ℝ), (Real.cos (ν * t) : ℂ)
              * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))) - 4‖ ≤ C * h := by
  obtain ⟨h₃, C, hh₃, hC, hb⟩ := Kh_zero_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨min h₃ 1, 1000 * C + 16 * ν₀ ^ 2, lt_min hh₃ one_pos, fun h hh hlt z hz => ?_⟩
  obtain ⟨Uu, Um, hUu, hUm, hbd⟩ :=
    hb h hh (hlt.trans_le (min_le_left _ _)) z hz
  refine ⟨Uu, Um, hUu, hUm, fun ν hν => (hbd ν).trans ?_⟩
  have hh1 : h ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
  have hν2 : ν ^ 2 ≤ ν₀ ^ 2 * h := by
    have h1 : ν ^ 2 ≤ (ν₀ * h) ^ 2 := by
      rw [← sq_abs ν]
      exact pow_le_pow_left₀ (abs_nonneg ν) hν 2
    have h2 : (ν₀ * h) ^ 2 ≤ ν₀ ^ 2 * h := by
      rw [mul_pow]
      have : h ^ 2 ≤ h := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  nlinarith

end Separatrix.Dynamics
