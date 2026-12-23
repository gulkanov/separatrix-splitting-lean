module

public import Separatrix.Laplace.LaplaceConv

/-!
# Lemma 11.6(3)-(4), first part: rays with a moving start (Section 11.2)

* `Lplus_eq_rayL`, `Lminus_eq_rayL`: `𝓛^± f (x)` equals the integral along every ray of the open
  upper (lower) half-plane with `Re(x e^{iϑ}) > 0`.
* `rayLFrom ϑ z f x`: the Laplace integral along the ray `z + r e^{iϑ}`, `r ≥ 0`.
* `rayLFrom_path`: moving the start of the ray along a path `γ`,
  `∫_{γ(t₀) + ray} e^{-sx} f(s) ds = ∫_γ e^{-sx} f(s) ds + ∫_{γ(t₁) + ray} e^{-sx} f(s) ds`.
  The proof uses the fundamental theorem of calculus in the parameter of the path and along the
  ray, and Fubini's theorem, so Cauchy's theorem for unbounded domains is not needed.
* `ClassA.bound_path`: functions of `𝔸_N` are polynomially bounded on the rays from a path, if
  these rays stay in `Ω_N`.
* `exists_le_norm_sub_path`: rays from a path that avoid a point keep a positive distance from
  it; `norm_div_sub_le` turns this into bounds for `ĝ(s)/(n - s)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## `𝓛^±` along any admissible ray -/

theorem re_cexp_mul (ϑ : ℝ) (x : ℂ) :
    (cexp (ϑ * I) * x).re = Real.cos ϑ * x.re - Real.sin ϑ * x.im := by
  rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- If `Re(x e^{iϑ}) > 0` at the ends of an interval of length less than `π`, then on the whole
interval: `sin(b - a) e^{iϑ} = sin(b - ϑ) e^{ia} + sin(ϑ - a) e^{ib}`. -/
theorem re_cexp_mul_pos_of_mem {x : ℂ} {a b ϑ : ℝ} (hab : b - a < π) (ha : a ≤ ϑ) (hb : ϑ ≤ b)
    (hxa : 0 < (cexp (a * I) * x).re) (hxb : 0 < (cexp (b * I) * x).re) :
    0 < (cexp (ϑ * I) * x).re := by
  rcases eq_or_lt_of_le (ha.trans hb) with h | h
  · have hϑ : ϑ = a := le_antisymm (by rw [h]; exact hb) ha
    rwa [hϑ]
  rw [re_cexp_mul] at hxa hxb ⊢
  have hs : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  have h1 : 0 ≤ Real.sin (b - ϑ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ Real.sin (ϑ - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hid : Real.sin (b - a) * (Real.cos ϑ * x.re - Real.sin ϑ * x.im)
      = Real.sin (b - ϑ) * (Real.cos a * x.re - Real.sin a * x.im)
        + Real.sin (ϑ - a) * (Real.cos b * x.re - Real.sin b * x.im) := by
    simp only [Real.sin_sub]
    ring
  have hrhs : 0 < Real.sin (b - ϑ) * (Real.cos a * x.re - Real.sin a * x.im)
      + Real.sin (ϑ - a) * (Real.cos b * x.re - Real.sin b * x.im) := by
    rcases eq_or_lt_of_le hb with hϑb | hϑb
    · have h2' : 0 < Real.sin (ϑ - a) := by
        rw [hϑb]
        exact hs
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hxa.le) (mul_pos h2' hxb)
    · have h1' : 0 < Real.sin (b - ϑ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact add_pos_of_pos_of_nonneg (mul_pos h1' hxa) (mul_nonneg h2 hxb.le)
  rw [← hid] at hrhs
  exact pos_of_mul_pos_right hrhs hs.le

/-- **`𝓛⁺ f (x)` is the integral along every ray of the open upper half-plane** with
`Re(x e^{iϑ}) > 0`. -/
theorem Lplus_eq_rayL {f : ℂ → ℂ} (hf : UpperAdm f) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) {x : ℂ}
    (hx : 0 < (cexp (ϑ * I) * x).re) : Lplus f x = rayL ϑ f x := by
  have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2
  have hxD : x ∈ Dplus := by
    rw [mem_Dplus_iff]
    rintro ⟨h0, h1⟩
    rw [re_cexp_mul, h0, mul_zero, zero_sub] at hx
    nlinarith [mul_nonneg hs.le h1]
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hxD
  have hre := re_cexp_thetaPlus_pos hxD
  have hadm := hf (min (thetaPlus x) ϑ / 2) ((max (thetaPlus x) ϑ + π) / 2)
    (half_pos (lt_min h0 hϑ.1)) (by linarith [max_lt hπ hϑ.2])
  change rayL (thetaPlus x) f x = rayL ϑ f x
  refine rayL_eq hadm ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun φ hφ => ?_
  · linarith [min_le_left (thetaPlus x) ϑ]
  · linarith [le_max_left (thetaPlus x) ϑ]
  · linarith [min_le_right (thetaPlus x) ϑ, hϑ.1]
  · linarith [le_max_right (thetaPlus x) ϑ, hϑ.2]
  · rcases le_total (thetaPlus x) ϑ with hle | hle
    · rw [uIcc_of_le hle] at hφ
      exact re_cexp_mul_pos_of_mem (by linarith [hϑ.2]) hφ.1 hφ.2 hre hx
    · rw [uIcc_of_ge hle] at hφ
      exact re_cexp_mul_pos_of_mem (by linarith [hϑ.1]) hφ.1 hφ.2 hx hre

/-- **`𝓛⁻ f (x)` is the integral along every ray of the open lower half-plane** with
`Re(x e^{iϑ}) > 0`. -/
theorem Lminus_eq_rayL {f : ℂ → ℂ} (hf : LowerAdm f) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (-π) 0) {x : ℂ}
    (hx : 0 < (cexp (ϑ * I) * x).re) : Lminus f x = rayL ϑ f x := by
  have hs : Real.sin ϑ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hϑ.2 hϑ.1
  have hxD : x ∈ Dminus := by
    rw [mem_Dminus_iff]
    rintro ⟨h0, h1⟩
    rw [re_cexp_mul, h0, mul_zero, zero_sub] at hx
    nlinarith [mul_nonneg (neg_nonneg.mpr hs.le) (neg_nonneg.mpr h1)]
  obtain ⟨h0, hπ⟩ := thetaMinus_mem hxD
  have hre := re_cexp_thetaMinus_pos hxD
  have hadm := hf ((min (thetaMinus x) ϑ - π) / 2) (max (thetaMinus x) ϑ / 2)
    (by linarith [lt_min h0 hϑ.1]) (by linarith [max_lt hπ hϑ.2])
  change rayL (thetaMinus x) f x = rayL ϑ f x
  refine rayL_eq hadm ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun φ hφ => ?_
  · linarith [min_le_left (thetaMinus x) ϑ]
  · linarith [le_max_left (thetaMinus x) ϑ]
  · linarith [min_le_right (thetaMinus x) ϑ, hϑ.1]
  · linarith [le_max_right (thetaMinus x) ϑ, hϑ.2]
  · rcases le_total (thetaMinus x) ϑ with hle | hle
    · rw [uIcc_of_le hle] at hφ
      exact re_cexp_mul_pos_of_mem (by linarith [hϑ.2]) hφ.1 hφ.2 hre hx
    · rw [uIcc_of_ge hle] at hφ
      exact re_cexp_mul_pos_of_mem (by linarith [hϑ.1]) hφ.1 hφ.2 hx hre

/-! ## Rays with a moving start -/

/-- The Laplace integral along the ray `z + r e^{iϑ}`, `r ≥ 0`. -/
def rayLFrom (ϑ : ℝ) (z : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (-((z + ray ϑ r) * x)) * f (z + ray ϑ r) * cexp (ϑ * I)

theorem rayLFrom_zero (ϑ : ℝ) (f : ℂ → ℂ) (x : ℂ) : rayLFrom ϑ 0 f x = rayL ϑ f x := by
  simp only [rayLFrom, rayL, zero_add]

theorem ray_zero (ϑ : ℝ) : ray ϑ 0 = 0 := by simp [ray]

theorem im_ray (ϑ r : ℝ) : (ray ϑ r).im = r * Real.sin ϑ := by
  rw [ray, im_ofReal_mul, exp_ofReal_mul_I_im]

theorem hasDerivAt_add_ray (z : ℂ) (ϑ r : ℝ) :
    HasDerivAt (fun r : ℝ => z + ray ϑ r) (cexp (ϑ * I)) r := by
  have h := ((hasDerivAt_id r).ofReal_comp.mul_const (cexp (ϑ * I))).const_add z
  simpa [ray] using h

theorem continuous_add_ray (z : ℂ) (ϑ : ℝ) : Continuous fun r : ℝ => z + ray ϑ r :=
  continuous_const.add (continuous_ray ϑ)

/-- `|e^{-(z + r e^{iϑ}) x}| ≤ e^{M |x|} e^{-r Re(x e^{iϑ})}` for `|z| ≤ M`. -/
theorem norm_cexp_neg_add_ray_mul_le {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) (ϑ r : ℝ) (x : ℂ) :
    ‖cexp (-((z + ray ϑ r) * x))‖
      ≤ Real.exp (M * ‖x‖) * Real.exp (-((cexp (ϑ * I) * x).re * r)) := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, neg_re, add_mul, add_re, re_ray_mul]
  have h1 : -(z * x).re ≤ M * ‖x‖ := by
    have h2 := abs_re_le_norm (z * x)
    rw [norm_mul] at h2
    have h3 : ‖z‖ * ‖x‖ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg x)
    linarith [neg_abs_le (z * x).re]
  nlinarith

/-- `e^{-zx} f(z)` has the derivative `e^{-zx} (f'(z) - x f(z))`. -/
theorem hasDerivAt_E {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hfU : DifferentiableOn ℂ f U)
    (x : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => cexp (-(w * x)) * f w)
      (cexp (-(z * x)) * (_root_.deriv f z - x * f z)) z := by
  have h1 : HasDerivAt (fun w : ℂ => cexp (-(w * x))) (cexp (-(z * x)) * -(1 * x)) z :=
    ((hasDerivAt_id z).mul_const x).neg.cexp
  have h2 := (hfU.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  exact (h1.mul h2).congr_deriv (by ring)

theorem norm_E_le {f : ℂ → ℂ} {ϑ : ℝ} {x z : ℂ} {M C r : ℝ} {K : ℕ} (hz : ‖z‖ ≤ M)
    (hr : 0 ≤ r) (h₀ : ‖f (z + ray ϑ r)‖ ≤ C * (1 + r) ^ K) :
    ‖cexp (-((z + ray ϑ r) * x)) * f (z + ray ϑ r)‖
      ≤ Real.exp (M * ‖x‖) * (|C| * (1 + ‖x‖))
        * ((1 + r) ^ K * Real.exp (-((cexp (ϑ * I) * x).re * r))) := by
  rw [norm_mul]
  have h1 := norm_cexp_neg_add_ray_mul_le hz ϑ r x
  have hp : 0 ≤ (1 + r) ^ K := by positivity
  have h2 : ‖f (z + ray ϑ r)‖ ≤ |C| * (1 + ‖x‖) * (1 + r) ^ K := by
    have h3 : C * (1 + r) ^ K ≤ |C| * (1 + r) ^ K :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hp
    have h4 : 0 ≤ |C| * (1 + r) ^ K * ‖x‖ :=
      mul_nonneg (mul_nonneg (abs_nonneg C) hp) (norm_nonneg x)
    nlinarith
  calc ‖cexp (-((z + ray ϑ r) * x))‖ * ‖f (z + ray ϑ r)‖
      ≤ (Real.exp (M * ‖x‖) * Real.exp (-((cexp (ϑ * I) * x).re * r)))
        * (|C| * (1 + ‖x‖) * (1 + r) ^ K) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_E'_le {f : ℂ → ℂ} {ϑ : ℝ} {x z : ℂ} {M C r : ℝ} {K : ℕ} (hz : ‖z‖ ≤ M)
    (hr : 0 ≤ r) (h₀ : ‖f (z + ray ϑ r)‖ ≤ C * (1 + r) ^ K)
    (h₁ : ‖_root_.deriv f (z + ray ϑ r)‖ ≤ C * (1 + r) ^ K) :
    ‖cexp (-((z + ray ϑ r) * x)) * (_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r))‖
      ≤ Real.exp (M * ‖x‖) * (|C| * (1 + ‖x‖))
        * ((1 + r) ^ K * Real.exp (-((cexp (ϑ * I) * x).re * r))) := by
  rw [norm_mul]
  have h1 := norm_cexp_neg_add_ray_mul_le hz ϑ r x
  have hp : 0 ≤ (1 + r) ^ K := by positivity
  have h2 : ‖_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r)‖
      ≤ |C| * (1 + ‖x‖) * (1 + r) ^ K := by
    have h3 : ‖_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r)‖
        ≤ C * (1 + r) ^ K + ‖x‖ * (C * (1 + r) ^ K) := by
      calc ‖_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r)‖
          ≤ ‖_root_.deriv f (z + ray ϑ r)‖ + ‖x * f (z + ray ϑ r)‖ := norm_sub_le _ _
        _ = ‖_root_.deriv f (z + ray ϑ r)‖ + ‖x‖ * ‖f (z + ray ϑ r)‖ := by rw [norm_mul]
        _ ≤ C * (1 + r) ^ K + ‖x‖ * (C * (1 + r) ^ K) :=
            add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ (norm_nonneg x))
    have h4 : C * ((1 + r) ^ K * (1 + ‖x‖)) ≤ |C| * ((1 + r) ^ K * (1 + ‖x‖)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    nlinarith [mul_nonneg (abs_nonneg C) (mul_nonneg hp (norm_nonneg x))]
  calc ‖cexp (-((z + ray ϑ r) * x))‖
        * ‖_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r)‖
      ≤ (Real.exp (M * ‖x‖) * Real.exp (-((cexp (ϑ * I) * x).re * r)))
        * (|C| * (1 + ‖x‖) * (1 + r) ^ K) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Integrability on `(0, ∞)` from continuity and a bound `B (1 + r)^K e^{-cr}`. -/
theorem integrableOn_Ioi_of_le {F : ℝ → ℂ} {B c : ℝ} {K : ℕ} (hc : 0 < c)
    (hF : ContinuousOn F (Ici 0))
    (hb : ∀ r : ℝ, 0 ≤ r → ‖F r‖ ≤ B * ((1 + r) ^ K * Real.exp (-(c * r)))) :
    IntegrableOn F (Ioi 0) :=
  Integrable.mono' ((integrableOn_one_add_pow_mul_exp hc K).const_mul B)
    ((hF.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r hr => hb r (le_of_lt hr)))

theorem tendsto_zero_of_le {F : ℝ → ℂ} {B c : ℝ} {K : ℕ} (hc : 0 < c)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖F r‖ ≤ B * ((1 + r) ^ K * Real.exp (-(c * r)))) :
    Tendsto F atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_one_add_pow_mul_exp hc K).const_mul B |>.trans (by simp))
  filter_upwards [eventually_ge_atTop 0] with r hr using hb r hr

/-- Along a ray in the half-plane of convergence,
`∫₀^∞ (e^{-sx} f(s))' e^{iϑ} dr = -e^{-zx} f(z)`, `s = z + r e^{iϑ}`. -/
theorem integral_deriv_along_ray {f : ℂ → ℂ} {ϑ : ℝ} {x z : ℂ}
    (hx : 0 < (cexp (ϑ * I) * x).re) {U : Set ℂ} (hU : IsOpen U) (hfU : DifferentiableOn ℂ f U)
    (hsU : ∀ r : ℝ, 0 ≤ r → z + ray ϑ r ∈ U) {C : ℝ} {K : ℕ}
    (hb₀ : ∀ r : ℝ, 0 ≤ r → ‖f (z + ray ϑ r)‖ ≤ C * (1 + r) ^ K)
    (hb₁ : ∀ r : ℝ, 0 ≤ r → ‖_root_.deriv f (z + ray ϑ r)‖ ≤ C * (1 + r) ^ K) :
    ∫ r in Ioi (0 : ℝ), cexp (-((z + ray ϑ r) * x))
        * (_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r)) * cexp (ϑ * I)
      = -(cexp (-(z * x)) * f z) := by
  have hE'c : ContinuousOn (fun w => cexp (-(w * x)) * (_root_.deriv f w - x * f w)) U :=
    ((continuous_id.mul continuous_const).neg.cexp.continuousOn).mul
      ((hfU.deriv hU).continuousOn.sub (continuousOn_const.mul hfU.continuousOn))
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r : ℝ => cexp (-((z + ray ϑ r) * x)) * f (z + ray ϑ r))
        (cexp (-((z + ray ϑ r) * x)) * (_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r))
          * cexp (ϑ * I)) r := fun r hr => by
    have h := (hasDerivAt_E hU hfU x (hsU r (le_of_lt hr))).comp r (hasDerivAt_add_ray z ϑ r)
    exact h
  have hcont : ContinuousWithinAt (fun r : ℝ => cexp (-((z + ray ϑ r) * x)) * f (z + ray ϑ r))
      (Ici 0) 0 := by
    have h := (hasDerivAt_E hU hfU x (hsU 0 le_rfl)).comp (0 : ℝ) (hasDerivAt_add_ray z ϑ 0)
    exact h.continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun r : ℝ => cexp (-((z + ray ϑ r) * x))
      * (_root_.deriv f (z + ray ϑ r) - x * f (z + ray ϑ r)) * cexp (ϑ * I)) (Ioi 0) := by
    refine integrableOn_Ioi_of_le (B := Real.exp (‖z‖ * ‖x‖) * (|C| * (1 + ‖x‖))) (K := K) hx ?_
      fun r hr => ?_
    · exact (hE'c.comp (continuous_add_ray z ϑ).continuousOn fun r hr => hsU r hr).mul
        continuousOn_const
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      exact norm_E'_le le_rfl hr (hb₀ r hr) (hb₁ r hr)
  have hlim : Tendsto (fun r : ℝ => cexp (-((z + ray ϑ r) * x)) * f (z + ray ϑ r)) atTop (𝓝 0) :=
    tendsto_zero_of_le hx fun r hr => norm_E_le le_rfl hr (hb₀ r hr)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim, ray_zero, add_zero, zero_sub]

/-- **Moving the start of the ray along a path.** If `f` is holomorphic on an open set containing
the rays `γ(t) + r e^{iϑ}`, `t₀ ≤ t ≤ t₁`, `r ≥ 0`, and `f`, `f'` are polynomially bounded on
them, then for `Re(x e^{iϑ}) > 0`
`∫_{γ(t₀) + ray} e^{-sx} f(s) ds = ∫_γ e^{-sx} f(s) ds + ∫_{γ(t₁) + ray} e^{-sx} f(s) ds`. -/
theorem rayLFrom_path {f : ℂ → ℂ} {ϑ : ℝ} {x : ℂ} (hx : 0 < (cexp (ϑ * I) * x).re)
    {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {U : Set ℂ} (hU : IsOpen U) (hfU : DifferentiableOn ℂ f U)
    (hsU : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → γ t + ray ϑ r ∈ U) {C : ℝ} {K : ℕ}
    (hb₀ : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → ‖f (γ t + ray ϑ r)‖ ≤ C * (1 + r) ^ K)
    (hb₁ : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r →
      ‖_root_.deriv f (γ t + ray ϑ r)‖ ≤ C * (1 + r) ^ K) :
    rayLFrom ϑ (γ t₀) f x
      = (∫ t in t₀..t₁, cexp (-(γ t * x)) * f (γ t) * γ' t) + rayLFrom ϑ (γ t₁) f x := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hγc.continuousOn
  obtain ⟨M', hM'⟩ :=
    (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hγ'.continuousOn
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' t₀ ⟨le_rfl, ht⟩)
  have hE'c : ContinuousOn (fun w => cexp (-(w * x)) * (_root_.deriv f w - x * f w)) U :=
    ((continuous_id.mul continuous_const).neg.cexp.continuousOn).mul
      ((hfU.deriv hU).continuousOn.sub (continuousOn_const.mul hfU.continuousOn))
  -- the fundamental theorem of calculus in `t`, for each `r`
  have houter : ∀ r : ℝ, 0 ≤ r →
      cexp (-((γ t₁ + ray ϑ r) * x)) * f (γ t₁ + ray ϑ r)
        - cexp (-((γ t₀ + ray ϑ r) * x)) * f (γ t₀ + ray ϑ r)
      = ∫ t in t₀..t₁, cexp (-((γ t + ray ϑ r) * x))
          * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * γ' t := by
    intro r hr
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => cexp (-((γ t + ray ϑ r) * x)) * f (γ t + ray ϑ r)) (fun t ht' => ?_) ?_
    · rw [uIcc_of_le ht] at ht'
      have h := (hasDerivAt_E hU hfU x (hsU t ht' r hr)).comp t ((hγ t).add_const (ray ϑ r))
      exact h
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact (hE'c.comp (hγc.add continuous_const).continuousOn fun t ht' => hsU t ht' r hr).mul
        hγ'.continuousOn
  -- integrability along the rays from `γ t₀` and `γ t₁`
  have hint : ∀ t ∈ Icc t₀ t₁, IntegrableOn (fun r : ℝ =>
      cexp (-((γ t + ray ϑ r) * x)) * f (γ t + ray ϑ r) * cexp (ϑ * I)) (Ioi 0) := by
    intro t ht'
    refine integrableOn_Ioi_of_le (B := Real.exp (M * ‖x‖) * (|C| * (1 + ‖x‖))) (K := K) hx ?_
      fun r hr => ?_
    · have hc1 : ContinuousOn (fun r : ℝ => f (γ t + ray ϑ r)) (Ici 0) :=
        hfU.continuousOn.comp (continuous_add_ray (γ t) ϑ).continuousOn fun r hr => hsU t ht' r hr
      exact ((((continuous_add_ray (γ t) ϑ).mul continuous_const).neg.cexp.continuousOn).mul
        hc1).mul continuousOn_const
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      exact norm_E_le (hM t ht') hr (hb₀ t ht' r hr)
  have hdiff : rayLFrom ϑ (γ t₁) f x - rayLFrom ϑ (γ t₀) f x
      = ∫ r in Ioi (0 : ℝ), (∫ t in t₀..t₁, cexp (-((γ t + ray ϑ r) * x))
          * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * γ' t) * cexp (ϑ * I) := by
    rw [rayLFrom, rayLFrom, ← integral_sub (hint t₁ ⟨ht, le_rfl⟩) (hint t₀ ⟨le_rfl, ht⟩)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← houter r (le_of_lt hr)]
    ring
  -- Fubini's theorem
  set G : ℝ → ℝ → ℂ := fun r t => cexp (-((γ t + ray ϑ r) * x))
    * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * γ' t * cexp (ϑ * I) with hG
  have hGc : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ Ioc t₀ t₁) := by
    have hmap : Continuous fun p : ℝ × ℝ => γ p.2 + ray ϑ p.1 :=
      (hγc.comp continuous_snd).add ((continuous_ray ϑ).comp continuous_fst)
    have hmaps : MapsTo (fun p : ℝ × ℝ => γ p.2 + ray ϑ p.1) (Ioi 0 ×ˢ Ioc t₀ t₁) U :=
      fun p hp => hsU p.2 (Ioc_subset_Icc_self hp.2) p.1 (le_of_lt hp.1)
    exact ((hE'c.comp hmap.continuousOn hmaps).mul
      (hγ'.comp continuous_snd).continuousOn).mul continuousOn_const
  have hInt : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc t₀ t₁))) := by
    have hg₁ : Integrable (fun r : ℝ => Real.exp (M * ‖x‖) * (|C| * (1 + ‖x‖)) * M'
        * ((1 + r) ^ K * Real.exp (-((cexp (ϑ * I) * x).re * r)))) (volume.restrict (Ioi 0)) :=
      (integrableOn_one_add_pow_mul_exp hx K).const_mul _
    have hg₂ : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc t₀ t₁)) :=
      (continuous_const.integrableOn_Icc (a := t₀) (b := t₁)).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' (hg₁.mul_prod hg₂) ?_ ?_
    · rw [Measure.prod_restrict]
      exact hGc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)).mpr
        (Eventually.of_forall fun p hp => ?_)
      have ht' : p.2 ∈ Icc t₀ t₁ := Ioc_subset_Icc_self hp.2
      have hr : 0 ≤ p.1 := le_of_lt hp.1
      have h1 := norm_E'_le (x := x) (hM p.2 ht') hr (hb₀ p.2 ht' p.1 hr) (hb₁ p.2 ht' p.1 hr)
      have h2 := hM' p.2 ht'
      simp only [Function.uncurry_def, hG, mul_one]
      rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      calc ‖cexp (-((γ p.2 + ray ϑ p.1) * x))
            * (_root_.deriv f (γ p.2 + ray ϑ p.1) - x * f (γ p.2 + ray ϑ p.1))‖ * ‖γ' p.2‖
          ≤ (Real.exp (M * ‖x‖) * (|C| * (1 + ‖x‖))
            * ((1 + p.1) ^ K * Real.exp (-((cexp (ϑ * I) * x).re * p.1)))) * M' :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hswap : ∫ r in Ioi (0 : ℝ), (∫ t in t₀..t₁, cexp (-((γ t + ray ϑ r) * x))
        * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * γ' t) * cexp (ϑ * I)
      = ∫ t in t₀..t₁, (∫ r in Ioi (0 : ℝ), cexp (-((γ t + ray ϑ r) * x))
          * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * cexp (ϑ * I)) * γ' t := by
    have h1 : ∀ r : ℝ, (∫ t in t₀..t₁, cexp (-((γ t + ray ϑ r) * x))
        * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * γ' t) * cexp (ϑ * I)
        = ∫ t in Ioc t₀ t₁, G r t := fun r => by
      rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le ht]
    have h2 : ∀ t : ℝ, (∫ r in Ioi (0 : ℝ), cexp (-((γ t + ray ϑ r) * x))
        * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * cexp (ϑ * I)) * γ' t
        = ∫ r in Ioi (0 : ℝ), G r t := fun t => by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [hG]
      ring
    simp_rw [h1, h2]
    rw [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hInt
  -- the fundamental theorem of calculus along the rays
  have hfinal : ∫ t in t₀..t₁, (∫ r in Ioi (0 : ℝ), cexp (-((γ t + ray ϑ r) * x))
        * (_root_.deriv f (γ t + ray ϑ r) - x * f (γ t + ray ϑ r)) * cexp (ϑ * I)) * γ' t
      = ∫ t in t₀..t₁, -(cexp (-(γ t * x)) * f (γ t) * γ' t) := by
    refine intervalIntegral.integral_congr fun t ht' => ?_
    rw [uIcc_of_le ht] at ht'
    rw [integral_deriv_along_ray hx hU hfU (hsU t ht') (hb₀ t ht') (hb₁ t ht')]
    ring
  have hres : rayLFrom ϑ (γ t₁) f x - rayLFrom ϑ (γ t₀) f x
      = -∫ t in t₀..t₁, cexp (-(γ t * x)) * f (γ t) * γ' t := by
    rw [hdiff, hswap, hfinal, intervalIntegral.integral_neg]
  linear_combination -hres

/-! ## Bounds on the rays from a path -/

/-- **Functions of `𝔸_N` are polynomially bounded on the rays from a path**, if these rays stay
in `Ω_N` and are not horizontal. -/
theorem ClassA.bound_path {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) {γ : ℝ → ℂ}
    (hγ : Continuous γ) {t₀ t₁ ϑ : ℝ} (hϑ : Real.sin ϑ ≠ 0)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → γ t + ray ϑ r ∈ Omega N) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r →
      ‖f (γ t + ray ϑ r)‖ ≤ C * (1 + r) ^ K := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hγ.continuousOn
  set M₀ := max M 0 with hM₀
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  set s₀ := |Real.sin ϑ| with hs₀
  have hs₀pos : 0 < s₀ := abs_pos.mpr hϑ
  have hs₀le : s₀ ≤ 1 := Real.abs_sin_le_one (x := ϑ)
  set R₀ := 2 * M₀ / s₀ + 1 with hR₀
  -- the compact part `r ≤ R₀`
  have hgc : Continuous fun p : ℝ × ℝ => γ p.1 + ray ϑ p.2 :=
    (hγ.comp continuous_fst).add ((continuous_ray ϑ).comp continuous_snd)
  have hKc : IsCompact ((fun p : ℝ × ℝ => γ p.1 + ray ϑ p.2) '' (Icc t₀ t₁ ×ˢ Icc 0 R₀)) :=
    (isCompact_Icc.prod isCompact_Icc).image hgc
  have hKsub : (fun p : ℝ × ℝ => γ p.1 + ray ϑ p.2) '' (Icc t₀ t₁ ×ˢ Icc 0 R₀) ⊆ Omega N := by
    rintro _ ⟨p, hp, rfl⟩
    exact hsub p.1 hp.1 p.2 hp.2.1
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hf.diff.continuousOn.mono hKsub)
  -- the far part lies in the sector `δ ≤ |arg s| ≤ π - δ`, `δ = s₀ / 4`
  set δ := s₀ / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδπ : δ ≤ π / 2 := by rw [hδ]; linarith [Real.one_le_pi_div_two]
  obtain ⟨Cδ, Kδ, hCδ⟩ := hf.bound δ hδ0
  refine ⟨max B 0 + |Cδ| * (1 + M₀) ^ Kδ, Kδ, fun t ht r hr => ?_⟩
  have hpow : 1 ≤ (1 + r) ^ Kδ := one_le_pow₀ (by linarith)
  have hγt : ‖γ t‖ ≤ M₀ := (hM t ht).trans (le_max_left _ _)
  have hD0 : 0 ≤ |Cδ| * (1 + M₀) ^ Kδ := by positivity
  rcases le_or_gt r R₀ with hrR | hrR
  · have h1 : ‖f (γ t + ray ϑ r)‖ ≤ B := hB _ ⟨(t, r), ⟨ht, hr, hrR⟩, rfl⟩
    calc ‖f (γ t + ray ϑ r)‖ ≤ max B 0 := h1.trans (le_max_left _ _)
      _ ≤ max B 0 + |Cδ| * (1 + M₀) ^ Kδ := le_add_of_nonneg_right hD0
      _ ≤ (max B 0 + |Cδ| * (1 + M₀) ^ Kδ) * (1 + r) ^ Kδ :=
          le_mul_of_one_le_right (by positivity) hpow
  · have hrpos : 0 < r := by
      have : 0 ≤ 2 * M₀ / s₀ := by positivity
      linarith
    have hMr : 2 * M₀ < r * s₀ := by
      have h1 : 2 * M₀ / s₀ < r := by linarith
      exact (div_lt_iff₀ hs₀pos).mp h1
    have hM₀r : M₀ ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hs₀le hrpos.le]
    have hwim : r * s₀ / 2 ≤ |(γ t + ray ϑ r).im| := by
      rw [add_im, im_ray]
      have h1 : |(γ t).im| ≤ M₀ := (abs_im_le_norm _).trans hγt
      obtain ⟨h2a, h2b⟩ := abs_le.mp h1
      rcases lt_or_gt_of_ne hϑ with hneg | hpos
      · have hs : s₀ = -Real.sin ϑ := by rw [hs₀, abs_of_neg hneg]
        rw [hs] at hMr ⊢
        have hneg' : (γ t).im + r * Real.sin ϑ < 0 := by nlinarith
        rw [abs_of_neg hneg']
        nlinarith
      · have hs : s₀ = Real.sin ϑ := by rw [hs₀, abs_of_pos hpos]
        rw [hs] at hMr ⊢
        have hpos' : 0 < (γ t).im + r * Real.sin ϑ := by nlinarith
        rw [abs_of_pos hpos']
        nlinarith
    have hwn : ‖γ t + ray ϑ r‖ ≤ M₀ + r :=
      (norm_add_le _ _).trans (by rw [norm_ray hr]; linarith)
    have hw0 : γ t + ray ϑ r ≠ 0 := by
      intro h0
      rw [h0, zero_im, abs_zero] at hwim
      nlinarith
    have hsec := mem_sector_of_le_abs_im hδ0 hδπ hw0 (by
      have h1 : Real.sin δ ≤ δ := (Real.sin_lt hδ0).le
      have h2 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith)
      calc Real.sin δ * ‖γ t + ray ϑ r‖ ≤ δ * (M₀ + r) :=
            mul_le_mul h1 hwn (norm_nonneg _) hδ0.le
        _ ≤ r * s₀ / 2 := by rw [hδ]; nlinarith [mul_le_mul_of_nonneg_left hM₀r hs₀pos.le]
        _ ≤ |(γ t + ray ϑ r).im| := hwim)
    have hle : 1 + ‖γ t + ray ϑ r‖ ≤ (1 + M₀) * (1 + r) := by nlinarith
    calc ‖f (γ t + ray ϑ r)‖ ≤ Cδ * (1 + ‖γ t + ray ϑ r‖) ^ Kδ := hCδ _ (Or.inl hsec)
      _ ≤ |Cδ| * ((1 + M₀) * (1 + r)) ^ Kδ :=
          mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) hle Kδ) (by positivity)
            (abs_nonneg _)
      _ = |Cδ| * (1 + M₀) ^ Kδ * (1 + r) ^ Kδ := by rw [mul_pow]; ring
      _ ≤ (max B 0 + |Cδ| * (1 + M₀) ^ Kδ) * (1 + r) ^ Kδ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_right _ _)) (by positivity)

/-- Bounds of `f` and `f'` with a common constant and exponent, for `f ∈ 𝔸_N`. -/
theorem ClassA.bound_path₂ {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) {γ : ℝ → ℂ}
    (hγ : Continuous γ) {t₀ t₁ ϑ : ℝ} (hϑ : Real.sin ϑ ≠ 0)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → γ t + ray ϑ r ∈ Omega N) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r →
      ‖f (γ t + ray ϑ r)‖ ≤ C * (1 + r) ^ K
        ∧ ‖_root_.deriv f (γ t + ray ϑ r)‖ ≤ C * (1 + r) ^ K := by
  obtain ⟨C₁, K₁, h₁⟩ := hf.bound_path hγ hϑ hsub
  obtain ⟨C₂, K₂, h₂⟩ := (hf.deriv hN).bound_path hγ hϑ hsub
  refine ⟨|C₁| + |C₂|, max K₁ K₂, fun t ht r hr => ⟨?_, ?_⟩⟩
  · calc ‖f (γ t + ray ϑ r)‖ ≤ C₁ * (1 + r) ^ K₁ := h₁ t ht r hr
      _ ≤ |C₁| * (1 + r) ^ max K₁ K₂ := le_abs_mul_pow (by linarith) (le_max_left _ _)
      _ ≤ (|C₁| + |C₂|) * (1 + r) ^ max K₁ K₂ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  · calc ‖_root_.deriv f (γ t + ray ϑ r)‖ ≤ C₂ * (1 + r) ^ K₂ := h₂ t ht r hr
      _ ≤ |C₂| * (1 + r) ^ max K₁ K₂ := le_abs_mul_pow (by linarith) (le_max_right _ _)
      _ ≤ (|C₁| + |C₂|) * (1 + r) ^ max K₁ K₂ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)

/-- **Rays from a path that avoid a point keep a positive distance from it.** -/
theorem exists_le_norm_sub_path {γ : ℝ → ℂ} (hγ : Continuous γ) {t₀ t₁ ϑ : ℝ} {n : ℂ}
    (hn : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → γ t + ray ϑ r ≠ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → c ≤ ‖n - (γ t + ray ϑ r)‖ := by
  rcases lt_or_ge t₁ t₀ with h | h
  · exact ⟨1, one_pos, fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr h)⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hγ.continuousOn
  set R₁ := max M 0 + ‖n‖ + 1 with hR₁
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hφc : Continuous fun p : ℝ × ℝ => ‖n - (γ p.1 + ray ϑ p.2)‖ :=
    (continuous_const.sub ((hγ.comp continuous_fst).add
      ((continuous_ray ϑ).comp continuous_snd))).norm
  obtain ⟨p₀, hp₀, hmin⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := R₁))).exists_isMinOn
      ⟨(t₀, 0), ⟨le_rfl, h⟩, le_rfl, hR₁0⟩ hφc.continuousOn
  have hc₀ : 0 < ‖n - (γ p₀.1 + ray ϑ p₀.2)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hn p₀.1 hp₀.1 p₀.2 hp₀.2.1).symm)
  refine ⟨min ‖n - (γ p₀.1 + ray ϑ p₀.2)‖ 1, lt_min hc₀ one_pos, fun t ht r hr => ?_⟩
  rcases le_or_gt r R₁ with hrR | hrR
  · exact (min_le_left _ _).trans (isMinOn_iff.mp hmin (t, r) ⟨ht, hr, hrR⟩)
  · refine (min_le_right _ _).trans ?_
    have hγt : ‖γ t‖ ≤ max M 0 := (hM t ht).trans (le_max_left _ _)
    have h1 : ‖ray ϑ r‖ ≤ ‖n - (γ t + ray ϑ r)‖ + ‖n‖ + ‖γ t‖ := by
      have e : ray ϑ r = -(n - (γ t + ray ϑ r)) + n - γ t := by ring
      calc ‖ray ϑ r‖ = ‖-(n - (γ t + ray ϑ r)) + n - γ t‖ := by rw [← e]
        _ ≤ ‖-(n - (γ t + ray ϑ r)) + n‖ + ‖γ t‖ := norm_sub_le _ _
        _ ≤ ‖-(n - (γ t + ray ϑ r))‖ + ‖n‖ + ‖γ t‖ := by
            gcongr
            exact norm_add_le _ _
        _ = ‖n - (γ t + ray ϑ r)‖ + ‖n‖ + ‖γ t‖ := by rw [norm_neg]
    rw [norm_ray hr] at h1
    linarith

/-- Bounds for `ĝ(s)/(n - s)` from bounds for `ĝ`, `ĝ'` and `|n - s| ≥ c`. -/
theorem norm_div_sub_le {g : ℂ → ℂ} {n w : ℂ} {c C P : ℝ} (hc : 0 < c) (hd : c ≤ ‖n - w‖)
    (hP : 0 ≤ P) (hg₀ : ‖g w‖ ≤ C * P) (hg₁ : ‖_root_.deriv g w‖ ≤ C * P)
    (hgd : DifferentiableAt ℂ g w) :
    ‖g w / (n - w)‖ ≤ (|C| / c + |C| / c ^ 2) * P
      ∧ ‖_root_.deriv (fun s => g s / (n - s)) w‖ ≤ (|C| / c + |C| / c ^ 2) * P := by
  have hd0 : 0 < ‖n - w‖ := lt_of_lt_of_le hc hd
  have hne : n - w ≠ 0 := norm_pos_iff.mp hd0
  have hg₀' : ‖g w‖ ≤ |C| * P := hg₀.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hP)
  have hg₁' : ‖_root_.deriv g w‖ ≤ |C| * P :=
    hg₁.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hP)
  have hq1 : ‖g w / (n - w)‖ ≤ |C| / c * P := by
    rw [norm_div, div_le_iff₀ hd0]
    calc ‖g w‖ ≤ |C| * P := hg₀'
      _ = |C| / c * P * c := by field_simp
      _ ≤ |C| / c * P * ‖n - w‖ := mul_le_mul_of_nonneg_left hd (by positivity)
  have hq2 : ‖g w / (n - w) ^ 2‖ ≤ |C| / c ^ 2 * P := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    calc ‖g w‖ ≤ |C| * P := hg₀'
      _ = |C| / c ^ 2 * P * c ^ 2 := by field_simp
      _ ≤ |C| / c ^ 2 * P * ‖n - w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hd 2) (by positivity)
  have hq3 : ‖_root_.deriv g w / (n - w)‖ ≤ |C| / c * P := by
    rw [norm_div, div_le_iff₀ hd0]
    calc ‖_root_.deriv g w‖ ≤ |C| * P := hg₁'
      _ = |C| / c * P * c := by field_simp
      _ ≤ |C| / c * P * ‖n - w‖ := mul_le_mul_of_nonneg_left hd (by positivity)
  have hderiv : _root_.deriv (fun s => g s / (n - s)) w
      = _root_.deriv g w / (n - w) + g w / (n - w) ^ 2 := by
    have h : HasDerivAt (fun s => g s / (n - s))
        ((_root_.deriv g w * (n - w) - g w * (0 - 1)) / (n - w) ^ 2) w :=
      hgd.hasDerivAt.div ((hasDerivAt_const w n).sub (hasDerivAt_id w)) hne
    rw [h.deriv]
    field_simp
    ring
  refine ⟨hq1.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hP), ?_⟩
  rw [hderiv]
  calc ‖_root_.deriv g w / (n - w) + g w / (n - w) ^ 2‖
      ≤ |C| / c * P + |C| / c ^ 2 * P := (norm_add_le _ _).trans (add_le_add hq3 hq2)
    _ = (|C| / c + |C| / c ^ 2) * P := by ring

end Separatrix.Laplace
