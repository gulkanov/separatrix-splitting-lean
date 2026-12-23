module

public import Separatrix.Laplace.HatComplex
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Laplace integrals along rays; Lemma 11.6(1)-(2) except the convolution (Section 11.2)

* `ray ϑ r = r e^{iϑ}` and the closed sectors `sector a b = {r e^{iϑ} : r ≥ 0, a ≤ ϑ ≤ b}`.
* `rayL ϑ f x = ∫₀^{∞ e^{iϑ}} e^{-s x} f(s) ds`, parametrized by `s = r e^{iϑ}`.
* `LapAdm f a b`: `f` is holomorphic near the closed sector and `f`, `f'` are polynomially bounded
  on it. Functions of `𝔸_N` are admissible on every closed sector inside `0 < |arg s| < π`.
* The integral converges for `Re(x e^{iϑ}) > 0` and is holomorphic there, with
  `∂ₓ rayL ϑ f = rayL ϑ (-s f)` (Lemma 11.6(1), second rule, along one ray).
* `rayL_eq`: the integrals along two rays agree when `Re(x e^{iϑ}) > 0` for all directions `ϑ`
  between them. The derivative in `ϑ` is a boundary term that vanishes.
* `Lplus`, `Lminus`: the transforms `𝓛^±` on `ℂ ∖ (±i)[0, ∞)`, given by the ray of direction
  `thetaPlus x = π/2 - arg(ix)/2`, resp. `thetaMinus x = thetaPlus (-x) - π`. They are
  holomorphic there (`hasDerivAt_Lplus`), and the other rules of Lemma 11.6(1) hold for them
  (`Lplus_mul_x`, `Lplus_pow_div` and the `𝓛⁻` versions).
* `Lplus_decay`: Lemma 11.6(2) for `𝓛⁺`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

/-! ## Rays -/

/-- The point `r e^{iϑ}` of the ray of direction `ϑ`. -/
def ray (ϑ r : ℝ) : ℂ := (r : ℂ) * cexp (ϑ * I)

theorem norm_ray {ϑ r : ℝ} (hr : 0 ≤ r) : ‖ray ϑ r‖ = r := by
  rw [ray, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_exp_ofReal_mul_I,
    mul_one]

theorem re_ray_mul (ϑ r : ℝ) (x : ℂ) : (ray ϑ r * x).re = r * (cexp (ϑ * I) * x).re := by
  rw [ray, mul_assoc, re_ofReal_mul]

theorem norm_cexp_neg_ray_mul (ϑ r : ℝ) (x : ℂ) :
    ‖cexp (-(ray ϑ r * x))‖ = Real.exp (-(r * (cexp (ϑ * I) * x).re)) := by
  rw [Complex.norm_exp, neg_re, re_ray_mul]

theorem arg_ray {ϑ r : ℝ} (hr : 0 < r) (hϑ : ϑ ∈ Ioc (-π) π) : arg (ray ϑ r) = ϑ := by
  rw [ray, arg_ofReal_mul hr, exp_mul_I, arg_cos_add_sin_mul_I hϑ]

theorem continuous_ray (ϑ : ℝ) : Continuous fun r : ℝ => ray ϑ r :=
  continuous_ofReal.mul continuous_const

/-- The Laplace integral along the ray of direction `ϑ`:
`∫₀^{∞ e^{iϑ}} e^{-s x} f(s) ds = ∫₀^∞ e^{-r e^{iϑ} x} f(r e^{iϑ}) e^{iϑ} dr`. -/
def rayL (ϑ : ℝ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (-(ray ϑ r * x)) * f (ray ϑ r) * cexp (ϑ * I)

/-! ## Closed sectors and admissible functions -/

/-- The closed sector `{r e^{iϑ} : r ≥ 0, a ≤ ϑ ≤ b}`. -/
def sector (a b : ℝ) : Set ℂ := {s | ∃ r : ℝ, 0 ≤ r ∧ ∃ ϑ ∈ Icc a b, s = ray ϑ r}

theorem ray_mem_sector {a b ϑ r : ℝ} (hr : 0 ≤ r) (hϑ : ϑ ∈ Icc a b) : ray ϑ r ∈ sector a b :=
  ⟨r, hr, ϑ, hϑ, rfl⟩

/-- `f` is holomorphic on a neighbourhood of the closed sector, and `f`, `f'` are polynomially
bounded on it. -/
structure LapAdm (f : ℂ → ℂ) (a b : ℝ) : Prop where
  diff : ∃ U : Set ℂ, IsOpen U ∧ sector a b ⊆ U ∧ DifferentiableOn ℂ f U
  bound : ∃ C : ℝ, ∃ K : ℕ, ∀ s ∈ sector a b,
    ‖f s‖ ≤ C * (1 + ‖s‖) ^ K ∧ ‖_root_.deriv f s‖ ≤ C * (1 + ‖s‖) ^ K

theorem sector_subset_Sigma {N a b δ : ℝ} (hN : 0 ≤ N)
    (hab : ∀ ϑ ∈ Icc a b, ϑ ∈ Ioc (-π) π ∧ δ ≤ |ϑ| ∧ |ϑ| ≤ π - δ) :
    sector a b ⊆ Sigma N δ := by
  rintro s ⟨r, hr, ϑ, hϑ, rfl⟩
  rcases eq_or_lt_of_le hr with h0 | hpos
  · right
    rw [← h0, ray, ofReal_zero, zero_mul, mem_closedBall, dist_self]
    positivity
  · left
    obtain ⟨hI, h1, h2⟩ := hab ϑ hϑ
    rw [mem_ofPred_eq, arg_ray hpos hI]
    exact ⟨h1, h2⟩

/-- Functions of `𝔸_N` are admissible on every closed sector `a ≤ ϑ ≤ b` with
`δ ≤ |ϑ| ≤ π - δ`. -/
theorem ClassA.lapAdm {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) {a b δ : ℝ}
    (hδ : 0 < δ) (hab : ∀ ϑ ∈ Icc a b, ϑ ∈ Ioc (-π) π ∧ δ ≤ |ϑ| ∧ |ϑ| ≤ π - δ) :
    LapAdm f a b := by
  have hsub := sector_subset_Sigma hN.le hab
  refine ⟨⟨Omega N, isOpen_Omega N, hsub.trans (Sigma_subset_Omega hN hδ), hf.diff⟩, ?_⟩
  obtain ⟨C₁, K₁, h₁⟩ := hf.bound δ hδ
  obtain ⟨C₂, K₂, h₂⟩ := (hf.deriv hN).bound δ hδ
  refine ⟨max |C₁| |C₂|, max K₁ K₂, fun s hs => ⟨?_, ?_⟩⟩
  · calc ‖f s‖ ≤ C₁ * (1 + ‖s‖) ^ K₁ := h₁ s (hsub hs)
      _ ≤ |C₁| * (1 + ‖s‖) ^ max K₁ K₂ :=
          le_abs_mul_pow (one_le_one_add_norm s) (le_max_left _ _)
      _ ≤ max |C₁| |C₂| * (1 + ‖s‖) ^ max K₁ K₂ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _)
  · calc ‖_root_.deriv f s‖ ≤ C₂ * (1 + ‖s‖) ^ K₂ := h₂ s (hsub hs)
      _ ≤ |C₂| * (1 + ‖s‖) ^ max K₁ K₂ :=
          le_abs_mul_pow (one_le_one_add_norm s) (le_max_right _ _)
      _ ≤ max |C₁| |C₂| * (1 + ‖s‖) ^ max K₁ K₂ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by positivity) _)

/-! ## Convergence -/

theorem one_add_pow_le {r : ℝ} (hr : 0 ≤ r) (K : ℕ) : (1 + r) ^ K ≤ 2 ^ K * (1 + r ^ K) := by
  rcases le_or_gt r 1 with h1 | h1
  · calc (1 + r) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
      _ ≤ 2 ^ K * (1 + r ^ K) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg hr K])
  · calc (1 + r) ^ K ≤ (2 * r) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
      _ = 2 ^ K * r ^ K := mul_pow _ _ _
      _ ≤ 2 ^ K * (1 + r ^ K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem integrableOn_one_add_pow_mul_exp {c : ℝ} (hc : 0 < c) (K : ℕ) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ K * Real.exp (-(c * r))) (Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => Real.exp (-c * r)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hc
  have h2 : IntegrableOn (fun r : ℝ => r ^ (K : ℝ) * Real.exp (-c * r ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) one_pos hc
  have h2' : IntegrableOn (fun r : ℝ => r ^ K * Real.exp (-c * r)) (Ioi 0) :=
    h2.congr_fun (fun r _ => by simp only [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
  refine Integrable.mono' ((h1.add h2').const_mul (2 ^ K))
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he : 0 < Real.exp (-c * r) := Real.exp_pos _
  calc (1 + r) ^ K * Real.exp (-(c * r)) ≤ 2 ^ K * (1 + r ^ K) * Real.exp (-c * r) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right (one_add_pow_le hr0 K) (Real.exp_pos _).le
    _ = 2 ^ K * (Real.exp (-c * r) + r ^ K * Real.exp (-c * r)) := by ring

/-- The integrand of `rayL` is integrable when `Re(x e^{iϑ}) ≥ c > 0` and `f` is continuous and
polynomially bounded on the ray. -/
theorem integrableOn_rayL_integrand {f : ℂ → ℂ} {ϑ c C : ℝ} {K : ℕ} {x : ℂ} (hc : 0 < c)
    (hx : c ≤ (cexp (ϑ * I) * x).re)
    (hcont : ContinuousOn (fun r : ℝ => f (ray ϑ r)) (Ici 0))
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C * (1 + r) ^ K) :
    IntegrableOn (fun r : ℝ => cexp (-(ray ϑ r * x)) * f (ray ϑ r) * cexp (ϑ * I)) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_one_add_pow_mul_exp hc K).const_mul |C|) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((((continuous_ray ϑ).mul continuous_const).neg.cexp.continuousOn).mul
      (hcont.mono Ioi_subset_Ici_self)).mul continuousOn_const
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    rw [norm_mul, norm_mul, norm_cexp_neg_ray_mul, norm_exp_ofReal_mul_I, mul_one]
    have he : Real.exp (-(r * (cexp (ϑ * I) * x).re)) ≤ Real.exp (-(c * r)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx hr0])
    calc Real.exp (-(r * (cexp (ϑ * I) * x).re)) * ‖f (ray ϑ r)‖
        ≤ Real.exp (-(c * r)) * (|C| * (1 + r) ^ K) :=
          mul_le_mul he ((hb r hr0).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (by positivity))) (norm_nonneg _) (Real.exp_pos _).le
      _ = |C| * ((1 + r) ^ K * Real.exp (-(c * r))) := by ring

/-- `x ↦ rayL ϑ f x` is holomorphic on the half-plane `Re(x e^{iϑ}) > 0`, with derivative
`rayL ϑ (-s f)`. -/
theorem hasDerivAt_rayL {f : ℂ → ℂ} {ϑ C : ℝ} {K : ℕ}
    (hcont : ContinuousOn (fun r : ℝ => f (ray ϑ r)) (Ici 0))
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C * (1 + r) ^ K) {x₀ : ℂ}
    (hx₀ : 0 < (cexp (ϑ * I) * x₀).re) :
    HasDerivAt (rayL ϑ f) (rayL ϑ (fun s => -s * f s) x₀) x₀ := by
  set c := (cexp (ϑ * I) * x₀).re / 2 with hc
  have hc0 : 0 < c := by positivity
  have hnear : ∀ x ∈ ball x₀ c, c ≤ (cexp (ϑ * I) * x).re := by
    intro x hx
    have h1 : |(cexp (ϑ * I) * x).re - (cexp (ϑ * I) * x₀).re| ≤ ‖x - x₀‖ := by
      calc |(cexp (ϑ * I) * x).re - (cexp (ϑ * I) * x₀).re|
          = |(cexp (ϑ * I) * (x - x₀)).re| := by rw [mul_sub, sub_re]
        _ ≤ ‖cexp (ϑ * I) * (x - x₀)‖ := abs_re_le_norm _
        _ = ‖x - x₀‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [mem_ball, dist_eq_norm] at hx
    have h2 := (abs_sub_lt_iff.mp (lt_of_le_of_lt h1 hx)).2
    linarith
  have hmeas : ∀ x : ℂ, AEStronglyMeasurable
      (fun r : ℝ => cexp (-(ray ϑ r * x)) * f (ray ϑ r) * cexp (ϑ * I))
      (volume.restrict (Ioi 0)) := fun x =>
    ContinuousOn.aestronglyMeasurable (((((continuous_ray ϑ).mul continuous_const).neg.cexp
      ).continuousOn.mul (hcont.mono Ioi_subset_Ici_self)).mul continuousOn_const)
      measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable
      (fun r : ℝ => cexp (-(ray ϑ r * x₀)) * (-(ray ϑ r) * f (ray ϑ r)) * cexp (ϑ * I))
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (((((continuous_ray ϑ).mul continuous_const).neg.cexp
      ).continuousOn.mul ((continuous_ray ϑ).neg.continuousOn.mul
        (hcont.mono Ioi_subset_Ici_self))).mul continuousOn_const) measurableSet_Ioi
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun x r => cexp (-(ray ϑ r * x)) * f (ray ϑ r) * cexp (ϑ * I))
    (F' := fun x r => cexp (-(ray ϑ r * x)) * (-(ray ϑ r) * f (ray ϑ r)) * cexp (ϑ * I))
    (x₀ := x₀) (s := ball x₀ c)
    (bound := fun r => |C| * ((1 + r) ^ (K + 1) * Real.exp (-(c * r))))
    (ball_mem_nhds x₀ hc0) (Eventually.of_forall fun x => hmeas x)
    (integrableOn_rayL_integrand (c := c) hc0 (by linarith) hcont hb) hmeas' ?_
    ((integrableOn_one_add_pow_mul_exp hc0 (K + 1)).const_mul |C|) ?_
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr x hx => ?_)
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have hxc := hnear x hx
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_cexp_neg_ray_mul, norm_ray hr0,
      norm_exp_ofReal_mul_I, mul_one]
    have he : Real.exp (-(r * (cexp (ϑ * I) * x).re)) ≤ Real.exp (-(c * r)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hxc hr0])
    have hf' : ‖f (ray ϑ r)‖ ≤ |C| * (1 + r) ^ K :=
      (hb r hr0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc Real.exp (-(r * (cexp (ϑ * I) * x).re)) * (r * ‖f (ray ϑ r)‖)
        ≤ Real.exp (-(c * r)) * ((1 + r) * (|C| * (1 + r) ^ K)) :=
          mul_le_mul he (mul_le_mul (by linarith) hf' (norm_nonneg _) (by positivity))
            (by positivity) (Real.exp_pos _).le
      _ = |C| * ((1 + r) ^ (K + 1) * Real.exp (-(c * r))) := by ring
  · refine Eventually.of_forall fun r x _ => ?_
    have h := ((((hasDerivAt_id x).const_mul (ray ϑ r)).neg).cexp.mul_const
      (f (ray ϑ r))).mul_const (cexp (ϑ * I))
    refine h.congr_deriv ?_
    simp only [id, mul_one, Pi.neg_apply]
    ring

/-! ## Independence of the direction of the ray -/

theorem tendsto_one_add_pow_mul_exp {c : ℝ} (hc : 0 < c) (K : ℕ) :
    Tendsto (fun r : ℝ => (1 + r) ^ K * Real.exp (-(c * r))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.exp (-(c * r))) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simpa [Real.rpow_zero, neg_mul] using this
  have h2 : Tendsto (fun r : ℝ => r ^ K * Real.exp (-(c * r))) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K c hc
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [Real.rpow_natCast, neg_mul]
  have h3 : Tendsto (fun r : ℝ => 2 ^ K * (Real.exp (-(c * r)) + r ^ K * Real.exp (-(c * r))))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul (2 ^ K)
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_ge_atTop 0] with r hr
    positivity
  · filter_upwards [eventually_ge_atTop 0] with r hr
    calc (1 + r) ^ K * Real.exp (-(c * r)) ≤ 2 ^ K * (1 + r ^ K) * Real.exp (-(c * r)) :=
          mul_le_mul_of_nonneg_right (one_add_pow_le hr K) (Real.exp_pos _).le
      _ = 2 ^ K * (Real.exp (-(c * r)) + r ^ K * Real.exp (-(c * r))) := by ring

theorem hasDerivAt_cexp_angle (ϑ : ℝ) :
    HasDerivAt (fun ϑ : ℝ => cexp (ϑ * I)) (cexp (ϑ * I) * I) ϑ := by
  have h := ((hasDerivAt_id ϑ).ofReal_comp.mul_const I).cexp
  simpa using h

/-- The derivative of `ϑ ↦ rayL ϑ f x` vanishes (the derivative of the integrand in `ϑ` is
`i e^{iϑ} ∂_r [r e^{-r e^{iϑ} x} f(r e^{iϑ})]`). -/
theorem hasDerivAt_rayL_angle {f : ℂ → ℂ} {a b : ℝ} (hf : LapAdm f a b) {ϑ₀ : ℝ}
    (hϑ₀ : ϑ₀ ∈ Ioo a b) {x : ℂ} (hx : 0 < (cexp (ϑ₀ * I) * x).re) :
    HasDerivAt (fun ϑ => rayL ϑ f x) 0 ϑ₀ := by
  obtain ⟨U, hU, hsU, hdf⟩ := hf.diff
  obtain ⟨C, K, hCK⟩ := hf.bound
  have hcf : ContinuousOn f U := hdf.continuousOn
  have hcd : ContinuousOn (_root_.deriv f) U := (hdf.deriv hU).continuousOn
  set c := (cexp (ϑ₀ * I) * x).re / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ ϑ ∈ ball ϑ₀ ε, ϑ ∈ Ioo a b ∧ c ≤ (cexp (ϑ * I) * x).re := by
    have h1 : Ioo a b ∈ 𝓝 ϑ₀ := isOpen_Ioo.mem_nhds hϑ₀
    have h2 : {ϑ : ℝ | c < (cexp (ϑ * I) * x).re} ∈ 𝓝 ϑ₀ :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
        change c < (cexp (ϑ₀ * I) * x).re
        linarith)
    obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
    exact ⟨ε, hε0, fun ϑ hϑ => ⟨(hε hϑ).1, le_of_lt (hε hϑ).2⟩⟩
  have hmem : ∀ ϑ ∈ Icc a b, ∀ r : ℝ, 0 ≤ r → ray ϑ r ∈ U := fun ϑ hϑ r hr =>
    hsU (ray_mem_sector hr hϑ)
  have hcont_r : ∀ ϑ ∈ Icc a b, ContinuousOn (fun r : ℝ => f (ray ϑ r)) (Ici 0) := fun ϑ hϑ =>
    hcf.comp (continuous_ray ϑ).continuousOn fun r hr => hmem ϑ hϑ r hr
  have hcontd_r : ∀ ϑ ∈ Icc a b, ContinuousOn (fun r : ℝ => _root_.deriv f (ray ϑ r)) (Ici 0) :=
    fun ϑ hϑ => hcd.comp (continuous_ray ϑ).continuousOn fun r hr => hmem ϑ hϑ r hr
  have hϑ₀' : ϑ₀ ∈ Icc a b := Ioo_subset_Icc_self hϑ₀
  -- the derivative of the integrand in `ϑ`
  set G : ℝ → ℝ → ℂ := fun ϑ r => cexp (-(ray ϑ r * x)) * f (ray ϑ r)
    + r * (cexp (-(ray ϑ r * x)) * (-(cexp (ϑ * I) * x) * f (ray ϑ r)
      + _root_.deriv f (ray ϑ r) * cexp (ϑ * I))) with hG
  have hbnd : ∀ ϑ ∈ ball ϑ₀ ε, ∀ r : ℝ, 0 ≤ r →
      ‖G ϑ r‖ ≤ (2 + ‖x‖) * |C| * ((1 + r) ^ (K + 1) * Real.exp (-(c * r))) := by
    intro ϑ hϑ r hr
    obtain ⟨hϑab, hϑc⟩ := hε ϑ hϑ
    obtain ⟨hf1, hf2⟩ := hCK _ (ray_mem_sector hr (Ioo_subset_Icc_self hϑab))
    rw [norm_ray hr] at hf1 hf2
    have hf1' : ‖f (ray ϑ r)‖ ≤ |C| * (1 + r) ^ K :=
      hf1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have hf2' : ‖_root_.deriv f (ray ϑ r)‖ ≤ |C| * (1 + r) ^ K :=
      hf2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have he : ‖cexp (-(ray ϑ r * x))‖ ≤ Real.exp (-(c * r)) := by
      rw [norm_cexp_neg_ray_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hϑc hr])
    have hE : ‖cexp (ϑ * I)‖ = 1 := norm_exp_ofReal_mul_I ϑ
    have hP : 0 ≤ (1 + r) ^ K := by positivity
    calc ‖G ϑ r‖ ≤ ‖cexp (-(ray ϑ r * x))‖ * ‖f (ray ϑ r)‖
          + r * (‖cexp (-(ray ϑ r * x))‖ * (‖x‖ * ‖f (ray ϑ r)‖
            + ‖_root_.deriv f (ray ϑ r)‖)) := by
          simp only [hG]
          refine (norm_add_le _ _).trans (add_le_add (by rw [norm_mul]) ?_)
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hr
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg, norm_mul, hE, one_mul]
          · rw [norm_mul, hE, mul_one]
      _ ≤ Real.exp (-(c * r)) * (|C| * (1 + r) ^ K)
          + r * (Real.exp (-(c * r)) * (‖x‖ * (|C| * (1 + r) ^ K) + |C| * (1 + r) ^ K)) := by
          gcongr
      _ ≤ (2 + ‖x‖) * |C| * ((1 + r) ^ (K + 1) * Real.exp (-(c * r))) := by
          have hr1 : r ≤ 1 + r := by linarith
          have hX : 0 ≤ |C| * (1 + r) ^ K * Real.exp (-(c * r)) := by positivity
          have hN : 0 ≤ ‖x‖ := norm_nonneg x
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left hr1 hX, mul_nonneg hN hX,
            mul_le_mul_of_nonneg_left hr1 (mul_nonneg hN hX)]
  have hmeasF : ∀ ϑ ∈ Icc a b, AEStronglyMeasurable
      (fun r : ℝ => cexp (-(ray ϑ r * x)) * f (ray ϑ r) * cexp (ϑ * I))
      (volume.restrict (Ioi 0)) := fun ϑ hϑ =>
    ContinuousOn.aestronglyMeasurable (((((continuous_ray ϑ).mul continuous_const).neg.cexp
      ).continuousOn.mul ((hcont_r ϑ hϑ).mono Ioi_subset_Ici_self)).mul continuousOn_const)
      measurableSet_Ioi
  have hcontG : ContinuousOn (G ϑ₀) (Ici 0) := by
    simp only [hG]
    refine ((((continuous_ray ϑ₀).mul continuous_const).neg.cexp.continuousOn).mul
      (hcont_r ϑ₀ hϑ₀')).add ?_
    exact continuous_ofReal.continuousOn.mul ((((continuous_ray ϑ₀).mul
      continuous_const).neg.cexp.continuousOn).mul ((continuousOn_const.mul
      (hcont_r ϑ₀ hϑ₀')).add ((hcontd_r ϑ₀ hϑ₀').mul continuousOn_const)))
  have hmeasF' : AEStronglyMeasurable (fun r : ℝ => I * cexp (ϑ₀ * I) * G ϑ₀ r)
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (continuousOn_const.mul
      (hcontG.mono Ioi_subset_Ici_self)) measurableSet_Ioi
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun ϑ r => cexp (-(ray ϑ r * x)) * f (ray ϑ r) * cexp (ϑ * I))
    (F' := fun ϑ r => I * cexp (ϑ * I) * G ϑ r)
    (x₀ := ϑ₀) (s := ball ϑ₀ ε)
    (bound := fun r => (2 + ‖x‖) * |C| * ((1 + r) ^ (K + 1) * Real.exp (-(c * r))))
    (ball_mem_nhds ϑ₀ hε0)
    (Filter.eventually_of_mem (ball_mem_nhds ϑ₀ hε0) fun ϑ hϑ =>
      hmeasF ϑ (Ioo_subset_Icc_self (hε ϑ hϑ).1))
    (integrableOn_rayL_integrand (c := c) hc0 (by linarith) (hcont_r ϑ₀ hϑ₀') fun r hr => by
      have := (hCK _ (ray_mem_sector hr hϑ₀')).1
      rwa [norm_ray hr] at this)
    hmeasF' ?_ ((integrableOn_one_add_pow_mul_exp hc0 (K + 1)).const_mul ((2 + ‖x‖) * |C|)) ?_
  · -- the derivative of `ϑ ↦ rayL ϑ f x` at `ϑ₀` is `∫ i e^{iϑ₀} G ϑ₀ = 0`
    have hint0 : ∫ r in Ioi (0 : ℝ), G ϑ₀ r = 0 := by
      have hgderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt
          (fun r : ℝ => (r : ℂ) * (cexp (-(ray ϑ₀ r * x)) * f (ray ϑ₀ r))) (G ϑ₀ r) r := by
        intro r hr
        have hray : HasDerivAt (fun r : ℝ => ray ϑ₀ r) (cexp (ϑ₀ * I)) r := by
          have h := (hasDerivAt_id r).ofReal_comp.mul_const (cexp (ϑ₀ * I))
          simpa [ray] using h
        have hA : HasDerivAt (fun r : ℝ => cexp (-(ray ϑ₀ r * x)))
            (cexp (-(ray ϑ₀ r * x)) * -(cexp (ϑ₀ * I) * x)) r :=
          (hray.mul_const x).neg.cexp
        have hB : HasDerivAt (fun r : ℝ => f (ray ϑ₀ r))
            (_root_.deriv f (ray ϑ₀ r) * cexp (ϑ₀ * I)) r :=
          (hdf.differentiableAt (hU.mem_nhds (hmem ϑ₀ hϑ₀' r (le_of_lt hr)))).hasDerivAt.comp r hray
        have h := (hasDerivAt_id r).ofReal_comp.mul (hA.mul hB)
        refine h.congr_deriv ?_
        simp only [hG, id, Pi.mul_apply]
        push_cast
        ring
      have hlim : Tendsto (fun r : ℝ => (r : ℂ) * (cexp (-(ray ϑ₀ r * x)) * f (ray ϑ₀ r))) atTop
          (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          ((tendsto_one_add_pow_mul_exp (c := c) hc0 (K + 1)).const_mul |C| |>.trans ?_)
        · filter_upwards [eventually_ge_atTop 0] with r hr
          obtain ⟨hf1, -⟩ := hCK _ (ray_mem_sector hr hϑ₀')
          rw [norm_ray hr] at hf1
          have he : ‖cexp (-(ray ϑ₀ r * x))‖ ≤ Real.exp (-(c * r)) := by
            rw [norm_cexp_neg_ray_mul]
            exact Real.exp_le_exp.mpr (by nlinarith [(hε ϑ₀ (mem_ball_self hε0)).2])
          rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
          calc r * (‖cexp (-(ray ϑ₀ r * x))‖ * ‖f (ray ϑ₀ r)‖)
              ≤ (1 + r) * (Real.exp (-(c * r)) * (|C| * (1 + r) ^ K)) :=
                mul_le_mul (by linarith) (mul_le_mul he (hf1.trans
                  (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (norm_nonneg _)
                  (Real.exp_pos _).le) (by positivity) (by positivity)
            _ = |C| * ((1 + r) ^ (K + 1) * Real.exp (-(c * r))) := by ring
        · simp
      have hGint : IntegrableOn (G ϑ₀) (Ioi 0) := by
        refine Integrable.mono' ((integrableOn_one_add_pow_mul_exp hc0 (K + 1)).const_mul
          ((2 + ‖x‖) * |C|)) (hcontG.mono Ioi_subset_Ici_self |>.aestronglyMeasurable
            measurableSet_Ioi) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
        exact hbnd ϑ₀ (mem_ball_self hε0) r (le_of_lt hr)
      have h := integral_Ioi_of_hasDerivAt_of_tendsto
        (continuous_ofReal.continuousAt.continuousWithinAt.mul
          ((((continuous_ray ϑ₀).mul continuous_const).neg.cexp.continuousAt.continuousWithinAt
          ).mul ((hcont_r ϑ₀ hϑ₀') 0 (mem_Ici.mpr le_rfl)))) hgderiv hGint hlim
      simpa using h
    have h2 : ∫ r in Ioi (0 : ℝ), I * cexp (ϑ₀ * I) * G ϑ₀ r = 0 := by
      rw [integral_const_mul, hint0, mul_zero]
    have := key.2
    rw [h2] at this
    exact this
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ϑ hϑ => ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_exp_ofReal_mul_I, one_mul]
    exact hbnd ϑ hϑ r (le_of_lt hr)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ϑ hϑ => ?_)
    have hϑab : ϑ ∈ Icc a b := Ioo_subset_Icc_self (hε ϑ hϑ).1
    have hE := hasDerivAt_cexp_angle ϑ
    have hray : HasDerivAt (fun ϑ : ℝ => ray ϑ r) ((r : ℂ) * (cexp (ϑ * I) * I)) ϑ := by
      simpa [ray] using hE.const_mul (r : ℂ)
    have hA : HasDerivAt (fun ϑ : ℝ => cexp (-(ray ϑ r * x)))
        (cexp (-(ray ϑ r * x)) * -((r : ℂ) * (cexp (ϑ * I) * I) * x)) ϑ :=
      (hray.mul_const x).neg.cexp
    have hB : HasDerivAt (fun ϑ : ℝ => f (ray ϑ r))
        (_root_.deriv f (ray ϑ r) * ((r : ℂ) * (cexp (ϑ * I) * I))) ϑ :=
      (hdf.differentiableAt (hU.mem_nhds (hmem ϑ hϑab r (le_of_lt hr)))).hasDerivAt.comp ϑ hray
    have h := (hA.mul hB).mul hE
    refine h.congr_deriv ?_
    simp only [hG, Pi.mul_apply]
    ring

/-- **Independence of the direction**: the Laplace integrals along two rays in the open sector
`a < ϑ < b` agree when `Re(x e^{iϑ}) > 0` for all directions between them. -/
theorem rayL_eq {f : ℂ → ℂ} {a b : ℝ} (hf : LapAdm f a b) {ϑ₁ ϑ₂ : ℝ}
    (h₁ : ϑ₁ ∈ Ioo a b) (h₂ : ϑ₂ ∈ Ioo a b) {x : ℂ}
    (hx : ∀ ϑ ∈ uIcc ϑ₁ ϑ₂, 0 < (cexp (ϑ * I) * x).re) : rayL ϑ₁ f x = rayL ϑ₂ f x := by
  wlog h12 : ϑ₁ ≤ ϑ₂ generalizing ϑ₁ ϑ₂
  · exact (this h₂ h₁ (by rwa [uIcc_comm]) (not_le.mp h12).le).symm
  have hd : ∀ ϑ ∈ Icc ϑ₁ ϑ₂, HasDerivAt (fun ϑ => rayL ϑ f x) 0 ϑ := fun ϑ hϑ =>
    hasDerivAt_rayL_angle hf ⟨lt_of_lt_of_le h₁.1 hϑ.1, lt_of_le_of_lt hϑ.2 h₂.2⟩
      (hx ϑ (by rw [uIcc_of_le h12]; exact hϑ))
  have h := constant_of_has_deriv_right_zero (f := fun ϑ => rayL ϑ f x) (a := ϑ₁) (b := ϑ₂)
    (fun ϑ hϑ => (hd ϑ hϑ).continuousAt.continuousWithinAt)
    (fun ϑ hϑ => (hd ϑ (Ico_subset_Icc_self hϑ)).hasDerivWithinAt)
  exact (h ϑ₂ (right_mem_Icc.mpr h12)).symm

/-! ## The transform `𝓛⁺` -/

/-- The domain `ℂ ∖ i[0, ∞)` of `𝓛⁺`, written as `{x : i x ∈ slitPlane}`. -/
def Dplus : Set ℂ := {x | I * x ∈ slitPlane}

theorem mem_Dplus_iff {x : ℂ} : x ∈ Dplus ↔ ¬(x.re = 0 ∧ 0 ≤ x.im) := by
  simp only [Dplus, mem_ofPred_eq, mem_slitPlane_iff, mul_re, mul_im, I_re, I_im, zero_mul,
    one_mul, zero_sub, zero_add]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · linarith
    · exact h h1
  · intro h
    by_cases h1 : x.re = 0
    · left
      have h2 : ¬0 ≤ x.im := fun h2 => h ⟨h1, h2⟩
      linarith [not_le.mp h2]
    · exact Or.inr h1

theorem isOpen_Dplus : IsOpen Dplus :=
  isOpen_slitPlane.preimage (continuous_const.mul continuous_id)

/-- The direction of the ray used for `𝓛⁺ f (x)`: `ϑ⁺(x) = π/2 - arg(i x)/2 ∈ (0, π)`. -/
def thetaPlus (x : ℂ) : ℝ := π / 2 - arg (I * x) / 2

theorem arg_I_mul_mem {x : ℂ} (hx : x ∈ Dplus) : arg (I * x) ∈ Ioo (-π) π :=
  ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hx).1⟩

theorem thetaPlus_mem {x : ℂ} (hx : x ∈ Dplus) : thetaPlus x ∈ Ioo 0 π := by
  obtain ⟨h1, h2⟩ := arg_I_mul_mem hx
  constructor <;> simp only [thetaPlus] <;> linarith

theorem re_cexp_thetaPlus_mul (x : ℂ) :
    (cexp (thetaPlus x * I) * x).re = ‖x‖ * Real.cos (arg (I * x) / 2) := by
  have hw : ‖I * x‖ = ‖x‖ := by rw [norm_mul, norm_I, one_mul]
  have hre : (I * x).re = ‖x‖ * Real.cos (arg (I * x)) := by rw [← hw, norm_mul_cos_arg]
  have him : (I * x).im = ‖x‖ * Real.sin (arg (I * x)) := by rw [← hw, norm_mul_sin_arg]
  have hxre : x.re = (I * x).im := by simp
  have hxim : x.im = -(I * x).re := by simp
  have h := Real.cos_sub (arg (I * x)) (arg (I * x) / 2)
  rw [show arg (I * x) - arg (I * x) / 2 = arg (I * x) / 2 by ring] at h
  rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hxre, hxim, hre, him, thetaPlus,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  linear_combination (-‖x‖) * h

theorem re_cexp_thetaPlus_pos {x : ℂ} (hx : x ∈ Dplus) : 0 < (cexp (thetaPlus x * I) * x).re := by
  rw [re_cexp_thetaPlus_mul]
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Dplus, mem_slitPlane_iff] at hx
  obtain ⟨h1, h2⟩ := arg_I_mul_mem hx
  exact mul_pos (norm_pos_iff.mpr hx0) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem continuousAt_thetaPlus {x : ℂ} (hx : x ∈ Dplus) : ContinuousAt thetaPlus x :=
  continuousAt_const.sub (((continuousAt_arg hx).comp
    (continuous_const.mul continuous_id).continuousAt).div_const 2)

/-- `𝓛⁺ f (x)`: the Laplace integral along the ray of direction `ϑ⁺(x)` in the upper
half-plane. By `rayL_eq`, another direction gives the same value when `Re(x e^{iϑ}) > 0` for all
directions `ϑ` between the two. -/
def Lplus (f : ℂ → ℂ) (x : ℂ) : ℂ := rayL (thetaPlus x) f x

/-- Admissibility of `f` on every closed sector inside the open upper half-plane (true for every
function of `𝔸_N`, `ClassA.upperAdm`). -/
def UpperAdm (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, 0 < a → b < π → LapAdm f a b

theorem ClassA.upperAdm {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) : UpperAdm f := by
  intro a b ha hb
  refine hf.lapAdm hN (δ := min a (π - b)) (lt_min ha (by linarith)) fun ϑ hϑ => ?_
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le ha hϑ.1
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [hϑ.2]⟩, ?_, ?_⟩
  · rw [abs_of_pos hϑ0]
    exact (min_le_left _ _).trans hϑ.1
  · rw [abs_of_pos hϑ0]
    linarith [min_le_right a (π - b), hϑ.2]

theorem LapAdm.ray_cont_bound {f : ℂ → ℂ} {a b : ℝ} (hf : LapAdm f a b) {ϑ : ℝ}
    (hϑ : ϑ ∈ Icc a b) : ContinuousOn (fun r : ℝ => f (ray ϑ r)) (Ici 0) ∧
      ∃ C : ℝ, ∃ K : ℕ, ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C * (1 + r) ^ K := by
  obtain ⟨U, _, hsU, hdf⟩ := hf.diff
  obtain ⟨C, K, hCK⟩ := hf.bound
  refine ⟨hdf.continuousOn.comp (continuous_ray ϑ).continuousOn
    fun r hr => hsU (ray_mem_sector hr hϑ), C, K, fun r hr => ?_⟩
  have h := (hCK _ (ray_mem_sector hr hϑ)).1
  rwa [norm_ray hr] at h

/-- If the direction `θ x` depends continuously on `x` at `x₀` and lies inside an admissible open
sector, then near `x₀` the integral along the ray of direction `θ x` coincides with the integral
along the fixed ray of direction `θ x₀`. -/
theorem rayL_eventuallyEq {f : ℂ → ℂ} {θ : ℂ → ℝ} {x₀ : ℂ} (hθc : ContinuousAt θ x₀) {a b : ℝ}
    (hab : LapAdm f a b) (hmem : θ x₀ ∈ Ioo a b) (hre : 0 < (cexp (θ x₀ * I) * x₀).re) :
    (fun x => rayL (θ x) f x) =ᶠ[𝓝 x₀] rayL (θ x₀) f := by
  set ϑ₀ := θ x₀ with hϑ₀
  have hcontP : Continuous fun p : ℂ × ℝ => (cexp (p.2 * I) * p.1).re := by fun_prop
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.mem_nhds_iff.mp (hcontP.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds hre) : _ ∈ 𝓝 (x₀, ϑ₀))
  have hθ : ∀ᶠ x in 𝓝 x₀, θ x ∈ ball ϑ₀ ρ ∩ Ioo a b :=
    hθc (Filter.inter_mem (ball_mem_nhds ϑ₀ hρ0) (isOpen_Ioo.mem_nhds hmem))
  filter_upwards [hθ, ball_mem_nhds x₀ hρ0] with x hx hxb
  refine rayL_eq hab hx.2 hmem fun ϑ hϑ => ?_
  have hϑb : ϑ ∈ ball ϑ₀ ρ := by
    have h1 : θ x ∈ Ioo (ϑ₀ - ρ) (ϑ₀ + ρ) := by
      rw [← Real.ball_eq_Ioo]
      exact hx.1
    have h2 : ϑ₀ ∈ Ioo (ϑ₀ - ρ) (ϑ₀ + ρ) := ⟨by linarith, by linarith⟩
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo.uIcc_subset h1 h2 hϑ
  exact hρ (show (x, ϑ) ∈ ball (x₀, ϑ₀) ρ by
    rw [← ball_prod_same]
    exact ⟨hxb, hϑb⟩)

/-- Near a point of `ℂ ∖ i[0, ∞)`, `𝓛⁺ f` coincides with the integral along one fixed ray. -/
theorem Lplus_eventuallyEq {f : ℂ → ℂ} (hf : UpperAdm f) {x₀ : ℂ} (hx₀ : x₀ ∈ Dplus) :
    Lplus f =ᶠ[𝓝 x₀] rayL (thetaPlus x₀) f := by
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hx₀
  exact rayL_eventuallyEq (continuousAt_thetaPlus hx₀) (hf (thetaPlus x₀ / 2)
    ((thetaPlus x₀ + π) / 2) (by positivity) (by linarith)) ⟨by linarith, by linarith⟩
    (re_cexp_thetaPlus_pos hx₀)

/-- **`𝓛⁺ f` is holomorphic** in `ℂ ∖ i[0, ∞)`, and `∂ₓ 𝓛⁺ f = 𝓛⁺(-s f)` (Lemma 11.6(1)). -/
theorem hasDerivAt_Lplus {f : ℂ → ℂ} (hf : UpperAdm f) {x₀ : ℂ} (hx₀ : x₀ ∈ Dplus) :
    HasDerivAt (Lplus f) (Lplus (fun s => -s * f s) x₀) x₀ := by
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hx₀
  have hab : LapAdm f (thetaPlus x₀ / 2) ((thetaPlus x₀ + π) / 2) :=
    hf _ _ (by positivity) (by linarith)
  obtain ⟨hcont, C, K, hb⟩ := hab.ray_cont_bound (ϑ := thetaPlus x₀) ⟨by linarith, by linarith⟩
  exact (hasDerivAt_rayL hcont hb (re_cexp_thetaPlus_pos hx₀)).congr_of_eventuallyEq
    (Lplus_eventuallyEq hf hx₀)

theorem differentiableOn_Lplus {f : ℂ → ℂ} (hf : UpperAdm f) :
    DifferentiableOn ℂ (Lplus f) Dplus := fun _ hx =>
  (hasDerivAt_Lplus hf hx).differentiableAt.differentiableWithinAt

/-! ## The transform `𝓛⁻` -/

/-- The domain `ℂ ∖ (-i)[0, ∞)` of `𝓛⁻`. -/
def Dminus : Set ℂ := {x | -x ∈ Dplus}

theorem mem_Dminus_iff {x : ℂ} : x ∈ Dminus ↔ ¬(x.re = 0 ∧ x.im ≤ 0) := by
  simp only [Dminus, mem_ofPred_eq, mem_Dplus_iff, neg_re, neg_im, neg_eq_zero, neg_nonneg]

theorem isOpen_Dminus : IsOpen Dminus := isOpen_Dplus.preimage continuous_neg

/-- The direction of the ray used for `𝓛⁻ f (x)`: `ϑ⁻(x) = ϑ⁺(-x) - π ∈ (-π, 0)`. -/
def thetaMinus (x : ℂ) : ℝ := thetaPlus (-x) - π

theorem thetaMinus_mem {x : ℂ} (hx : x ∈ Dminus) : thetaMinus x ∈ Ioo (-π) 0 := by
  obtain ⟨h1, h2⟩ := thetaPlus_mem (x := -x) hx
  constructor <;> simp only [thetaMinus] <;> linarith

theorem re_cexp_thetaMinus_pos {x : ℂ} (hx : x ∈ Dminus) :
    0 < (cexp (thetaMinus x * I) * x).re := by
  have h := re_cexp_thetaPlus_pos (x := -x) hx
  have he : cexp (thetaMinus x * I) = -cexp (thetaPlus (-x) * I) := by
    rw [thetaMinus, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  rw [he, neg_mul, ← mul_neg]
  exact h

theorem continuousAt_thetaMinus {x : ℂ} (hx : x ∈ Dminus) : ContinuousAt thetaMinus x :=
  ((continuousAt_thetaPlus hx).comp continuous_neg.continuousAt).sub continuousAt_const

/-- `𝓛⁻ f (x)`: the Laplace integral along the ray of direction `ϑ⁻(x)` in the lower
half-plane. -/
def Lminus (f : ℂ → ℂ) (x : ℂ) : ℂ := rayL (thetaMinus x) f x

/-- Admissibility of `f` on every closed sector inside the open lower half-plane (true for every
function of `𝔸_N`, `ClassA.lowerAdm`). -/
def LowerAdm (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, -π < a → b < 0 → LapAdm f a b

theorem ClassA.lowerAdm {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) : LowerAdm f := by
  intro a b ha hb
  refine hf.lapAdm hN (δ := min (-b) (π + a)) (lt_min (by linarith) (by linarith))
    fun ϑ hϑ => ?_
  have hϑ0 : ϑ < 0 := lt_of_le_of_lt hϑ.2 hb
  refine ⟨⟨by linarith [hϑ.1], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · rw [abs_of_neg hϑ0]
    linarith [min_le_left (-b) (π + a), hϑ.2]
  · rw [abs_of_neg hϑ0]
    linarith [min_le_right (-b) (π + a), hϑ.1]

theorem Lminus_eventuallyEq {f : ℂ → ℂ} (hf : LowerAdm f) {x₀ : ℂ} (hx₀ : x₀ ∈ Dminus) :
    Lminus f =ᶠ[𝓝 x₀] rayL (thetaMinus x₀) f := by
  obtain ⟨h0, hπ⟩ := thetaMinus_mem hx₀
  exact rayL_eventuallyEq (continuousAt_thetaMinus hx₀) (hf ((thetaMinus x₀ - π) / 2)
    (thetaMinus x₀ / 2) (by linarith) (by linarith)) ⟨by linarith, by linarith⟩
    (re_cexp_thetaMinus_pos hx₀)

/-- **`𝓛⁻ f` is holomorphic** in `ℂ ∖ (-i)[0, ∞)`, and `∂ₓ 𝓛⁻ f = 𝓛⁻(-s f)`. -/
theorem hasDerivAt_Lminus {f : ℂ → ℂ} (hf : LowerAdm f) {x₀ : ℂ} (hx₀ : x₀ ∈ Dminus) :
    HasDerivAt (Lminus f) (Lminus (fun s => -s * f s) x₀) x₀ := by
  obtain ⟨h0, hπ⟩ := thetaMinus_mem hx₀
  have hab : LapAdm f ((thetaMinus x₀ - π) / 2) (thetaMinus x₀ / 2) :=
    hf _ _ (by linarith) (by linarith)
  obtain ⟨hcont, C, K, hb⟩ := hab.ray_cont_bound (ϑ := thetaMinus x₀) ⟨by linarith, by linarith⟩
  exact (hasDerivAt_rayL hcont hb (re_cexp_thetaMinus_pos hx₀)).congr_of_eventuallyEq
    (Lminus_eventuallyEq hf hx₀)

theorem differentiableOn_Lminus {f : ℂ → ℂ} (hf : LowerAdm f) :
    DifferentiableOn ℂ (Lminus f) Dminus := fun _ hx =>
  (hasDerivAt_Lminus hf hx).differentiableAt.differentiableWithinAt

/-! ## Lemma 11.6(1): integration by parts -/

/-- `x 𝓛 f = f(0) + 𝓛 f'` along one ray (integration by parts). -/
theorem rayL_mul_x {f : ℂ → ℂ} {a b : ℝ} (hf : LapAdm f a b) {ϑ : ℝ} (hϑ : ϑ ∈ Icc a b)
    {x : ℂ} (hx : 0 < (cexp (ϑ * I) * x).re) :
    x * rayL ϑ f x = f 0 + rayL ϑ (_root_.deriv f) x := by
  obtain ⟨U, hU, hsU, hdf⟩ := hf.diff
  obtain ⟨C, K, hCK⟩ := hf.bound
  set e := cexp (ϑ * I) with he
  set c := (e * x).re with hc
  have hmem : ∀ r : ℝ, 0 ≤ r → ray ϑ r ∈ U := fun r hr => hsU (ray_mem_sector hr hϑ)
  have hb0 : ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C * (1 + r) ^ K := fun r hr => by
    have h := (hCK _ (ray_mem_sector hr hϑ)).1
    rwa [norm_ray hr] at h
  have hb1 : ∀ r : ℝ, 0 ≤ r → ‖_root_.deriv f (ray ϑ r)‖ ≤ C * (1 + r) ^ K := fun r hr => by
    have h := (hCK _ (ray_mem_sector hr hϑ)).2
    rwa [norm_ray hr] at h
  have hcont0 : ContinuousOn (fun r : ℝ => f (ray ϑ r)) (Ici 0) :=
    hdf.continuousOn.comp (continuous_ray ϑ).continuousOn fun r hr => hmem r hr
  have hcont1 : ContinuousOn (fun r : ℝ => _root_.deriv f (ray ϑ r)) (Ici 0) :=
    (hdf.deriv hU).continuousOn.comp (continuous_ray ϑ).continuousOn fun r hr => hmem r hr
  have i0 := integrableOn_rayL_integrand (c := c) hx le_rfl hcont0 hb0
  have i1 := integrableOn_rayL_integrand (c := c) hx le_rfl hcont1 hb1
  have hray : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ray ϑ r) e r := fun r => by
    have h := (hasDerivAt_id r).ofReal_comp.mul_const e
    simpa [ray] using h
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => cexp (-(ray ϑ r * x)) * f (ray ϑ r))
      (-x * (cexp (-(ray ϑ r * x)) * f (ray ϑ r) * e)
        + cexp (-(ray ϑ r * x)) * _root_.deriv f (ray ϑ r) * e) r := by
    intro r hr
    have hA : HasDerivAt (fun r : ℝ => cexp (-(ray ϑ r * x)))
        (cexp (-(ray ϑ r * x)) * -(e * x)) r := ((hray r).mul_const x).neg.cexp
    have hB : HasDerivAt (fun r : ℝ => f (ray ϑ r)) (_root_.deriv f (ray ϑ r) * e) r :=
      (hdf.differentiableAt (hU.mem_nhds (hmem r (le_of_lt hr)))).hasDerivAt.comp r (hray r)
    exact (hA.mul hB).congr_deriv (by ring)
  have hlim : Tendsto (fun r : ℝ => cexp (-(ray ϑ r * x)) * f (ray ϑ r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_one_add_pow_mul_exp (c := c) hx K).const_mul |C| |>.trans (by simp))
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [norm_mul, norm_cexp_neg_ray_mul]
    calc Real.exp (-(r * (e * x).re)) * ‖f (ray ϑ r)‖
        ≤ Real.exp (-(c * r)) * (|C| * (1 + r) ^ K) := by
          rw [mul_comm r]
          exact mul_le_mul_of_nonneg_left ((hb0 r hr).trans (mul_le_mul_of_nonneg_right
            (le_abs_self C) (by positivity))) (Real.exp_pos _).le
      _ = |C| * ((1 + r) ^ K * Real.exp (-(c * r))) := by ring
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun r : ℝ => cexp (-(ray ϑ r * x)) * f (ray ϑ r))
    (((((continuous_ray ϑ).mul continuous_const).neg.cexp).continuousAt.continuousWithinAt).mul
      (hcont0 0 (mem_Ici.mpr le_rfl))) hderiv ((i0.const_mul (-x)).add i1) hlim
  rw [integral_add (i0.const_mul (-x)) i1, integral_const_mul] at hint
  have h0 : cexp (-(ray ϑ 0 * x)) * f (ray ϑ 0) = f 0 := by simp [ray]
  rw [h0] at hint
  change -x * rayL ϑ f x + rayL ϑ (_root_.deriv f) x = 0 - f 0 at hint
  linear_combination -hint

theorem Lplus_mul_x {f : ℂ → ℂ} (hf : UpperAdm f) {x : ℂ} (hx : x ∈ Dplus) :
    x * Lplus f x = f 0 + Lplus (_root_.deriv f) x := by
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hx
  exact rayL_mul_x (hf (thetaPlus x / 2) ((thetaPlus x + π) / 2) (by positivity) (by linarith))
    ⟨by linarith, by linarith⟩ (re_cexp_thetaPlus_pos hx)

theorem Lminus_mul_x {f : ℂ → ℂ} (hf : LowerAdm f) {x : ℂ} (hx : x ∈ Dminus) :
    x * Lminus f x = f 0 + Lminus (_root_.deriv f) x := by
  obtain ⟨h0, hπ⟩ := thetaMinus_mem hx
  exact rayL_mul_x (hf ((thetaMinus x - π) / 2) (thetaMinus x / 2) (by linarith) (by linarith))
    ⟨by linarith, by linarith⟩ (re_cexp_thetaMinus_pos hx)

/-! ## Lemma 11.6(1): the transforms of `s^m / m!` -/

/-- `𝓛 1 = 1/x` along one ray. -/
theorem rayL_one {ϑ : ℝ} {x : ℂ} (hx : 0 < (cexp (ϑ * I) * x).re) :
    rayL ϑ (fun _ => 1) x = x⁻¹ := by
  set e := cexp (ϑ * I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hpt : ∀ r : ℝ, cexp (-(ray ϑ r * x)) * (fun _ => (1 : ℂ)) (ray ϑ r) * e
      = e * cexp (-(e * x) * r) := by
    intro r
    simp only [ray, mul_one]
    rw [mul_comm]
    congr 2
    ring
  have hre : (-(e * x)).re < 0 := by rw [neg_re]; linarith
  rw [rayL, setIntegral_congr_fun measurableSet_Ioi fun r _ => hpt r, integral_const_mul,
    integral_exp_mul_complex_Ioi hre 0]
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

theorem classA_pow_div (N : ℝ) (m : ℕ) : ClassA N (fun s : ℂ => s ^ m / (m.factorial : ℂ)) := by
  have h := (ClassA.pow (N := N) m).const_mul (1 / (m.factorial : ℂ))
  have he : (fun s : ℂ => 1 / (m.factorial : ℂ) * s ^ m) = fun s => s ^ m / (m.factorial : ℂ) := by
    funext s
    ring
  rwa [he] at h

theorem deriv_pow_div (m : ℕ) :
    _root_.deriv (fun s : ℂ => s ^ (m + 1) / ((m + 1).factorial : ℂ))
      = fun s => s ^ m / (m.factorial : ℂ) := by
  funext s
  have h := (hasDerivAt_pow (m + 1) s).div_const ((m + 1).factorial : ℂ)
  rw [h.deriv, Nat.factorial_succ]
  push_cast
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp

/-- `𝓛⁺(s^m / m!) = x^{-m-1}` (Lemma 11.6(1), fourth rule). -/
theorem Lplus_pow_div (m : ℕ) {x : ℂ} (hx : x ∈ Dplus) :
    Lplus (fun s : ℂ => s ^ m / (m.factorial : ℂ)) x = x⁻¹ ^ (m + 1) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Dplus, mem_slitPlane_iff] at hx
  induction m with
  | zero =>
    have he : (fun s : ℂ => s ^ 0 / ((0 : ℕ).factorial : ℂ)) = fun _ => 1 := by
      funext s
      simp
    rw [he, Lplus, rayL_one (re_cexp_thetaPlus_pos hx), zero_add, pow_one]
  | succ m ih =>
    have h := Lplus_mul_x ((classA_pow_div 2 (m + 1)).upperAdm two_pos) hx
    rw [deriv_pow_div, ih] at h
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, zero_add] at h
    calc Lplus (fun s : ℂ => s ^ (m + 1) / ((m + 1).factorial : ℂ)) x
        = x⁻¹ * (x * Lplus (fun s : ℂ => s ^ (m + 1) / ((m + 1).factorial : ℂ)) x) := by
          field_simp
      _ = x⁻¹ ^ (m + 1 + 1) := by
          rw [h]
          ring

/-- `𝓛⁻(s^m / m!) = x^{-m-1}`. -/
theorem Lminus_pow_div (m : ℕ) {x : ℂ} (hx : x ∈ Dminus) :
    Lminus (fun s : ℂ => s ^ m / (m.factorial : ℂ)) x = x⁻¹ ^ (m + 1) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Dminus, Dplus, mem_slitPlane_iff] at hx
  induction m with
  | zero =>
    have he : (fun s : ℂ => s ^ 0 / ((0 : ℕ).factorial : ℂ)) = fun _ => 1 := by
      funext s
      simp
    rw [he, Lminus, rayL_one (re_cexp_thetaMinus_pos hx), zero_add, pow_one]
  | succ m ih =>
    have h := Lminus_mul_x ((classA_pow_div 2 (m + 1)).lowerAdm two_pos) hx
    rw [deriv_pow_div, ih] at h
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, zero_add] at h
    calc Lminus (fun s : ℂ => s ^ (m + 1) / ((m + 1).factorial : ℂ)) x
        = x⁻¹ * (x * Lminus (fun s : ℂ => s ^ (m + 1) / ((m + 1).factorial : ℂ)) x) := by
          field_simp
      _ = x⁻¹ ^ (m + 1 + 1) := by
          rw [h]
          ring

/-! ## Lemma 11.6(2): decay of the transform -/

/-- Along one ray with `Re(x e^{iϑ}) ≥ c |x|`: if `|f(r e^{iϑ})| ≤ C r^m (1 + r)^K`, then
`|rayL ϑ f x| ≤ D |x|^{-m-1}` for `|x| ≥ 1`. -/
theorem norm_rayL_le {f : ℂ → ℂ} {ϑ c C : ℝ} {m K : ℕ} (hc : 0 < c)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C * (r ^ m * (1 + r) ^ K)) {x : ℂ} (hx1 : 1 ≤ ‖x‖)
    (hx : c * ‖x‖ ≤ (cexp (ϑ * I) * x).re) :
    ‖rayL ϑ f x‖
      ≤ |C| * (∫ u in Ioi (0 : ℝ), (1 + u) ^ (m + K) * Real.exp (-(c * u))) * ‖x‖⁻¹ ^ (m + 1) := by
  set X := ‖x‖ with hX
  have hX0 : 0 < X := by linarith
  have hI : IntegrableOn (fun u : ℝ => (1 + u) ^ (m + K) * Real.exp (-(c * u))) (Ioi 0) :=
    integrableOn_one_add_pow_mul_exp hc (m + K)
  -- pointwise bound in the substituted variable
  have hpt : ∀ u : ℝ, 0 ≤ u → (u / X) ^ m * (1 + u / X) ^ K * Real.exp (-(c * u))
      ≤ X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u))) := by
    intro u hu
    have h1 : (u / X) ^ m ≤ X⁻¹ ^ m * (1 + u) ^ m := by
      rw [div_eq_mul_inv, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (by linarith) m) (by positivity)
    have h2 : (1 + u / X) ^ K ≤ (1 + u) ^ K := by
      refine pow_le_pow_left₀ (by positivity) ?_ K
      have : u / X ≤ u := div_le_self hu hx1
      linarith
    calc (u / X) ^ m * (1 + u / X) ^ K * Real.exp (-(c * u))
        ≤ X⁻¹ ^ m * (1 + u) ^ m * (1 + u) ^ K * Real.exp (-(c * u)) := by
          gcongr
      _ = X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u))) := by rw [pow_add]; ring
  set g : ℝ → ℝ := fun u => |C| * ((u / X) ^ m * (1 + u / X) ^ K * Real.exp (-(c * u)))
    with hg
  have hgint : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' (hI.const_mul (|C| * X⁻¹ ^ m))
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc g u ≤ |C| * (X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u)))) :=
          mul_le_mul_of_nonneg_left (hpt u hu0) (abs_nonneg C)
      _ = |C| * X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u))) := by ring
  -- the bound in the original variable
  have hgX : IntegrableOn (fun r : ℝ => g (X * r)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff g 0 hX0).mpr
    simp only [mul_zero] at h
    exact h hgint
  have h1 : ‖rayL ϑ f x‖ ≤ ∫ r in Ioi (0 : ℝ), g (X * r) := by
    refine norm_integral_le_of_norm_le hgX ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    rw [norm_mul, norm_mul, norm_cexp_neg_ray_mul, norm_exp_ofReal_mul_I, mul_one]
    have he : Real.exp (-(r * (cexp (ϑ * I) * x).re)) ≤ Real.exp (-(c * (X * r))) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx hr0])
    have hfr := (hb r hr0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have hXr : X * r / X = r := by field_simp
    calc Real.exp (-(r * (cexp (ϑ * I) * x).re)) * ‖f (ray ϑ r)‖
        ≤ Real.exp (-(c * (X * r))) * (|C| * (r ^ m * (1 + r) ^ K)) :=
          mul_le_mul he hfr (norm_nonneg _) (Real.exp_pos _).le
      _ = g (X * r) := by
          simp only [hg, hXr]
          ring
  have h2 : ∫ r in Ioi (0 : ℝ), g (X * r) = X⁻¹ * ∫ u in Ioi (0 : ℝ), g u := by
    have h := integral_comp_mul_left_Ioi g 0 hX0
    rw [mul_zero, smul_eq_mul] at h
    exact h
  have h3 : ∫ u in Ioi (0 : ℝ), g u
      ≤ ∫ u in Ioi (0 : ℝ), |C| * X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u))) := by
    refine setIntegral_mono_on hgint (hI.const_mul _) measurableSet_Ioi fun u hu => ?_
    calc g u ≤ |C| * (X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u)))) :=
          mul_le_mul_of_nonneg_left (hpt u (le_of_lt hu)) (abs_nonneg C)
      _ = |C| * X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u))) := by ring
  have h3' : ∫ u in Ioi (0 : ℝ), |C| * X⁻¹ ^ m * ((1 + u) ^ (m + K) * Real.exp (-(c * u)))
      = |C| * X⁻¹ ^ m * ∫ u in Ioi (0 : ℝ), (1 + u) ^ (m + K) * Real.exp (-(c * u)) :=
    integral_const_mul _ _
  rw [h3'] at h3
  calc ‖rayL ϑ f x‖ ≤ X⁻¹ * ∫ u in Ioi (0 : ℝ), g u := h1.trans h2.le
    _ ≤ X⁻¹ * (|C| * X⁻¹ ^ m *
          ∫ u in Ioi (0 : ℝ), (1 + u) ^ (m + K) * Real.exp (-(c * u))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = |C| * (∫ u in Ioi (0 : ℝ), (1 + u) ^ (m + K) * Real.exp (-(c * u))) * X⁻¹ ^ (m + 1) := by
        ring

/-- **Lemma 11.6(2) for `𝓛⁺`**: on the closed subsector `|arg(i x)| ≤ π - ε` of `ℂ ∖ i[0, ∞)`,
if `|f(s)| ≤ C |s|^m (1 + |s|)^K` on the sector `ε/2 ≤ arg s ≤ π - ε/2` (that is,
`f(s) = O(s^m)` at zero together with the polynomial bound), then `|𝓛⁺ f(x)| ≤ D |x|^{-m-1}` for
`|x| ≥ 1`. Every closed subsector of `ℂ ∖ i[0, ∞)` lies in one of these. -/
theorem Lplus_decay {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < π) {C : ℝ} {m K : ℕ}
    (hb : ∀ s ∈ sector (ε / 2) (π - ε / 2), ‖f s‖ ≤ C * (‖s‖ ^ m * (1 + ‖s‖) ^ K)) :
    ∃ D : ℝ, ∀ x : ℂ, x ≠ 0 → |arg (I * x)| ≤ π - ε → 1 ≤ ‖x‖ →
      ‖Lplus f x‖ ≤ D * ‖x‖⁻¹ ^ (m + 1) := by
  set c := Real.sin (ε / 2) with hc
  have hc0 : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  refine ⟨|C| * (∫ u in Ioi (0 : ℝ), (1 + u) ^ (m + K) * Real.exp (-(c * u))),
    fun x hx0 harg hx1 => ?_⟩
  have hθ : thetaPlus x ∈ Icc (ε / 2) (π - ε / 2) := by
    have := abs_le.mp harg
    constructor <;> simp only [thetaPlus] <;> linarith
  refine norm_rayL_le hc0 (fun r hr => ?_) hx1 ?_
  · have h := hb _ (ray_mem_sector hr hθ)
    rwa [norm_ray hr] at h
  · rw [re_cexp_thetaPlus_mul, mul_comm c]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
    have h1 : |arg (I * x) / 2| ≤ π / 2 - ε / 2 := by
      rw [abs_div, abs_two]
      linarith
    have h2 : Real.cos (π / 2 - ε / 2) ≤ Real.cos (|arg (I * x) / 2|) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
    rw [Real.cos_abs, Real.cos_pi_div_two_sub] at h2
    exact h2

end Separatrix.Laplace
