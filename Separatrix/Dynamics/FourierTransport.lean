module

public import Separatrix.Dynamics.Lemma81Modes
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Equations (7.7) and (7.8) with a source, for one angle

The end of Lemma 7.2, item 5, for one angle and a right-hand side `S ≠ 0`:

* `hasDerivAt_fcoeff_transport_source`: **the passage to (7.7)**: if on the real line
  `∂_y F(y, x) = c(y) ∂_x F(y, x) + s(y, x)`, `F(y, ·)` is holomorphic and bounded on a strip and
  `F(y, 2π) = F(y, 0)`, then `c_k(F)' = c(y) i k c_k(F) + c_k(s)`.
* `xk_transport_of_bound`: **formula (7.8)** from (7.7) for a source `S̃_k(v)` that is only bounded
  on the interval: the integrand of (7.8) is, up to a factor, the derivative of
  `X_k(v) e^{-λ(v - iW₀(v))}`, and a derivative is measurable, so no continuity of `S̃_k` is
  needed (compare `xk_transport`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

/-- `c_k(F + G) = c_k(F) + c_k(G)` for functions continuous on the real line. -/
theorem fcoeff_add {F G : ℂ → ℂ} (hF : Continuous fun x : ℝ => F x)
    (hG : Continuous fun x : ℝ => G x) (k : ℤ) :
    fcoeff (fun w => F w + G w) k = fcoeff F k + fcoeff G k := by
  unfold fcoeff
  have hcexp : Continuous fun x : ℝ => cexp (-(I * k * x)) := by fun_prop
  have h1 : Continuous fun x : ℝ => F x * cexp (-(I * k * x)) := hF.mul hcexp
  have h2 : Continuous fun x : ℝ => G x * cexp (-(I * k * x)) := hG.mul hcexp
  rw [← mul_add, ← intervalIntegral.integral_add (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- **The Fourier coefficients of a solution of `∂_y F = c(y) ∂_b F + s(y, b)`** (the passage to
(7.7) with a source): if for `y ∈ (y₁, y₂)` the function `F(y, ·)` is holomorphic and bounded by
`M` on the strip `|Im b| < r`, `F(y, 2π) = F(y, 0)`, `|c(y)| ≤ M_c`, `s(y, ·)` is continuous and
bounded by `M_s` on the real line, and `∂_y F(y, x) = c(y) ∂_x F(y, x) + s(y, x)` there, then
`c_k(F(y, ·))' = c(y) i k c_k(F(y, ·)) + c_k(s(y, ·))`. -/
theorem hasDerivAt_fcoeff_transport_source {F : ℝ → ℂ → ℂ} {c : ℝ → ℂ} {s : ℝ → ℂ → ℂ}
    {y₁ y₂ r M Mc Ms : ℝ}
    (hr : 0 < r) (hF : ∀ y ∈ Ioo y₁ y₂, DifferentiableOn ℂ (F y) {w : ℂ | |w.im| < r})
    (hper : ∀ y ∈ Ioo y₁ y₂, F y ((2 * π : ℝ) : ℂ) = F y ((0 : ℝ) : ℂ))
    (hM : ∀ y ∈ Ioo y₁ y₂, ∀ w : ℂ, |w.im| < r → ‖F y w‖ ≤ M)
    (hc : ∀ y ∈ Ioo y₁ y₂, ‖c y‖ ≤ Mc)
    (hs : ∀ y ∈ Ioo y₁ y₂, Continuous fun x : ℝ => s y x)
    (hsM : ∀ y ∈ Ioo y₁ y₂, ∀ x : ℝ, ‖s y x‖ ≤ Ms)
    (hd : ∀ y ∈ Ioo y₁ y₂, ∀ x : ℝ,
      HasDerivAt (fun y' => F y' x) (c y * deriv (F y) x + s y x) y)
    {y : ℝ} (hy : y ∈ Ioo y₁ y₂) (k : ℤ) :
    HasDerivAt (fun y => fcoeff (F y) k)
      (c y * (I * k) * fcoeff (F y) k + fcoeff (s y) k) y := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {w : ℂ | |w.im| < r} := fun x => by
    simp [hr]
  have hMc : 0 ≤ Mc := (norm_nonneg _).trans (hc y hy)
  set δ := min (y - y₁) (y₂ - y) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [hy.1]) (by linarith [hy.2])
  have hball : ∀ y' ∈ ball y δ, y' ∈ Ioo y₁ y₂ := by
    intro y' hy'
    rw [Real.ball_eq_Ioo] at hy'
    have h1 : δ ≤ y - y₁ := min_le_left _ _
    have h2 : δ ≤ y₂ - y := min_le_right _ _
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hderiv : ∀ x : ℝ, HasDerivAt (F y) (deriv (F y) x) (x : ℂ) :=
    fun x => ((hF y hy).differentiableAt ((isOpen_imStrip r).mem_nhds (hreal x))).hasDerivAt
  have hcd : Continuous fun x : ℝ => deriv (F y) x :=
    ((hF y hy).deriv (isOpen_imStrip r)).continuousOn.comp_continuous continuous_ofReal hreal
  have key := hasDerivAt_fcoeff_param (G := F)
    (G' := fun y' x => c y' * deriv (F y') x + s y' x)
    (C := Mc * (M / (r / 2 / 2)) + Ms) hδ0
    (fun y' hy' x => hd y' (hball y' hy') x)
    (fun y' hy' x => by
      have hx : |(x : ℂ).im| < r - r / 2 := by simp; linarith
      refine (norm_add_le _ _).trans (add_le_add ?_ (hsM y' (hball y' hy') x))
      rw [norm_mul]
      exact mul_le_mul (hc y' (hball y' hy'))
        (norm_deriv_le_strip (by linarith) (hF y' (hball y' hy')) (hM y' (hball y' hy')) hx)
        (norm_nonneg _) hMc)
    (fun y' hy' => (hF y' (hball y' hy')).continuousOn.comp_continuous continuous_ofReal hreal)
    ((continuous_const.mul hcd).add (hs y hy)) k
  have e1 : fcoeff (fun x => c y * deriv (F y) x + s y x) k
      = c y * fcoeff (deriv (F y)) k + fcoeff (s y) k := by
    rw [fcoeff_add (F := fun x => c y * deriv (F y) x) (continuous_const.mul hcd) (hs y hy) k,
      fcoeff_const_mul]
  have e2 : fcoeff (deriv (F y)) k = I * k * fcoeff (F y) k :=
    fcoeff_deriv_of_periodic (fun x => (hderiv x).comp_ofReal) hcd (hper y hy) k
  convert key using 1
  rw [e1, e2]
  ring

/-- **Formula (7.8) from (7.7) for a bounded source**: if `X' = λ(1 - iW₀')X + iS̃` on the closed
interval between `0` and `y`, `W₀(0) = 0` and `|S̃| ≤ M_s` there, then
`X(0) = X(y) e^{-λ(y - iW₀(y))} - i ∫_0^y e^{-λ(v - iW₀(v))} S̃(v) dv`. The integrand is
measurable, since it is a multiple of a derivative. -/
theorem xk_transport_of_bound {X W S W' : ℝ → ℂ} {lam y Ms : ℝ} (hW0 : W 0 = 0)
    (hX : ∀ v ∈ Set.uIcc 0 y, HasDerivAt X (lam * (1 - I * W' v) * X v + I * S v) v)
    (hW : ∀ v ∈ Set.uIcc 0 y, HasDerivAt W (W' v) v)
    (hS : ∀ v ∈ Set.uIcc 0 y, ‖S v‖ ≤ Ms) :
    X 0 = X y * cexp (-(lam * ((y : ℂ) - I * W y)))
      - I * ∫ v in (0)..y, cexp (-(lam * ((v : ℂ) - I * W v))) * S v := by
  set Φ : ℝ → ℂ := fun v => X v * cexp (-(lam * ((v : ℂ) - I * W v))) with hΦ
  have hE : ∀ v ∈ Set.uIcc 0 y, HasDerivAt (fun v : ℝ => cexp (-(lam * ((v : ℂ) - I * W v))))
      (cexp (-(lam * ((v : ℂ) - I * W v))) * (-(lam * (1 - I * W' v)))) v := fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
    have h2 : HasDerivAt (fun v : ℝ => -((lam : ℂ) * ((v : ℂ) - I * W v)))
        (-((lam : ℂ) * (1 - I * W' v))) v :=
      ((h1.sub ((hW v hv).const_mul I)).const_mul (lam : ℂ)).neg
    exact h2.cexp
  have hΦd : ∀ v ∈ Set.uIcc 0 y, HasDerivAt Φ
      (I * (cexp (-(lam * ((v : ℂ) - I * W v))) * S v)) v := fun v hv => by
    have h := (hX v hv).mul (hE v hv)
    convert h using 1
    ring
  have hWc : ContinuousOn W (Set.uIcc 0 y) := fun v hv =>
    (hW v hv).continuousAt.continuousWithinAt
  have hEc : ContinuousOn (fun v : ℝ => cexp (-(lam * ((v : ℂ) - I * W v)))) (Set.uIcc 0 y) := by
    refine Complex.continuous_exp.comp_continuousOn ?_
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.sub
      (continuousOn_const.mul hWc)))).neg
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hEc
  have hint : IntervalIntegrable
      (fun v : ℝ => I * (cexp (-(lam * ((v : ℂ) - I * W v))) * S v)) volume 0 y := by
    have hmeas : AEStronglyMeasurable
        (fun v : ℝ => I * (cexp (-(lam * ((v : ℂ) - I * W v))) * S v))
        (volume.restrict (Ι 0 y)) := by
      have h1 : AEStronglyMeasurable (deriv Φ) (volume.restrict (Ι 0 y)) :=
        (measurable_deriv Φ).aestronglyMeasurable
      refine h1.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact Filter.Eventually.of_forall fun v hv => (hΦd v (uIoc_subset_uIcc hv)).deriv
    refine (intervalIntegrable_iff.mpr ?_)
    refine IntegrableOn.of_bound (by simp) hmeas (B * Ms) ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv' := uIoc_subset_uIcc hv
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
    exact mul_le_mul (hB v hv') (hS v hv') (norm_nonneg _)
      ((norm_nonneg _).trans (hB v hv'))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦd hint
  rw [intervalIntegral.integral_const_mul] at hFTC
  have h0 : Φ 0 = X 0 := by
    simp [hΦ, hW0]
  rw [h0] at hFTC
  rw [hFTC]
  simp only [hΦ]
  ring

end Separatrix.Dynamics
