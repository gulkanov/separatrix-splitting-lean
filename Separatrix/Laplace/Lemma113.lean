module

public import Separatrix.Laplace.LaplaceJump
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Lemma 11.3: uniqueness (Section 11.1)

`lemma_11_3`: let `S` be an open preconnected set of the `x`-plane containing a ray `x₀ + t`,
`t ≥ 0` (along it `x → +∞`), and a ray `x₁ + t e^{iα}`, `t ≥ 0`, with `cos α < 0` (along it
`Re x → -∞`). Let `d(x, θ)`, `x ∈ S`, `θ` real, be holomorphic in `x`, differentiable and
`2π`-periodic in `θ`, with `d` and `∂ₓ d` continuous on `S × ℝ`. If `|d| ≤ C/|x|` and
`x (∂ₓ - i ∂_θ) d - 2d = 0`, then `d = 0`.

The proof is that of the paper. The Fourier mode `dₙ(x) = ∫₀^{2π} e^{-inθ} d(x, θ) dθ` is
holomorphic in `x` (`hasDerivAt_mode`). Integration by parts in `θ` turns the equation into
`x (dₙ' + n dₙ) = 2 dₙ` (`mode_ode`). Hence `dₙ = cₙ x² e^{-nx}` on `S`, and the bound
`|dₙ| ≤ 2πC/|x|` along the first ray gives `cₙ = 0` for `n ≤ 0`, along the second ray for `n > 0`
(`eq_zero_of_ode`). A continuous periodic function whose Fourier modes all vanish is zero
(`eq_zero_of_mode_eq_zero`, from `hasSum_fourier_series_of_summable` of Mathlib).

The paper assumes `d` analytic on `S × 𝕋_{σ'}`; here only real `θ` are used. An analytic `d`
satisfies the hypotheses, and `d = 0` for real `θ` gives `d = 0` on the strip by the identity
theorem in `θ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## Fourier modes -/

/-- The Fourier mode `∫₀^{2π} e^{-inθ} f(θ) dθ` (without the factor `1/(2π)`). -/
def mode (n : ℤ) (f : ℝ → ℂ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, cexp (-((n : ℂ) * θ * I)) * f θ

theorem continuous_cexp_mode (n : ℤ) : Continuous fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) := by
  fun_prop

theorem norm_cexp_mode (n : ℤ) (θ : ℝ) : ‖cexp (-((n : ℂ) * θ * I))‖ = 1 := by
  rw [show -((n : ℂ) * θ * I) = ((-(n * θ) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem mode_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    mode n (fun θ => f θ - g θ) = mode n f - mode n g := by
  have hi₁ : IntervalIntegrable (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * f θ) volume 0 (2 * π) :=
    ((continuous_cexp_mode n).mul hf).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * g θ) volume 0 (2 * π) :=
    ((continuous_cexp_mode n).mul hg).intervalIntegrable _ _
  simp only [mode]
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  congr 1
  funext θ
  ring

theorem mode_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    mode n (fun θ => c * f θ) = c * mode n f := by
  simp only [mode]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  ring

/-- **A continuous `2π`-periodic function whose Fourier modes all vanish is zero.** -/
theorem eq_zero_of_mode_eq_zero {f : ℝ → ℂ} (hc : Continuous f)
    (hper : ∀ θ : ℝ, f (θ + 2 * π) = f θ) (h : ∀ n : ℤ, mode n f = 0) (θ : ℝ) : f θ = 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) 0 f, AddCircle.liftIco_continuous (hper 0).symm hc.continuousOn⟩
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeff F n = 0 := by
    intro n
    change AddCircle.fourierCoeff (AddCircle.liftIco (2 * π) 0 f) n = 0
    rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
    simp only [AddCircle.fourier_coe_apply, zero_add, sub_zero]
    have h2 : ∫ x in (0 : ℝ)..2 * π,
        cexp (2 * π * I * ((-n : ℤ) : ℂ) * x / ((2 * π : ℝ) : ℂ)) • f x = mode n f := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [smul_eq_mul]
      congr 2
      push_cast
      field_simp
    rw [h2, h n, smul_zero]
  have hzero : AddCircle.fourierCoeff F = 0 := funext hcoeff
  have hsum : HasSum (fun i => AddCircle.fourierCoeff F i • AddCircle.fourier i) F :=
    AddCircle.hasSum_fourier_series_of_summable (by rw [hzero]; exact summable_zero)
  simp only [hcoeff, zero_smul] at hsum
  have hF0 : F = 0 := hsum.unique hasSum_zero
  have hval : ∀ t ∈ Ico (0 : ℝ) (2 * π), f t = 0 := by
    intro t ht
    have h1 : F (t : AddCircle (2 * π)) = f t := AddCircle.liftIco_zero_coe_apply ht
    rw [← h1, hF0]
    rfl
  have hper' : Function.Periodic f (2 * π) := hper
  have h2π := Real.two_pi_pos
  have hk1 : ((⌊θ / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) ≤ θ := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * π))) h2π.le
    rwa [div_mul_cancel₀ _ h2π.ne'] at this
  have hk2 : θ < (((⌊θ / (2 * π)⌋ : ℤ) : ℝ) + 1) * (2 * π) := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * π))) h2π
    rwa [div_mul_cancel₀ _ h2π.ne'] at this
  rw [← hper'.sub_int_mul_eq ⌊θ / (2 * π)⌋]
  exact hval _ ⟨by linarith, by linarith⟩

/-! ## The equation for a Fourier mode -/

theorem hasDerivAt_cexp_mode (n : ℤ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)))
      (cexp (-((n : ℂ) * θ * I)) * -((n : ℂ) * I)) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp.const_mul (n : ℂ)).mul_const I).neg.cexp
  simpa using h

/-- Integration by parts: the mode of `f'` is `i n` times the mode of `f`. -/
theorem mode_deriv {f f' : ℝ → ℂ} (hf : ∀ θ : ℝ, HasDerivAt f (f' θ) θ) (hc : Continuous f')
    (hper : f (2 * π) = f 0) (n : ℤ) : mode n f' = (n : ℂ) * I * mode n f := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun θ => (hf θ).continuousAt
  have he := continuous_cexp_mode n
  have hg : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * f θ)
        (cexp (-((n : ℂ) * θ * I)) * -((n : ℂ) * I) * f θ + cexp (-((n : ℂ) * θ * I)) * f' θ)
        θ := fun θ _ => (hasDerivAt_cexp_mode n θ).mul (hf θ)
  have hi₁ : IntervalIntegrable (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * -((n : ℂ) * I) * f θ)
      volume 0 (2 * π) := ((he.mul continuous_const).mul hfc).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * f' θ)
      volume 0 (2 * π) := (he.mul hc).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hi₁.add hi₂)
  have h1 : cexp (-((n : ℂ) * ((2 * π : ℝ) : ℂ) * I)) = 1 := by
    rw [show -((n : ℂ) * ((2 * π : ℝ) : ℂ) * I) = ((-n : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring]
    exact exp_int_mul_two_pi_mul_I (-n)
  rw [intervalIntegral.integral_add hi₁ hi₂, h1, hper] at hftc
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
    sub_self] at hftc
  have h2 : ∫ θ in (0 : ℝ)..2 * π, cexp (-((n : ℂ) * θ * I)) * -((n : ℂ) * I) * f θ
      = -((n : ℂ) * I) * mode n f := by
    rw [mode, ← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    ring
  rw [h2] at hftc
  change -((n : ℂ) * I) * mode n f + mode n f' = 0 at hftc
  linear_combination hftc

/-- The mode `∫₀^{2π} e^{-inθ} d(x, θ) dθ` is holomorphic in `x`, with the mode of `∂ₓ d` as its
derivative. -/
theorem hasDerivAt_mode {S : Set ℂ} (hSo : IsOpen S) {d dx : ℂ → ℝ → ℂ}
    (hdx : ∀ x ∈ S, ∀ θ : ℝ, HasDerivAt (fun y => d y θ) (dx x θ) x)
    (hc : ContinuousOn (Function.uncurry d) (S ×ˢ univ))
    (hcx : ContinuousOn (Function.uncurry dx) (S ×ˢ univ)) (n : ℤ) {x₀ : ℂ} (hx₀ : x₀ ∈ S) :
    HasDerivAt (fun x => mode n (d x)) (mode n (dx x₀)) x₀ := by
  obtain ⟨r, hr0, hrS⟩ := Metric.isOpen_iff.mp hSo x₀ hx₀
  have hcb : closedBall x₀ (r / 2) ⊆ S := (closedBall_subset_ball (half_lt_self hr0)).trans hrS
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ (r / 2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
      (hcx.mono (prod_mono hcb (subset_univ _)))
  have hcont : ∀ x ∈ S, Continuous (d x) := fun x hx =>
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hx, mem_univ θ⟩
  have hcontx : ∀ x ∈ S, Continuous (dx x) := fun x hx =>
    hcx.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hx, mem_univ θ⟩
  have he := continuous_cexp_mode n
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x θ => cexp (-((n : ℂ) * θ * I)) * d x θ)
    (F' := fun x θ => cexp (-((n : ℂ) * θ * I)) * dx x θ)
    (x₀ := x₀) (s := ball x₀ (r / 2)) (bound := fun _ => B) (a := 0) (b := 2 * π)
    (ball_mem_nhds x₀ (half_pos hr0))
    (eventually_of_mem (hSo.mem_nhds hx₀) fun x hx => (he.mul (hcont x hx)).aestronglyMeasurable)
    ((he.mul (hcont x₀ hx₀)).intervalIntegrable _ _)
    ((he.mul (hcontx x₀ hx₀)).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
  · exact key.2
  · refine Eventually.of_forall fun θ hθ x hx => ?_
    rw [uIoc_of_le Real.two_pi_pos.le] at hθ
    rw [norm_mul, norm_cexp_mode, one_mul]
    exact hB (x, θ) ⟨ball_subset_closedBall hx, Ioc_subset_Icc_self hθ⟩
  · refine Eventually.of_forall fun θ _ x hx => ?_
    exact (hdx x (hrS (ball_subset_ball (half_le_self hr0.le) hx)) θ).const_mul _

/-- **The equation for a mode**: `x (dₙ' + n dₙ) = 2 dₙ` at `x ≠ 0`. -/
theorem mode_ode {d dx dθ : ℂ → ℝ → ℂ} {x : ℂ} (hx0 : x ≠ 0)
    (hdθ : ∀ θ : ℝ, HasDerivAt (d x) (dθ x θ) θ) (hper : d x (2 * π) = d x 0)
    (hcd : Continuous (d x)) (hcdx : Continuous (dx x))
    (heq : ∀ θ : ℝ, x * (dx x θ - I * dθ x θ) - 2 * d x θ = 0) (n : ℤ) :
    x * (mode n (dx x) + n * mode n (d x)) = 2 * mode n (d x) := by
  have hxI : x * I ≠ 0 := mul_ne_zero hx0 I_ne_zero
  have hθ_eq : dθ x = fun θ => (x * dx x θ - 2 * d x θ) / (x * I) := by
    funext θ
    rw [eq_div_iff hxI]
    linear_combination -(heq θ)
  have hcθ : Continuous (dθ x) := by
    rw [hθ_eq]
    fun_prop
  have hparts := mode_deriv hdθ hcθ hper n
  have hs : mode n (fun θ => x * dx x θ - 2 * d x θ)
      = mode n (fun θ => x * dx x θ) - mode n (fun θ => 2 * d x θ) :=
    mode_sub (by fun_prop) (by fun_prop) n
  have hA : mode n (dθ x) = (x * I)⁻¹ * (x * mode n (dx x) - 2 * mode n (d x)) := by
    rw [hθ_eq, show (fun θ => (x * dx x θ - 2 * d x θ) / (x * I))
        = fun θ => (x * I)⁻¹ * (x * dx x θ - 2 * d x θ) from funext fun θ => div_eq_inv_mul _ _,
      mode_const_mul, hs, mode_const_mul, mode_const_mul]
  have key : (x * I)⁻¹ * (x * mode n (dx x) - 2 * mode n (d x)) = n * I * mode n (d x) :=
    hA.symm.trans hparts
  have key2 : x * mode n (dx x) - 2 * mode n (d x) = x * I * (n * I * mode n (d x)) := by
    rw [← key, ← mul_assoc, mul_inv_cancel₀ hxI, one_mul]
  linear_combination key2 + (x * n * mode n (d x)) * I_mul_I

/-! ## A mode that decays along the two rays vanishes -/

theorem le_norm_add_of_norm_eq {z w : ℂ} {t : ℝ} (hw : ‖w‖ = t) : t - ‖z‖ ≤ ‖z + w‖ := by
  have h := norm_sub_le (z + w) z
  rw [add_sub_cancel_left, hw] at h
  linarith

/-- If `|c| a |u(t)|³ ≤ K` whenever `|u(t)| ≥ 1`, and `|u(t)| ≥ t - M`, then `c = 0`. -/
theorem eq_zero_of_ray_bound {c : ℂ} {a K M : ℝ} (ha : 0 < a) {u : ℝ → ℂ}
    (hu : ∀ t : ℝ, 0 ≤ t → t - M ≤ ‖u t‖)
    (h : ∀ t : ℝ, 0 ≤ t → 1 ≤ ‖u t‖ → ‖c‖ * a * ‖u t‖ ^ 3 ≤ K) : c = 0 := by
  by_contra hc
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hca : 0 < ‖c‖ * a := mul_pos hc' ha
  have hq : 0 ≤ |K| / (‖c‖ * a) := div_nonneg (abs_nonneg K) hca.le
  have ht0 : 0 ≤ |M| + 1 + |K| / (‖c‖ * a) := by positivity
  have h1 : 1 + |K| / (‖c‖ * a) ≤ ‖u (|M| + 1 + |K| / (‖c‖ * a))‖ := by
    linarith [hu _ ht0, le_abs_self M]
  have h2 : 1 ≤ ‖u (|M| + 1 + |K| / (‖c‖ * a))‖ := by linarith
  have h3 : ‖u (|M| + 1 + |K| / (‖c‖ * a))‖ ≤ ‖u (|M| + 1 + |K| / (‖c‖ * a))‖ ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by positivity :
      (0 : ℝ) ≤ ‖u (|M| + 1 + |K| / (‖c‖ * a))‖ * (‖u (|M| + 1 + |K| / (‖c‖ * a))‖ + 1))]
  have h4 := h _ ht0 h2
  have h5 : ‖c‖ * a * (1 + |K| / (‖c‖ * a)) ≤ ‖c‖ * a * ‖u (|M| + 1 + |K| / (‖c‖ * a))‖ ^ 3 :=
    mul_le_mul_of_nonneg_left (h1.trans h3) hca.le
  have h6 : ‖c‖ * a * (1 + |K| / (‖c‖ * a)) = ‖c‖ * a + |K| / (‖c‖ * a) * (‖c‖ * a) := by ring
  rw [div_mul_cancel₀ _ hca.ne'] at h6
  linarith [le_abs_self K]

/-- **A holomorphic solution of `x (D' + n D) = 2D` with `|D| ≤ K/|x|` on the two rays is
zero**: `D = c x² e^{-nx}`, and the bound gives `c = 0`. -/
theorem eq_zero_of_ode {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {x₀ : ℂ} (hray₀ : ∀ t : ℝ, 0 ≤ t → x₀ + t ∈ S)
    {x₁ : ℂ} {α : ℝ} (hα : Real.cos α < 0)
    (hray₁ : ∀ t : ℝ, 0 ≤ t → x₁ + t * cexp (α * I) ∈ S)
    {D D' : ℂ → ℂ} (hD : ∀ x ∈ S, HasDerivAt D (D' x) x) (n : ℤ)
    (hode : ∀ x ∈ S, x ≠ 0 → x * (D' x + n * D x) = 2 * D x)
    {K : ℝ} (hb : ∀ x ∈ S, 1 ≤ ‖x‖ → ‖D x‖ ≤ K / ‖x‖) : ∀ x ∈ S, D x = 0 := by
  -- a point of the first ray with `|xs| ≥ 1`
  have hxs : 1 ≤ ‖x₀ + ((‖x₀‖ + 1 : ℝ) : ℂ)‖ := by
    have := le_norm_add_of_norm_eq (z := x₀) (w := ((‖x₀‖ + 1 : ℝ) : ℂ)) (t := ‖x₀‖ + 1)
      (by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    linarith
  have hxsS : x₀ + ((‖x₀‖ + 1 : ℝ) : ℂ) ∈ S := hray₀ _ (by positivity)
  set xs := x₀ + ((‖x₀‖ + 1 : ℝ) : ℂ) with hxsdef
  obtain ⟨r, hr0, hrS⟩ := Metric.isOpen_iff.mp hSo xs hxsS
  have hρ0 : 0 < min r (1 / 2) := lt_min hr0 (by norm_num)
  have hballS : ball xs (min r (1 / 2)) ⊆ S := (ball_subset_ball (min_le_left _ _)).trans hrS
  have hball0 : ∀ y ∈ ball xs (min r (1 / 2)), y ≠ 0 := by
    intro y hy h0
    rw [h0, mem_ball, dist_zero_left] at hy
    have : min r (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  -- `D(y) e^{ny} / y²` has zero derivative near `xs`
  have hderiv0 : ∀ y ∈ ball xs (min r (1 / 2)),
      HasDerivAt (fun y => D y * cexp (n * y) / (y * y)) 0 y := by
    intro y hy
    have hy0 := hball0 y hy
    have hyS := hballS hy
    have hE : HasDerivAt (fun y : ℂ => cexp (n * y)) (cexp (n * y) * n) y := by
      simpa using ((hasDerivAt_id y).const_mul (n : ℂ)).cexp
    have hN : HasDerivAt (fun y => D y * cexp (n * y))
        (D' y * cexp (n * y) + D y * (cexp (n * y) * n)) y := (hD y hyS).mul hE
    have hQ : HasDerivAt (fun y : ℂ => y * y) (1 * y + y * 1) y :=
      (hasDerivAt_id y).mul (hasDerivAt_id y)
    have hdiv : HasDerivAt (fun y => D y * cexp (n * y) / (y * y))
        (((D' y * cexp (n * y) + D y * (cexp (n * y) * n)) * (y * y)
          - D y * cexp (n * y) * (1 * y + y * 1)) / (y * y) ^ 2) y :=
      hN.div hQ (mul_ne_zero hy0 hy0)
    refine hdiv.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    linear_combination (cexp (n * y) * y) * hode y hyS hy0
  have hconst : ∀ y ∈ ball xs (min r (1 / 2)),
      D y * cexp (n * y) / (y * y) = D xs * cexp (n * xs) / (xs * xs) := fun y hy =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball xs _).isPreconnected
      (fun z hz => (hderiv0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv0 z hz).deriv) hy (mem_ball_self hρ0)
  set c := D xs * cexp (n * xs) / (xs * xs) with hc
  -- hence `D = c x² e^{-nx}` on `S`
  have hDform : ∀ y ∈ S, D y = c * (y * y) * cexp (-(n * y)) := by
    have han : AnalyticOnNhd ℂ D S :=
      DifferentiableOn.analyticOnNhd
        (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt) hSo
    have han' : AnalyticOnNhd ℂ (fun y => c * (y * y) * cexp (-(n * y))) S :=
      fun z _ => Differentiable.analyticAt (by fun_prop) z
    have hev : D =ᶠ[𝓝 xs] fun y => c * (y * y) * cexp (-(n * y)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ0)] with y hy
      have h1 := hconst y hy
      rw [div_eq_iff (mul_ne_zero (hball0 y hy) (hball0 y hy))] at h1
      rw [← h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    exact fun y hy => han.eqOn_of_preconnected_of_eventuallyEq han' hSc hxsS hev hy
  -- the bound in terms of `c`
  have hb' : ∀ y ∈ S, 1 ≤ ‖y‖ → ‖c‖ * Real.exp (-(n * y.re)) * ‖y‖ ^ 3 ≤ K := by
    intro y hy hy1
    have h1 := hb y hy hy1
    have hre : (-((n : ℂ) * y)).re = -(n * y.re) := by simp [mul_re]
    rw [hDform y hy, norm_mul, norm_mul, Complex.norm_exp, hre, norm_mul,
      le_div_iff₀ (by linarith)] at h1
    calc ‖c‖ * Real.exp (-(n * y.re)) * ‖y‖ ^ 3
        = ‖c‖ * (‖y‖ * ‖y‖) * Real.exp (-(n * y.re)) * ‖y‖ := by ring
      _ ≤ K := h1
  have hc0 : c = 0 := by
    rcases le_or_gt n 0 with hn | hn
    · -- along `x₀ + t`: `|e^{-nx}| ≥ e^{-n Re x₀}`
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      refine eq_zero_of_ray_bound (a := Real.exp (-(n * x₀.re))) (K := K) (M := ‖x₀‖)
        (u := fun t => x₀ + t) (Real.exp_pos _)
        (fun t ht => le_norm_add_of_norm_eq (by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg ht]))
        fun t ht h1 => ?_
      have h2 := hb' _ (hray₀ t ht) h1
      have hre : (x₀ + (t : ℂ)).re = x₀.re + t := by simp
      rw [hre] at h2
      have h3 : Real.exp (-(n * x₀.re)) ≤ Real.exp (-(n * (x₀.re + t))) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (neg_nonneg.mpr hn') ht])
      calc ‖c‖ * Real.exp (-(n * x₀.re)) * ‖x₀ + (t : ℂ)‖ ^ 3
          ≤ ‖c‖ * Real.exp (-(n * (x₀.re + t))) * ‖x₀ + (t : ℂ)‖ ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg c))
              (by positivity)
        _ ≤ K := h2
    · -- along `x₁ + t e^{iα}`: `|e^{-nx}| ≥ e^{-n Re x₁}`
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine eq_zero_of_ray_bound (a := Real.exp (-(n * x₁.re))) (K := K) (M := ‖x₁‖)
        (u := fun t => x₁ + t * cexp (α * I)) (Real.exp_pos _)
        (fun t ht => le_norm_add_of_norm_eq (by
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_exp_ofReal_mul_I,
            mul_one]))
        fun t ht h1 => ?_
      have h2 := hb' _ (hray₁ t ht) h1
      have hre : (x₁ + t * cexp (α * I)).re = x₁.re + t * Real.cos α := by
        rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
      rw [hre] at h2
      have h3 : Real.exp (-(n * x₁.re)) ≤ Real.exp (-(n * (x₁.re + t * Real.cos α))) :=
        Real.exp_le_exp.mpr
          (by nlinarith [mul_nonneg (mul_nonneg hn'.le ht) (neg_nonneg.mpr hα.le)])
      calc ‖c‖ * Real.exp (-(n * x₁.re)) * ‖x₁ + t * cexp (α * I)‖ ^ 3
          ≤ ‖c‖ * Real.exp (-(n * (x₁.re + t * Real.cos α))) * ‖x₁ + t * cexp (α * I)‖ ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg c))
              (by positivity)
        _ ≤ K := h2
  intro x hx
  rw [hDform x hx, hc0, zero_mul, zero_mul]

/-! ## Lemma 11.3 -/

/-- **Lemma 11.3 (uniqueness).** Let `S` be an open preconnected set containing a ray `x₀ + t`,
`t ≥ 0`, and a ray `x₁ + t e^{iα}`, `t ≥ 0`, with `cos α < 0`. Let `d(x, θ)` be holomorphic in
`x ∈ S`, differentiable and `2π`-periodic in real `θ`, with `d`, `∂ₓ d` continuous on `S × ℝ`,
`|d| ≤ C/|x|` and `x (∂ₓ - i ∂_θ) d - 2d = 0`. Then `d = 0`. -/
theorem lemma_11_3 {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {x₀ : ℂ} (hray₀ : ∀ t : ℝ, 0 ≤ t → x₀ + t ∈ S)
    {x₁ : ℂ} {α : ℝ} (hα : Real.cos α < 0)
    (hray₁ : ∀ t : ℝ, 0 ≤ t → x₁ + t * cexp (α * I) ∈ S)
    {d dx dθ : ℂ → ℝ → ℂ}
    (hdx : ∀ x ∈ S, ∀ θ : ℝ, HasDerivAt (fun y => d y θ) (dx x θ) x)
    (hdθ : ∀ x ∈ S, ∀ θ : ℝ, HasDerivAt (d x) (dθ x θ) θ)
    (hper : ∀ x ∈ S, ∀ θ : ℝ, d x (θ + 2 * π) = d x θ)
    (hc : ContinuousOn (Function.uncurry d) (S ×ˢ univ))
    (hcx : ContinuousOn (Function.uncurry dx) (S ×ˢ univ))
    {C : ℝ} (hb : ∀ x ∈ S, x ≠ 0 → ∀ θ : ℝ, ‖d x θ‖ ≤ C / ‖x‖)
    (heq : ∀ x ∈ S, ∀ θ : ℝ, x * (dx x θ - I * dθ x θ) - 2 * d x θ = 0) :
    ∀ x ∈ S, ∀ θ : ℝ, d x θ = 0 := by
  have hcont : ∀ x ∈ S, Continuous (d x) := fun x hx =>
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hx, mem_univ θ⟩
  have hcontx : ∀ x ∈ S, Continuous (dx x) := fun x hx =>
    hcx.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hx, mem_univ θ⟩
  have hmode : ∀ n : ℤ, ∀ x ∈ S, mode n (d x) = 0 := by
    intro n
    refine eq_zero_of_ode hSo hSc hray₀ hα hray₁ (D := fun x => mode n (d x))
      (D' := fun x => mode n (dx x)) (fun x hx => hasDerivAt_mode hSo hdx hc hcx n hx) n
      (fun x hx hx0 => mode_ode hx0 (hdθ x hx) (by simpa using hper x hx 0) (hcont x hx)
        (hcontx x hx) (heq x hx) n) (K := 2 * π * C) fun x hx hx1 => ?_
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx1
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * d x θ) (C := C / ‖x‖) (a := 0)
      (b := 2 * π) fun θ _ => by
        rw [norm_mul, norm_cexp_mode, one_mul]
        exact hb x hx hx0 θ
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    calc ‖mode n (d x)‖ ≤ C / ‖x‖ * (2 * π) := h1
      _ = 2 * π * C / ‖x‖ := by ring
  intro x hx θ
  exact eq_zero_of_mode_eq_zero (hcont x hx) (hper x hx) (fun n => hmode n x hx) θ

end Separatrix.Laplace
