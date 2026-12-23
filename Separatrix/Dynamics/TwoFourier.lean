module

public import Separatrix.Dynamics.TaylorLine
public import Separatrix.Dynamics.Lemma81Item3
public import Separatrix.Dynamics.Hessian

/-!
# Exponentially small Hessian for two angles (Lemma 7.3, items 1 and 3)

The problem with the weak term. Let `X(y, β)`, `|y| < y_*`, `β ∈ 𝕋²_r`, satisfy the
transport equation of Lemma 7.2, item 5, in the straightened coordinates,
`-i ∂_y X + (1 - iW₀') ω · ∂_β X = 0`, `ω = (ν, 1/h)`. The paper passes to the Fourier coefficients
in both angles. Here the slow angle is moved along the characteristics: for fixed `β₁` the function
`F(y, b) = X(y, β₁ + iν(y - iW₀(y)), b)` satisfies `∂_y F = c(y) ∂_b F`, the equation with one
angle, so its Fourier coefficients in `b` are transported with the factors
`e^{(n/h)(y - iW₀(y))}`.

* `second_order_bound`, `hasDerivAt_moving`: the derivative of `y ↦ G(y, w(y))` for `G`
  holomorphic in the second variable and differentiable in `y` at every point.
* `fcoeff_slow_bound`: **`|c_n(X(0, β₁, ·))| ≤ B e^{|n|(1 - y_*/h)}`** if `|X| ≤ B`, `|W₀| ≤ h`.
* `norm_snd_deriv_le`: the derivative of `X(0, ·)` in the fast angle is exponentially small on a
  complex neighborhood of the torus.
* `det_hessM_le`: **the Hessian determinant of `X(0, ·)`** at a point near the real torus is at
  most `C B² e^{-y_*/h}`, with `C` depending only on `r`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Laplace
open scoped Real

/-! ## The derivative at a moving point -/

/-- `|g(v) - g(c) - g'(c)(v - c)| ≤ (16M/R²)|v - c|²` for `|v - c| < R/4`, if `|g| ≤ M` on the disc
of radius `R` about `c`. -/
theorem second_order_bound {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hM : ∀ v ∈ ball c R, ‖g v‖ ≤ M) {v : ℂ}
    (hv : ‖v - c‖ < R / 4) :
    ‖g v - g c - deriv g c * (v - c)‖ ≤ 16 * M / R ^ 2 * ‖v - c‖ ^ 2 := by
  have hdg : DifferentiableOn ℂ (deriv g) (ball c R) := hg.deriv isOpen_ball
  have hcl : ∀ {ρ : ℝ} (w : ℂ), w ∈ ball c ρ → closedBall w (R / 4) ⊆ ball c (ρ + R / 4) := by
    intro ρ w hw x hx
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hx
    linarith [dist_triangle x w c]
  have hsub : ∀ {ρ : ℝ}, ρ ≤ R → ball c ρ ⊆ ball c R := fun h => ball_subset_ball h
  -- `|g'| ≤ 4M/R` on the disc of radius `R/2`
  have h1 : ∀ w ∈ ball c (R / 2), ‖deriv g w‖ ≤ M / (R / 4) := by
    intro w hw
    have hs : closedBall w (R / 4) ⊆ ball c R := (hcl w hw).trans (hsub (by linarith))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hg.diffContOnCl_ball hs) (fun x hx => hM x (hs (sphere_subset_closedBall hx)))
  -- `|g''| ≤ 16M/R²` on the disc of radius `R/4`
  have h2 : ∀ w ∈ ball c (R / 4), ‖deriv (deriv g) w‖ ≤ M / (R / 4) / (R / 4) := by
    intro w hw
    have hs : closedBall w (R / 4) ⊆ ball c (R / 2) := by
      have := hcl w hw
      rwa [show R / 4 + R / 4 = R / 2 by ring] at this
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hdg.mono (hsub (by linarith))).diffContOnCl_ball hs)
      (fun x hx => h1 x (hs (sphere_subset_closedBall hx)))
  have hc4 : c ∈ ball c (R / 4) := mem_ball_self (by positivity)
  have hdat : ∀ w ∈ ball c (R / 4), DifferentiableAt ℂ g w ∧ DifferentiableAt ℂ (deriv g) w :=
    fun w hw => ⟨(hg w (hsub (by linarith) hw)).differentiableAt
      (isOpen_ball.mem_nhds (hsub (by linarith) hw)),
      (hdg w (hsub (by linarith) hw)).differentiableAt
        (isOpen_ball.mem_nhds (hsub (by linarith) hw))⟩
  have h3 : ∀ w ∈ ball c (R / 4), ‖deriv g w - deriv g c‖ ≤ M / (R / 4) / (R / 4) * ‖w - c‖ :=
    fun w hw => Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx => (hdat x hx).2) h2
      (convex_ball c (R / 4)) hc4 hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hR))
  -- the mean value inequality for `g(w) - g'(c) w`
  have h4 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun w => g w - deriv g c * w) (s := closedBall c ‖v - c‖)
    (C := M / (R / 4) / (R / 4) * ‖v - c‖) (x := c) (y := v)
    (fun x hx => by
      have hx4 : x ∈ ball c (R / 4) := by
        rw [mem_closedBall, dist_eq_norm] at hx
        rw [mem_ball, dist_eq_norm]
        linarith
      exact (hdat x hx4).1.sub (differentiableAt_id.const_mul _))
    (fun x hx => by
      have hx' : ‖x - c‖ ≤ ‖v - c‖ := by rwa [mem_closedBall, dist_eq_norm] at hx
      have hx4 : x ∈ ball c (R / 4) := by
        rw [mem_ball, dist_eq_norm]
        linarith
      have hd : HasDerivAt (fun w => g w - deriv g c * w) (deriv g x - deriv g c) x := by
        have h := (hdat x hx4).1.hasDerivAt.fun_sub ((hasDerivAt_id' x).const_mul (deriv g c))
        rwa [mul_one] at h
      rw [hd.deriv]
      exact (h3 x hx4).trans (mul_le_mul_of_nonneg_left hx' (by positivity)))
    (convex_closedBall c _) (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall, dist_eq_norm])
  have e : g v - g c - deriv g c * (v - c) = g v - deriv g c * v - (g c - deriv g c * c) := by ring
  rw [e]
  refine h4.trans (le_of_eq ?_)
  field_simp
  ring

/-- **The derivative at a moving point.** Let `G(y, ·)` be holomorphic and bounded by `M` on the
disc of radius `R` about `w(y₀)` for `y` near `y₀`, let `y ↦ G(y, v)` be continuous at `y₀` for
every `v` in the disc and differentiable at `y₀` for `v = w(y₀)`. Then
`d/dy G(y, w(y)) = ∂_y G + ∂_v G · w'` at `y₀`. -/
theorem hasDerivAt_moving {G : ℝ → ℂ → ℂ} {w : ℝ → ℂ} {y₀ R M : ℝ} {w' Gy : ℂ} (hR : 0 < R)
    (hG : ∀ᶠ y in 𝓝 y₀, DifferentiableOn ℂ (G y) (ball (w y₀) R))
    (hM : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ ball (w y₀) R, ‖G y v‖ ≤ M)
    (hc : ∀ v ∈ ball (w y₀) R, ContinuousAt (fun y => G y v) y₀)
    (hy : HasDerivAt (fun y => G y (w y₀)) Gy y₀) (hw : HasDerivAt w w' y₀) :
    HasDerivAt (fun y => G y (w y)) (Gy + deriv (G y₀) (w y₀) * w') y₀ := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = w y₀ := ⟨_, rfl⟩
  rw [← hcdef] at hG hM hc hy ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = 16 * M / R ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨y, h1⟩ := hM.exists
    exact (norm_nonneg _).trans (h1 c (mem_ball_self hR))
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsec : ∀ᶠ y in 𝓝 y₀, ∀ v : ℂ, ‖v - c‖ < R / 4 →
      ‖G y v - G y c - deriv (G y) c * (v - c)‖ ≤ K * ‖v - c‖ ^ 2 := by
    filter_upwards [hG, hM] with y h1 h2 v hv
    rw [hK]
    exact second_order_bound hR h1 h2 hv
  have hsec0 := hsec.self_of_nhds
  -- `∂_v G(y, c)` is continuous at `y₀`
  have hdc : Tendsto (fun y => deriv (G y) c) (𝓝 y₀) (𝓝 (deriv (G y₀) c)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨e, he⟩ : ∃ e, e = min (R / 8) (ε / (8 * (K + 1))) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have he1 : e < R / 4 := by
      have := min_le_left (R / 8) (ε / (8 * (K + 1)))
      rw [he]
      linarith
    have he2 : K * e ≤ ε / 8 := by
      have h1 : e ≤ ε / (8 * (K + 1)) := he ▸ min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have hen : ‖(c + (e : ℂ)) - c‖ = e := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg he0.le]
    have hem : c + (e : ℂ) ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, hen]
      linarith
    have h1 := (hc _ hem).tendsto.eventually (Metric.ball_mem_nhds _ (by positivity :
      0 < ε * e / 8))
    have h2 := (hc c (mem_ball_self hR)).tendsto.eventually (Metric.ball_mem_nhds _
      (by positivity : 0 < ε * e / 8))
    filter_upwards [hsec, h1, h2] with y h3 h4 h5
    have h6 := h3 (c + e) (by rw [hen]; exact he1)
    have h7 := hsec0 (c + e) (by rw [hen]; exact he1)
    rw [hen, add_sub_cancel_left] at h6 h7
    rw [dist_eq_norm] at h4 h5
    rw [dist_eq_norm]
    have e1 : (deriv (G y) c - deriv (G y₀) c) * e
        = -(G y (c + e) - G y c - deriv (G y) c * e)
          + (G y₀ (c + e) - G y₀ c - deriv (G y₀) c * e)
          + (G y (c + e) - G y₀ (c + e)) - (G y c - G y₀ c) := by ring
    have h8 : ‖(deriv (G y) c - deriv (G y₀) c) * e‖ ≤ K * e ^ 2 + K * e ^ 2 + ε * e / 8
        + ε * e / 8 := by
      rw [e1]
      refine (norm_sub_le _ _).trans (add_le_add ?_ h5.le)
      refine (norm_add_le _ _).trans (add_le_add ?_ h4.le)
      refine (norm_add_le _ _).trans (add_le_add ?_ h7)
      rw [norm_neg]
      exact h6
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he0.le] at h8
    have h9 : ‖deriv (G y) c - deriv (G y₀) c‖ * e < ε * e := by nlinarith
    exact lt_of_mul_lt_mul_right h9 he0.le
  -- the increment `G(y, w(y)) - G(y, c)`
  have hws := hasDerivAt_iff_tendsto_slope.mp hw
  have hwc : Tendsto w (𝓝[≠] y₀) (𝓝 c) := by
    rw [hcdef]
    exact hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hinc : HasDerivAt (fun y => G y (w y) - G y c) (deriv (G y₀) c * w') y₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlead : Tendsto (fun y => deriv (G y) c * slope w y₀ y) (𝓝[≠] y₀)
        (𝓝 (deriv (G y₀) c * w')) := (hdc.mono_left nhdsWithin_le_nhds).mul hws
    have hrem : Tendsto (fun y => K * ‖w y - c‖ * ‖slope w y₀ y‖) (𝓝[≠] y₀) (𝓝 0) := by
      have h1 : Tendsto (fun y => ‖w y - c‖) (𝓝[≠] y₀) (𝓝 0) := by
        have := (hwc.sub_const c).norm
        rwa [sub_self, norm_zero] at this
      have := (h1.const_mul K).mul hws.norm
      rwa [mul_zero, zero_mul] at this
    have hdiff : Tendsto (fun y => slope (fun y => G y (w y) - G y c) y₀ y
        - deriv (G y) c * slope w y₀ y) (𝓝[≠] y₀) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hrem
      have hw4 : ∀ᶠ y in 𝓝[≠] y₀, ‖w y - c‖ < R / 4 := by
        have h1 := hwc.eventually (Metric.ball_mem_nhds c (by positivity : 0 < R / 4))
        filter_upwards [h1] with y h2
        rwa [dist_eq_norm] at h2
      filter_upwards [nhdsWithin_le_nhds hsec, hw4, self_mem_nhdsWithin] with y h1 h2 h3
      have h4 := h1 (w y) h2
      have hne : (y - y₀) ≠ 0 := sub_ne_zero.mpr h3
      have e1 : slope (fun y => G y (w y) - G y c) y₀ y - deriv (G y) c * slope w y₀ y
          = (y - y₀)⁻¹ • (G y (w y) - G y c - deriv (G y) c * (w y - c)) := by
        rw [slope_def_module, slope_def_module, ← hcdef]
        simp only [sub_self, sub_zero, Complex.real_smul]
        ring
      have e2 : ‖slope w y₀ y‖ = |y - y₀|⁻¹ * ‖w y - c‖ := by
        rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← hcdef]
      rw [e1, e2, norm_smul, norm_inv, Real.norm_eq_abs]
      calc |y - y₀|⁻¹ * ‖G y (w y) - G y c - deriv (G y) c * (w y - c)‖
          ≤ |y - y₀|⁻¹ * (K * ‖w y - c‖ ^ 2) := by gcongr
        _ = K * ‖w y - c‖ * (|y - y₀|⁻¹ * ‖w y - c‖) := by ring
    have := hlead.add hdiff
    rw [add_zero] at this
    refine this.congr fun y => ?_
    ring
  have := hy.add hinc
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]
  ring

/-! ## The Fourier coefficients in the fast angle -/

/-- **The Fourier coefficients in the fast angle** (Lemma 7.3, item 1): let `X(y, ·)` be holomorphic
on `𝕋²_r`, `2π`-periodic in the fast angle and bounded by `B` for `|y| < y_*`, and let
`-i ∂_y X + (1 + H₀) (ν ∂₁X + h⁻¹ ∂₂X) = 0`, `W₀' = iH₀`, `W₀(0) = 0`, `|W₀| ≤ h`. If
`|ν|(y_* + h) ≤ r/2`, then for `|Im β₁| < r/2` the Fourier coefficients of `X(0, β₁, ·)` are bounded
by `B e^{|n|} e^{-|n| y_*/h}`. -/
theorem fcoeff_slow_bound {X : ℝ → ℂ × ℂ → ℂ} {H₀ W₀ : ℝ → ℂ} {r yS h ν B MH : ℝ} (hr : 0 < r)
    (hyS : 0 < yS) (hh : 0 < h)
    (hXB : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, ‖X y β‖ ≤ B)
    (hper : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, X y (β.1, β.2 + 2 * π) = X y β)
    (hpde : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, ∃ Xy : ℂ, ∃ DX : ℂ × ℂ →L[ℂ] ℂ,
      HasDerivAt (fun y' => X y' β) Xy y ∧ HasFDerivAt (X y) DX β ∧
        -I * Xy + (1 + H₀ y) * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0)
    (hW0 : W₀ 0 = 0) (hWd : ∀ y ∈ Ioo (-yS) yS, HasDerivAt W₀ (I * H₀ y) y)
    (hWb : ∀ y ∈ Ioo (-yS) yS, ‖W₀ y‖ ≤ h) (hHb : ∀ y ∈ Ioo (-yS) yS, ‖H₀ y‖ ≤ MH)
    (hν : |ν| * (yS + h) ≤ r / 2) {β₁ : ℂ} (hβ₁ : |β₁.im| < r / 2) (n : ℤ) :
    ‖fcoeff (fun b => X 0 (β₁, b)) n‖
      ≤ B * Real.exp |(n : ℝ)| * Real.exp (-(|(n : ℝ)| * yS / h)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-yS) yS := ⟨by linarith, hyS⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, w = fun y : ℝ => β₁ + I * ν * ((y : ℂ) - I * W₀ y) := ⟨_, rfl⟩
  have hw0 : w 0 = β₁ := by rw [hw]; simp [hW0]
  have hwim : ∀ y ∈ Ioo (-yS) yS, |(w y).im| < r := by
    intro y hy
    have h1 : (w y).im = β₁.im + ν * (y + (W₀ y).im) := by
      rw [hw]
      simp [Complex.mul_im, Complex.mul_re]
    have h2 : |(W₀ y).im| ≤ h := (Complex.abs_im_le_norm _).trans (hWb y hy)
    have h3 : |y| ≤ yS := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
    have h4 : |ν * (y + (W₀ y).im)| ≤ r / 2 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ν)).trans hν
      exact (abs_add_le _ _).trans (add_le_add h3 h2)
    rw [h1]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    linarith
  have hwd : ∀ y ∈ Ioo (-yS) yS, HasDerivAt w (I * ν * (1 + H₀ y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) - I * W₀ y) (1 - I * (I * H₀ y)) y :=
      ((hasDerivAt_id y).ofReal_comp).sub ((hWd y hy).const_mul I)
    rw [hw]
    refine ((h1.const_mul (I * ν)).const_add β₁).congr_deriv ?_
    linear_combination (-(I * ν * H₀ y)) * I_mul_I
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ → ℂ, F = fun y b => X y (w y, b) := ⟨_, rfl⟩
  have hmem : ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r → (w y, b) ∈ polyStrip r :=
    fun y hy b hb => ⟨hwim y hy, hb⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = fun y => -I * (1 + H₀ y) * ((1 / h : ℝ) : ℂ) := ⟨_, rfl⟩
  -- the derivatives of `F`
  have hFb : ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r → ∀ DX : ℂ × ℂ →L[ℂ] ℂ,
      HasFDerivAt (X y) DX (w y, b) → HasDerivAt (F y) (DX (0, 1)) b := by
    intro y hy b hb DX hDX
    rw [hF]
    exact HasFDerivAt.comp_hasDerivAt_of_eq (f := fun b' : ℂ => ((w y, b') : ℂ × ℂ)) _ hDX
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) rfl
  have hFd : ∀ y ∈ Ioo (-yS) yS, DifferentiableOn ℂ (F y) {b : ℂ | |b.im| < r} := by
    intro y hy b hb
    obtain ⟨-, DX, -, hDX, -⟩ := hpde y hy _ (hmem y hy b hb)
    exact (hFb y hy b hb DX hDX).differentiableAt.differentiableWithinAt
  have hFy : ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r →
      HasDerivAt (fun y' => F y' b) (c y * deriv (F y) b) y := by
    intro y hy b hb
    obtain ⟨Xy, DX, hXy, hDX, heq⟩ := hpde y hy _ (hmem y hy b hb)
    obtain ⟨R, hR⟩ : ∃ R, R = r - |(w y).im| := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; linarith [hwim y hy]
    have hballm : ∀ v ∈ ball (w y) R, |v.im| < r := by
      intro v hv
      rw [mem_ball, dist_eq_norm] at hv
      have h1 : |v.im - (w y).im| ≤ ‖v - w y‖ := by
        rw [← Complex.sub_im]
        exact Complex.abs_im_le_norm _
      have h2 : |v.im| ≤ |v.im - (w y).im| + |(w y).im| := by
        have := abs_add_le (v.im - (w y).im) (w y).im
        rwa [sub_add_cancel] at this
      linarith
    have hnh : ∀ᶠ y' in 𝓝 y, y' ∈ Ioo (-yS) yS := isOpen_Ioo.mem_nhds hy
    have h1 := hasDerivAt_moving (G := fun y' v => X y' (v, b)) (w := w) (y₀ := y) (M := B) hR0
      (by
        filter_upwards [hnh] with y' hy' v hv
        obtain ⟨-, DX', -, hDX', -⟩ := hpde y' hy' (v, b) ⟨hballm v hv, hb⟩
        have h2 : HasDerivAt (fun v => X y' (v, b)) (DX' (1, 0)) v :=
          HasFDerivAt.comp_hasDerivAt_of_eq (f := fun v' : ℂ => ((v', b) : ℂ × ℂ)) _ hDX'
            ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl
        exact h2.differentiableAt.differentiableWithinAt)
      (by
        filter_upwards [hnh] with y' hy' v hv
        exact hXB y' hy' (v, b) ⟨hballm v hv, hb⟩)
      (fun v hv => by
        obtain ⟨Xy', -, h2, -, -⟩ := hpde y hy (v, b) ⟨hballm v hv, hb⟩
        exact h2.continuousAt)
      hXy (hwd y hy)
    have h2 : deriv (fun v => X y (v, b)) (w y) = DX (1, 0) :=
      (HasFDerivAt.comp_hasDerivAt_of_eq (f := fun v' : ℂ => ((v', b) : ℂ × ℂ)) (w y) hDX
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl).deriv
    have h3 : deriv (F y) b = DX (0, 1) := (hFb y hy b hb DX hDX).deriv
    have h4 : DX ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = ν * DX (1, 0) + ((1 / h : ℝ) : ℂ) * DX (0, 1) := by
      have e : ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = (ν : ℂ) • ((1 : ℂ), (0 : ℂ))
          + ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hF]
    refine h1.congr_deriv ?_
    rw [h2, ← hF, h3, hc]
    rw [h4] at heq
    linear_combination I * heq + (Xy) * I_mul_I
  -- the transport of the Fourier coefficients
  have hFper : ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r → F y (b + 2 * π) = F y b := by
    intro y hy b hb
    rw [hF]
    exact hper y hy (w y, b) (hmem y hy b hb)
  have hFB : ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r → ‖F y b‖ ≤ B := by
    intro y hy b hb
    rw [hF]
    exact hXB y hy _ (hmem y hy b hb)
  have hreal : ∀ x : ℝ, |((x : ℂ)).im| < r := fun x => by simpa using hr
  have hode := fun (y : ℝ) (hy : y ∈ Ioo (-yS) yS) =>
    hasDerivAt_fcoeff_transport (F := F) (c := c) (Mc := (1 + MH) * (1 / h)) hr hFd
      (fun y hy => by
        have h1 := hFper y hy 0 (by simpa using hr)
        rw [zero_add] at h1
        push_cast
        exact h1) hFB
      (fun y hy => by
        rw [hc, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / h)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        linarith [hHb y hy])
      (fun y hy x => hFy y hy x (hreal x)) hy n
  have hsol := fun (y : ℝ) (hy : y ∈ Ioo (-yS) yS) =>
    eq_mul_cexp_of_transport (X := fun y => fcoeff (F y) n) (W₀ := W₀) (H₀ := H₀)
      (lam := n / h) h0 hW0 (fun y hy => by
        refine (hode y hy).congr_deriv ?_
        rw [hc]
        push_cast
        linear_combination (-(1 + H₀ y) * (1 / h) * n * fcoeff (F y) n) * I_mul_I) hWd hy
  -- the bound
  have hF0 : F 0 = fun b => X 0 (β₁, b) := by
    rw [hF]
    funext b
    simp only [hw0]
  have hstep : ∀ y₁ ∈ Ioo (-yS) yS, ‖fcoeff (fun b => X 0 (β₁, b)) n‖
      ≤ B * Real.exp |(n : ℝ)| * Real.exp ((n / h) * (0 - y₁)) := by
    intro y₁ hy₁
    have h1 := hsol y₁ hy₁
    rw [hF0] at h1
    have h2 : ‖fcoeff (F y₁) n‖ ≤ B := by
      refine (norm_fcoeff_le_strip hr (hFd y₁ hy₁) (hFper y₁ hy₁) (hFB y₁ hy₁) n).trans ?_
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hFB y₁ hy₁ 0 (by simpa using hr))
      have h3 : Real.exp (-(r * |(n : ℝ)|)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg hr.le (abs_nonneg (n : ℝ))
        linarith
      exact mul_le_of_le_one_right hB0 h3
    have h3 : fcoeff (fun b => X 0 (β₁, b)) n = fcoeff (F y₁) n
        * cexp (-(((n / h : ℝ) : ℂ) * ((y₁ : ℂ) - I * W₀ y₁))) := by
      rw [h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have h4 : (-(((n / h : ℝ) : ℂ) * ((y₁ : ℂ) - I * W₀ y₁))).re
        = (n / h) * (0 - y₁) - (n / h) * (W₀ y₁).im := by
      simp [Complex.mul_re]
      ring
    have h5 : -((n / h) * (W₀ y₁).im) ≤ |(n : ℝ)| := by
      have h6 : |(W₀ y₁).im| ≤ h := (Complex.abs_im_le_norm _).trans (hWb y₁ hy₁)
      calc -((n / h) * (W₀ y₁).im) ≤ |(n / h) * (W₀ y₁).im| := neg_le_abs _
        _ = |(n : ℝ)| / h * |(W₀ y₁).im| := by rw [abs_mul, abs_div, abs_of_pos hh]
        _ ≤ |(n : ℝ)| / h * h := by gcongr
        _ = |(n : ℝ)| := by field_simp
    have hB0 : 0 ≤ B := (norm_nonneg _).trans h2
    rw [h3, norm_mul, Complex.norm_exp, h4]
    calc ‖fcoeff (F y₁) n‖ * Real.exp ((n / h) * (0 - y₁) - (n / h) * (W₀ y₁).im)
        ≤ B * Real.exp ((n / h) * (0 - y₁) + |(n : ℝ)|) := by
          refine mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hB0
      _ = B * Real.exp |(n : ℝ)| * Real.exp ((n / h) * (0 - y₁)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have := le_of_transport_bound (yS := yS) hh h0 hstep
  rwa [mul_zero, sub_zero] at this

/-! ## The Hessian of `X(0, ·)` -/

/-- `Σ_n e^{-|n|}` over `ℤ`. -/
def sumExpInt : ℝ := ∑' n : ℤ, Real.exp (-(1 * |(n : ℝ)|))

theorem sumExpInt_nonneg : 0 ≤ sumExpInt := tsum_nonneg fun _ => (Real.exp_pos _).le

/-- **The non-constant part of the Fourier series**: if `|c_n(F)| ≤ B e^{-|n| L}` for `n ≠ 0` and
`L ≥ σ' + 1`, then `|F(θ) - c_0(F)| ≤ B Σ_n e^{-|n|} e^{-(L - σ' - 1)}` for `|Im θ| < σ'`. -/
theorem norm_sub_fcoeff_zero_le {F : ℂ → ℂ} {σ M B L σ' : ℝ} (hσ : 0 < σ)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ})
    (hper : ∀ w : ℂ, |w.im| < σ → F (w + 2 * π) = F w)
    (hM : ∀ w : ℂ, |w.im| < σ → ‖F w‖ ≤ M) (hσ' : σ' < σ) (hσ'0 : 0 < σ') (hB : 0 ≤ B)
    (hb : ∀ n : ℤ, ‖fcoeff F n‖ ≤ B * Real.exp (-(|(n : ℝ)| * L))) (hL : σ' + 1 ≤ L) {θ : ℂ}
    (hθ : |θ.im| < σ') :
    ‖F θ - fcoeff F 0‖ ≤ B * sumExpInt * Real.exp (-(L - σ' - 1)) := by
  have hE : ∀ n : ℤ, ‖cexp (n * θ * I)‖ ≤ Real.exp (|(n : ℝ)| * σ') := fun n =>
    norm_cexp_mode_le hθ
  have hs1 := summable_exp_abs_int (r := 1) one_pos
  have hterm : ∀ n : ℤ, ‖fcoeff F n * cexp (n * θ * I)‖
      ≤ B * Real.exp (-(|(n : ℝ)| * (L - σ'))) := fun n => by
    rw [norm_mul]
    calc ‖fcoeff F n‖ * ‖cexp (n * θ * I)‖
        ≤ (B * Real.exp (-(|(n : ℝ)| * L))) * Real.exp (|(n : ℝ)| * σ') :=
          mul_le_mul (hb n) (hE n) (norm_nonneg _) (by positivity)
      _ = B * Real.exp (-(|(n : ℝ)| * (L - σ'))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hsum : Summable fun n : ℤ => fcoeff F n * cexp (n * θ * I) := by
    refine Summable.of_norm_bounded (hs1.mul_left B) fun n => (hterm n).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ L - σ') (abs_nonneg (n : ℝ))
    linarith
  have h1 := eq_tsum_fcoeff_strip hσ hF hper hM hσ' hσ'0 hθ
  have h2 := hsum.hasSum.sub (hasSum_ite_eq (0 : ℤ) (fcoeff F 0))
  rw [← h1] at h2
  rw [← h2.tsum_eq]
  have h3 : HasSum (fun n : ℤ => B * Real.exp (-(L - σ' - 1)) * Real.exp (-(1 * |(n : ℝ)|)))
      (B * Real.exp (-(L - σ' - 1)) * sumExpInt) := hs1.hasSum.mul_left _
  refine (tsum_of_norm_bounded h3 fun n => ?_).trans (le_of_eq (by ring))
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, ite_true, sub_self, norm_zero]
    positivity
  · simp only [hn, ite_false, sub_zero]
    refine (hterm n).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h4 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast h4
    nlinarith

/-- The Hessian matrix through the partial derivatives `dir2`. -/
theorem hessM_eq_dir2 {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x) (i j : Fin 2) :
    hessM f x i j = dir2 (e2 i) (dir2 (e2 j) f) x := by
  have hd : DifferentiableAt ℂ (fderiv ℂ f) x := hf.fderiv.differentiableAt
  have h2 : HasFDerivAt (dir2 (e2 j) f)
      ((ContinuousLinearMap.apply ℂ ℂ (e2 j)).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
    (ContinuousLinearMap.apply ℂ ℂ (e2 j)).hasFDerivAt.comp x hd.hasFDerivAt
  change _ = fderiv ℂ (dir2 (e2 j) f) x (e2 i)
  rw [h2.fderiv]
  rfl

theorem hasDerivAt_dir2_fst {f : ℂ × ℂ → ℂ} {x θ : ℂ} (hf : DifferentiableAt ℂ f (x, θ)) :
    HasDerivAt (fun x' => f (x', θ)) (dir2 (1, 0) f (x, θ)) x :=
  HasFDerivAt.comp_hasDerivAt_of_eq (f := fun x' : ℂ => ((x', θ) : ℂ × ℂ)) _ hf.hasFDerivAt
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl

theorem hasDerivAt_dir2_snd {f : ℂ × ℂ → ℂ} {x θ : ℂ} (hf : DifferentiableAt ℂ f (x, θ)) :
    HasDerivAt (fun θ' => f (x, θ')) (dir2 (0, 1) f (x, θ)) θ :=
  HasFDerivAt.comp_hasDerivAt_of_eq (f := fun θ' : ℂ => ((x, θ') : ℂ × ℂ)) _ hf.hasFDerivAt
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) rfl

theorem polyStrip_mono {r s : ℝ} (h : r ≤ s) : polyStrip r ⊆ polyStrip s := fun _ hα =>
  ⟨lt_of_lt_of_le hα.1 h, lt_of_lt_of_le hα.2 h⟩

/-- **Cauchy's inequality for the partial derivatives on `𝕋²_ρ`**. -/
theorem norm_dir2_le {f : ℂ × ℂ → ℂ} {ρ ς M : ℝ} (hς : 0 < ς)
    (hf : AnalyticOnNhd ℂ f (polyStrip ρ)) (hM : ∀ α ∈ polyStrip ρ, ‖f α‖ ≤ M) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip (ρ - ς)) :
    ‖dir2 (1, 0) f α‖ ≤ M / (ς / 2) ∧ ‖dir2 (0, 1) f α‖ ≤ M / (ς / 2) := by
  have hα' : α ∈ polyStrip ρ := polyStrip_mono (by linarith) hα
  have hd := (hf α hα').differentiableAt
  constructor
  · rw [← (hasDerivAt_dir2_fst (f := f) (x := α.1) (θ := α.2) hd).deriv]
    exact norm_deriv_le_strip hς (fun x hx => (hasDerivAt_dir2_fst (hf (x, α.2)
      ⟨hx, hα'.2⟩).differentiableAt).differentiableAt.differentiableWithinAt)
      (fun x hx => hM (x, α.2) ⟨hx, hα'.2⟩) hα.1
  · rw [← (hasDerivAt_dir2_snd (f := f) (x := α.1) (θ := α.2) hd).deriv]
    exact norm_deriv_le_strip hς (fun x hx => (hasDerivAt_dir2_snd (hf (α.1, x)
      ⟨hα'.1, hx⟩).differentiableAt).differentiableAt.differentiableWithinAt)
      (fun x hx => hM (α.1, x) ⟨hα'.1, hx⟩) hα.2

/-- The constant of `det_hessM_le`. -/
def cDet (r : ℝ) : ℝ :=
  (4096 * sumExpInt + 16384 * sumExpInt ^ 2) * Real.exp (2 + r / 2) / r ^ 4

theorem cDet_nonneg (r : ℝ) : 0 ≤ cDet r := by
  have := sumExpInt_nonneg
  unfold cDet
  positivity

/-- **The Hessian determinant is exponentially small** (Lemma 7.3, item 3, `N = 1`): if `X₀` is
analytic and bounded by `B` on `𝕋²_r`, `2π`-periodic in the fast angle and
`|c_n(X₀(β₁, ·))| ≤ B e^{|n|} e^{-|n| L}` for `|Im β₁| < r/2`, `L ≥ r/2 + 2`, then
`|det ∂²X₀(β)| ≤ C(r) B² e^{-L}` for `β ∈ 𝕋²_{r/8}`. -/
theorem det_hessM_le {X₀ : ℂ × ℂ → ℂ} {r B L : ℝ} (hr : 0 < r)
    (hX : AnalyticOnNhd ℂ X₀ (polyStrip r)) (hB : ∀ β ∈ polyStrip r, ‖X₀ β‖ ≤ B)
    (hper : ∀ β ∈ polyStrip r, X₀ (β.1, β.2 + 2 * π) = X₀ β) (hL : r / 2 + 2 ≤ L)
    (hc : ∀ β₁ : ℂ, |β₁.im| < r / 2 → ∀ n : ℤ, ‖fcoeff (fun b => X₀ (β₁, b)) n‖
      ≤ B * Real.exp |(n : ℝ)| * Real.exp (-(|(n : ℝ)| * L))) {β : ℂ × ℂ}
    (hβ : β ∈ polyStrip (r / 8)) :
    ‖(hessM X₀ β).det‖ ≤ cDet r * B ^ 2 * Real.exp (-L) := by
  have h0r : (0 : ℂ × ℂ) ∈ polyStrip r := ⟨by simpa using hr, by simpa using hr⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0r)
  have hK := sumExpInt_nonneg
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 + r / 2) * Real.exp (-L) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hE1 : E ≤ 1 := by
    rw [hE, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  -- `|∂₂X₀| ≤ 8 B K E/r` on `𝕋²_{r/4}`
  have hP : ∀ α ∈ polyStrip (r / 4),
      ‖dir2 (0, 1) X₀ α‖ ≤ B * sumExpInt * E / (r / 4 / 2) := by
    intro α hα
    have hαr : α ∈ polyStrip r := polyStrip_mono (by linarith) hα
    have hd := (hX α hαr).differentiableAt
    have hhol : DifferentiableOn ℂ (fun b => X₀ (α.1, b)) {w : ℂ | |w.im| < r} := fun b hb =>
      (hasDerivAt_dir2_snd (hX (α.1, b) ⟨hαr.1, hb⟩).differentiableAt).differentiableAt
        |>.differentiableWithinAt
    have h1 : |α.1.im| < r / 2 := by
      have := hα.1
      linarith
    have hsm : ∀ b : ℂ, |b.im| < r / 2 →
        ‖X₀ (α.1, b) - fcoeff (fun b => X₀ (α.1, b)) 0‖ ≤ B * sumExpInt * E := by
      intro b hb
      have h2 := norm_sub_fcoeff_zero_le (F := fun b => X₀ (α.1, b)) (L := L - 1) (B := B) hr hhol
        (fun w hw => hper (α.1, w) ⟨hαr.1, hw⟩) (fun w hw => hB (α.1, w) ⟨hαr.1, hw⟩)
        (by linarith : r / 2 < r) (by positivity) hB0 (fun n => by
          refine (hc α.1 h1 n).trans (le_of_eq ?_)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring) (by linarith) hb
      refine h2.trans (le_of_eq ?_)
      rw [hE, ← Real.exp_add]
      congr 2
      ring
    rw [← (hasDerivAt_dir2_snd (f := X₀) (x := α.1) (θ := α.2) hd).deriv]
    have h3 : deriv (fun b => X₀ (α.1, b)) α.2
        = deriv (fun b => X₀ (α.1, b) - fcoeff (fun b => X₀ (α.1, b)) 0) α.2 := by
      rw [deriv_sub_const]
    rw [h3]
    refine norm_deriv_le_strip (ρ := r / 2) (by positivity) ?_ hsm (by
      have := hα.2
      linarith)
    exact (hhol.mono fun w hw =>
      lt_of_lt_of_le (show |w.im| < r / 2 from hw) (by linarith)).sub_const _
  -- the entries of the Hessian matrix
  have hβ4 : β ∈ polyStrip (r / 4 - r / 8) := polyStrip_mono (by linarith) hβ
  have hβr : β ∈ polyStrip r := polyStrip_mono (by linarith) hβ
  have hX2 : AnalyticOnNhd ℂ (dir2 (0, 1) X₀) (polyStrip (r / 4)) := fun α hα =>
    analyticAt_dir2 (hX α (polyStrip_mono (by linarith) hα)) _
  obtain ⟨h01, h11⟩ := norm_dir2_le (by positivity : 0 < r / 8) hX2 hP hβ4
  have hX1 : AnalyticOnNhd ℂ (dir2 (1, 0) X₀) (polyStrip (r / 2)) := fun α hα =>
    analyticAt_dir2 (hX α (polyStrip_mono (by linarith) hα)) _
  have h00 : ‖dir2 (1, 0) (dir2 (1, 0) X₀) β‖ ≤ B / (r / 2 / 2) / (r / 4 / 2) := by
    refine (norm_dir2_le (ρ := r / 2) (by positivity : 0 < r / 4) hX1 (fun α hα => ?_)
      (polyStrip_mono (by linarith) hβ)).1
    exact (norm_dir2_le (ρ := r) (by positivity : 0 < r / 2) hX hB
      (polyStrip_mono (by linarith) hα)).1
  have e0 : e2 0 = (1, 0) := rfl
  have e1 : e2 1 = (0, 1) := rfl
  have hA := hX β hβr
  rw [Matrix.det_fin_two, hessM_eq_dir2 hA, hessM_eq_dir2 hA, hessM_eq_dir2 hA, hessM_eq_dir2 hA,
    e0, e1, dir2_comm hA (0, 1) (1, 0)]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B * sumExpInt * E := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY] at h01 h11
  have hYle : Y ≤ B * sumExpInt := by
    rw [hY]
    exact mul_le_of_le_one_right (by positivity) hE1
  have e2 : Y / (r / 4 / 2) / (r / 8 / 2) = 128 * Y / r ^ 2 := by field_simp; ring
  have e3 : B / (r / 2 / 2) / (r / 4 / 2) = 32 * B / r ^ 2 := by field_simp; ring
  rw [e2] at h01 h11
  rw [e3] at h00
  calc ‖dir2 (1, 0) (dir2 (1, 0) X₀) β * dir2 (0, 1) (dir2 (0, 1) X₀) β
        - dir2 (1, 0) (dir2 (0, 1) X₀) β * dir2 (1, 0) (dir2 (0, 1) X₀) β‖
      ≤ 32 * B / r ^ 2 * (128 * Y / r ^ 2) + 128 * Y / r ^ 2 * (128 * Y / r ^ 2) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul h00 h11 (norm_nonneg _) (by positivity)
        · rw [norm_mul]
          exact mul_le_mul h01 h01 (norm_nonneg _) (by positivity)
    _ = (4096 * B + 16384 * Y) * Y / r ^ 4 := by field_simp; ring
    _ ≤ (4096 * B + 16384 * (B * sumExpInt)) * Y / r ^ 4 := by gcongr
    _ = cDet r * B ^ 2 * Real.exp (-L) := by
        rw [hY, hE]
        unfold cDet
        field_simp

end Separatrix.Dynamics
