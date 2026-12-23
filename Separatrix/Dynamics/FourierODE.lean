module

public import Separatrix.Dynamics.FourierInversion

/-!
# Fourier coefficients and derivatives (towards equation (7.7))

Two general facts for the passage from the transport equation for
`X(y, β)` to equation (7.7) for its Fourier coefficients (Lemma 7.2, item 5):

* `fcoeff_deriv_of_periodic`: **`c_k(F') = i k c_k(F)`** for a `2π`-periodic `F` with a continuous
  derivative along the real line (integration by parts; the boundary terms cancel by periodicity).
* `hasDerivAt_fcoeff_param`: **`∂_y c_k(G(y, ·)) = c_k(∂_y G(y, ·))`** if `∂_y G` is bounded
  uniformly for `y` near `y₀` and continuous in `x` (differentiation under the integral sign).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Real MeasureTheory
open scoped Interval

theorem norm_cexp_neg_I_mul (k : ℤ) (x : ℝ) : ‖cexp (-(I * k * x))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- **`c_k(F') = i k c_k(F)`** for `F` with the derivative `F'` along the real line, `F'`
continuous and `F(2π) = F(0)`. -/
theorem fcoeff_deriv_of_periodic {F F' : ℂ → ℂ}
    (hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => F t) (F' x) x)
    (hc : Continuous fun x : ℝ => F' x) (hper : F ((2 * π : ℝ) : ℂ) = F ((0 : ℝ) : ℂ))
    (k : ℤ) : fcoeff F' k = I * k * fcoeff F k := by
  have hu : ∀ x ∈ [[(0 : ℝ), 2 * π]], HasDerivAt (fun t : ℝ => cexp (-(I * k * t)))
      (-(I * k) * cexp (-(I * k * x))) x := by
    intro x _
    have h0 : HasDerivAt (fun w : ℂ => -(I * k * w)) (-(I * k)) (x : ℂ) := by
      have := ((hasDerivAt_id (x : ℂ)).const_mul (I * (k : ℂ))).neg
      convert this using 1
      · funext w
        simp
      · ring
    have h1 : HasDerivAt (fun t : ℝ => -(I * k * (t : ℂ))) (-(I * k)) x :=
      HasDerivAt.comp_ofReal (e := fun w : ℂ => -(I * k * w)) h0
    have := h1.cexp
    convert this using 1
    ring
  have hv : ∀ x ∈ [[(0 : ℝ), 2 * π]], HasDerivAt (fun t : ℝ => F t) (F' x) x :=
    fun x _ => hd x
  have hcu : Continuous fun x : ℝ => -(I * k) * cexp (-(I * k * x)) := by fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hcu.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have he : cexp (-(I * k * ((2 * π : ℝ) : ℂ))) = 1 := by
    have : -(I * k * ((2 * π : ℝ) : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have h0 : cexp (-(I * k * ((0 : ℝ) : ℂ))) = 1 := by simp
  simp only [he, h0, hper, one_mul, sub_self, zero_sub] at hparts
  unfold fcoeff
  have e1 : ∫ x : ℝ in (0)..(2 * π), F' x * cexp (-(I * k * x))
      = ∫ x : ℝ in (0)..(2 * π), cexp (-(I * k * x)) * F' x :=
    intervalIntegral.integral_congr fun x _ => by ring
  have e2 : ∫ x : ℝ in (0)..(2 * π), -(I * k) * cexp (-(I * k * x)) * F x
      = -(I * k) * ∫ x : ℝ in (0)..(2 * π), F x * cexp (-(I * k * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [e1, hparts, e2]
  ring

/-- **Differentiation of a Fourier coefficient in a parameter**: if `G(·, x)` has the derivative
`G'(y, x)` for `y` near `y₀`, `|G'| ≤ C` there, `G(y, ·)` is continuous on `ℝ` and `G'(y₀, ·)`
is continuous, then `∂_y c_k(G(y, ·)) = c_k(G'(y₀, ·))` at `y₀`. -/
theorem hasDerivAt_fcoeff_param {G G' : ℝ → ℂ → ℂ} {y₀ δ C : ℝ} (hδ : 0 < δ)
    (hG : ∀ y ∈ Metric.ball y₀ δ, ∀ x : ℝ, HasDerivAt (fun y' => G y' x) (G' y x) y)
    (hb : ∀ y ∈ Metric.ball y₀ δ, ∀ x : ℝ, ‖G' y x‖ ≤ C)
    (hc : ∀ y ∈ Metric.ball y₀ δ, Continuous fun x : ℝ => G y x)
    (hc' : Continuous fun x : ℝ => G' y₀ x) (k : ℤ) :
    HasDerivAt (fun y => fcoeff (G y) k) (fcoeff (G' y₀) k) y₀ := by
  unfold fcoeff
  have hs : Metric.ball y₀ δ ∈ 𝓝 y₀ := Metric.ball_mem_nhds y₀ hδ
  have hcexp : Continuous fun x : ℝ => cexp (-(I * k * x)) := by fun_prop
  have hmeas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable
      (fun x : ℝ => G y x * cexp (-(I * k * x))) (volume.restrict (Ι 0 (2 * π))) := by
    filter_upwards [hs] with y hy
    exact ((hc y hy).mul hcexp).aestronglyMeasurable
  have hint : IntervalIntegrable (fun x : ℝ => G y₀ x * cexp (-(I * k * x))) volume 0 (2 * π) :=
    ((hc y₀ (Metric.mem_ball_self hδ)).mul hcexp).intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (fun x : ℝ => G' y₀ x * cexp (-(I * k * x)))
      (volume.restrict (Ι 0 (2 * π))) := (hc'.mul hcexp).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, x ∈ Ι 0 (2 * π) → ∀ y ∈ Metric.ball y₀ δ,
      ‖G' y x * cexp (-(I * k * x))‖ ≤ C := by
    refine Eventually.of_forall fun x _ y hy => ?_
    rw [norm_mul, norm_cexp_neg_I_mul, mul_one]
    exact hb y hy x
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι 0 (2 * π) → ∀ y ∈ Metric.ball y₀ δ,
      HasDerivAt (fun y => G y x * cexp (-(I * k * x))) (G' y x * cexp (-(I * k * x))) y :=
    Eventually.of_forall fun x _ y hy => (hG y hy x).mul_const _
  obtain ⟨-, h⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas
    hint hmeas' hbound intervalIntegrable_const hdiff
  exact h.const_mul _

end Separatrix.Dynamics
