module

public import Separatrix.Laplace.LaplaceShift
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Lemma 11.6(3)-(4): the difference `𝓛⁺ - 𝓛⁻` (Section 11.2)

For real `x > 0`, `𝓛⁺ f (x)` and `𝓛⁻ f (x)` are the integrals along the rays of directions
`±π/4` from `0` (`Lplus_ofReal`, `Lminus_ofReal`). The starts of the two rays are moved from `0`
to `T` along the upper and the lower half of the circle `C(T/2, T/2)` (`rayLFrom_path`), so
`𝓛⁺ f (x) - 𝓛⁻ f (x) = ∫_{T + ray(π/4)} - ∫_{T + ray(-π/4)} - ∮_{C(T/2, T/2)} e^{-sx} f(s) ds`
(`rayL_sub_rayL_eq_circle`). The rays from `T` give `O(e^{-Tx})` (`norm_rayLFrom_ofReal_le`), and
the circle integral is `0` by Cauchy's theorem or `-2πi ĝ(n) e^{-nx}` by Cauchy's integral
formula. With `T` close to `N`:

* `lemma_11_6_3`: `(𝓛⁺ - 𝓛⁻) f̂ (x) = O(e^{-(N-δ)x})` as `x → +∞`, for `f̂ ∈ 𝔸_N`;
* `lemma_11_6_3_div_sub`: the same for `ĝ(s)/(n - s)` with `ĝ ∈ 𝔸_N`, `n < 0`;
* `lemma_11_6_4`: `(𝓛⁺ - 𝓛⁻)[ĝ(s)/(n - s)](x) = 2πi ĝ(n) e^{-nx} + O(e^{-(N-δ)x})` for
  `0 < n < N`;
* `iteratedDeriv_Lplus`, `iteratedDeriv_Lminus`, and `lemma_11_6_3_deriv`,
  `lemma_11_6_3_div_sub_deriv`, `lemma_11_6_4_deriv`: the estimates are preserved under
  differentiation in `x`.

Finally, `ClassA.Lplus_decay`, `ClassA.Lminus_decay` and the `_div_sub` versions state
Lemma 11.6(2) with the hypothesis of the paper, `f̂(s) = O(s^m)` at zero, for `f̂ ∈ 𝔸_N` and for
`ĝ(s)/(n - s)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## Real `x`: the rays of directions `±π/4` -/

theorem thetaPlus_ofReal {x : ℝ} (hx : 0 < x) : thetaPlus x = π / 4 := by
  rw [thetaPlus, show I * (x : ℂ) = (x : ℂ) * I by ring, arg_ofReal_mul hx, arg_I]
  ring

theorem thetaMinus_ofReal {x : ℝ} (hx : 0 < x) : thetaMinus x = -(π / 4) := by
  rw [thetaMinus, thetaPlus, show I * -(x : ℂ) = (x : ℂ) * -I by ring, arg_ofReal_mul hx,
    arg_neg_I]
  ring

theorem Lplus_ofReal (f : ℂ → ℂ) {x : ℝ} (hx : 0 < x) : Lplus f x = rayL (π / 4) f x := by
  change rayL (thetaPlus x) f x = _
  rw [thetaPlus_ofReal hx]

theorem Lminus_ofReal (f : ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    Lminus f x = rayL (-(π / 4)) f x := by
  change rayL (thetaMinus x) f x = _
  rw [thetaMinus_ofReal hx]

theorem ofReal_mem_Dplus {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ Dplus := by
  rw [mem_Dplus_iff, ofReal_re]
  rintro ⟨h, -⟩
  linarith

theorem ofReal_mem_Dminus {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ Dminus := by
  rw [mem_Dminus_iff, ofReal_re]
  rintro ⟨h, -⟩
  linarith

theorem sin_pi_div_four_pos : 0 < Real.sin (π / 4) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem cos_pi_div_four_pos : 0 < Real.cos (π / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem sin_pi_div_four_ne : Real.sin (π / 4) ≠ 0 := sin_pi_div_four_pos.ne'

theorem sin_neg_pi_div_four_ne : Real.sin (-(π / 4)) ≠ 0 := by
  rw [Real.sin_neg]
  exact neg_ne_zero.mpr sin_pi_div_four_ne

/-! ## The circle `C(R, R)` through `0` and `2R` -/

theorem circleMap_self_zero (R : ℝ) : circleMap (R : ℂ) R 0 = ((2 * R : ℝ) : ℂ) := by
  simp only [circleMap, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ofReal_mul,
    ofReal_ofNat]
  ring

theorem circleMap_self_pi (R : ℝ) : circleMap (R : ℂ) R π = 0 := by
  simp only [circleMap, exp_pi_mul_I]
  ring

theorem circleMap_self_neg_pi (R : ℝ) : circleMap (R : ℂ) R (-π) = 0 := by
  simp only [circleMap, ofReal_neg, neg_mul, Complex.exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  ring

theorem im_circleMap_self (R θ : ℝ) : (circleMap (R : ℂ) R θ).im = R * Real.sin θ := by
  simp only [circleMap, add_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im, zero_add]

theorem re_circleMap_self (R θ : ℝ) : (circleMap (R : ℂ) R θ).re = R + R * Real.cos θ := by
  simp only [circleMap, add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- A ray from a point `z` with `Im z` of the sign of `sin ϑ` meets the real axis at most at `z`. -/
theorem eq_zero_of_im_add_ray {z : ℂ} {ϑ r : ℝ} (hr : 0 ≤ r) (hs : Real.sin ϑ ≠ 0)
    (hz : 0 ≤ z.im * Real.sin ϑ) (h : (z + ray ϑ r).im = 0) : r = 0 := by
  rw [add_im, im_ray] at h
  have h2 : 0 < Real.sin ϑ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have h3 : z.im * Real.sin ϑ = -(r * Real.sin ϑ ^ 2) := by
    have h4 : z.im = -(r * Real.sin ϑ) := by linarith
    rw [h4]
    ring
  have h5 : r * Real.sin ϑ ^ 2 ≤ 0 := by linarith
  have h6 : r ≤ 0 := by
    by_contra hc
    nlinarith [mul_pos (not_le.mp hc) h2]
  linarith

theorem sign_upper {R θ : ℝ} (hR : 0 ≤ R) (hθ : θ ∈ Icc 0 π) :
    0 ≤ (circleMap (R : ℂ) R θ).im * Real.sin (π / 4) := by
  rw [im_circleMap_self]
  exact mul_nonneg (mul_nonneg hR (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))
    sin_pi_div_four_pos.le

theorem sign_lower {R θ : ℝ} (hR : 0 ≤ R) (hθ : θ ∈ Icc (-π) 0) :
    0 ≤ (circleMap (R : ℂ) R θ).im * Real.sin (-(π / 4)) := by
  rw [im_circleMap_self, Real.sin_neg]
  have h1 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1
  have h2 := mul_nonneg (mul_nonneg hR (neg_nonneg.mpr h1)) sin_pi_div_four_pos.le
  linarith

/-- The rays from the two halves of `C(R, R)` stay in `Ω_N` when `2R < N`. -/
theorem mem_Omega_of_arc {N R θ r ϑ : ℝ} (hR : 0 ≤ R) (h2R : 2 * R < N) (hr : 0 ≤ r)
    (hs : Real.sin ϑ ≠ 0) (hsign : 0 ≤ (circleMap (R : ℂ) R θ).im * Real.sin ϑ) :
    circleMap (R : ℂ) R θ + ray ϑ r ∈ Omega N := by
  intro him
  have hr0 := eq_zero_of_im_add_ray hr hs hsign him
  rw [hr0, ray_zero, add_zero, re_circleMap_self]
  have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hR
  have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hR
  rw [abs_lt]
  constructor <;> linarith

/-- The rays from the two halves of `C(R, R)` avoid every real point off the circle. -/
theorem ne_of_arc {R θ r ϑ n : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (hs : Real.sin ϑ ≠ 0)
    (hsign : 0 ≤ (circleMap (R : ℂ) R θ).im * Real.sin ϑ) (hn : |n - R| ≠ R) :
    circleMap (R : ℂ) R θ + ray ϑ r ≠ (n : ℂ) := by
  intro h
  have him : (circleMap (R : ℂ) R θ + ray ϑ r).im = 0 := by rw [h, ofReal_im]
  have hr0 := eq_zero_of_im_add_ray hr hs hsign him
  rw [hr0, ray_zero, add_zero] at h
  apply hn
  have h1 : ‖circleMap (R : ℂ) R θ - R‖ = |R| := by
    rw [circleMap_sub_center, norm_circleMap_zero]
  rw [h, abs_of_nonneg hR, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h1
  exact h1

theorem closedBall_self_subset_Omega {N R : ℝ} (hR : 0 ≤ R) (h2R : 2 * R < N) :
    closedBall (R : ℂ) R ⊆ Omega N := by
  intro s hs him
  rw [mem_closedBall, dist_eq_norm] at hs
  have h1 := abs_re_le_norm (s - R)
  rw [sub_re, ofReal_re] at h1
  obtain ⟨h2, h3⟩ := abs_le.mp (h1.trans hs)
  rw [abs_lt]
  constructor <;> linarith

theorem mem_ball_self_iff {R n : ℝ} : (n : ℂ) ∈ ball (R : ℂ) R ↔ |n - R| < R := by
  rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]

/-! ## The contour -/

/-- The two halves of a circle integral, for `C(R, R)` parametrized by `θ ∈ [-π, π]`. -/
theorem circleIntegral_eq_halves {g : ℂ → ℂ} {R : ℝ}
    (hg₁ : ContinuousOn (fun θ => g (circleMap (R : ℂ) R θ)) (Icc 0 π))
    (hg₂ : ContinuousOn (fun θ => g (circleMap (R : ℂ) R θ)) (Icc (-π) 0)) :
    (∫ θ in (-π)..0, g (circleMap (R : ℂ) R θ) * (circleMap 0 R θ * I))
      + (∫ θ in (0 : ℝ)..π, g (circleMap (R : ℂ) R θ) * (circleMap 0 R θ * I))
      = ∮ z in C(R, R), g z := by
  have hc : Continuous fun θ : ℝ => circleMap 0 R θ * I :=
    (continuous_circleMap 0 R).mul continuous_const
  have i₁ : IntervalIntegrable (fun θ => g (circleMap (R : ℂ) R θ) * (circleMap 0 R θ * I))
      volume (-π) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact hg₂.mul hc.continuousOn
  have i₂ : IntervalIntegrable (fun θ => g (circleMap (R : ℂ) R θ) * (circleMap 0 R θ * I))
      volume 0 π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.pi_pos.le]
    exact hg₁.mul hc.continuousOn
  rw [intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  have hper : Function.Periodic
      (fun θ : ℝ => g (circleMap (R : ℂ) R θ) * (circleMap 0 R θ * I)) (2 * π) := by
    intro θ
    simp only [periodic_circleMap (R : ℂ) R θ, periodic_circleMap 0 R θ]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h, circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap, smul_eq_mul]
  ring

/-- **The contour.** If `f` is holomorphic near the rays of direction `π/4` from the upper half and
of direction `-π/4` from the lower half of `C(R, R)`, with polynomial bounds on them, then for
`Re(x e^{±iπ/4}) > 0`
`∫_{ray(π/4)} - ∫_{ray(-π/4)}`
`= ∫_{2R + ray(π/4)} - ∫_{2R + ray(-π/4)} - ∮_{C(R,R)} e^{-sx} f(s) ds`. -/
theorem rayL_sub_rayL_eq_circle {f : ℂ → ℂ} {x : ℂ}
    (hx₁ : 0 < (cexp ((π / 4 : ℝ) * I) * x).re) (hx₂ : 0 < (cexp ((-(π / 4) : ℝ) * I) * x).re)
    {R : ℝ} {U : Set ℂ} (hU : IsOpen U) (hfU : DifferentiableOn ℂ f U)
    (hU₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r → circleMap (R : ℂ) R θ + ray (π / 4) r ∈ U)
    (hU₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r → circleMap (R : ℂ) R θ + ray (-(π / 4)) r ∈ U)
    {C₁ C₂ : ℝ} {K₁ K₂ : ℕ}
    (hb₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      ‖f (circleMap (R : ℂ) R θ + ray (π / 4) r)‖ ≤ C₁ * (1 + r) ^ K₁
        ∧ ‖_root_.deriv f (circleMap (R : ℂ) R θ + ray (π / 4) r)‖ ≤ C₁ * (1 + r) ^ K₁)
    (hb₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      ‖f (circleMap (R : ℂ) R θ + ray (-(π / 4)) r)‖ ≤ C₂ * (1 + r) ^ K₂
        ∧ ‖_root_.deriv f (circleMap (R : ℂ) R θ + ray (-(π / 4)) r)‖ ≤ C₂ * (1 + r) ^ K₂) :
    rayL (π / 4) f x - rayL (-(π / 4)) f x
      = rayLFrom (π / 4) ((2 * R : ℝ) : ℂ) f x - rayLFrom (-(π / 4)) ((2 * R : ℝ) : ℂ) f x
        - ∮ z in C(R, R), cexp (-(z * x)) * f z := by
  have hγ' : Continuous fun θ : ℝ => circleMap 0 R θ * I :=
    (continuous_circleMap 0 R).mul continuous_const
  have hup := rayLFrom_path hx₁ (hasDerivAt_circleMap (R : ℂ) R) hγ' Real.pi_pos.le hU hfU hU₁
    (fun θ hθ r hr => (hb₁ θ hθ r hr).1) (fun θ hθ r hr => (hb₁ θ hθ r hr).2)
  have hlow := rayLFrom_path hx₂ (hasDerivAt_circleMap (R : ℂ) R) hγ'
    (by linarith [Real.pi_pos] : -π ≤ (0 : ℝ)) hU hfU hU₂
    (fun θ hθ r hr => (hb₂ θ hθ r hr).1) (fun θ hθ r hr => (hb₂ θ hθ r hr).2)
  rw [circleMap_self_zero, circleMap_self_pi, rayLFrom_zero] at hup
  rw [circleMap_self_neg_pi, circleMap_self_zero, rayLFrom_zero] at hlow
  have hcU : ContinuousOn (fun z => cexp (-(z * x)) * f z) U :=
    ((continuous_id.mul continuous_const).neg.cexp.continuousOn).mul hfU.continuousOn
  have hcirc := circleIntegral_eq_halves (g := fun z => cexp (-(z * x)) * f z) (R := R)
    (hcU.comp (continuous_circleMap _ _).continuousOn fun θ hθ => by
      simpa [ray_zero] using hU₁ θ hθ 0 le_rfl)
    (hcU.comp (continuous_circleMap _ _).continuousOn fun θ hθ => by
      simpa [ray_zero] using hU₂ θ hθ 0 le_rfl)
  beta_reduce at hcirc
  linear_combination -hup - hlow - hcirc

/-- The integral along a ray of a direction `ϑ` with `cos ϑ > 0` from a real point `T`, for real
`x ≥ 1`, is `O(e^{-Tx})`. -/
theorem norm_rayLFrom_ofReal_le {f : ℂ → ℂ} {ϑ T C : ℝ} {K : ℕ} (hcos : 0 < Real.cos ϑ)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f ((T : ℂ) + ray ϑ r)‖ ≤ C * (1 + r) ^ K) {x : ℝ} (hx : 1 ≤ x) :
    ‖rayLFrom ϑ (T : ℂ) f (x : ℂ)‖
      ≤ |C| * (∫ r in Ioi (0 : ℝ), (1 + r) ^ K * Real.exp (-(Real.cos ϑ * r)))
        * Real.exp (-(T * x)) := by
  have hint := integrableOn_one_add_pow_mul_exp hcos K
  rw [rayLFrom]
  refine (norm_integral_le_of_norm_le (hint.const_mul (|C| * Real.exp (-(T * x))))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_))).trans
    (le_of_eq ?_)
  · have hr0 : 0 ≤ r := le_of_lt hr
    have hre : (-(((T : ℂ) + ray ϑ r) * (x : ℂ))).re = -(T * x) - r * (x * Real.cos ϑ) := by
      rw [neg_re, add_mul, add_re, re_ray_mul, re_cexp_mul]
      simp only [ofReal_re, ofReal_im, mul_re, mul_zero, sub_zero]
      ring
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, hre]
    have h1 : Real.exp (-(T * x) - r * (x * Real.cos ϑ))
        ≤ Real.exp (-(T * x)) * Real.exp (-(Real.cos ϑ * r)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hr0 hcos.le]
    have h2 : ‖f ((T : ℂ) + ray ϑ r)‖ ≤ |C| * (1 + r) ^ K :=
      (hb r hr0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc Real.exp (-(T * x) - r * (x * Real.cos ϑ)) * ‖f ((T : ℂ) + ray ϑ r)‖
        ≤ (Real.exp (-(T * x)) * Real.exp (-(Real.cos ϑ * r))) * (|C| * (1 + r) ^ K) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = |C| * Real.exp (-(T * x)) * ((1 + r) ^ K * Real.exp (-(Real.cos ϑ * r))) := by ring
  · rw [integral_const_mul]
    ring

/-- **The common part of Lemma 11.6(3)-(4).** If `f` is holomorphic on an open set containing the
rays of direction `π/4` from the upper half and of direction `-π/4` from the lower half of
`C(T/2, T/2)`, with polynomial bounds on them, then for real `x ≥ 1`
`|(𝓛⁺ - 𝓛⁻) f (x) + ∮_{C(T/2, T/2)} e^{-sx} f(s) ds| ≤ D e^{-Tx}`. -/
theorem Lplus_sub_Lminus_add_circle {f : ℂ → ℂ} {T : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hfU : DifferentiableOn ℂ f U)
    (hU₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r ∈ U)
    (hU₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r ∈ U)
    {C₁ C₂ : ℝ} {K₁ K₂ : ℕ}
    (hb₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      ‖f (circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r)‖ ≤ C₁ * (1 + r) ^ K₁
        ∧ ‖_root_.deriv f (circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r)‖
          ≤ C₁ * (1 + r) ^ K₁)
    (hb₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      ‖f (circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r)‖ ≤ C₂ * (1 + r) ^ K₂
        ∧ ‖_root_.deriv f (circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r)‖
          ≤ C₂ * (1 + r) ^ K₂) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 1 ≤ x →
      ‖Lplus f x - Lminus f x + ∮ z in C((T / 2 : ℝ), T / 2), cexp (-(z * x)) * f z‖
        ≤ D * Real.exp (-(T * x)) := by
  have hcos := cos_pi_div_four_pos
  have hcos' : 0 < Real.cos (-(π / 4)) := by rw [Real.cos_neg]; exact hcos
  have hI₁ : 0 ≤ ∫ r in Ioi (0 : ℝ), (1 + r) ^ K₁ * Real.exp (-(Real.cos (π / 4) * r)) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hr]) _) (Real.exp_pos _).le
  have hI₂ : 0 ≤ ∫ r in Ioi (0 : ℝ), (1 + r) ^ K₂ * Real.exp (-(Real.cos (-(π / 4)) * r)) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hr]) _) (Real.exp_pos _).le
  refine ⟨|C₁| * (∫ r in Ioi (0 : ℝ), (1 + r) ^ K₁ * Real.exp (-(Real.cos (π / 4) * r)))
    + |C₂| * (∫ r in Ioi (0 : ℝ), (1 + r) ^ K₂ * Real.exp (-(Real.cos (-(π / 4)) * r))),
    add_nonneg (mul_nonneg (abs_nonneg _) hI₁) (mul_nonneg (abs_nonneg _) hI₂),
    fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hT2 : ((2 * (T / 2) : ℝ) : ℂ) = (T : ℂ) := by
    congr 1
    ring
  have hre₁ : 0 < (cexp ((π / 4 : ℝ) * I) * x).re := by
    rw [re_cexp_mul, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_pos hcos hx0
  have hre₂ : 0 < (cexp ((-(π / 4) : ℝ) * I) * x).re := by
    rw [re_cexp_mul, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_pos hcos' hx0
  have hcont := rayL_sub_rayL_eq_circle hre₁ hre₂ hU hfU hU₁ hU₂ hb₁ hb₂
  rw [hT2] at hcont
  rw [Lplus_ofReal f hx0, Lminus_ofReal f hx0, hcont, sub_add_cancel]
  have hb₁T : ∀ r : ℝ, 0 ≤ r → ‖f ((T : ℂ) + ray (π / 4) r)‖ ≤ C₁ * (1 + r) ^ K₁ := by
    intro r hr
    have h := (hb₁ 0 ⟨le_rfl, Real.pi_pos.le⟩ r hr).1
    rwa [circleMap_self_zero, hT2] at h
  have hb₂T : ∀ r : ℝ, 0 ≤ r → ‖f ((T : ℂ) + ray (-(π / 4)) r)‖ ≤ C₂ * (1 + r) ^ K₂ := by
    intro r hr
    have h := (hb₂ 0 ⟨by linarith [Real.pi_pos], le_rfl⟩ r hr).1
    rwa [circleMap_self_zero, hT2] at h
  have n₁ := norm_rayLFrom_ofReal_le hcos hb₁T hx
  have n₂ := norm_rayLFrom_ofReal_le hcos' hb₂T hx
  calc ‖rayLFrom (π / 4) (T : ℂ) f x - rayLFrom (-(π / 4)) (T : ℂ) f x‖
      ≤ ‖rayLFrom (π / 4) (T : ℂ) f x‖ + ‖rayLFrom (-(π / 4)) (T : ℂ) f x‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add n₁ n₂
    _ = _ := by ring

/-! ## Lemma 11.6(3)-(4) -/

/-- Bounds of `ĝ(s)/(n - s)` and its derivative on the rays from a path in `Ω_N` that avoid `n`. -/
theorem ClassA.bound_path_div_sub {N : ℝ} (hN : 0 < N) {g : ℂ → ℂ} (hg : ClassA N g) {n : ℂ}
    {γ : ℝ → ℂ} (hγ : Continuous γ) {t₀ t₁ ϑ : ℝ} (hϑ : Real.sin ϑ ≠ 0)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → γ t + ray ϑ r ∈ Omega N)
    (hn : ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r → γ t + ray ϑ r ≠ n) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ r : ℝ, 0 ≤ r →
      ‖g (γ t + ray ϑ r) / (n - (γ t + ray ϑ r))‖ ≤ C * (1 + r) ^ K
        ∧ ‖_root_.deriv (fun s => g s / (n - s)) (γ t + ray ϑ r)‖ ≤ C * (1 + r) ^ K := by
  obtain ⟨C, K, hCK⟩ := hg.bound_path₂ hN hγ hϑ hsub
  obtain ⟨c, hc, hdist⟩ := exists_le_norm_sub_path hγ hn
  refine ⟨|C| / c + |C| / c ^ 2, K, fun t ht r hr => ?_⟩
  exact norm_div_sub_le hc (hdist t ht r hr) (by positivity) (hCK t ht r hr).1 (hCK t ht r hr).2
    (hg.diff.differentiableAt ((isOpen_Omega N).mem_nhds (hsub t ht r hr)))

/-- **Lemma 11.6(3)**: for `f̂ ∈ 𝔸_N` and `δ > 0`, `(𝓛⁺ - 𝓛⁻) f̂ (x) = O(e^{-(N-δ)x})` as
`x → +∞`. -/
theorem lemma_11_6_3 {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ‖Lplus f x - Lminus f x‖ ≤ C * Real.exp (-((N - δ) * x)) := by
  set T := N - min δ (N / 2) with hT
  have hTN : T < N := by linarith [lt_min hδ (half_pos hN)]
  have hTδ : N - δ ≤ T := by linarith [min_le_left δ (N / 2)]
  have hR : 0 ≤ T / 2 := by linarith [min_le_right δ (N / 2)]
  have h2R : 2 * (T / 2) < N := by linarith
  have hU₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r ∈ Omega N := fun θ hθ r hr =>
    mem_Omega_of_arc hR h2R hr sin_pi_div_four_ne (sign_upper hR hθ)
  have hU₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r ∈ Omega N := fun θ hθ r hr =>
    mem_Omega_of_arc hR h2R hr sin_neg_pi_div_four_ne (sign_lower hR hθ)
  obtain ⟨C₁, K₁, hb₁⟩ := hf.bound_path₂ hN (continuous_circleMap _ _) sin_pi_div_four_ne hU₁
  obtain ⟨C₂, K₂, hb₂⟩ := hf.bound_path₂ hN (continuous_circleMap _ _) sin_neg_pi_div_four_ne hU₂
  obtain ⟨D, hD0, hD⟩ := Lplus_sub_Lminus_add_circle (isOpen_Omega N) hf.diff hU₁ hU₂ hb₁ hb₂
  refine ⟨D, fun x hx => ?_⟩
  have hball := closedBall_self_subset_Omega hR h2R
  have hd : DifferentiableOn ℂ (fun z => cexp (-(z * x)) * f z) (Omega N) :=
    ((differentiable_id.mul_const _).neg.cexp.differentiableOn).mul hf.diff
  have hcirc : ∮ z in C((T / 2 : ℝ), T / 2), cexp (-(z * x)) * f z = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
      (hd.continuousOn.mono hball) fun z hz =>
        hd.differentiableAt ((isOpen_Omega N).mem_nhds (hball (ball_subset_closedBall hz.1)))
  have h := hD x hx
  rw [hcirc, add_zero] at h
  calc ‖Lplus f x - Lminus f x‖ ≤ D * Real.exp (-(T * x)) := h
    _ ≤ D * Real.exp (-((N - δ) * x)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [mul_le_mul_of_nonneg_right hTδ (zero_le_one.trans hx)])) hD0

/-- **Lemma 11.6(3) for `ĝ(s)/(n - s)` with `n < 0`** (the last paragraph of Lemma 11.6): the
pole lies on the negative half-axis and does not fall between the rays. -/
theorem lemma_11_6_3_div_sub {N n : ℝ} (hN : 0 < N) (hn : n < 0) {g : ℂ → ℂ} (hg : ClassA N g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖Lplus (fun s => g s / ((n : ℂ) - s)) x - Lminus (fun s => g s / ((n : ℂ) - s)) x‖
        ≤ C * Real.exp (-((N - δ) * x)) := by
  set T := N - min δ (N / 2) with hT
  have hTN : T < N := by linarith [lt_min hδ (half_pos hN)]
  have hTδ : N - δ ≤ T := by linarith [min_le_left δ (N / 2)]
  have hR : 0 ≤ T / 2 := by linarith [min_le_right δ (N / 2)]
  have h2R : 2 * (T / 2) < N := by linarith
  have hnR : |n - T / 2| ≠ T / 2 := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hΩ₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r ∈ Omega N := fun θ hθ r hr =>
    mem_Omega_of_arc hR h2R hr sin_pi_div_four_ne (sign_upper hR hθ)
  have hΩ₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r ∈ Omega N := fun θ hθ r hr =>
    mem_Omega_of_arc hR h2R hr sin_neg_pi_div_four_ne (sign_lower hR hθ)
  have hne₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r ≠ (n : ℂ) := fun θ hθ r hr =>
    ne_of_arc hR hr sin_pi_div_four_ne (sign_upper hR hθ) hnR
  have hne₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r ≠ (n : ℂ) := fun θ hθ r hr =>
    ne_of_arc hR hr sin_neg_pi_div_four_ne (sign_lower hR hθ) hnR
  set U := Omega N ∩ {s : ℂ | (n : ℂ) - s ≠ 0} with hUdef
  have hUo : IsOpen U :=
    (isOpen_Omega N).inter (isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const)
  have hdU : DifferentiableOn ℂ (fun s => g s / ((n : ℂ) - s)) U :=
    (hg.diff.mono inter_subset_left).div ((differentiableOn_const _).sub differentiableOn_id)
      fun s hs => hs.2
  obtain ⟨C₁, K₁, hb₁⟩ :=
    hg.bound_path_div_sub hN (continuous_circleMap _ _) sin_pi_div_four_ne hΩ₁ hne₁
  obtain ⟨C₂, K₂, hb₂⟩ :=
    hg.bound_path_div_sub hN (continuous_circleMap _ _) sin_neg_pi_div_four_ne hΩ₂ hne₂
  obtain ⟨D, hD0, hD⟩ := Lplus_sub_Lminus_add_circle hUo hdU
    (fun θ hθ r hr => ⟨hΩ₁ θ hθ r hr, sub_ne_zero.mpr (hne₁ θ hθ r hr).symm⟩)
    (fun θ hθ r hr => ⟨hΩ₂ θ hθ r hr, sub_ne_zero.mpr (hne₂ θ hθ r hr).symm⟩) hb₁ hb₂
  refine ⟨D, fun x hx => ?_⟩
  have hballU : closedBall ((T / 2 : ℝ) : ℂ) (T / 2) ⊆ U := by
    intro s hs
    refine ⟨closedBall_self_subset_Omega hR h2R hs, ?_⟩
    intro h0
    have hsn : s = (n : ℂ) := (sub_eq_zero.mp h0).symm
    rw [hsn, mem_closedBall, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)] at hs
    linarith
  have hd : DifferentiableOn ℂ (fun z => cexp (-(z * x)) * (g z / ((n : ℂ) - z))) U :=
    ((differentiable_id.mul_const _).neg.cexp.differentiableOn).mul hdU
  have hcirc : ∮ z in C((T / 2 : ℝ), T / 2), cexp (-(z * x)) * (g z / ((n : ℂ) - z)) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
      (hd.continuousOn.mono hballU) fun z hz =>
        hd.differentiableAt (hUo.mem_nhds (hballU (ball_subset_closedBall hz.1)))
  have h := hD x hx
  rw [hcirc, add_zero] at h
  calc _ ≤ D * Real.exp (-(T * x)) := h
    _ ≤ D * Real.exp (-((N - δ) * x)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [mul_le_mul_of_nonneg_right hTδ (zero_le_one.trans hx)])) hD0

/-- **Lemma 11.6(4)**: for `ĝ ∈ 𝔸_N`, `0 < n < N` and `δ > 0`,
`(𝓛⁺ - 𝓛⁻)[ĝ(s)/(n - s)](x) = 2πi ĝ(n) e^{-nx} + O(e^{-(N-δ)x})` as `x → +∞` (formula (11.12)). -/
theorem lemma_11_6_4 {N n : ℝ} (hN : 0 < N) (hn : 0 < n) (hnN : n < N) {g : ℂ → ℂ}
    (hg : ClassA N g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖Lplus (fun s => g s / ((n : ℂ) - s)) x - Lminus (fun s => g s / ((n : ℂ) - s)) x
        - 2 * π * I * g n * cexp (-((n : ℂ) * x))‖ ≤ C * Real.exp (-((N - δ) * x)) := by
  set T := N - min δ ((N - n) / 2) with hT
  have hTN : T < N := by linarith [lt_min hδ (half_pos (sub_pos.mpr hnN))]
  have hTδ : N - δ ≤ T := by linarith [min_le_left δ ((N - n) / 2)]
  have hnT : n < T := by linarith [min_le_right δ ((N - n) / 2)]
  have hR : 0 ≤ T / 2 := by linarith
  have h2R : 2 * (T / 2) < N := by linarith
  have hnR : |n - T / 2| < T / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have hΩ₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r ∈ Omega N := fun θ hθ r hr =>
    mem_Omega_of_arc hR h2R hr sin_pi_div_four_ne (sign_upper hR hθ)
  have hΩ₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r ∈ Omega N := fun θ hθ r hr =>
    mem_Omega_of_arc hR h2R hr sin_neg_pi_div_four_ne (sign_lower hR hθ)
  have hne₁ : ∀ θ ∈ Icc 0 π, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (π / 4) r ≠ (n : ℂ) := fun θ hθ r hr =>
    ne_of_arc hR hr sin_pi_div_four_ne (sign_upper hR hθ) hnR.ne
  have hne₂ : ∀ θ ∈ Icc (-π) 0, ∀ r : ℝ, 0 ≤ r →
      circleMap ((T / 2 : ℝ) : ℂ) (T / 2) θ + ray (-(π / 4)) r ≠ (n : ℂ) := fun θ hθ r hr =>
    ne_of_arc hR hr sin_neg_pi_div_four_ne (sign_lower hR hθ) hnR.ne
  set U := Omega N ∩ {s : ℂ | (n : ℂ) - s ≠ 0} with hUdef
  have hUo : IsOpen U :=
    (isOpen_Omega N).inter (isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const)
  have hdU : DifferentiableOn ℂ (fun s => g s / ((n : ℂ) - s)) U :=
    (hg.diff.mono inter_subset_left).div ((differentiableOn_const _).sub differentiableOn_id)
      fun s hs => hs.2
  obtain ⟨C₁, K₁, hb₁⟩ :=
    hg.bound_path_div_sub hN (continuous_circleMap _ _) sin_pi_div_four_ne hΩ₁ hne₁
  obtain ⟨C₂, K₂, hb₂⟩ :=
    hg.bound_path_div_sub hN (continuous_circleMap _ _) sin_neg_pi_div_four_ne hΩ₂ hne₂
  obtain ⟨D, hD0, hD⟩ := Lplus_sub_Lminus_add_circle hUo hdU
    (fun θ hθ r hr => ⟨hΩ₁ θ hθ r hr, sub_ne_zero.mpr (hne₁ θ hθ r hr).symm⟩)
    (fun θ hθ r hr => ⟨hΩ₂ θ hθ r hr, sub_ne_zero.mpr (hne₂ θ hθ r hr).symm⟩) hb₁ hb₂
  refine ⟨D, fun x hx => ?_⟩
  have hball := closedBall_self_subset_Omega hR h2R
  -- Cauchy's integral formula for `-e^{-zx} ĝ(z)` at `n`
  have hd : DifferentiableOn ℂ (fun z => -(cexp (-(z * x)) * g z)) (Omega N) :=
    (((differentiable_id.mul_const _).neg.cexp.differentiableOn).mul hg.diff).neg
  have hnb : (n : ℂ) ∈ ball ((T / 2 : ℝ) : ℂ) (T / 2) := mem_ball_self_iff.mpr hnR
  have hcf := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty hnb
    (hd.continuousOn.mono hball) fun z hz =>
      hd.differentiableAt ((isOpen_Omega N).mem_nhds (hball (ball_subset_closedBall hz.1)))
  have heq : EqOn (fun z => cexp (-(z * x)) * (g z / ((n : ℂ) - z)))
      (fun z => (z - (n : ℂ))⁻¹ • -(cexp (-(z * x)) * g z))
      (sphere ((T / 2 : ℝ) : ℂ) (T / 2)) := fun z _ => by
    simp only [smul_eq_mul]
    rw [div_eq_mul_inv, show (n : ℂ) - z = -(z - n) by ring, inv_neg]
    ring
  have hcirc : ∮ z in C((T / 2 : ℝ), T / 2), cexp (-(z * x)) * (g z / ((n : ℂ) - z))
      = -(2 * π * I * g n * cexp (-((n : ℂ) * x))) := by
    rw [circleIntegral.integral_congr hR heq, hcf, smul_eq_mul]
    ring
  have h := hD x hx
  rw [hcirc, ← sub_eq_add_neg] at h
  calc _ ≤ D * Real.exp (-(T * x)) := h
    _ ≤ D * Real.exp (-((N - δ) * x)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [mul_le_mul_of_nonneg_right hTδ (zero_le_one.trans hx)])) hD0

/-! ## Differentiation in `x` -/

/-- `ClassA` is closed under multiplication by `(-s)^k`. -/
theorem ClassA.neg_pow_mul {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) (k : ℕ) :
    ClassA N (fun s => (-s) ^ k * f s) := by
  have h := (hf.pow_mul k).const_mul ((-1) ^ k)
  have he : (fun s => (-1) ^ k * (s ^ k * f s)) = fun s => (-s) ^ k * f s := by
    funext s
    rw [neg_pow]
    ring
  rwa [he] at h

/-- `∂ₓᵏ 𝓛⁺ f = 𝓛⁺((-s)^k f)` (Lemma 11.6(1) applied `k` times). -/
theorem iteratedDeriv_Lplus {f : ℂ → ℂ} (hf : ∀ k : ℕ, UpperAdm (fun s => (-s) ^ k * f s))
    (k : ℕ) {x : ℂ} (hx : x ∈ Dplus) :
    iteratedDeriv k (Lplus f) x = Lplus (fun s => (-s) ^ k * f s) x := by
  induction k generalizing x with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ k ih =>
    have heq : iteratedDeriv k (Lplus f) =ᶠ[𝓝 x] Lplus (fun s => (-s) ^ k * f s) := by
      filter_upwards [isOpen_Dplus.mem_nhds hx] with y hy using ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_Lplus (hf k) hx).deriv]
    have hfun : (fun s => -s * ((-s) ^ k * f s)) = fun s => (-s) ^ (k + 1) * f s := by
      funext s
      ring
    rw [hfun]

/-- `∂ₓᵏ 𝓛⁻ f = 𝓛⁻((-s)^k f)`. -/
theorem iteratedDeriv_Lminus {f : ℂ → ℂ} (hf : ∀ k : ℕ, LowerAdm (fun s => (-s) ^ k * f s))
    (k : ℕ) {x : ℂ} (hx : x ∈ Dminus) :
    iteratedDeriv k (Lminus f) x = Lminus (fun s => (-s) ^ k * f s) x := by
  induction k generalizing x with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ k ih =>
    have heq : iteratedDeriv k (Lminus f) =ᶠ[𝓝 x] Lminus (fun s => (-s) ^ k * f s) := by
      filter_upwards [isOpen_Dminus.mem_nhds hx] with y hy using ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_Lminus (hf k) hx).deriv]
    have hfun : (fun s => -s * ((-s) ^ k * f s)) = fun s => (-s) ^ (k + 1) * f s := by
      funext s
      ring
    rw [hfun]

theorem neg_pow_mul_div_sub (g : ℂ → ℂ) (n : ℂ) (k : ℕ) :
    (fun s => (-s) ^ k * (g s / (n - s))) = fun s => (-s) ^ k * g s / (n - s) := by
  funext s
  ring

/-- **Lemma 11.6(3), derivatives**: the estimate holds for every derivative in `x`. -/
theorem lemma_11_6_3_deriv {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖iteratedDeriv k (Lplus f) x - iteratedDeriv k (Lminus f) x‖
        ≤ C * Real.exp (-((N - δ) * x)) := by
  obtain ⟨C, hC⟩ := lemma_11_6_3 hN (hf.neg_pow_mul k) hδ
  refine ⟨C, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  rw [iteratedDeriv_Lplus (fun j => (hf.neg_pow_mul j).upperAdm hN) k (ofReal_mem_Dplus hx0),
    iteratedDeriv_Lminus (fun j => (hf.neg_pow_mul j).lowerAdm hN) k (ofReal_mem_Dminus hx0)]
  exact hC x hx

/-- **Lemma 11.6(3) for `ĝ(s)/(n - s)`, `n < 0`, derivatives.** -/
theorem lemma_11_6_3_div_sub_deriv {N n : ℝ} (hN : 0 < N) (hn : n < 0) {g : ℂ → ℂ}
    (hg : ClassA N g) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖iteratedDeriv k (Lplus (fun s => g s / ((n : ℂ) - s))) x
        - iteratedDeriv k (Lminus (fun s => g s / ((n : ℂ) - s))) x‖
        ≤ C * Real.exp (-((N - δ) * x)) := by
  have hn0 : n ≠ 0 := hn.ne
  have hup : ∀ j : ℕ, UpperAdm (fun s => (-s) ^ j * (g s / ((n : ℂ) - s))) := fun j => by
    rw [neg_pow_mul_div_sub]
    exact (hg.neg_pow_mul j).upperAdm_div_sub hN hn0
  have hlow : ∀ j : ℕ, LowerAdm (fun s => (-s) ^ j * (g s / ((n : ℂ) - s))) := fun j => by
    rw [neg_pow_mul_div_sub]
    exact (hg.neg_pow_mul j).lowerAdm_div_sub hN hn0
  obtain ⟨C, hC⟩ := lemma_11_6_3_div_sub hN hn (hg.neg_pow_mul k) hδ
  refine ⟨C, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  rw [iteratedDeriv_Lplus hup k (ofReal_mem_Dplus hx0),
    iteratedDeriv_Lminus hlow k (ofReal_mem_Dminus hx0), neg_pow_mul_div_sub]
  exact hC x hx

/-- **Lemma 11.6(4), derivatives**: the `k`-th derivative of `(𝓛⁺ - 𝓛⁻)[ĝ(s)/(n - s)]` is
`2πi (-n)^k ĝ(n) e^{-nx} + O(e^{-(N-δ)x})`. -/
theorem lemma_11_6_4_deriv {N n : ℝ} (hN : 0 < N) (hn : 0 < n) (hnN : n < N) {g : ℂ → ℂ}
    (hg : ClassA N g) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖iteratedDeriv k (Lplus (fun s => g s / ((n : ℂ) - s))) x
        - iteratedDeriv k (Lminus (fun s => g s / ((n : ℂ) - s))) x
        - 2 * π * I * ((-(n : ℂ)) ^ k * g n) * cexp (-((n : ℂ) * x))‖
        ≤ C * Real.exp (-((N - δ) * x)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hup : ∀ j : ℕ, UpperAdm (fun s => (-s) ^ j * (g s / ((n : ℂ) - s))) := fun j => by
    rw [neg_pow_mul_div_sub]
    exact (hg.neg_pow_mul j).upperAdm_div_sub hN hn0
  have hlow : ∀ j : ℕ, LowerAdm (fun s => (-s) ^ j * (g s / ((n : ℂ) - s))) := fun j => by
    rw [neg_pow_mul_div_sub]
    exact (hg.neg_pow_mul j).lowerAdm_div_sub hN hn0
  obtain ⟨C, hC⟩ := lemma_11_6_4 hN hn hnN (hg.neg_pow_mul k) hδ
  refine ⟨C, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  rw [iteratedDeriv_Lplus hup k (ofReal_mem_Dplus hx0),
    iteratedDeriv_Lminus hlow k (ofReal_mem_Dminus hx0), neg_pow_mul_div_sub]
  exact hC x hx

/-! ## Lemma 11.6(2) with the hypothesis `f̂(s) = O(s^m)` at zero -/

/-- A bound `C (1 + |s|)^K` on a set and `|f(s)| ≤ C₀ |s|^m` for `|s| ≤ ρ` give
`|f(s)| ≤ C' |s|^m (1 + |s|)^K` on the set. -/
theorem bound_mul_pow_of_bound {S : Set ℂ} {f : ℂ → ℂ} {m K : ℕ} {C C₀ ρ : ℝ} (hρ : 0 < ρ)
    (h₀ : ∀ s : ℂ, ‖s‖ ≤ ρ → ‖f s‖ ≤ C₀ * ‖s‖ ^ m)
    (h₁ : ∀ s ∈ S, ‖f s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∀ s ∈ S, ‖f s‖ ≤ (|C₀| + |C| / ρ ^ m) * (‖s‖ ^ m * (1 + ‖s‖) ^ K) := by
  intro s hs
  have hp : 1 ≤ (1 + ‖s‖) ^ K := one_le_pow₀ (by linarith [norm_nonneg s])
  have hsm : 0 ≤ ‖s‖ ^ m := by positivity
  rcases le_or_gt ‖s‖ ρ with h | h
  · calc ‖f s‖ ≤ C₀ * ‖s‖ ^ m := h₀ s h
      _ ≤ |C₀| * ‖s‖ ^ m := mul_le_mul_of_nonneg_right (le_abs_self _) hsm
      _ ≤ |C₀| * (‖s‖ ^ m * (1 + ‖s‖) ^ K) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hsm hp) (abs_nonneg _)
      _ ≤ (|C₀| + |C| / ρ ^ m) * (‖s‖ ^ m * (1 + ‖s‖) ^ K) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hρm : ρ ^ m ≤ ‖s‖ ^ m := pow_le_pow_left₀ hρ.le h.le m
    have hρm0 : 0 < ρ ^ m := pow_pos hρ m
    calc ‖f s‖ ≤ C * (1 + ‖s‖) ^ K := h₁ s hs
      _ ≤ |C| * (1 + ‖s‖) ^ K := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| / ρ ^ m * (ρ ^ m * (1 + ‖s‖) ^ K) := by
          rw [div_mul_eq_mul_div, eq_div_iff hρm0.ne']
          ring
      _ ≤ |C| / ρ ^ m * (‖s‖ ^ m * (1 + ‖s‖) ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρm (by positivity))
            (by positivity)
      _ ≤ (|C₀| + |C| / ρ ^ m) * (‖s‖ ^ m * (1 + ‖s‖) ^ K) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)

theorem mem_Icc_upper_sector {ε : ℝ} (hε : 0 < ε) :
    ∀ ϑ ∈ Icc (ε / 2) (π - ε / 2), ϑ ∈ Ioc (-π) π ∧ ε / 2 ≤ |ϑ| ∧ |ϑ| ≤ π - ε / 2 := by
  intro ϑ hϑ
  have h0 : 0 < ϑ := by linarith [hϑ.1]
  rw [abs_of_pos h0]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [hϑ.2]⟩, hϑ.1, hϑ.2⟩

theorem mem_Icc_lower_sector {ε : ℝ} (hε : 0 < ε) :
    ∀ ϑ ∈ Icc (ε / 2 - π) (-(ε / 2)), ϑ ∈ Ioc (-π) π ∧ ε / 2 ≤ |ϑ| ∧ |ϑ| ≤ π - ε / 2 := by
  intro ϑ hϑ
  have h0 : ϑ < 0 := by linarith [hϑ.2]
  rw [abs_of_neg h0]
  exact ⟨⟨by linarith [hϑ.1], by linarith [Real.pi_pos]⟩, by linarith [hϑ.2], by linarith [hϑ.1]⟩

/-- **Lemma 11.6(2) for `𝓛⁺`, as in the paper**: if `f̂ ∈ 𝔸_N` and `f̂(s) = O(s^m)` at zero,
then `|𝓛⁺ f̂(x)| ≤ D |x|^{-m-1}` for `|x| ≥ 1` in the closed sector `|arg(ix)| ≤ π - ε`. -/
theorem ClassA.Lplus_decay {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) {m : ℕ}
    {ρ C₀ : ℝ} (hρ : 0 < ρ) (hm : ∀ s : ℂ, ‖s‖ ≤ ρ → ‖f s‖ ≤ C₀ * ‖s‖ ^ m) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < π) :
    ∃ D : ℝ, ∀ x : ℂ, x ≠ 0 → |arg (I * x)| ≤ π - ε → 1 ≤ ‖x‖ →
      ‖Lplus f x‖ ≤ D * ‖x‖⁻¹ ^ (m + 1) := by
  have hsub := sector_subset_Sigma (N := N) hN.le (mem_Icc_upper_sector hε)
  obtain ⟨C, K, hC⟩ := hf.bound (ε / 2) (by positivity)
  exact Separatrix.Laplace.Lplus_decay hε hε'
    (bound_mul_pow_of_bound hρ hm fun s hs => hC s (hsub hs))

/-- **Lemma 11.6(2) for `𝓛⁻`, as in the paper.** -/
theorem ClassA.Lminus_decay {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) {m : ℕ}
    {ρ C₀ : ℝ} (hρ : 0 < ρ) (hm : ∀ s : ℂ, ‖s‖ ≤ ρ → ‖f s‖ ≤ C₀ * ‖s‖ ^ m) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < π) :
    ∃ D : ℝ, ∀ x : ℂ, x ≠ 0 → |arg (-I * x)| ≤ π - ε → 1 ≤ ‖x‖ →
      ‖Lminus f x‖ ≤ D * ‖x‖⁻¹ ^ (m + 1) := by
  have hsub := sector_subset_Sigma (N := N) hN.le (mem_Icc_lower_sector hε)
  obtain ⟨C, K, hC⟩ := hf.bound (ε / 2) (by positivity)
  exact Separatrix.Laplace.Lminus_decay hε hε'
    (bound_mul_pow_of_bound hρ hm fun s hs => hC s (hsub hs))

/-- **Lemma 11.6(2) for `𝓛⁺[ĝ(s)/(n - s)]`** (the last paragraph of Lemma 11.6): if
`ĝ(s)/(n - s) = O(s^m)` at zero, the estimate of item 2 holds. -/
theorem ClassA.Lplus_decay_div_sub {N n : ℝ} (hN : 0 < N) (hn0 : n ≠ 0) {g : ℂ → ℂ}
    (hg : ClassA N g) {m : ℕ} {ρ C₀ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ s : ℂ, ‖s‖ ≤ ρ → ‖g s / ((n : ℂ) - s)‖ ≤ C₀ * ‖s‖ ^ m) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < π) :
    ∃ D : ℝ, ∀ x : ℂ, x ≠ 0 → |arg (I * x)| ≤ π - ε → 1 ≤ ‖x‖ →
      ‖Lplus (fun s => g s / ((n : ℂ) - s)) x‖ ≤ D * ‖x‖⁻¹ ^ (m + 1) := by
  obtain ⟨C, K, hC⟩ := (hg.lapAdm_div_sub hN hn0 (by positivity) (mem_Icc_upper_sector hε)).bound
  exact Separatrix.Laplace.Lplus_decay hε hε'
    (bound_mul_pow_of_bound (f := fun s => g s / ((n : ℂ) - s)) hρ hm fun s hs => (hC s hs).1)

/-- **Lemma 11.6(2) for `𝓛⁻[ĝ(s)/(n - s)]`.** -/
theorem ClassA.Lminus_decay_div_sub {N n : ℝ} (hN : 0 < N) (hn0 : n ≠ 0) {g : ℂ → ℂ}
    (hg : ClassA N g) {m : ℕ} {ρ C₀ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ s : ℂ, ‖s‖ ≤ ρ → ‖g s / ((n : ℂ) - s)‖ ≤ C₀ * ‖s‖ ^ m) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < π) :
    ∃ D : ℝ, ∀ x : ℂ, x ≠ 0 → |arg (-I * x)| ≤ π - ε → 1 ≤ ‖x‖ →
      ‖Lminus (fun s => g s / ((n : ℂ) - s)) x‖ ≤ D * ‖x‖⁻¹ ^ (m + 1) := by
  obtain ⟨C, K, hC⟩ := (hg.lapAdm_div_sub hN hn0 (by positivity) (mem_Icc_lower_sector hε)).bound
  exact Separatrix.Laplace.Lminus_decay hε hε'
    (bound_mul_pow_of_bound (f := fun s => g s / ((n : ℂ) - s)) hρ hm fun s hs => (hC s hs).1)

end Separatrix.Laplace
