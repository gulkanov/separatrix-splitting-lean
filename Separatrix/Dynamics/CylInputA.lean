module

public import Separatrix.Dynamics.CylFrozen

/-!
# S3, first part: elementary bounds, the mean of a trigonometric series

* `s3_psi_tanh`: `|ψ₀(u)| ≤ C/δ(u)`, `1 + |tanh u| ≤ C/δ(u)` for `|Re u| ≤ δ(u)/8`.
* `s3_NR`: the points `u` and `-u` for `u ∈ NR κ h` lie in `D_{κh}`.
* `s3_fcoeff_tsum`: the mean over the period of a trigonometric series with integer frequencies.
* `s3_slow_sum_le`: `|Σ_j a_j e^{ijx}| ≤ C|x|²` for even coefficients with zero sum.
* `s3_shift_*`: functions that do not depend on `x`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The weights near the segment -/

/-- `|ψ₀(u)| ≤ C/δ(u)` and `1 + |tanh u| ≤ C/δ(u)` for `|Re u| ≤ δ(u)/8`. -/
theorem s3_psi_tanh : ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, 0 < dltU u → |u.re| ≤ 1 / 8 * dltU u →
    ‖psi0 u‖ ≤ C / dltU u ∧ 1 + ‖Complex.tanh u‖ ≤ C / dltU u := by
  have ha := aSing_pos
  have hCT := Two.CT_pos le_rfl
  refine ⟨6 + 8 * aSing + Two.CT 0, by linarith, fun u hδ hre => ?_⟩
  have hu₀ : u ∈ Uset (1 / 8) (dltU u) 1 := ⟨by rw [mul_one], hre⟩
  have e : u + ((0 : ℝ) : ℂ) + 0 = u := by simp
  have h1 := Two.one_add_tanh_tube (ξ := 0) (t := 0) (tS := 0) hδ hre le_rfl (by simp)
    (by rw [norm_zero]; positivity)
  rw [e, abs_zero, add_zero] at h1
  have h2 : ‖psi0 u‖ ≤ (6 + 8 * aSing) / dltU u := by
    rcases le_or_gt (dltU u) 1 with h3 | h3
    · have h4 := (lemma_5_1_item4_point' (ξ := 0) (t := 0) hu₀ (by linarith) le_rfl
        (by rw [norm_zero]; positivity) (by simpa using hδ) (by simpa using h3)).1
      rw [e, abs_zero, add_zero] at h4
      refine h4.trans ?_
      gcongr
      linarith
    · have h4 := (lemma_5_1_item4_far' (ξ := 0) (t := 0) (tS := 0) hu₀ (by linarith) le_rfl
        (by simp) (by rw [norm_zero]; positivity) (by simpa using h3)).1
      rw [e, abs_zero, add_zero, add_zero] at h4
      refine h4.trans ?_
      gcongr
      linarith
  exact ⟨h2.trans (div_le_div_of_nonneg_right (by linarith) hδ.le),
    h1.trans (div_le_div_of_nonneg_right (by linarith) hδ.le)⟩

/-- For `u ∈ NR κ h` the points `u` and `-u` lie in `D_{κh}`. -/
theorem s3_NR {κ h : ℝ} (hκh : 0 < κ * h) {u : ℂ} (hu : u ∈ NR κ h) :
    u ∈ Two.Drho (κ * h) ∧ -u ∈ Two.Drho (κ * h) ∧ 0 < dltU u ∧ |u.re| ≤ 1 / 8 * dltU u ∧
      2 * (κ * h) ≤ dltU u ∧ dltU u ≤ aSing := by
  have key : ∀ v ∈ NR κ h, v ∈ Two.Drho (κ * h) ∧ 0 < dltU v ∧ |v.re| ≤ 1 / 8 * dltU v ∧
      2 * (κ * h) ≤ dltU v ∧ dltU v ≤ aSing := by
    intro v hv
    have h1 : 2 * (κ * h) ≤ dltU v := by
      have := hv.1
      linarith
    have h2 : 0 < dltU v := by linarith
    refine ⟨?_, h2, hv.2, h1, ?_⟩
    · refine (Two.tube_mem (u₀ := v) (t := 0) (tS := 0) h2 h1 hv.2 le_rfl (by simp) ?_).1
      simp only [ofReal_zero, add_zero, sub_self, norm_zero, abs_zero]
      positivity
    · unfold dltU
      linarith [abs_nonneg v.im]
  obtain ⟨h1, h2⟩ := key u hu
  exact ⟨h1, (key (-u) (neg_mem_Uset hu)).1, h2⟩

/-! ## The mean of a trigonometric series -/

/-- `∫₀^{2π} e^{inθ} dθ = 2π` for `n = 0` and `0` otherwise. -/
theorem s3_integral_exp (n : ℤ) :
    ∫ θ : ℝ in (0)..(2 * π), cexp (I * n * θ) = if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hc : I * (n : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr h)
    rw [integral_exp_mul_complex hc]
    have e : I * (n : ℂ) * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) := by
      push_cast
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- **The mean over the period of a trigonometric series** with integer frequencies `n_k`. -/
theorem s3_fcoeff_tsum {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) (n : ℤ × ℤ → ℤ) :
    fcoeff (fun θ => ∑' k, a k * cexp (I * n k * θ)) 0 = ∑' k, if n k = 0 then a k else 0 := by
  have hnorm : ∀ (k : ℤ × ℤ) (θ : ℝ), ‖a k * cexp (I * n k * θ)‖ = ‖a k‖ := fun k θ => by
    have e : I * (n k : ℂ) * (θ : ℂ) = ((n k * θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : HasSum (fun k => ∫ θ : ℝ in (0)..(2 * π), a k * cexp (I * n k * θ))
      (∫ θ : ℝ in (0)..(2 * π), ∑' k, a k * cexp (I * n k * θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖a k‖)
      (fun k => Continuous.aestronglyMeasurable (by fun_prop))
      (fun k => Eventually.of_forall fun θ _ => (hnorm k θ).le)
      (Eventually.of_forall fun θ _ => ha) (by simp)
      (Eventually.of_forall fun θ _ => ?_)
    exact (Summable.of_norm (ha.congr fun k => (hnorm k θ).symm)).hasSum
  have h2 : ∀ k, ∫ θ : ℝ in (0)..(2 * π), a k * cexp (I * n k * θ)
      = (2 * π : ℂ) * if n k = 0 then a k else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul, s3_integral_exp]
    split_ifs
    · ring
    · ring
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  unfold fcoeff
  have h3 : ∫ θ : ℝ in (0)..(2 * π), (∑' k, a k * cexp (I * n k * θ))
      * cexp (-(I * ((0 : ℤ) : ℂ) * θ))
        = ∫ θ : ℝ in (0)..(2 * π), ∑' k, a k * cexp (I * n k * θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp
  rw [h3, ← h1.tsum_eq, tsum_congr h2, tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-! ## The slow part near `x = 0` -/

/-- `|e^w - 1 - w| ≤ |w|² e^{|w|}`. -/
theorem s3_exp_sub (w : ℂ) : ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [sub_sub] using h

/-- **The slow part near `x = 0`**: for even coefficients with zero sum
`|Σ_j a_j e^{ijx}| ≤ C|x|²`, `|x| ≤ 2`. -/
theorem s3_slow_sum_le (N : ℕ) (a : ℤ → ℝ) (heven : ∀ j, a (-j) = a j)
    (hsum : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖x‖ ≤ 2 →
      ‖∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * cexp (I * j * x)‖ ≤ C * ‖x‖ ^ 2 := by
  refine ⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, |a j| * (|(j : ℝ)| ^ 2 * Real.exp (|(j : ℝ)| * 2)),
    Finset.sum_nonneg fun j _ => by positivity, fun x hx => ?_⟩
  have h1 : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) = 0 := by exact_mod_cast hsum
  have h2 : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * (j : ℂ) = 0 := by
    have h3 : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * (j : ℂ)
        = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, -((a j : ℂ) * (j : ℂ)) := by
      refine Finset.sum_nbij' (fun j => -j) (fun j => -j) (fun j hj => ?_) (fun j hj => ?_)
        (fun j _ => neg_neg j) (fun j _ => neg_neg j) (fun j _ => ?_)
      · rw [Finset.mem_Icc] at hj ⊢
        constructor <;> omega
      · rw [Finset.mem_Icc] at hj ⊢
        constructor <;> omega
      · rw [heven]
        push_cast
        ring
    rw [Finset.sum_neg_distrib] at h3
    exact self_eq_neg.mp h3
  have e : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * cexp (I * j * x)
      = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * (cexp (I * j * x) - 1 - I * j * x) := by
    have h3 : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * (cexp (I * j * x) - 1 - I * j * x)
        = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * cexp (I * j * x)
          - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ)
          - I * x * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (a j : ℂ) * (j : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h3, h1, h2]
    ring
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hn : ‖I * (j : ℂ) * x‖ = |(j : ℝ)| * ‖x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have h4 : Real.exp (|(j : ℝ)| * ‖x‖) ≤ Real.exp (|(j : ℝ)| * 2) := by gcongr
  have h5 := s3_exp_sub (I * (j : ℂ) * x)
  rw [hn] at h5
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |a j| * ‖cexp (I * j * x) - 1 - I * j * x‖
      ≤ |a j| * ((|(j : ℝ)| * ‖x‖) ^ 2 * Real.exp (|(j : ℝ)| * ‖x‖)) := by gcongr
    _ ≤ |a j| * ((|(j : ℝ)| * ‖x‖) ^ 2 * Real.exp (|(j : ℝ)| * 2)) := by gcongr
    _ = _ := by ring

/-! ## Functions that do not depend on `x` -/

section

variable {F : ℂ × ℂ × ℂ → ℂ}

/-- The derivatives of a function that does not depend on `x` do not depend on `x`. -/
theorem s3_shift_dirD (hF : ∀ u x x' θ, F (u, x, θ) = F (u, x', θ)) (v : ℂ × ℂ × ℂ)
    (u x x' θ : ℂ) : dirD v F (u, x, θ) = dirD v F (u, x', θ) := by
  have h1 : (fun p : ℂ × ℂ × ℂ => F (p + (0, x' - x, 0))) = F := by
    funext p
    obtain ⟨p1, p2, p3⟩ := p
    simp only [Prod.mk_add_mk, add_zero]
    exact hF _ _ _ _
  have h2 : fderiv ℂ F (u, x, θ) = fderiv ℂ F ((u, x, θ) + (0, x' - x, 0)) := by
    rw [← fderiv_comp_add_right (f := F) (x := (u, x, θ)) (0, x' - x, 0), h1]
  unfold dirD
  rw [h2]
  simp

theorem s3_shift_DD (hF : ∀ u x x' θ, F (u, x, θ) = F (u, x', θ)) (u x x' θ : ℂ) :
    DD F (u, x, θ) = DD F (u, x', θ) := by
  unfold DD
  simp only [Prod.neg_mk]
  rw [hF u x x' θ, hF (-u) (-x) (-x') (-θ)]

theorem s3_shift_Esym (hF : ∀ u x x' θ, F (u, x, θ) = F (u, x', θ)) (u x x' θ : ℂ) :
    Esym F (u, x, θ) = Esym F (u, x', θ) := by
  unfold Esym Two.Efun
  simp only [Prod.neg_mk]
  rw [s3_shift_dirD hF _ u x x' θ, s3_shift_dirD hF _ (-u) (-x) (-x') (-θ)]

end

end Separatrix.Dynamics.Cyl
