module

public import Separatrix.Laplace.InnerH1

/-!
# Taylor coefficients in `z` (Section 11.1)

`coeffZ r j f = (2πi)⁻¹ ∮_{|z| = r} z^{-j-1} f(z) dz` is the `j`-th Taylor coefficient of `f` at
`0`.
* `coeffZ_eq_of_hasSum`: if `f(z) = Σ cₘ zᵐ` on the circle `|z| = r`, with `Σ |cₘ| rᵐ < ∞`, then
  `coeffZ r j f = c_j`.
* `hasSum_coeffZ`, `summable_coeffZ`: a function holomorphic on `|z| < R` is the sum of its Taylor
  series on `|w| < r < R`, absolutely.
* `coeffZ_radius`: the coefficients do not depend on the radius.
* `coeffZ_mul`: the coefficients of a product are given by the Cauchy product.
* `norm_coeffZ_le`: Cauchy's inequality `|coeffZ r j f| ≤ M / r^j`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric Finset
open scoped Real Interval

/-- The `j`-th Taylor coefficient at `0`, `(2πi)⁻¹ ∮_{|z| = r} z^{-j-1} f(z) dz`. -/
def coeffZ (r : ℝ) (j : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(0, r), (z ^ (j + 1))⁻¹ * f z

theorem ne_zero_of_mem_sphere_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    z ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at hz
  exact norm_pos_iff.mp (hz ▸ hr)

theorem continuous_inv_circleMap_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Continuous fun θ : ℝ => (circleMap 0 r θ ^ n)⁻¹ :=
  ((continuous_circleMap 0 r).pow n).inv₀ fun _ => pow_ne_zero n (circleMap_ne_center hr.ne')

/-- `∮_{|z| = r} z^{-j-1} zᵐ dz = 2πi` for `m = j`, and `0` otherwise. -/
theorem circleIntegral_inv_pow_mul_pow {r : ℝ} (hr : 0 < r) (j m : ℕ) :
    (∮ z in C(0, r), (z ^ (j + 1))⁻¹ * z ^ m) = if m = j then 2 * π * I else 0 := by
  have h1 : EqOn (fun z : ℂ => (z ^ (j + 1))⁻¹ * z ^ m)
      (fun z => (z - 0) ^ ((m : ℤ) - ((j + 1 : ℕ) : ℤ))) (sphere (0 : ℂ) r) := by
    intro z hz
    have hz0 := ne_zero_of_mem_sphere_zero hr hz
    simp only [sub_zero]
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast]
    ring
  rw [circleIntegral.integral_congr hr.le h1]
  split_ifs with hm
  · subst hm
    have h2 : ((m : ℤ) - ((m + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
    rw [h2]
    simp only [zpow_neg_one]
    exact circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)
  · have h2 : ((m : ℤ) - ((j + 1 : ℕ) : ℤ)) ≠ -1 := by
      intro h
      apply hm
      push_cast at h
      omega
    exact circleIntegral.integral_sub_zpow_of_ne h2 0 0 r

/-- **The coefficients of a series**: if `F(z) = Σ cₘ zᵐ` on `|z| = r` with `Σ |cₘ| rᵐ < ∞`, then
`coeffZ r j F = c_j`. -/
theorem coeffZ_eq_of_hasSum {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : Summable fun m => ‖c m‖ * r ^ m)
    (hF : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun m => c m * z ^ m) (F z)) (j : ℕ) :
    coeffZ r j F = c j := by
  have hsum : HasSum (fun m => ∮ z in C(0, r), (z ^ (j + 1))⁻¹ * (c m * z ^ m))
      (∮ z in C(0, r), (z ^ (j + 1))⁻¹ * F z) := by
    simp only [circleIntegral, deriv_circleMap]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => r * (r ^ (j + 1))⁻¹ * (‖c m‖ * r ^ m)) (fun m => ?_) (fun m => ?_) ?_
      intervalIntegrable_const ?_
    · exact Continuous.aestronglyMeasurable
        ((((continuous_circleMap 0 r).mul continuous_const).smul
          ((continuous_inv_circleMap_pow hr (j + 1)).mul
            (continuous_const.mul ((continuous_circleMap 0 r).pow m)))))
    · refine Eventually.of_forall fun θ _ => le_of_eq ?_
      simp only [smul_eq_mul, norm_mul, norm_inv, norm_pow, norm_circleMap_zero, norm_I,
        abs_of_pos hr]
      ring
    · exact Eventually.of_forall fun θ _ => hc.mul_left _
    · refine Eventually.of_forall fun θ _ => ?_
      exact ((hF _ (circleMap_mem_sphere 0 hr.le θ)).mul_left
        ((circleMap 0 r θ ^ (j + 1))⁻¹)).const_smul (circleMap 0 r θ * I)
  have hterm : ∀ m, (∮ z in C(0, r), (z ^ (j + 1))⁻¹ * (c m * z ^ m))
      = c m * (if m = j then 2 * π * I else 0) := by
    intro m
    rw [← circleIntegral_inv_pow_mul_pow hr j m, ← circleIntegral.integral_const_mul]
    congr 1
    funext z
    ring
  simp only [hterm] at hsum
  have hsum' : HasSum (fun m => c m * (if m = j then 2 * π * I else 0)) (c j * (2 * π * I)) := by
    convert hasSum_ite_eq j (c j * (2 * π * I)) using 1
    funext m
    split_ifs with hm
    · rw [hm]
    · rw [mul_zero]
  have hval := hsum.unique hsum'
  rw [coeffZ, hval]
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-- **Cauchy's inequality**: if `|f| ≤ M` on `|z| = r`, then `|coeffZ r j f| ≤ M / r^j`. -/
theorem norm_coeffZ_le {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (j : ℕ) : ‖coeffZ r j f‖ ≤ M / r ^ j := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z => (z ^ (j + 1))⁻¹ * f z) (C := M / r ^ (j + 1)) hr.le fun z hz => by
      rw [norm_mul, norm_inv, norm_pow, mem_sphere_zero_iff_norm.mp hz, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hf z hz) (by positivity)
  rw [smul_eq_mul] at h
  calc ‖coeffZ r j f‖ ≤ r * (M / r ^ (j + 1)) := h
    _ = M / r ^ j := by field_simp; ring

theorem summable_coeffZ {R r ρ : ℝ} (hr : 0 < r) (hrR : r < R) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) :
    Summable fun j => ‖coeffZ r j f‖ * ρ ^ j := by
  have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) R :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hrR)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have hq : ρ / r < 1 := (div_lt_one hr).mpr hρr
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) hq).mul_left M)
  calc ‖coeffZ r j f‖ * ρ ^ j ≤ M / r ^ j * ρ ^ j :=
        mul_le_mul_of_nonneg_right (norm_coeffZ_le hr hM j) (by positivity)
    _ = M * (ρ / r) ^ j := by rw [div_pow]; ring

/-- **A holomorphic function is the sum of its Taylor series**: for `f` holomorphic on `|z| < R`,
`0 < r < R` and `|w| < r`, `f(w) = Σ_j coeffZ r j f · w^j`. -/
theorem hasSum_coeffZ {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) {w : ℂ} (hw : ‖w‖ < r) :
    HasSum (fun j => coeffZ r j f * w ^ j) (f w) := by
  have hcb : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R := closedBall_subset_ball hrR
  have hc : ContinuousOn f (closedBall (0 : ℂ) r) := hf.continuousOn.mono hcb
  have hci : CircleIntegrable f 0 r := (hc.mono sphere_subset_closedBall).circleIntegrable hr.le
  have h1 := hasSum_two_pi_I_cauchyPowerSeries_integral hci hw
  have h2 := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty (mem_ball_zero_iff.mpr hw) hc
    (fun z hz => hf.differentiableAt (isOpen_ball.mem_nhds (hcb (ball_subset_closedBall hz.1))))
  rw [zero_add] at h1
  have h3 := h1.const_smul ((2 * π * I : ℂ)⁻¹)
  rw [h2] at h3
  have h4 : ∀ n : ℕ, (∮ z in C(0, r), (w / (z - 0)) ^ n • (z - 0)⁻¹ • f z)
      = w ^ n * ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z := by
    intro n
    rw [← circleIntegral.integral_const_mul]
    congr 1
    funext z
    simp only [sub_zero, smul_eq_mul]
    rw [div_pow, pow_succ, mul_inv]
    ring
  convert h3 using 1
  funext n
  rw [h4 n, coeffZ, smul_eq_mul]
  ring

/-- **The coefficients do not depend on the radius.** -/
theorem coeffZ_radius {R r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₁R : r₁ < R) (h₂R : r₂ < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (j : ℕ) :
    coeffZ r₁ j f = coeffZ r₂ j f := by
  wlog h : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this h₂ h₁ h₂R h₁R (le_of_not_ge h)).symm
  rcases eq_or_lt_of_le h with rfl | hlt
  · rfl
  refine coeffZ_eq_of_hasSum h₁ (summable_coeffZ h₂ h₂R h₁.le hlt hf) (fun z hz => ?_) j
  exact hasSum_coeffZ h₂ h₂R hf (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hlt)

/-- **The coefficients of a product** are given by the Cauchy product. -/
theorem coeffZ_mul {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R))
    (j : ℕ) :
    coeffZ r j (fun z => f z * h z)
      = ∑ kl ∈ antidiagonal j, coeffZ r kl.1 f * coeffZ r kl.2 h := by
  set r' := (r + R) / 2 with hr'
  have hr'0 : 0 < r' := by linarith
  have hrr' : r < r' := by linarith
  have hr'R : r' < R := by linarith
  have hsa := summable_coeffZ hr'0 hr'R hr.le hrr' hf
  have hsb := summable_coeffZ hr'0 hr'R hr.le hrr' hh
  -- the Cauchy product on the circle `|z| = r`
  have hprod : ∀ z ∈ sphere (0 : ℂ) r,
      HasSum (fun n => (∑ kl ∈ antidiagonal n, coeffZ r' kl.1 f * coeffZ r' kl.2 h) * z ^ n)
        (f z * h z) := by
    intro z hz
    have hz : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hzr : ‖z‖ < r' := by rw [hz]; exact hrr'
    have hfa : HasSum (fun m => coeffZ r' m f * z ^ m) (f z) := hasSum_coeffZ hr'0 hr'R hf hzr
    have hhb : HasSum (fun m => coeffZ r' m h * z ^ m) (h z) := hasSum_coeffZ hr'0 hr'R hh hzr
    have hna : Summable fun m => ‖coeffZ r' m f * z ^ m‖ := by
      simpa [norm_mul, norm_pow, hz] using hsa
    have hnb : Summable fun m => ‖coeffZ r' m h * z ^ m‖ := by
      simpa [norm_mul, norm_pow, hz] using hsb
    have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb
    rw [hfa.tsum_eq, hhb.tsum_eq] at hmul
    have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hna hnb).of_norm
    have hterm : ∀ n, ∑ kl ∈ antidiagonal n,
          coeffZ r' kl.1 f * z ^ kl.1 * (coeffZ r' kl.2 h * z ^ kl.2)
        = (∑ kl ∈ antidiagonal n, coeffZ r' kl.1 f * coeffZ r' kl.2 h) * z ^ n := by
      intro n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      ring
    simp only [hterm] at hmul hs
    rw [hmul]
    exact hs.hasSum
  -- the norms of the Cauchy product are summable
  have hsum : Summable fun n =>
      ‖∑ kl ∈ antidiagonal n, coeffZ r' kl.1 f * coeffZ r' kl.2 h‖ * r ^ n := by
    have hna : Summable fun m => ‖coeffZ r' m f * (r : ℂ) ^ m‖ := by
      simpa [norm_mul, norm_pow, abs_of_pos hr] using hsa
    have hnb : Summable fun m => ‖coeffZ r' m h * (r : ℂ) ^ m‖ := by
      simpa [norm_mul, norm_pow, abs_of_pos hr] using hsb
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hna hnb
    refine h1.congr fun n => ?_
    have h2 : ∑ kl ∈ antidiagonal n,
          coeffZ r' kl.1 f * (r : ℂ) ^ kl.1 * (coeffZ r' kl.2 h * (r : ℂ) ^ kl.2)
        = (∑ kl ∈ antidiagonal n, coeffZ r' kl.1 f * coeffZ r' kl.2 h) * (r : ℂ) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      ring
    rw [h2, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [coeffZ_eq_of_hasSum hr hsum hprod j]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [coeffZ_radius hr'0 hr hr'R hrR hf, coeffZ_radius hr'0 hr hr'R hrR hh]

theorem coeffZ_const_mul (r : ℝ) (j : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    coeffZ r j (fun z => c * f z) = c * coeffZ r j f := by
  have : (fun z : ℂ => (z ^ (j + 1))⁻¹ * (c * f z)) = fun z => c * ((z ^ (j + 1))⁻¹ * f z) := by
    funext z
    ring
  rw [coeffZ, coeffZ, this, circleIntegral.integral_const_mul]
  ring

theorem circleIntegrable_coeffZ {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (j : ℕ) :
    CircleIntegrable (fun z => (z ^ (j + 1))⁻¹ * f z) 0 r := by
  have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) R :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hrR)
  refine ContinuousOn.circleIntegrable hr.le ?_
  refine ContinuousOn.mul ?_ (hf.continuousOn.mono hsub)
  exact (continuousOn_id.pow (j + 1)).inv₀ fun z hz =>
    pow_ne_zero _ (ne_zero_of_mem_sphere_zero hr hz)

theorem coeffZ_add {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R))
    (j : ℕ) : coeffZ r j (fun z => f z + h z) = coeffZ r j f + coeffZ r j h := by
  rw [coeffZ, coeffZ, coeffZ, ← mul_add, ← circleIntegral.integral_add
    (circleIntegrable_coeffZ hr hrR hf j) (circleIntegrable_coeffZ hr hrR hh j)]
  congr 1
  congr 1
  funext z
  ring

theorem coeffZ_sub {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R))
    (j : ℕ) : coeffZ r j (fun z => f z - h z) = coeffZ r j f - coeffZ r j h := by
  rw [coeffZ, coeffZ, coeffZ, ← mul_sub, ← circleIntegral.integral_sub
    (circleIntegrable_coeffZ hr hrR hf j) (circleIntegrable_coeffZ hr hrR hh j)]
  congr 1
  congr 1
  funext z
  ring

/-- The coefficients of `z ↦ z c`: `c` for `j = 1` and `0` otherwise. -/
theorem coeffZ_id_mul (r : ℝ) (hr : 0 < r) (j : ℕ) (c : ℂ) :
    coeffZ r j (fun z => z * c) = if j = 1 then c else 0 := by
  have hc : Summable fun m => ‖(if m = 1 then c else 0 : ℂ)‖ * r ^ m := by
    refine (hasSum_single 1 fun m hm => ?_).summable
    simp [hm]
  rw [coeffZ_eq_of_hasSum hr hc (fun z _ => ?_) j]
  have h := hasSum_ite_eq 1 (c * z ^ 1)
  convert h using 1
  · funext m
    split_ifs with hm
    · rw [hm]
    · rw [zero_mul]
  · ring

end Separatrix.Laplace
