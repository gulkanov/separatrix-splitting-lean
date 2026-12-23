module

public import Separatrix.Dynamics.CylDefs

/-!
# S4a. Fourier coefficients of functions on a strip

Auxiliary facts for the solution operator of `-i∂_y g + h⁻¹∂_θ g = f` (files `S4b`, `S4`).

* `s4_fcoeff_shift`: the shift of the contour, `c_k(F) = e^{kτ} c_k(F(· + iτ))`.
* `s4_bessel`: **Bessel's inequality** `Σ_{k ∈ S} |c_k(F)|² ≤ sup|F|²`.
* `s4_damped_le`: **the positive harmonics with the damping `e^{-ℓw}`**, `w > 0`:
  `|Σ_{ℓ ∈ S} e^{-ℓw} c_ℓ(F) e^{iℓθ}| ≤ (e^{2w} - 1)^{-1/2} sup|F|` at every point of the strip.
* `s4_kernel`: `∫_y^Y (e^{2(v-y)/h} - 1)^{-1/2} dv ≤ 2h`.
* `s4_hasSum_fcoeff`: the Fourier series in the strip `|Im θ| < 1/2`.
* `s4_fcoeff_tsum`: the coefficients of an absolutely convergent series.
* `s4_fcoeff_sub`, `s4_fcoeff_congr`, `s4_fcoeff_comp_neg`: elementary operations.
* `s4_continuousOn_fcoeff`, `s4_differentiableOn_fcoeff`: the coefficients of a function that
  depends continuously on a real parameter, holomorphically on a complex parameter.
* `s4_hasDerivWithinAt_tsum`: term-by-term differentiation on a closed interval.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The strip and the exponentials -/

theorem s4_ofReal_add_mem_strip {σ τ : ℝ} (hτ : |τ| < σ) (x : ℝ) :
    (x : ℂ) + τ * I ∈ strip σ := by
  change |((x : ℂ) + τ * I).im| < σ
  simpa using hτ

theorem s4_ofReal_mem_strip {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : (x : ℂ) ∈ strip σ := by
  change |(x : ℂ).im| < σ
  simpa using hσ

theorem s4_neg_mem_strip {σ : ℝ} {θ : ℂ} (hθ : θ ∈ strip σ) : -θ ∈ strip σ := by
  change |(-θ).im| < σ
  rw [Complex.neg_im, abs_neg]
  exact hθ

theorem s4_add_real_mem_strip {σ : ℝ} {θ : ℂ} (hθ : θ ∈ strip σ) (x : ℝ) :
    θ + x ∈ strip σ := by
  change |(θ + x).im| < σ
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact hθ

theorem s4_add_two_pi_mem_strip {σ : ℝ} {θ : ℂ} (hθ : θ ∈ strip σ) : θ + 2 * π ∈ strip σ := by
  have h1 := s4_add_real_mem_strip hθ (2 * π)
  push_cast at h1
  exact h1

/-- `|e^{iℓθ}| ≤ e^{|ℓ|s}` for `|Im θ| ≤ s`. -/
theorem s4_norm_cexp_le {θ : ℂ} {s : ℝ} (hθ : |θ.im| ≤ s) (ℓ : ℤ) :
    ‖cexp (I * ℓ * θ)‖ ≤ Real.exp (|(ℓ : ℝ)| * s) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (I * (ℓ : ℂ) * θ).re = -((ℓ : ℝ) * θ.im) := by simp [Complex.mul_re, Complex.mul_im]
  rw [h1]
  calc -((ℓ : ℝ) * θ.im) ≤ |(ℓ : ℝ) * θ.im| := neg_le_abs _
    _ = |(ℓ : ℝ)| * |θ.im| := abs_mul _ _
    _ ≤ |(ℓ : ℝ)| * s := mul_le_mul_of_nonneg_left hθ (abs_nonneg _)

theorem s4_cexp_add_two_pi (ℓ : ℤ) (θ : ℂ) :
    cexp (I * ℓ * (θ + 2 * π)) = cexp (I * ℓ * θ) := by
  rw [show I * (ℓ : ℂ) * (θ + 2 * π) = I * ℓ * θ + ℓ * (2 * π * I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## Elementary operations on the coefficients -/

/-- `c_k(F - G) = c_k(F) - c_k(G)` for functions continuous on the real line. -/
theorem s4_fcoeff_sub {F G : ℂ → ℂ} (hF : Continuous fun x : ℝ => F x)
    (hG : Continuous fun x : ℝ => G x) (k : ℤ) :
    fcoeff (fun w => F w - G w) k = fcoeff F k - fcoeff G k := by
  unfold fcoeff
  have h1 : Continuous fun x : ℝ => F x * cexp (-(I * k * x)) := hF.mul (by fun_prop)
  have h2 : Continuous fun x : ℝ => G x * cexp (-(I * k * x)) := hG.mul (by fun_prop)
  rw [← mul_sub, ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- `c_k(F)` depends only on the values at the real points. -/
theorem s4_fcoeff_congr {F G : ℂ → ℂ} (h : ∀ x : ℝ, F x = G x) (k : ℤ) :
    fcoeff F k = fcoeff G k := by
  unfold fcoeff
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [h x]

/-- `c_{-k}(F(-·)) = c_k(F)` for a `2π`-periodic function. -/
theorem s4_fcoeff_comp_neg {F : ℂ → ℂ} (hper : ∀ x : ℝ, F ((x : ℂ) + 2 * π) = F x) (k : ℤ) :
    fcoeff (fun θ => F (-θ)) (-k) = fcoeff F k := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun x : ℝ => F x * cexp (-(I * k * x)) := ⟨_, rfl⟩
  have hGp : Function.Periodic G (2 * π) := fun x => by
    rw [hG]
    simp only
    have h1 := hper x
    push_cast
    rw [h1, show -(I * k * ((x : ℂ) + 2 * π)) = -(I * k * x) + (-k : ℤ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : ∀ x : ℝ, F (-(x : ℂ)) * cexp (-(I * ((-k : ℤ) : ℂ) * x)) = G (-x) := fun x => by
    rw [hG]
    simp only
    push_cast
    congr 2
    ring
  unfold fcoeff
  simp_rw [h2]
  rw [intervalIntegral.integral_comp_neg]
  have h3 := hGp.intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at h3
  rw [neg_zero, h3, hG]

/-! ## The shift of the contour -/

/-- **The shift of the contour**: `c_k(F) = e^{kτ} c_k(F(· + iτ))` for `F` holomorphic and
`2π`-periodic on the strip `|Im w| < σ`, `|τ| < σ`. -/
theorem s4_fcoeff_shift {F : ℂ → ℂ} {σ : ℝ} (hF : DifferentiableOn ℂ F (strip σ))
    (hper : ∀ w ∈ strip σ, F (w + 2 * π) = F w) {τ : ℝ} (hτ : |τ| < σ) (k : ℤ) :
    fcoeff F k = cexp (k * τ) * fcoeff (fun x => F (x + τ * I)) k := by
  classical
  have hσ : 0 < σ := (abs_nonneg _).trans_lt hτ
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ,
      G = fun w => if w ∈ strip σ then F w * cexp (-(I * k * w)) else 0 := ⟨_, rfl⟩
  have hGF : ∀ w ∈ strip σ, G w = F w * cexp (-(I * k * w)) := fun w hw => by
    rw [hG]
    exact ite_eq_left hw
  have hGper : ∀ w, G (w + 2 * π) = G w := by
    intro w
    by_cases hw : w ∈ strip σ
    · rw [hGF _ (s4_add_two_pi_mem_strip hw), hGF w hw, hper w hw]
      congr 1
      rw [show -(I * (k : ℂ) * (w + 2 * π)) = -(I * k * w) + ((-k : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · have hw' : w + 2 * π ∉ strip σ := fun h1 => hw (by
        have h2 := s4_add_real_mem_strip h1 (-(2 * π))
        have h3 : w + 2 * π + ((-(2 * π) : ℝ) : ℂ) = w := by push_cast; ring
        rwa [h3] at h2)
      rw [hG]
      simp only [hw, hw', ite_false]
  have hGd : DifferentiableOn ℂ G {w : ℂ | |w.im| < σ} :=
    (hF.mul (Differentiable.differentiableOn (by fun_prop))).congr hGF
  have h1 := integral_shift_of_periodic hGd hGper hτ
  have h2 : ∫ x : ℝ in (0)..(2 * π), G x
      = ∫ x : ℝ in (0)..(2 * π), F x * cexp (-(I * k * x)) :=
    intervalIntegral.integral_congr fun x _ => hGF _ (s4_ofReal_mem_strip hσ x)
  have h3 : ∫ x : ℝ in (0)..(2 * π), G (x + τ * I)
      = cexp (k * τ) * ∫ x : ℝ in (0)..(2 * π), F (x + τ * I) * cexp (-(I * k * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hGF _ (s4_ofReal_add_mem_strip hτ x)]
    have h4 : cexp (-(I * k * ((x : ℂ) + τ * I))) = cexp (k * τ) * cexp (-(I * k * x)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (-(k : ℂ) * τ) * I_sq
    rw [h4]
    ring
  unfold fcoeff
  rw [← h2, h1, h3]
  ring

/-- `|c_k(F) e^{ikθ}| = |c_k(F(· + i Im θ))|`: the harmonics of `F` on the line through `θ`. -/
theorem s4_norm_harmonic {F : ℂ → ℂ} {σ : ℝ} (hF : DifferentiableOn ℂ F (strip σ))
    (hper : ∀ w ∈ strip σ, F (w + 2 * π) = F w) {θ : ℂ} (hθ : θ ∈ strip σ) (k : ℤ) :
    ‖fcoeff F k * cexp (I * k * θ)‖ = ‖fcoeff (fun x => F (x + θ.im * I)) k‖ := by
  rw [s4_fcoeff_shift hF hper hθ k, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (I * (k : ℂ) * θ).re = -((k : ℝ) * θ.im) := by simp [Complex.mul_re, Complex.mul_im]
  have h2 : ((k : ℂ) * (θ.im : ℂ)).re = (k : ℝ) * θ.im := by simp [Complex.mul_re]
  rw [h1, h2, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ## Bessel's inequality -/

/-- **Bessel's inequality**: `Σ_{k ∈ S} |c_k(F)|² ≤ B²` if `|F| ≤ B` on the real line. -/
theorem s4_bessel {F : ℂ → ℂ} {B : ℝ} (hF : Continuous fun x : ℝ => F x)
    (hB : ∀ x : ℝ, ‖F x‖ ≤ B) (S : Finset ℤ) : ∑ k ∈ S, ‖fcoeff F k‖ ^ 2 ≤ B ^ 2 := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hcoef : ∀ k : ℤ, fcoeff F k = AddCircle.fourierCoeffOn hpi (fun x : ℝ => F x) k := by
    intro k
    rw [AddCircle.fourierCoeffOn_eq_integral, fcoeff]
    simp only [AddCircle.fourier_coe_apply, sub_zero, Complex.real_smul, smul_eq_mul]
    congr 1
    · push_cast
      ring
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_comm]
      congr 2
      push_cast
      field_simp
  have hL2 : MemLp (fun x : ℝ => F x) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    MemLp.of_bound hF.aestronglyMeasurable B (Eventually.of_forall hB)
  have h1 := AddCircle.hasSum_sq_fourierCoeffOn hpi hL2
  have h2 := sum_le_hasSum S (fun k _ => by positivity) h1
  simp only [← hcoef] at h2
  refine h2.trans ?_
  have h3 : ∫ x : ℝ in (0)..(2 * π), ‖F x‖ ^ 2 ≤ ∫ _ : ℝ in (0)..(2 * π), B ^ 2 := by
    refine intervalIntegral.integral_mono_on hpi.le ((hF.norm.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const fun x _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
  rw [sub_zero, smul_eq_mul]
  calc (2 * π)⁻¹ * ∫ x : ℝ in (0)..(2 * π), ‖F x‖ ^ 2 ≤ (2 * π)⁻¹ * (2 * π * B ^ 2) := by gcongr
    _ = B ^ 2 := by field_simp

/-! ## The positive harmonics with the damping `e^{-ℓw}` -/

/-- `Σ_{ℓ ∈ S} e^{-2ℓw} ≤ (e^{2w} - 1)⁻¹` for a finite set `S` of positive integers. -/
theorem s4_geom_le {w : ℝ} (hw : 0 < w) {S : Finset ℤ} (hS : ∀ ℓ ∈ S, 0 < ℓ) :
    ∑ ℓ ∈ S, Real.exp (-(ℓ * w)) ^ 2 ≤ (Real.exp (2 * w) - 1)⁻¹ := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(2 * w)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have h1 : HasSum (fun n : ℕ => q * q ^ n) (q * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
  have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) := fun a b hab => by
    simpa using hab
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, g = fun ℓ : ℤ => if 0 < ℓ then Real.exp (-(ℓ * w)) ^ 2 else 0 :=
    ⟨_, rfl⟩
  have h2 : HasSum g (q * (1 - q)⁻¹) := by
    rw [← hinj.hasSum_iff]
    · refine h1.congr_fun fun n => ?_
      have h3 : (0 : ℤ) < (n : ℤ) + 1 := by positivity
      rw [Function.comp_apply, hg]
      simp only [h3, ite_true]
      rw [hq, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · intro ℓ hℓ
      have h3 : ¬ 0 < ℓ := fun h4 => hℓ ⟨(ℓ - 1).toNat, by
        simp only
        rw [Int.toNat_of_nonneg (by linarith)]
        ring⟩
      rw [hg]
      simp only [h3, ite_false]
  have h3 : ∑ ℓ ∈ S, Real.exp (-(ℓ * w)) ^ 2 = ∑ ℓ ∈ S, g ℓ := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [hg]
    simp only [hS ℓ hℓ, ite_true]
  rw [h3]
  refine (sum_le_hasSum S (fun ℓ _ => ?_) h2).trans (le_of_eq ?_)
  · rw [hg]
    simp only
    split_ifs <;> positivity
  · have h4 : Real.exp (2 * w) = q⁻¹ := by rw [hq, Real.exp_neg, inv_inv]
    have h5 : 1 - q ≠ 0 := by linarith
    rw [h4]
    field_simp

/-- **The positive harmonics with the damping `e^{-ℓw}`**, `w > 0`:
`|Σ_{ℓ ∈ S} e^{-ℓw} c_ℓ(F) e^{iℓθ}| ≤ (e^{2w} - 1)^{-1/2} B` if `|F| ≤ B` in the strip. The
constant does not depend on the distance of `θ` to the boundary of the strip (Bessel's inequality
on the line through `θ`). -/
theorem s4_damped_le {F : ℂ → ℂ} {σ B : ℝ} (hF : DifferentiableOn ℂ F (strip σ))
    (hper : ∀ w ∈ strip σ, F (w + 2 * π) = F w) (hB : ∀ w ∈ strip σ, ‖F w‖ ≤ B) {w : ℝ}
    (hw : 0 < w) {S : Finset ℤ} (hS : ∀ ℓ ∈ S, 0 < ℓ) {θ : ℂ} (hθ : θ ∈ strip σ) :
    ‖∑ ℓ ∈ S, cexp (-(ℓ * w)) * fcoeff F ℓ * cexp (I * ℓ * θ)‖
      ≤ (√(Real.exp (2 * w) - 1))⁻¹ * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB θ hθ)
  have h1 : ∀ ℓ ∈ S, ‖cexp (-(ℓ * w)) * fcoeff F ℓ * cexp (I * ℓ * θ)‖
      = Real.exp (-(ℓ * w)) * ‖fcoeff (fun x => F (x + θ.im * I)) ℓ‖ := fun ℓ _ => by
    rw [mul_assoc, norm_mul, s4_norm_harmonic hF hper hθ, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  have hc : Continuous fun x : ℝ => F ((x : ℂ) + θ.im * I) :=
    hF.continuousOn.comp_continuous (by fun_prop) fun x => s4_ofReal_add_mem_strip hθ x
  have h2 : ∑ ℓ ∈ S, ‖fcoeff (fun x => F (x + θ.im * I)) ℓ‖ ^ 2 ≤ B ^ 2 :=
    s4_bessel (F := fun x => F (x + θ.im * I)) hc (fun x => hB _ (s4_ofReal_add_mem_strip hθ x)) S
  calc ‖∑ ℓ ∈ S, cexp (-(ℓ * w)) * fcoeff F ℓ * cexp (I * ℓ * θ)‖
      ≤ ∑ ℓ ∈ S, ‖cexp (-(ℓ * w)) * fcoeff F ℓ * cexp (I * ℓ * θ)‖ := norm_sum_le _ _
    _ = ∑ ℓ ∈ S, Real.exp (-(ℓ * w)) * ‖fcoeff (fun x => F (x + θ.im * I)) ℓ‖ :=
        Finset.sum_congr rfl h1
    _ ≤ √(∑ ℓ ∈ S, Real.exp (-(ℓ * w)) ^ 2)
          * √(∑ ℓ ∈ S, ‖fcoeff (fun x => F (x + θ.im * I)) ℓ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √((Real.exp (2 * w) - 1)⁻¹) * √(B ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (s4_geom_le hw hS)) (Real.sqrt_le_sqrt h2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (√(Real.exp (2 * w) - 1))⁻¹ * B := by rw [Real.sqrt_inv, Real.sqrt_sq hB0]

/-- **The kernel** `(e^{2(v-y)/h} - 1)^{-1/2}` is integrable on `[y, Y]` and its integral is at most
`2h`: its primitive is `h arctan (e^{2(v-y)/h} - 1)^{1/2}`, and `π/2 ≤ 2`. -/
theorem s4_kernel {h y Y : ℝ} (hh : 0 < h) (hy : y ≤ Y) :
    IntervalIntegrable (fun v => (√(Real.exp (2 * ((v - y) / h)) - 1))⁻¹) volume y Y ∧
      ∫ v in y..Y, (√(Real.exp (2 * ((v - y) / h)) - 1))⁻¹ ≤ 2 * h := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ,
      K = fun v => h * Real.arctan (√(Real.exp (2 * ((v - y) / h)) - 1)) := ⟨_, rfl⟩
  have hKc : Continuous K := by
    rw [hK]
    exact continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))
  have hKd : ∀ v ∈ Ioo y Y, HasDerivAt K ((√(Real.exp (2 * ((v - y) / h)) - 1))⁻¹) v := by
    intro v hv
    have hw : 0 < 2 * ((v - y) / h) := by
      have := sub_pos.mpr hv.1
      positivity
    have hE : 0 < Real.exp (2 * ((v - y) / h)) - 1 := by
      have := Real.one_lt_exp_iff.mpr hw
      linarith
    have h1 : HasDerivAt (fun v : ℝ => 2 * ((v - y) / h)) (2 * (1 / h)) v :=
      (((hasDerivAt_id v).sub_const y).div_const h).const_mul 2
    have h2 := ((h1.exp.sub_const 1).sqrt hE.ne').arctan.const_mul h
    rw [hK]
    refine h2.congr_deriv ?_
    have hs := Real.sq_sqrt hE.le
    have hs0 := Real.sqrt_pos.mpr hE
    rw [hs]
    have h3 := Real.exp_pos (2 * ((v - y) / h))
    field_simp
    ring
  have hI : IntervalIntegrable (fun v => (√(Real.exp (2 * ((v - y) / h)) - 1))⁻¹) volume y Y := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := K) hKc.continuousOn ?_ ?_
    · rw [min_eq_left hy, max_eq_right hy]
      exact hKd
    · intro v _
      positivity
  refine ⟨hI, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hKc.continuousOn hKd hI, hK]
  simp only [sub_self, zero_div, mul_zero, Real.exp_zero, Real.sqrt_zero, Real.arctan_zero,
    sub_zero]
  have h1 := Real.arctan_lt_pi_div_two (√(Real.exp (2 * ((Y - y) / h)) - 1))
  have h2 := Real.pi_le_four
  nlinarith

/-! ## Coefficients depending on a parameter -/

/-- The coefficients `c_ℓ(f(v, ·))` are continuous in `v ∈ [a, b]` if `f` is continuous on
`[a, b] × {|Im θ| < σ}`. -/
theorem s4_continuousOn_fcoeff {f : ℝ → ℂ → ℂ} {a b σ : ℝ} (hσ : 0 < σ)
    (hf : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc a b ×ˢ strip σ)) (ℓ : ℤ) :
    ContinuousOn (fun v => fcoeff (f v) ℓ) (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty (not_le.mpr hab)]
    exact continuousOn_empty _
  have h1 : Continuous (Function.uncurry fun (v : ℝ) (x : ℝ) =>
      f (projIcc a b hab v) x * cexp (-(I * ℓ * x))) := by
    refine Continuous.mul ?_ (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ => ((projIcc a b hab p.1 : ℝ), (p.2 : ℂ)) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)
    exact hf.comp_continuous h2 fun p =>
      ⟨(projIcc a b hab p.1).property, s4_ofReal_mem_strip hσ p.2⟩
  have h3 : Continuous fun v : ℝ => fcoeff (f (projIcc a b hab v)) ℓ := by
    unfold fcoeff
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _)
  refine h3.continuousOn.congr fun v hv => ?_
  simp only
  rw [projIcc_of_mem hab hv]

/-- The coefficients `c_ℓ(f(w, ·))` are holomorphic in the parameter `w`. -/
theorem s4_differentiableOn_fcoeff {Z : Set ℂ} (hZ : IsOpen Z) {F : ℂ → ℂ → ℂ} {B : ℝ}
    (hc : ∀ w ∈ Z, Continuous fun x : ℝ => F w x) (hB : ∀ w ∈ Z, ∀ x : ℝ, ‖F w x‖ ≤ B)
    (hd : ∀ x : ℝ, DifferentiableOn ℂ (fun w => F w x) Z) (ℓ : ℤ) :
    DifferentiableOn ℂ (fun w => fcoeff (F w) ℓ) Z := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  unfold fcoeff
  refine DifferentiableOn.const_mul ?_ _
  simp only [intervalIntegral.integral_of_le hpi]
  refine differentiableOn_integral_of_bound hZ (g := fun _ => B) (fun w hw => ?_)
    (integrable_const B) ?_ ?_
  · exact ((hc w hw).mul (by fun_prop)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x w hw => ?_
    rw [norm_mul, norm_cexp_neg_I_mul, mul_one]
    exact hB w hw x
  · exact Filter.Eventually.of_forall fun x => (hd x).mul_const _

/-! ## The Fourier series -/

/-- `Σ_ℓ C e^{-|ℓ|/2} e^{|ℓ|s} < ∞` for `s < 1/2`. -/
theorem s4_summable (C : ℝ) {s : ℝ} (hs : s < 1 / 2) :
    Summable fun ℓ : ℤ => C * Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) * Real.exp (|(ℓ : ℝ)| * s) := by
  refine ((summable_exp_abs_int (r := 1 / 2 - s) (by linarith)).mul_left C).congr fun ℓ => ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `Σ_ℓ C|ℓ| e^{-|ℓ|/2} e^{|ℓ|s} < ∞` for `s < 1/2`. -/
theorem s4_summable_mul (C : ℝ) {s : ℝ} (hs : s < 1 / 2) :
    Summable fun ℓ : ℤ =>
      C * |(ℓ : ℝ)| * Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) * Real.exp (|(ℓ : ℝ)| * s) := by
  obtain ⟨r, hr⟩ : ∃ r, r = (1 / 2 - s) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  refine Summable.of_norm_bounded ((summable_exp_abs_int hr0).mul_left (|C| * r⁻¹)) fun ℓ => ?_
  have h0 : 0 ≤ |(ℓ : ℝ)| := abs_nonneg _
  have h1 : |(ℓ : ℝ)| ≤ r⁻¹ * Real.exp (r * |(ℓ : ℝ)|) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hr0]
    linarith [Real.add_one_le_exp (r * |(ℓ : ℝ)|)]
  have h2 : Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) * Real.exp (|(ℓ : ℝ)| * s)
      = Real.exp (-(r * |(ℓ : ℝ)|)) * Real.exp (-(r * |(ℓ : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hr]
    ring
  have h3 : Real.exp (r * |(ℓ : ℝ)|) * Real.exp (-(r * |(ℓ : ℝ)|)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_assoc, h2, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    Real.norm_of_nonneg (by positivity)]
  calc |C| * |(ℓ : ℝ)| * (Real.exp (-(r * |(ℓ : ℝ)|)) * Real.exp (-(r * |(ℓ : ℝ)|)))
      ≤ |C| * (r⁻¹ * Real.exp (r * |(ℓ : ℝ)|))
          * (Real.exp (-(r * |(ℓ : ℝ)|)) * Real.exp (-(r * |(ℓ : ℝ)|))) := by gcongr
    _ = |C| * r⁻¹ * Real.exp (-(r * |(ℓ : ℝ)|)) := by
        linear_combination (|C| * r⁻¹ * Real.exp (-(r * |(ℓ : ℝ)|))) * h3

/-- **The Fourier series in the strip** `|Im θ| < 1/2`. -/
theorem s4_hasSum_fcoeff {F : ℂ → ℂ} {B : ℝ} (hF : DifferentiableOn ℂ F (strip (1 / 2)))
    (hper : ∀ w ∈ strip (1 / 2), F (w + 2 * π) = F w) (hB : ∀ w ∈ strip (1 / 2), ‖F w‖ ≤ B)
    {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    HasSum (fun ℓ : ℤ => fcoeff F ℓ * cexp (I * ℓ * θ)) (F θ) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨s, hs1, hs2⟩ := exists_between (show |θ.im| < 1 / 2 from hθ)
  have hs0 : 0 < s := (abs_nonneg _).trans_lt hs1
  have h1 := eq_tsum_fcoeff_strip hσ hF hper hB hs2 hs0 hs1
  have h2 : Summable fun ℓ : ℤ => fcoeff F ℓ * cexp (I * ℓ * θ) := by
    refine Summable.of_norm_bounded (s4_summable B hs2) fun ℓ => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_fcoeff_le_strip hσ hF hper hB ℓ) (s4_norm_cexp_le hs1.le ℓ)
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hB θ hθ)) (Real.exp_pos _).le)
  have h3 : ∀ ℓ : ℤ, fcoeff F ℓ * cexp (ℓ * θ * I) = fcoeff F ℓ * cexp (I * ℓ * θ) := fun ℓ => by
    congr 2
    ring
  simp only [h3] at h1
  rw [h1]
  exact h2.hasSum

/-- **The coefficients of an absolutely convergent series** `Σ_ℓ c_ℓ e^{iℓθ}` are `c_n`. -/
theorem s4_fcoeff_tsum {c : ℤ → ℂ} (hc : Summable fun ℓ => ‖c ℓ‖) (n : ℤ) :
    fcoeff (fun θ => ∑' ℓ : ℤ, c ℓ * cexp (I * ℓ * θ)) n = c n := by
  have hn1 : ∀ (ℓ : ℤ) (x : ℝ), ‖cexp (I * ℓ * x)‖ = 1 := fun ℓ x => by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hn2 : ∀ x : ℝ, ‖cexp (-(I * n * x))‖ = 1 := fun x => by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hs : ∀ x : ℝ, Summable fun ℓ : ℤ => c ℓ * cexp (I * ℓ * x) := fun x =>
    Summable.of_norm_bounded hc fun ℓ => by rw [norm_mul, hn1, mul_one]
  have h1 : HasSum (fun ℓ : ℤ => ∫ x : ℝ in (0)..(2 * π),
        c ℓ * cexp (I * ℓ * x) * cexp (-(I * n * x)))
      (∫ x : ℝ in (0)..(2 * π), (∑' ℓ : ℤ, c ℓ * cexp (I * ℓ * x)) * cexp (-(I * n * x))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun ℓ _ => ‖c ℓ‖)
      (fun ℓ => Continuous.aestronglyMeasurable (by fun_prop)) (fun ℓ => ?_) ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun x _ => le_of_eq ?_
      rw [norm_mul, norm_mul, hn1, hn2, mul_one, mul_one]
    · exact Eventually.of_forall fun x _ => hc
    · exact Eventually.of_forall fun x _ => (hs x).hasSum.mul_right _
  have h2 : ∀ ℓ : ℤ, (2 * π : ℂ)⁻¹ * ∫ x : ℝ in (0)..(2 * π),
      c ℓ * cexp (I * ℓ * x) * cexp (-(I * n * x)) = if ℓ = n then c n else 0 := fun ℓ => by
    have h3 := fcoeff_const_mul (c ℓ) (fun w => cexp (I * (ℓ * w))) n
    rw [fcoeff_exp] at h3
    unfold fcoeff at h3
    simp only [← mul_assoc] at h3
    rw [h3]
    split_ifs with h4
    · rw [h4, mul_one]
    · rw [mul_zero]
  have h5 := h1.mul_left (2 * π : ℂ)⁻¹
  simp only [h2] at h5
  unfold fcoeff
  exact h5.unique (hasSum_ite_eq n (c n))

/-! ## Term-by-term differentiation on a closed interval -/

/-- **Term-by-term differentiation on a closed interval**, with one-sided derivatives at the end
points: the terms are extended to the whole line with the derivatives frozen at the end points. -/
theorem s4_hasDerivWithinAt_tsum {a b : ℝ} {g g' : ℤ → ℝ → ℂ} {u : ℤ → ℝ} (hu : Summable u)
    (hg : ∀ n, ∀ y ∈ Icc a b, HasDerivWithinAt (g n) (g' n y) (Icc a b) y)
    (hc : ∀ n, ContinuousOn (g' n) (Icc a b)) (hb : ∀ n, ∀ y ∈ Icc a b, ‖g' n y‖ ≤ u n)
    (h0 : Summable fun n => g n a) {y : ℝ} (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun z => ∑' n, g n z) (∑' n, g' n y) (Icc a b) y := by
  have hab : a ≤ b := hy.1.trans hy.2
  -- the extended derivatives
  obtain ⟨D, hD⟩ : ∃ D : ℤ → ℝ → ℂ, D = fun n v => g' n (projIcc a b hab v) := ⟨_, rfl⟩
  have hDc : ∀ n, Continuous (D n) := fun n => by
    rw [hD]
    exact (hc n).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun v => (projIcc a b hab v).property
  have hDe : ∀ n, ∀ v ∈ Icc a b, D n v = g' n v := fun n v hv => by
    rw [hD]
    simp only
    rw [projIcc_of_mem hab hv]
  -- the extended terms
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ → ℂ, G = fun n z => g n a + ∫ v in a..z, D n v := ⟨_, rfl⟩
  have hGd : ∀ n z, HasDerivAt (G n) (D n z) z := fun n z => by
    rw [hG]
    exact ((hDc n).integral_hasStrictDerivAt a z).hasDerivAt.const_add _
  have hGe : ∀ n, ∀ z ∈ Icc a b, G n z = g n z := fun n z hz => by
    have h1 : ∫ v in a..z, D n v = g n z - g n a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 (fun x hx => ?_)
        (fun x hx => ?_) ((hDc n).intervalIntegrable _ _)
      · exact ((hg n x ⟨hx.1, hx.2.trans hz.2⟩).continuousWithinAt).mono
          (Icc_subset_Icc le_rfl hz.2)
      · have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans hz.2⟩
        rw [hDe n x hx']
        exact (hg n x hx').hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le hz.2))
    rw [hG]
    simp only
    rw [h1]
    ring
  have hsum := hasDerivAt_tsum hu hGd (fun n z => by
    rw [hD]
    exact hb n _ (projIcc a b hab z).property) (y₀ := a)
    (h0.congr fun n => (hGe n a ⟨le_rfl, hab⟩).symm) y
  have h2 : ∑' n, D n y = ∑' n, g' n y := tsum_congr fun n => hDe n y hy
  rw [h2] at hsum
  exact hsum.hasDerivWithinAt.congr (fun z hz => tsum_congr fun n => (hGe n z hz).symm)
    (tsum_congr fun n => (hGe n y hy).symm)

end Separatrix.Dynamics.Cyl
