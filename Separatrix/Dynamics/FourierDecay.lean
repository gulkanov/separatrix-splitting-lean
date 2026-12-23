module

public import Separatrix.Dynamics.NormsProps
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Decay of the Fourier coefficients of analytic periodic functions (Section 7.1)

The third "obvious" property after formula (7.1): if
`sup |f| ≤ A` on the strip of width `ρ'`, then `|f_k| ≤ e^{-ρ'|k|} A` and
`‖f‖_ρ ≤ c(ρ' - ρ) A`.

* `integral_shift_of_periodic`: **the shift of the contour** for a `2π`-periodic function
  analytic in the strip `|Im z| < σ`: `∫_0^{2π} f(x) dx = ∫_0^{2π} f(x + iτ) dx`, `|τ| < σ`
  (Cauchy's theorem for the rectangle; the vertical sides cancel by periodicity).
* `fcoeff`: the Fourier coefficient `c_k(F) = (2π)^{-1} ∫_0^{2π} F(x) e^{-ikx} dx`;
  `norm_fcoeff_le`: **`|c_k(F)| ≤ M e^{-σ|k|}`** if `|F| ≤ M` in the strip `|Im z| < σ`.
* `fcoeff2`, `norm_fcoeff2_le`: the same for two angles, `|c_k(F)| ≤ M e^{-σ(|k₁| + |k₂|)}`
  (the shift in each angle and Fubini, `integral_swap_square`).
* `cConst`: `c(r) = Σ_{k ∈ ℤ²} e^{-r|k|}`; `normR_le_cConst`: **`‖f‖_ρ ≤ c(ρ' - ρ) A`** if
  `|f_k(y)| ≤ e^{-ρ'|k|} A`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology
open scoped Real Interval

/-- **The shift of the contour** for a `2π`-periodic function analytic in the strip
`|Im z| < σ`: `∫_0^{2π} f(x) dx = ∫_0^{2π} f(x + iτ) dx` for `|τ| < σ`. -/
theorem integral_shift_of_periodic {f : ℂ → ℂ} {σ τ : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < σ}) (hper : ∀ z, f (z + 2 * π) = f z)
    (hτ : |τ| < σ) :
    ∫ x : ℝ in (0)..(2 * π), f x = ∫ x : ℝ in (0)..(2 * π), f (x + τ * I) := by
  have hsub : [[(0 : ℂ).re, (⟨2 * π, τ⟩ : ℂ).re]] ×ℂ [[(0 : ℂ).im, (⟨2 * π, τ⟩ : ℂ).im]]
      ⊆ {w : ℂ | |w.im| < σ} := by
    intro z hz
    rw [mem_reProdIm] at hz
    have h2 := hz.2
    simp only [Complex.zero_im] at h2
    rw [Set.mem_uIcc] at h2
    have hτ' := abs_lt.mp hτ
    have h3 := neg_abs_le τ
    have h4 := le_abs_self τ
    change |z.im| < σ
    rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 ⟨2 * π, τ⟩
    (hf.mono hsub)
  simp only [Complex.zero_re, Complex.zero_im, ofReal_zero, zero_mul, add_zero, zero_add] at H
  have hv : (∫ y : ℝ in (0)..τ, f (((2 * π : ℝ) : ℂ) + y * I))
      = ∫ y : ℝ in (0)..τ, f (y * I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := hper (y * I)
    rw [add_comm] at this
    simpa using this
  rw [hv] at H
  have H' : (∫ x : ℝ in (0)..(2 * π), f x) - ∫ x : ℝ in (0)..(2 * π), f (x + τ * I) = 0 := by
    have : (∫ x : ℝ in (0)..(2 * π), f x) - (∫ x : ℝ in (0)..(2 * π), f (x + τ * I))
        = ((∫ x : ℝ in (0)..(2 * π), f x) - (∫ x : ℝ in (0)..(2 * π), f (x + τ * I))
          + I • (∫ y : ℝ in (0)..τ, f (y * I))) - I • (∫ y : ℝ in (0)..τ, f (y * I)) := by
      abel
    rw [this]
    convert H using 3
  exact sub_eq_zero.mp H'

/-- The Fourier coefficient `c_k(F) = (2π)^{-1} ∫_0^{2π} F(x) e^{-ikx} dx`. -/
def fcoeff (F : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ x : ℝ in (0)..(2 * π), F x * cexp (-(I * k * x))

theorem norm_cexp_shift (k : ℤ) (x τ : ℝ) :
    ‖cexp (-(I * k * ((x : ℂ) + τ * I)))‖ = Real.exp (k * τ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- **The Fourier coefficients of an analytic periodic function decay exponentially**:
if `F` is `2π`-periodic, analytic in the strip `|Im z| < σ` and `|F| ≤ M` there, then
`|c_k(F)| ≤ M e^{-σ|k|}`. -/
theorem norm_fcoeff_le {F : ℂ → ℂ} {σ M : ℝ} (hσ : 0 < σ)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ}) (hper : ∀ z, F (z + 2 * π) = F z)
    (hM : ∀ w : ℂ, |w.im| < σ → ‖F w‖ ≤ M) (k : ℤ) :
    ‖fcoeff F k‖ ≤ M * Real.exp (-(σ * |(k : ℝ)|)) := by
  set f : ℂ → ℂ := fun z => F z * cexp (-(I * k * z)) with hfdef
  have hfd : DifferentiableOn ℂ f {w : ℂ | |w.im| < σ} :=
    hF.mul (Differentiable.differentiableOn (by fun_prop))
  have hfper : ∀ z, f (z + 2 * π) = f z := fun z => by
    simp only [hfdef, hper]
    congr 1
    have h1 : -(I * k * (z + 2 * π)) = -(I * k * z) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- the bound for every `t ∈ (0, σ)`
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hσ))
  have hbound : ∀ t ∈ Ioo 0 σ, ‖fcoeff F k‖ ≤ M * Real.exp (-(t * |(k : ℝ)|)) := by
    intro t ht
    set τ : ℝ := if 0 ≤ (k : ℝ) then -t else t with hτdef
    have hτ : |τ| < σ := by
      rw [hτdef]
      split_ifs <;> simp [abs_of_pos ht.1, ht.2]
    have hkτ : (k : ℝ) * τ = -(t * |(k : ℝ)|) := by
      rw [hτdef]
      split_ifs with hk
      · rw [abs_of_nonneg hk]
        ring
      · rw [abs_of_neg (not_le.mp hk)]
        ring
    have hsh := integral_shift_of_periodic hfd hfper hτ
    rw [fcoeff, hsh, norm_mul]
    have hint : ‖∫ x : ℝ in (0)..(2 * π), f (x + τ * I)‖
        ≤ M * Real.exp (-(t * |(k : ℝ)|)) * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
      simp only [hfdef]
      rw [norm_mul, norm_cexp_shift, hkτ]
      gcongr
      refine hM _ ?_
      simpa using hτ
    have h2π : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h2π]
    calc (2 * π)⁻¹ * ‖∫ x : ℝ in (0)..(2 * π), f (x + τ * I)‖
        ≤ (2 * π)⁻¹ * (M * Real.exp (-(t * |(k : ℝ)|)) * |2 * π - 0|) := by gcongr
      _ = M * Real.exp (-(t * |(k : ℝ)|)) := by
          rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          field_simp
  -- the limit `t → σ`
  have hc : Continuous fun t : ℝ => M * Real.exp (-(t * |(k : ℝ)|)) := by fun_prop
  have hlim := (hc.tendsto σ).mono_left (nhdsWithin_le_nhds (s := Iio σ))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hσ] with t ht
  exact hbound t ht

/-! ## Two angles -/

/-- Fubini for a continuous function on the square `[0, L]²`. -/
theorem integral_swap_square {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) {L : ℝ}
    (hL : 0 ≤ L) :
    ∫ y in (0)..L, ∫ x in (0)..L, G x y = ∫ x in (0)..L, ∫ y in (0)..L, G x y := by
  simp only [intervalIntegral.integral_of_le hL]
  refine MeasureTheory.integral_integral_swap (f := fun y x => G x y) ?_
  rw [MeasureTheory.Measure.prod_restrict]
  refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (hG.comp continuous_swap).continuousOn

/-- The Fourier coefficient of a function of two angles,
`c_k(F) = (2π)^{-2} ∫_0^{2π} ∫_0^{2π} F(x, y) e^{-i(k₁x + k₂y)} dx dy`. -/
def fcoeff2 (F : ℂ → ℂ → ℂ) (k : ℤ × ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ ^ 2 * ∫ y : ℝ in (0)..(2 * π), ∫ x : ℝ in (0)..(2 * π),
    F x y * cexp (-(I * (k.1 * x + k.2 * y)))

theorem norm_cexp_shift2 (k : ℤ × ℤ) (x y τ₁ τ₂ : ℝ) :
    ‖cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * ((y : ℂ) + τ₂ * I))))‖
      = Real.exp (k.1 * τ₁ + k.2 * τ₂) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem exp_periodic_one (k : ℤ × ℤ) (z w : ℂ) :
    cexp (-(I * (k.1 * (z + 2 * π) + k.2 * w))) = cexp (-(I * (k.1 * z + k.2 * w))) := by
  have h1 : -(I * (k.1 * (z + 2 * π) + k.2 * w))
      = -(I * (k.1 * z + k.2 * w)) + ((-k.1 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_periodic_two (k : ℤ × ℤ) (z w : ℂ) :
    cexp (-(I * (k.1 * z + k.2 * (w + 2 * π)))) = cexp (-(I * (k.1 * z + k.2 * w))) := by
  have h1 : -(I * (k.1 * z + k.2 * (w + 2 * π)))
      = -(I * (k.1 * z + k.2 * w)) + ((-k.2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `τ = ∓t` with `k τ = -t|k|`. -/
theorem exists_shift {t σ : ℝ} (ht : t ∈ Ioo 0 σ) (k : ℤ) :
    ∃ τ : ℝ, |τ| < σ ∧ (k : ℝ) * τ = -(t * |(k : ℝ)|) := by
  rcases le_or_gt 0 (k : ℝ) with hk | hk
  · refine ⟨-t, by simp [abs_of_pos ht.1, ht.2], ?_⟩
    rw [abs_of_nonneg hk]
    ring
  · refine ⟨t, by simp [abs_of_pos ht.1, ht.2], ?_⟩
    rw [abs_of_neg hk]
    ring

/-- **The Fourier coefficients of an analytic function of two angles decay exponentially**
(Section 7.1): if `F` is `2π`-periodic in each angle, analytic in each angle and continuous in the
product of the strips `|Im w_i| < σ`, and `|F| ≤ M` there, then `|c_k(F)| ≤ M e^{-σ|k|}` with
`|k| = |k₁| + |k₂|`. -/
theorem norm_fcoeff2_le {F : ℂ → ℂ → ℂ} {σ M : ℝ} (hσ : 0 < σ)
    (hF1 : ∀ w₂ : ℂ, |w₂.im| < σ →
      DifferentiableOn ℂ (fun w₁ => F w₁ w₂) {w : ℂ | |w.im| < σ})
    (hF2 : ∀ w₁ : ℂ, |w₁.im| < σ →
      DifferentiableOn ℂ (fun w₂ => F w₁ w₂) {w : ℂ | |w.im| < σ})
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2)
      ({w : ℂ | |w.im| < σ} ×ˢ {w : ℂ | |w.im| < σ}))
    (hper1 : ∀ w₁ w₂, F (w₁ + 2 * π) w₂ = F w₁ w₂)
    (hper2 : ∀ w₁ w₂, F w₁ (w₂ + 2 * π) = F w₁ w₂)
    (hM : ∀ w₁ w₂ : ℂ, |w₁.im| < σ → |w₂.im| < σ → ‖F w₁ w₂‖ ≤ M) (k : ℤ × ℤ) :
    ‖fcoeff2 F k‖ ≤ M * Real.exp (-(σ * kabs k)) := by
  have hσ' : |(0 : ℝ)| < σ := by simpa using hσ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 (by simpa using hσ) (by simpa using hσ))
  have hbound : ∀ t ∈ Ioo 0 σ, ‖fcoeff2 F k‖ ≤ M * Real.exp (-(t * kabs k)) := by
    intro t ht
    obtain ⟨τ₁, hτ₁, hk₁⟩ := exists_shift ht k.1
    obtain ⟨τ₂, hτ₂, hk₂⟩ := exists_shift ht k.2
    have him1 : ∀ x : ℝ, |(((x : ℂ) + τ₁ * I)).im| < σ := fun x => by simpa using hτ₁
    have him2 : ∀ y : ℝ, |(((y : ℂ) + τ₂ * I)).im| < σ := fun y => by simpa using hτ₂
    have himR : ∀ y : ℝ, |((y : ℂ)).im| < σ := fun y => by simpa using hσ
    -- step 1: the shift in the first angle for every real `y`
    have step1 : ∀ y : ℝ,
        ∫ x : ℝ in (0)..(2 * π), F x y * cexp (-(I * (k.1 * x + k.2 * y)))
          = ∫ x : ℝ in (0)..(2 * π), F (x + τ₁ * I) y
              * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * y))) := by
      intro y
      refine integral_shift_of_periodic
        (f := fun w => F w y * cexp (-(I * (k.1 * w + k.2 * y)))) ?_ ?_ hτ₁
      · exact (hF1 y (himR y)).mul (Differentiable.differentiableOn (by fun_prop))
      · intro z
        simp only [hper1, exp_periodic_one]
    -- step 2: Fubini
    have hc2 : Continuous (Function.uncurry fun x y : ℝ => F (x + τ₁ * I) y
        * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * y)))) := by
      have h1 : Continuous fun p : ℝ × ℝ => F (p.1 + τ₁ * I) p.2 := by
        have hm : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) + τ₁ * I, (p.2 : ℂ)) := by fun_prop
        exact hcont.comp_continuous hm fun p => ⟨him1 p.1, himR p.2⟩
      exact h1.mul (by fun_prop)
    have step2 := integral_swap_square hc2 (L := 2 * π) (by positivity)
    -- step 3: the shift in the second angle for every real `x`
    have step3 : ∀ x : ℝ,
        ∫ y : ℝ in (0)..(2 * π), F (x + τ₁ * I) y
            * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * y)))
          = ∫ y : ℝ in (0)..(2 * π), F (x + τ₁ * I) (y + τ₂ * I)
              * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * ((y : ℂ) + τ₂ * I)))) := by
      intro x
      refine integral_shift_of_periodic
        (f := fun w => F (x + τ₁ * I) w * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * w))))
        ?_ ?_ hτ₂
      · exact (hF2 _ (him1 x)).mul (Differentiable.differentiableOn (by fun_prop))
      · intro z
        simp only [hper2, exp_periodic_two]
    -- step 4: the bound
    have hb : ∀ x y : ℝ, ‖F (x + τ₁ * I) (y + τ₂ * I)
        * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * ((y : ℂ) + τ₂ * I))))‖
          ≤ M * Real.exp (-(t * kabs k)) := fun x y => by
      rw [norm_mul, norm_cexp_shift2, hk₁, hk₂]
      have he : -(t * |(k.1 : ℝ)|) + -(t * |(k.2 : ℝ)|) = -(t * kabs k) := by
        rw [kabs]
        ring
      rw [he]
      gcongr
      exact hM _ _ (him1 x) (him2 y)
    rw [fcoeff2, intervalIntegral.integral_congr fun y _ => step1 y, step2,
      intervalIntegral.integral_congr fun x _ => step3 x, norm_mul]
    have hinner : ∀ x : ℝ, ‖∫ y : ℝ in (0)..(2 * π), F (x + τ₁ * I) (y + τ₂ * I)
        * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * ((y : ℂ) + τ₂ * I))))‖
          ≤ M * Real.exp (-(t * kabs k)) * |2 * π - 0| := fun x =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hb x y
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * π) fun x _ => hinner x
    have h2π : ‖(2 * π : ℂ)⁻¹ ^ 2‖ = ((2 * π)⁻¹) ^ 2 := by
      rw [norm_pow, norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2π]
    have hpos : (0 : ℝ) < 2 * π := by positivity
    calc ((2 * π)⁻¹) ^ 2 * ‖∫ x : ℝ in (0)..(2 * π), ∫ y : ℝ in (0)..(2 * π),
          F (x + τ₁ * I) (y + τ₂ * I)
            * cexp (-(I * (k.1 * ((x : ℂ) + τ₁ * I) + k.2 * ((y : ℂ) + τ₂ * I))))‖
        ≤ ((2 * π)⁻¹) ^ 2 * (M * Real.exp (-(t * kabs k)) * |2 * π - 0| * |2 * π - 0|) := by
          gcongr
      _ = M * Real.exp (-(t * kabs k)) := by
          rw [sub_zero, abs_of_pos hpos]
          field_simp
  -- the limit `t → σ`
  have hc : Continuous fun t : ℝ => M * Real.exp (-(t * kabs k)) := by fun_prop
  have hlim := (hc.tendsto σ).mono_left (nhdsWithin_le_nhds (s := Iio σ))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hσ] with t ht
  exact hbound t ht

/-! ## The constant `c(r)` and the norm of a family with exponentially decaying modes -/

theorem summable_exp_abs_int {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℤ => Real.exp (-(r * |(n : ℝ)|)) := by
  have hg : Summable fun n : ℕ => Real.exp (-r) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have he : ∀ n : ℕ, Real.exp (-r) ^ n = Real.exp (-(r * |((n : ℤ) : ℝ)|)) := fun n => by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr he
  · refine hg.congr fun n => ?_
    rw [he n]
    congr 2
    push_cast
    rw [abs_neg]

/-- `c(r) = Σ_{k ∈ ℤ²} e^{-r|k|}` (Section 7.1). -/
def cConst (r : ℝ) : ℝ := ∑' k : ℤ × ℤ, Real.exp (-(r * kabs k))

theorem summable_exp_kabs {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℤ × ℤ => Real.exp (-(r * kabs k)) := by
  have h := (summable_exp_abs_int hr).mul_of_nonneg (summable_exp_abs_int hr)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine h.congr fun k => ?_
  rw [← Real.exp_add, kabs]
  congr 1
  ring

/-- **`‖f‖_ρ ≤ c(ρ' - ρ) A`** (Section 7.1): if the modes of `f` are continuous and
`|f_k(y)| ≤ e^{-ρ'|k|} A` on the segment, `ρ' > ρ`, then `‖f‖_ρ` is finite and at most
`c(ρ' - ρ) A`. With `norm_fcoeff2_le` this is the third property after formula (7.1). -/
theorem normR_le_cConst {ρ ρ' yS A : ℝ} (hρ : ρ < ρ') (hyS : 0 ≤ yS)
    {f : ℤ × ℤ → ℝ → ℂ} (hc : ∀ k, Continuous (f k))
    (hf : ∀ k, ∀ y ∈ Icc (-yS) yS, ‖f k y‖ ≤ Real.exp (-(ρ' * kabs k)) * A) :
    FinNorm ρ yS f ∧ normR ρ yS f ≤ cConst (ρ' - ρ) * A := by
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hf 0 0 ⟨by linarith, hyS⟩)
    have he : 0 < Real.exp (-(ρ' * kabs 0)) := Real.exp_pos _
    exact nonneg_of_mul_nonneg_right (by linarith) he
  have hsup : ∀ k, supY yS (f k) ≤ Real.exp (-(ρ' * kabs k)) * A := fun k =>
    supY_le hyS fun y hy => hf k y hy
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS (f k)
      ≤ Real.exp (-((ρ' - ρ) * kabs k)) * A := fun k => by
    calc Real.exp (ρ * kabs k) * supY yS (f k)
        ≤ Real.exp (ρ * kabs k) * (Real.exp (-(ρ' * kabs k)) * A) := by
          gcongr
          exact hsup k
      _ = Real.exp (-((ρ' - ρ) * kabs k)) * A := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hs : Summable fun k => Real.exp (-((ρ' - ρ) * kabs k)) * A :=
    (summable_exp_kabs (by linarith)).mul_right A
  have hnn : ∀ k, 0 ≤ Real.exp (ρ * kabs k) * supY yS (f k) := fun k =>
    mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hc k))
  have hsP : Summable fun k => Real.exp (ρ * kabs k) * supY yS (f k) :=
    hs.of_nonneg_of_le hnn hle
  refine ⟨⟨hc, hsP⟩, ?_⟩
  calc normR ρ yS f ≤ ∑' k, Real.exp (-((ρ' - ρ) * kabs k)) * A := hsP.tsum_le_tsum hle hs
    _ = cConst (ρ' - ρ) * A := by rw [cConst, tsum_mul_right]

end Separatrix.Dynamics
