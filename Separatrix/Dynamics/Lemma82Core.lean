module

public import Separatrix.Dynamics.Lemma82Modes
public import Separatrix.Dynamics.Lemma81Item4
public import Separatrix.Dynamics.Section9
public import Separatrix.Dynamics.Theorem1

/-!
# Lemma 8.2: the estimates for a given change of the angle

Items 3 and 4 of Lemma 8.2 and formula (8.10) for a given solution of (E1)
and a given `OneAngle` (Lemma 7.2 for one angle).

* `Xh`, `Uh`: the quantities `𝒳_h = i h² e^{a/h} Ξ₁(0)`, `U_h(zg) = -∂²_θ 𝒟(0, 0)/(2 L_h)`
  (formula (8.7)).
* `norm_fcoeff_XiD_le`: `|Ξ_n(y)| ≤ C h^{-2} e^{-r|n|/4} e^{-(|n| y_* - n y)/h}` (Lemma 8.1(3) in
  the straightened angle).
* `norm_fcoeff_XiD_sub_le`: the Fourier coefficients of `Ξ(y, ·)` and of `∂_u 𝒟(iy, ·)` differ by
  `O(h/δ(y)) sup |∂_u 𝒟|`.
* `Xh_via_D`: **formula (8.10)**, `𝒳_h = i e^x (h² ∂_u 𝒟(i(a - xh), ·))^{[1]} + O(1/x)`. The proof
  differs from the paper: instead of deforming the contour of integration in the straightened
  angle, the two functions are compared on the real circle.
* `fourier_tail_le`: the harmonics `|k| ≥ 2` of `Ξ(0, ·)` contribute `O(h^{-2} e^{-2a/h})`.
* `exists_zero_XiD`: the point `β₀` with `a(0, β₀) = 0`, `Ξ(0, β₀) = 0`.
* `norm_Uh_sub_Xh_le`: **Lemma 8.2, item 4**, `|U_h - 𝒳_h| ≤ C h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `𝒳_h = i h² e^{a/h} Ξ₁(0)` (formula (8.7)). -/
def Xh (g : TrigPoly) (h : ℝ) (z : ℂ) (a : ℝ → ℂ → ℂ) : ℂ :=
  I * (h : ℂ) ^ 2 * (Real.exp (aSing / h) : ℂ) * fcoeff (XiD g h z a 0) 1

/-- **The normalized fast entry** `U_h(zg) = -∂²_θ 𝒟(0, 0)/(2 L_h)`, `L_h = h^{-1} e^{-a/h}`
(formula (8.7)). -/
def Uh (g : TrigPoly) (h : ℝ) (z : ℂ) : ℂ :=
  -deriv (fun θ => partTh (DS g h z) (0, θ)) 0 / (2 * (Lh h : ℂ))

/-- If `|F(x) - G(x)| ≤ M` for real `x`, then the Fourier coefficients differ by at most `M`. -/
theorem norm_fcoeff_sub_le {F G : ℂ → ℂ} {M : ℝ} (hF : Continuous fun x : ℝ => F x)
    (hG : Continuous fun x : ℝ => G x) (hM : ∀ x : ℝ, ‖F x - G x‖ ≤ M) (k : ℤ) :
    ‖fcoeff F k - fcoeff G k‖ ≤ M := by
  unfold fcoeff
  have hc : Continuous fun x : ℝ => cexp (-(I * k * x)) := by fun_prop
  have h1 : Continuous fun x : ℝ => F x * cexp (-(I * k * x)) := hF.mul hc
  have h2 : Continuous fun x : ℝ => G x * cexp (-(I * k * x)) := hG.mul hc
  rw [← mul_sub, ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _)]
  have h3 : ‖∫ x : ℝ in (0)..(2 * π), (F x * cexp (-(I * k * x)) - G x * cexp (-(I * k * x)))‖
      ≤ M * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    have h4 : ‖cexp (-(I * k * x))‖ = 1 := by
      rw [show -(I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [← sub_mul, norm_mul, h4, mul_one]
    exact hM x
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h5 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv]
    congr 1
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
  rw [norm_mul, h5]
  rw [sub_zero, abs_of_pos hpi] at h3
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

/-- `|c_k(F)| ≤ M` if `|F(x)| ≤ M` for real `x`. -/
theorem norm_fcoeff_le_of_real {F : ℂ → ℂ} {M : ℝ} (hF : Continuous fun x : ℝ => F x)
    (hM : ∀ x : ℝ, ‖F x‖ ≤ M) (k : ℤ) : ‖fcoeff F k‖ ≤ M := by
  have h0 : fcoeff (fun _ => (0 : ℂ)) k = 0 := by simp [fcoeff]
  have h1 := norm_fcoeff_sub_le (G := fun _ => (0 : ℂ)) hF continuous_const
    (fun x => by rw [sub_zero]; exact hM x) k
  rwa [h0, sub_zero] at h1

/-- **The tail of a Fourier series**: if `F` is holomorphic, bounded and `2π`-periodic on
`|Im w| < s`, `c_0(F) = 0` and `|c_k(F)| ≤ M e^{-m|k|} e^{-|k| D}`, `D ≥ 0`, then for
`|Im b| < r₁ < min(m, s)` the harmonics `|k| ≥ 2` contribute at most `M c₁(m - r₁) e^{-2D}`. -/
theorem fourier_tail_le {F : ℂ → ℂ} {s M₀ M m D r₁ : ℝ} (hs : 0 < s)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < s})
    (hper : ∀ w : ℂ, |w.im| < s → F (w + 2 * π) = F w)
    (hbd : ∀ w : ℂ, |w.im| < s → ‖F w‖ ≤ M₀) (h0 : fcoeff F 0 = 0)
    (hc : ∀ k : ℤ, ‖fcoeff F k‖ ≤ M * Real.exp (-(m * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * D)))
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hr₁ : r₁ < m) (hr₁s : r₁ < s) (hr₁0 : 0 < r₁)
    {b : ℂ} (hb : |b.im| < r₁) :
    ‖F b - fcoeff F 1 * cexp (I * b) - fcoeff F (-1) * cexp (-(I * b))‖
      ≤ M * cConst1 (m - r₁) * Real.exp (-(2 * D)) := by
  have hterm : ∀ k : ℤ, ‖fcoeff F k * cexp (k * b * I)‖
      ≤ M * Real.exp (-((m - r₁) * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * D)) := by
    intro k
    rw [norm_mul, Complex.norm_exp]
    have h1 : ((k : ℂ) * b * I).re = -((k : ℝ) * b.im) := by simp [Complex.mul_re, Complex.mul_im]
    have h2 : -((k : ℝ) * b.im) ≤ |(k : ℝ)| * r₁ := by
      calc -((k : ℝ) * b.im) ≤ |(k : ℝ) * b.im| := neg_le_abs _
        _ = |(k : ℝ)| * |b.im| := abs_mul _ _
        _ ≤ |(k : ℝ)| * r₁ := by gcongr
    rw [h1]
    calc ‖fcoeff F k‖ * Real.exp (-((k : ℝ) * b.im))
        ≤ M * Real.exp (-(m * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * D))
          * Real.exp (|(k : ℝ)| * r₁) := by
          gcongr
          exact hc k
      _ = M * Real.exp (-((m - r₁) * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * D)) := by
          rw [show -((m - r₁) * |(k : ℝ)|) = -(m * |(k : ℝ)|) + |(k : ℝ)| * r₁ by ring,
            Real.exp_add]
          ring
  have hsum := summable_exp_abs_int (r := m - r₁) (by linarith)
  have hf : Summable fun k : ℤ => fcoeff F k * cexp (k * b * I) := by
    refine Summable.of_norm_bounded (hsum.mul_left M) fun k => (hterm k).trans ?_
    have h1 : Real.exp (-(|(k : ℝ)| * D)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg (abs_nonneg (k : ℝ)) hD
      linarith)
    exact mul_le_of_le_one_right (by positivity) h1
  have hS := hf.hasSum
  rw [← eq_tsum_fcoeff_strip hs hF hper hbd hr₁s hr₁0 hb] at hS
  have h1 := hasSum_ite_sub_hasSum (hasSum_ite_sub_hasSum hS (1 : ℤ)) (-1 : ℤ)
  have e : F b - fcoeff F ((1 : ℤ)) * cexp (((1 : ℤ) : ℂ) * b * I)
      - (if (-1 : ℤ) = 1 then 0 else fcoeff F (-1) * cexp (((-1 : ℤ) : ℂ) * b * I))
      = F b - fcoeff F 1 * cexp (I * b) - fcoeff F (-1) * cexp (-(I * b)) := by
    have e1 : ((1 : ℤ) : ℂ) * b * I = I * b := by
      push_cast
      ring
    have e2 : ((-1 : ℤ) : ℂ) * b * I = -(I * b) := by
      push_cast
      ring
    rw [ite_eq_right (by norm_num), e1, e2]
  rw [e] at h1
  have h2 := (hsum.mul_left (M * Real.exp (-(2 * D)))).hasSum
  have h3 := h1.norm_le_of_bounded h2 fun k => ?_
  · refine h3.trans (le_of_eq ?_)
    rw [tsum_mul_left, cConst1]
    ring
  · split_ifs with hk1 hk2
    · rw [norm_zero]
      positivity
    · rw [norm_zero]
      positivity
    · by_cases hk0 : k = 0
      · rw [hk0, h0, zero_mul, norm_zero]
        positivity
      have hk : (2 : ℝ) ≤ |(k : ℝ)| := by
        have : (2 : ℤ) ≤ |k| := by
          rcases le_or_gt 0 k with h4 | h4
          · rw [abs_of_nonneg h4]
            omega
          · rw [abs_of_neg h4]
            omega
        exact_mod_cast this
      refine (hterm k).trans ?_
      have h4 : Real.exp (-(|(k : ℝ)| * D)) ≤ Real.exp (-(2 * D)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hk hD
        linarith
      calc M * Real.exp (-((m - r₁) * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * D))
          ≤ M * Real.exp (-((m - r₁) * |(k : ℝ)|)) * Real.exp (-(2 * D)) := by gcongr
        _ = M * Real.exp (-(2 * D)) * Real.exp (-((m - r₁) * |(k : ℝ)|)) := by ring

section

variable {g : TrigPoly} {h : ℝ} {z : ℂ} {yS r r' K : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
  {R₀ σ ϱ₁ ϱ₂ κ₁ C_E : ℝ}

/-- `∂_u 𝒟(iy, ·)` is holomorphic on the strip `|Im θ| < σ`. -/
theorem partU_DS_holo (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂)
    (hz1 : ‖z‖ < R₀ + 1) {y : ℝ} (hy : |y| < aSing - κ₁ * h) :
    DifferentiableOn ℂ (fun θ => partU (DS g h z) ((y : ℂ) * I, θ)) {θ : ℂ | |θ.im| < σ} := by
  intro θ hθ
  have h1 := (analyticAt_DS hT hϱ₂ hz1 hy hθ).fderiv.differentiableAt
  exact (DifferentiableAt.comp (g := partU (DS g h z))
    (f := fun θ : ℂ => (((y : ℂ) * I, θ) : ℂ × ℂ)) θ (h1.clm_apply (differentiableAt_const _))
    ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt

/-- **Lemma 8.1, item 3, in the straightened angle**: if `|∂_u 𝒟(iy₁, θ)| ≤ B` for
`|y₁| ≤ y_*`, `|Im θ| < r'`, then `|Ξ_n(y)| ≤ (9/4) B e^{-r|n|/4} e^{-(|n| y_* - n y)/h}`. -/
theorem norm_fcoeff_XiD_le (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' < σ)
    (hr : 0 < r) {B : ℝ} (hB : ∀ y ∈ Icc (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B) (n : ℤ) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) :
    ‖fcoeff (XiD g h z a y) n‖ ≤ 9 / 4 * B * Real.exp (-(r / 4 * |(n : ℝ)|))
      * Real.exp (-((|(n : ℝ)| * yS - n * y) / h)) := by
  have hy' := Ioo_subset_Icc_self hy
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y hy' 0 (by
    have h1 := hA.mem y hy' 0 (by simpa using hr)
    simpa using lt_of_le_of_lt (abs_nonneg _) h1))
  refine le_of_transport_bound hh hy fun y₁ hy₁ => ?_
  have hy₁' := Ioo_subset_Icc_self hy₁
  have h1 := (fcoeff_XiD_transport hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr n hy).1
  have h2 := (fcoeff_XiD_transport hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr n hy₁).1
  have h3 := transport_two_points h1 h2
  obtain ⟨-, hXd, hXp⟩ := XiD_holo hA hT hϱ₂ hz1 hySlt hr'.le hy₁'
  have h4 : ‖fcoeff (XiD g h z a y₁) n‖ ≤ 9 / 4 * B * Real.exp (-(r / 2 * |(n : ℝ)|)) := by
    refine norm_fcoeff_le_strip (by positivity : 0 < r / 2)
      (hXd.mono fun w (hw : |w.im| < r / 2) => (by
        change |w.im| < r
        linarith)) (fun w hw => hXp w (by linarith)) (fun w hw => ?_) n
    refine (norm_XiD_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr'.le hr hy₁' hw).trans ?_
    gcongr
    exact hB y₁ hy₁' _ (hA.mem y₁ hy₁' w (by linarith))
  have h5 : |((n : ℝ) / h)| * (‖W₀ y‖ + ‖W₀ y₁‖) ≤ r / 4 * |(n : ℝ)| := by
    rw [abs_div, abs_of_pos hh]
    have h6 := hA.W0_bound y hy'
    have h7 := hA.W0_bound y₁ hy₁'
    calc |(n : ℝ)| / h * (‖W₀ y‖ + ‖W₀ y₁‖) ≤ |(n : ℝ)| / h * (r / 4 * h) := by
          gcongr
          linarith
      _ = r / 4 * |(n : ℝ)| := by field_simp
  calc ‖fcoeff (XiD g h z a y) n‖
      ≤ 9 / 4 * B * Real.exp (-(r / 2 * |(n : ℝ)|))
          * Real.exp (n / h * (y - y₁) + r / 4 * |(n : ℝ)|) := by
        refine h3.trans (mul_le_mul h4 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (by positivity))
    _ = 9 / 4 * B * Real.exp (-(r / 4 * |(n : ℝ)|)) * Real.exp (n / h * (y - y₁)) := by
        rw [Real.exp_add, show -(r / 2 * |(n : ℝ)|)
          = -(r / 4 * |(n : ℝ)|) + -(r / 4 * |(n : ℝ)|) by ring, Real.exp_add,
          Real.exp_neg (r / 4 * |(n : ℝ)|)]
        field_simp

/-- **The comparison on the real circle**: the Fourier coefficients of `Ξ(y, ·)` and of
`∂_u 𝒟(iy, ·)` differ by at most `K (1 + 14/r) (h/δ(y)) sup |∂_u 𝒟(iy, ·)|`. -/
theorem norm_fcoeff_XiD_sub_le (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' ≤ σ)
    (hr : 0 < r) (hrσ : r ≤ σ) (hK : 0 ≤ K) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {B : ℝ}
    (hB : ∀ θ : ℂ, |θ.im| < r / 2 → ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B) (n : ℤ) :
    ‖fcoeff (XiD g h z a y) n - fcoeff (fun θ => partU (DS g h z) ((y : ℂ) * I, θ)) n‖
      ≤ K * (1 + 14 / r) * (h / dlt aSing y) * B := by
  have hyabs : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hδ : 0 < dlt aSing y := by
    unfold dlt
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simpa using hr))
  have hq : 0 ≤ h / dlt aSing y := by positivity
  have hreal : ∀ x : ℝ, |((x : ℂ)).im| < r := fun x => by simpa using hr
  have hGd := partU_DS_holo hT hϱ₂ hz1 hyabs
  have hXd := (XiD_holo hA hT hϱ₂ hz1 hySlt hr' hy).2.1
  refine norm_fcoeff_sub_le (hXd.continuousOn.comp_continuous continuous_ofReal hreal)
    (hGd.continuousOn.comp_continuous continuous_ofReal fun x => by
      change |((x : ℂ)).im| < σ
      linarith [hreal x]) (fun x => ?_) n
  have hx := hreal x
  have hx2 : |((x : ℂ)).im| < r / 2 := by simpa using hr
  rw [XiD_eq hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hy hx]
  obtain ⟨E, hE⟩ : ∃ e, e = Ebar (TSol g h) z ((y : ℂ) * I) (a y x) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ e, e = deriv (a y) x := ⟨_, rfl⟩
  have hE1 : ‖E‖ ≤ K * (h / dlt aSing y) := hE ▸ hA.E_K y hy _ (hA.mem y hy x hx)
  have hE2 : ‖E‖ ≤ 1 / 2 := hE ▸ hA.E_bound y hy _ (hA.mem y hy x hx)
  have hd1 : ‖d - 1‖ ≤ 4 * K / r * (h / dlt aSing y) :=
    hd ▸ (norm_deriv_a_sub_one_le hA hr hy hx2).1
  have hnear : ‖a y x - x‖ ≤ r / 8 := hA.near y hy x hx
  have hax : |(a y x).im| < r / 2 - r / 4 := by
    have h1 := (Complex.abs_im_le_norm (a y x - x)).trans hnear
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    linarith
  have hxx : |((x : ℂ)).im| < r / 2 - r / 4 := by
    rw [Complex.ofReal_im, abs_zero]
    linarith
  have hG1 : ‖partU (DS g h z) ((y : ℂ) * I, a y x)‖ ≤ B := hB _ (by linarith)
  have hG2 := norm_sub_le_strip (f := fun θ => partU (DS g h z) ((y : ℂ) * I, θ)) (ρ := r / 2)
    (ς := r / 4) (ε := B) (by positivity)
    (hGd.mono fun w (hw : |w.im| < r / 2) => (by
      change |w.im| < σ
      linarith)) hB hxx hax
  rw [← hE, ← hd]
  have e : (1 + E) * d * partU (DS g h z) ((y : ℂ) * I, a y x)
        - partU (DS g h z) ((y : ℂ) * I, (x : ℂ))
      = (E + (1 + E) * (d - 1)) * partU (DS g h z) ((y : ℂ) * I, a y x)
        + (partU (DS g h z) ((y : ℂ) * I, a y x) - partU (DS g h z) ((y : ℂ) * I, (x : ℂ))) := by
    ring
  rw [e]
  have h1E : ‖1 + E‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by
    rw [norm_one]
    linarith)
  have h2 : ‖E + (1 + E) * (d - 1)‖ ≤ K * (1 + 6 / r) * (h / dlt aSing y) := by
    calc ‖E + (1 + E) * (d - 1)‖ ≤ ‖E‖ + ‖1 + E‖ * ‖d - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ K * (h / dlt aSing y) + 3 / 2 * (4 * K / r * (h / dlt aSing y)) := by gcongr
      _ = K * (1 + 6 / r) * (h / dlt aSing y) := by ring
  have h3 : B / (r / 4 / 2) * ‖a y x - x‖ ≤ K * (8 / r) * (h / dlt aSing y) * B := by
    calc B / (r / 4 / 2) * ‖a y x - x‖
        ≤ B / (r / 4 / 2) * (K * (h / dlt aSing y)) := by
          gcongr
          exact hA.near_K y hy x hx
      _ = K * (8 / r) * (h / dlt aSing y) * B := by
          field_simp
          ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc ‖E + (1 + E) * (d - 1)‖ * ‖partU (DS g h z) ((y : ℂ) * I, a y x)‖ + _
      ≤ K * (1 + 6 / r) * (h / dlt aSing y) * B + K * (8 / r) * (h / dlt aSing y) * B :=
        add_le_add (mul_le_mul h2 hG1 (norm_nonneg _) (by positivity)) (hG2.trans h3)
    _ = K * (1 + 14 / r) * (h / dlt aSing y) * B := by ring

/-- **Formula (8.10)**: if `|∂_u 𝒟(iy, θ)| ≤ B h^{-2} e^{-x}` at `y = a - xh ≥ 0` for
`|Im θ| < r/2`, then `|𝒳_h - i e^x (h² ∂_u 𝒟(iy, ·))^{[1]}| ≤ B K (11/2 + 14/r)/x`. -/
theorem Xh_via_D (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' < σ)
    (hr : 0 < r) (hrσ : r ≤ σ) (hK : 0 ≤ K) {x B : ℝ} (hx0 : 0 < x) (hKx : K ≤ x)
    (hxa : x * h ≤ aSing) (hy : aSing - x * h ∈ Ioo (-yS) yS)
    (hB : ∀ θ : ℂ, |θ.im| < r / 2 →
      ‖partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)‖ ≤ B / h ^ 2 * Real.exp (-x)) :
    ‖Xh g h z a - I * (Real.exp x : ℂ)
        * fcoeff (fun θ => (h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) 1‖
      ≤ B * K * (11 / 2 + 14 / r) / x := by
  obtain ⟨y, hyx⟩ : ∃ y : ℝ, y = aSing - x * h := ⟨_, rfl⟩
  rw [← hyx] at hy hB ⊢
  have hy0 : 0 ≤ y := by linarith
  have hδ : dlt aSing y = x * h := by
    unfold dlt
    rw [abs_of_nonneg hy0]
    linarith
  have hqx : h / dlt aSing y = 1 / x := by
    rw [hδ]
    field_simp
  have hy' := Ioo_subset_Icc_self hy
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hB0 : 0 ≤ B / h ^ 2 * Real.exp (-x) := (norm_nonneg _).trans (hB 0 (by simpa using hr))
  -- the mode of `Ξ` at `y`
  have h1 := (fcoeff_XiD_transport hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr 1 hy).1
  have hsub := norm_fcoeff_XiD_sub_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr'.le hr hrσ hK hy' hB 1
  have hreal : ∀ x : ℝ, |((x : ℂ)).im| < r := fun x => by simpa using hr
  have hXd := (XiD_holo hA hT hϱ₂ hz1 hySlt hr'.le hy').2.1
  have hΞ : ‖fcoeff (XiD g h z a y) 1‖ ≤ 9 / 4 * (B / h ^ 2 * Real.exp (-x)) := by
    refine norm_fcoeff_le_of_real (hXd.continuousOn.comp_continuous continuous_ofReal hreal)
      (fun t => ?_) 1
    refine (norm_XiD_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr'.le hr hy' (b := (t : ℂ))
      (by simpa using hr)).trans ?_
    gcongr
    refine hB _ ?_
    have h2 := (Complex.abs_im_le_norm (a y t - t)).trans (hA.near y hy' t (hreal t))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    linarith
  obtain ⟨G, hG⟩ : ∃ G, G = fcoeff (fun θ => partU (DS g h z) ((y : ℂ) * I, θ)) 1 := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X, X = fcoeff (XiD g h z a y) 1 := ⟨_, rfl⟩
  have hfc : fcoeff (fun θ => (h : ℂ) ^ 2 * partU (DS g h z) ((y : ℂ) * I, θ)) 1
      = (h : ℂ) ^ 2 * G := by
    rw [hG]
    exact fcoeff_const_mul _ _ 1
  rw [← hG, ← hX1, hqx] at hsub
  rw [← hX1] at hΞ h1
  rw [hfc]
  -- `W₀(y)/h`
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = I * W₀ y / h := ⟨_, rfl⟩
  have hwn : ‖w‖ ≤ K / x := by
    have h2 := hA.W0_K y hy'
    rw [hqx] at h2
    rw [hw, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hh.le, div_le_iff₀ hh]
    calc ‖W₀ y‖ ≤ K * (1 / x) * h := h2
      _ = K / x * h := by ring
  have hw1 : ‖w‖ ≤ 1 := hwn.trans ((div_le_one hx0).mpr hKx)
  have hexp := Complex.norm_exp_sub_one_le hw1
  -- `𝒳_h = i e^x e^{iW₀/h} h² Ξ₁(y)`
  have hX : Xh g h z a = I * (Real.exp x : ℂ) * ((h : ℂ) ^ 2 * X1 * cexp w) := by
    unfold Xh
    rw [h1]
    have e1 : (Real.exp (aSing / h) : ℂ) = (Real.exp x : ℂ)
        * (cexp (((((1 : ℤ) : ℝ) / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)) * cexp w) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hw, hyx]
      push_cast
      field_simp
      ring
    rw [e1]
    ring
  have hfin : Xh g h z a - I * (Real.exp x : ℂ) * ((h : ℂ) ^ 2 * G)
      = I * (Real.exp x : ℂ) * (h : ℂ) ^ 2 * (X1 * (cexp w - 1) + (X1 - G)) := by
    rw [hX]
    ring
  rw [hfin, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos x).le, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  have h6 : ‖X1 * (cexp w - 1) + (X1 - G)‖ ≤ 9 / 4 * (B / h ^ 2 * Real.exp (-x)) * (2 * (K / x))
      + K * (1 + 14 / r) * (1 / x) * (B / h ^ 2 * Real.exp (-x)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hsub)
    rw [norm_mul]
    exact mul_le_mul hΞ (hexp.trans (by linarith)) (norm_nonneg _) (by positivity)
  calc Real.exp x * h ^ 2 * ‖X1 * (cexp w - 1) + (X1 - G)‖
      ≤ Real.exp x * h ^ 2 * (9 / 4 * (B / h ^ 2 * Real.exp (-x)) * (2 * (K / x))
      + K * (1 + 14 / r) * (1 / x) * (B / h ^ 2 * Real.exp (-x))) := by gcongr
    _ = B * K * (11 / 2 + 14 / r) / x := by
        rw [Real.exp_neg]
        field_simp
        ring

/-- **The zero of `Ξ(0, ·)`** (Step 4 of the proof of Lemma 8.2): since `∂_u 𝒟(0, 0) = 0`, the
point `β₀` with `a(0, β₀) = 0` satisfies `Ξ(0, β₀) = 0` and
`∂_b Ξ(0, β₀) = Q ∂_θ ∂_u 𝒟(0, 0)`, `Q = (1 + E(0, 0)) (∂_b a(0, β₀))² = 1 + O(h)`; also
`|β₀|, |E(0, 0)| ≤ K h`. -/
theorem exists_zero_XiD (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' < σ)
    (hr : 0 < r) (hK : 0 ≤ K) (hyS : 0 < yS) (h85z : partU (DS g h z) (0, 0) = 0) :
    ‖Eu (TSol g h) 0 0 z‖ ≤ K * h ∧ ∃ β₀ Q : ℂ, |β₀.im| ≤ r / 24 ∧ ‖β₀‖ ≤ K * h ∧ Q ≠ 0 ∧
      ‖Q⁻¹ - 1‖ ≤ K * (18 + 80 / r) * h ∧ XiD g h z a 0 β₀ = 0 ∧
      HasDerivAt (XiD g h z a 0) (Q * deriv (fun θ => partU (DS g h z) (0, θ)) 0) β₀ := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have h0I : (0 : ℝ) ∈ Icc (-yS) yS := ⟨by linarith, hyS.le⟩
  have hd0 : dlt aSing 0 = aSing := by simp [dlt]
  have hz0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  have hKr : 0 ≤ K / r := by positivity
  have hha : h / aSing ≤ h := div_le_self hh.le ha1
  -- the point `β₀` with `a(0, β₀) = 0`
  obtain ⟨β₀, hβ1, hβ0⟩ := hA.surj0 0 (by simpa using hr)
  rw [sub_zero] at hβ1
  have hβim : |β₀.im| ≤ r / 24 := (Complex.abs_im_le_norm _).trans hβ1
  have hβr : |β₀.im| < r := by linarith
  have hβn : ‖β₀‖ ≤ K * h := by
    have h1 := hA.near_K 0 h0I β₀ hβr
    rw [hβ0, zero_sub, norm_neg, hd0] at h1
    exact h1.trans (by gcongr)
  -- the values at `β₀`
  obtain ⟨E₀, hE₀⟩ : ∃ e, e = Eu (TSol g h) 0 0 z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ e, e = deriv (a 0) β₀ := ⟨_, rfl⟩
  have hEbar : Ebar (TSol g h) z (((0 : ℝ) : ℂ) * I) (a 0 β₀) = E₀ := by
    rw [hβ0, hz0, hE₀]
    unfold Ebar
    rw [neg_zero]
    ring
  have hE1 : ‖E₀‖ ≤ K * h := by
    have h1 := hA.E_K 0 h0I _ (hA.mem 0 h0I β₀ hβr)
    rw [hEbar, hd0] at h1
    exact h1.trans (by gcongr)
  have hE2 : ‖E₀‖ ≤ 1 / 2 := hEbar ▸ hA.E_bound 0 h0I _ (hA.mem 0 h0I β₀ hβr)
  obtain ⟨hd1, hd2⟩ := norm_deriv_a_sub_one_le hA hr h0I (b := β₀) (by linarith)
  rw [← hd] at hd1 hd2
  rw [hd0] at hd1
  have hd3 : ‖d - 1‖ ≤ 4 * (K / r) * h := by
    refine hd1.trans ?_
    calc 4 * K / r * (h / aSing) = 4 * (K / r) * (h / aSing) := by ring
      _ ≤ 4 * (K / r) * h := by gcongr
  -- the derivative of `Ξ(0, ·)` at `β₀`
  have hGd := partU_DS_holo hT hϱ₂ hz1 (y := 0) (by rw [abs_zero]; linarith)
  have h0σ : |((0 : ℂ)).im| < σ := by
    have h1 := hA.mem 0 h0I β₀ hβr
    rw [hβ0] at h1
    linarith
  have hG' : HasDerivAt (fun θ => partU (DS g h z) (((0 : ℝ) : ℂ) * I, θ))
      (deriv (fun θ => partU (DS g h z) (0, θ)) 0) 0 := by
    have h1 := (hGd.differentiableAt ((isOpen_imStrip σ).mem_nhds h0σ)).hasDerivAt
    rw [hz0] at h1 ⊢
    exact h1
  have hop := (isOpen_imStrip r).mem_nhds (show β₀ ∈ {b : ℂ | |b.im| < r} from hβr)
  have had : HasDerivAt (a 0) d β₀ :=
    hd ▸ ((hA.holo 0 h0I).differentiableAt hop).hasDerivAt
  have hPd : DifferentiableAt ℂ (fun b => (1 + Ebar (TSol g h) z (((0 : ℝ) : ℂ) * I) (a 0 b))
      * deriv (a 0) b) β₀ := by
    have h1 : DifferentiableAt ℂ (Ebar (TSol g h) z (((0 : ℝ) : ℂ) * I)) (a 0 β₀) :=
      (hA.E_holo 0 h0I).differentiableAt ((isOpen_imStrip r').mem_nhds (hA.mem 0 h0I β₀ hβr))
    exact ((differentiableAt_const _).add (DifferentiableAt.comp β₀ h1 had.differentiableAt)).mul
      (((hA.holo 0 h0I).deriv (isOpen_imStrip r)).differentiableAt hop)
  obtain ⟨G', hG'def⟩ : ∃ e, e = deriv (fun θ => partU (DS g h z) (0, θ)) 0 := ⟨_, rfl⟩
  rw [← hG'def] at hG' ⊢
  have hGa : HasDerivAt (fun b => partU (DS g h z) (((0 : ℝ) : ℂ) * I, a 0 b)) (G' * d) β₀ :=
    HasDerivAt.comp_of_eq β₀ hG' had hβ0.symm
  have hG0 : partU (DS g h z) (((0 : ℝ) : ℂ) * I, a 0 β₀) = 0 := by rw [hz0, hβ0, h85z]
  have hXeq : ∀ᶠ b in 𝓝 β₀, XiD g h z a 0 b
      = (1 + Ebar (TSol g h) z (((0 : ℝ) : ℂ) * I) (a 0 b)) * deriv (a 0) b
        * partU (DS g h z) (((0 : ℝ) : ℂ) * I, a 0 b) := by
    filter_upwards [hop] with b hb
    exact XiD_eq hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr'.le h0I hb
  -- `1/Q = 1 + O(h)`, `Q = (1 + E₀) d²`
  have h1E : 1 / 2 ≤ ‖1 + E₀‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-E₀)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h1
    linarith
  have h1d : 1 / 2 ≤ ‖d‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - d)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1
    linarith
  have hdle : ‖d‖ ≤ 3 / 2 := by
    have h4 := norm_add_le (d - 1) 1
    rw [sub_add_cancel, norm_one] at h4
    linarith
  obtain ⟨Q, hQ⟩ : ∃ q, q = (1 + E₀) * d * d := ⟨_, rfl⟩
  have hQn : 1 / 8 ≤ ‖Q‖ := by
    rw [hQ, norm_mul, norm_mul]
    calc (1 / 8 : ℝ) = 1 / 2 * (1 / 2) * (1 / 2) := by norm_num
      _ ≤ ‖1 + E₀‖ * ‖d‖ * ‖d‖ := by gcongr
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hQn
    linarith
  have hQ1 : ‖1 - Q‖ ≤ K * (18 + 80 / r) * h * (1 / 8) := by
    have e : 1 - Q = -(E₀ * (d * d) + (d - 1) * (d + 1)) := by
      rw [hQ]
      ring
    have hd4 : ‖d + 1‖ ≤ 5 / 2 := (norm_add_le _ _).trans (by
      rw [norm_one]
      linarith)
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖E₀‖ * (‖d‖ * ‖d‖) + ‖d - 1‖ * ‖d + 1‖
        ≤ K * h * (3 / 2 * (3 / 2)) + 4 * (K / r) * h * (5 / 2) := by gcongr
      _ = K * (18 + 80 / r) * h * (1 / 8) := by ring
  refine ⟨hE₀ ▸ hE1, β₀, Q, hβim, hβn, hQ0, ?_, ?_, ?_⟩
  · have e : Q⁻¹ - 1 = (1 - Q) / Q := by field_simp
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    calc ‖1 - Q‖ ≤ K * (18 + 80 / r) * h * (1 / 8) := hQ1
      _ ≤ K * (18 + 80 / r) * h * ‖Q‖ := by gcongr
  · rw [hXeq.self_of_nhds, hG0, mul_zero]
  · have h1 := (hPd.hasDerivAt.mul hGa).congr_of_eventuallyEq hXeq
    refine h1.congr_deriv ?_
    rw [hG0, mul_zero, zero_add, hEbar, ← hd, hQ]
    ring

/-- **Lemma 8.2, item 4**, `|U_h(zg) - 𝒳_h| ≤ C' h`, for given objects: if `|∂_u 𝒟(iy, θ)| ≤ B/h²`
for `|y| ≤ y_* = a - κ₀ h`, `|Im θ| < r'`, and item 5 of Lemma 8.1 holds, `C'` depends only on `C`,
where `C ≥ K(18 + 80/r)`, `C ≥ (9/4) B e^{κ₀}`,
`C ≥ (9/4) B c₁(r/8) e^{2κ₀}`, `C ≥ (9/4) B c₁(r/8) e^{2κ₀} (32/r)`. -/
theorem norm_Uh_sub_Xh_le {κ₀ : ℝ} (hA : OneAngle g h z (aSing - κ₀ * h) r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hh1 : h ≤ 1) (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1)
    (hySlt : aSing - κ₀ * h < aSing - κ₁ * h) (hr' : r' < σ) (hr : 0 < r) (hK : 0 ≤ K)
    (hyS : 0 < aSing - κ₀ * h) {B C : ℝ}
    (hB : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < r' →
      ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B / h ^ 2)
    (h85z : partU (DS g h z) (0, 0) = 0)
    (h85 : deriv (fun θ => partTh (DS g h z) (0, θ)) 0
      = -h * (1 + Eu (TSol g h) 0 0 z) * deriv (fun θ => partU (DS g h z) (0, θ)) 0)
    (hC1 : K * (18 + 80 / r) ≤ C) (hC2 : 9 / 4 * B * Real.exp κ₀ ≤ C)
    (hC3 : 9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) ≤ C)
    (hC4 : 9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) * (32 / r) ≤ C) :
    ‖Uh g h z - Xh g h z a‖
      ≤ (C * ((1 + C) ^ 3 * C * Real.exp C + C * (3 + 3 * C + C ^ 2))
          + (1 + C) ^ 3 * C / aSing) * h := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have h0o : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := ⟨by linarith, hyS⟩
  have h0I := Ioo_subset_Icc_self h0o
  have hB0 : 0 ≤ B / h ^ 2 := (norm_nonneg _).trans (hB 0 h0I 0 (by
    have h1 := hA.mem 0 h0I 0 (by simpa using hr)
    simpa using lt_of_le_of_lt (abs_nonneg _) h1))
  have hKC : K ≤ C := by
    have h1 : 0 ≤ K * (17 + 80 / r) := by positivity
    have e : K * (18 + 80 / r) = K * (17 + 80 / r) + K := by ring
    linarith
  have hC0 : 0 ≤ C := hK.trans hKC
  obtain ⟨hE1, β₀, Q, hβim, hβn, hQ0, hQ1, hΞ0, hdΞ⟩ :=
    exists_zero_XiD hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr hK hyS h85z
  obtain ⟨G', hG'def⟩ : ∃ e, e = deriv (fun θ => partU (DS g h z) (0, θ)) 0 := ⟨_, rfl⟩
  rw [← hG'def] at hdΞ h85
  -- the modes at `y = 0`
  obtain ⟨-, hXd, hXp⟩ := XiD_holo hA hT hϱ₂ hz1 hySlt hr'.le h0I
  have hmode : ∀ k : ℤ, ‖fcoeff (XiD g h z a 0) k‖ ≤ 9 / 4 * (B / h ^ 2)
      * Real.exp (-(r / 4 * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * ((aSing - κ₀ * h) / h))) := by
    intro k
    have h1 := norm_fcoeff_XiD_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr hB k h0o
    rwa [mul_zero, sub_zero, mul_div_assoc] at h1
  have hzero := (fcoeff_XiD_transport hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr 0 h0o).2
  have hexp2 : 9 / 4 * (B / h ^ 2) * cConst1 (r / 8)
        * Real.exp (-(2 * ((aSing - κ₀ * h) / h)))
      = 9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) / h ^ 2
        * Real.exp (-(2 * aSing / h)) := by
    have h1 : -(2 * ((aSing - κ₀ * h) / h)) = 2 * κ₀ + -(2 * aSing / h) := by
      field_simp
      ring
    rw [h1, Real.exp_add]
    ring
  have hexp1 : Real.exp (-(1 * ((aSing - κ₀ * h) / h)))
      = Real.exp κ₀ * Real.exp (-(aSing / h)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have htail : ∀ b : ℂ, |b.im| < r / 8 →
      ‖XiD g h z a 0 b - fcoeff (XiD g h z a 0) 1 * cexp (I * b)
        - fcoeff (XiD g h z a 0) (-1) * cexp (-(I * b))‖
        ≤ 9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) / h ^ 2
          * Real.exp (-(2 * aSing / h)) := by
    intro b hb
    have h1 := fourier_tail_le (F := XiD g h z a 0) (s := r / 2) (M₀ := 9 / 4 * (B / h ^ 2))
      (m := r / 4) (r₁ := r / 8) (by positivity)
      (hXd.mono fun w (hw : |w.im| < r / 2) => (by
        change |w.im| < r
        linarith)) (fun w hw => hXp w (by linarith))
      (fun w hw => (norm_XiD_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr'.le hr h0I hw).trans (by
        gcongr
        exact hB 0 h0I _ (hA.mem 0 h0I w (by linarith)))) hzero hmode
      (div_nonneg hyS.le hh.le) (by positivity) (by linarith) (by linarith) (by positivity) hb
    rwa [show r / 4 - r / 8 = r / 8 by ring, hexp2] at h1
  -- `T₀`, `T₁`
  have hTd : DifferentiableOn ℂ (fun b => XiD g h z a 0 b
      - fcoeff (XiD g h z a 0) 1 * cexp (I * b)
      - fcoeff (XiD g h z a 0) (-1) * cexp (-(I * b))) {b : ℂ | |b.im| < r / 8} := by
    have hsub8 : {b : ℂ | |b.im| < r / 8} ⊆ {b : ℂ | |b.im| < r} := fun w hw => by
      have h1 : |w.im| < r / 8 := hw
      change |w.im| < r
      linarith
    refine ((hXd.mono hsub8).sub ?_).sub ?_
    · exact Differentiable.differentiableOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
  have hT1 := norm_deriv_le_strip (ς := r / 16) (by positivity) hTd htail (w := β₀) (by linarith)
  have hT1d : HasDerivAt (fun b => XiD g h z a 0 b
      - fcoeff (XiD g h z a 0) 1 * cexp (I * b)
      - fcoeff (XiD g h z a 0) (-1) * cexp (-(I * b)))
      (Q * G' - fcoeff (XiD g h z a 0) 1 * (cexp (I * β₀) * I)
        - fcoeff (XiD g h z a 0) (-1) * (cexp (-(I * β₀)) * -I)) β₀ := by
    have h1 : HasDerivAt (fun b : ℂ => cexp (I * b)) (cexp (I * β₀) * I) β₀ := by
      have h2 : HasDerivAt (fun b : ℂ => I * b) I β₀ := by
        simpa using (hasDerivAt_id β₀).const_mul I
      exact h2.cexp
    have h3 : HasDerivAt (fun b : ℂ => cexp (-(I * b))) (cexp (-(I * β₀)) * -I) β₀ := by
      have h2 : HasDerivAt (fun b : ℂ => -(I * b)) (-I) β₀ := by
        simpa using ((hasDerivAt_id β₀).const_mul I).fun_neg
      exact h2.cexp
    exact (hdΞ.sub (h1.const_mul _)).sub (h3.const_mul _)
  rw [hT1d.deriv] at hT1
  have hT0 := htail β₀ (by linarith)
  rw [hΞ0] at hT0
  -- the assembly
  have hfin := lemma_8_2_item4_assembly (Ξ₁ := fcoeff (XiD g h z a 0) 1)
    (Ξm := fcoeff (XiD g h z a 0) (-1)) (β₀ := β₀) (H₀ := Q⁻¹ - 1) (b' := 1)
    (E₀ := Eu (TSol g h) 0 0 z) (dΞ := Q * G') (dθu := G')
    (dθθ := deriv (fun θ => partTh (DS g h z) (0, θ)) 0)
    (T₀ := 0 - fcoeff (XiD g h z a 0) 1 * cexp (I * β₀)
      - fcoeff (XiD g h z a 0) (-1) * cexp (-(I * β₀)))
    (T₁ := Q * G' - fcoeff (XiD g h z a 0) 1 * (cexp (I * β₀) * I)
      - fcoeff (XiD g h z a 0) (-1) * (cexp (-(I * β₀)) * -I)) (C := C) hh hh1 ha0 hC0
    (hβn.trans (by gcongr)) (hQ1.trans (by gcongr)) (by rw [sub_self, norm_zero]; positivity)
    (hE1.trans (by gcongr)) (hT0.trans (by gcongr)) (hT1.trans (le_of_eq_of_le (b :=
      9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) * (32 / r) / h ^ 2
        * Real.exp (-(2 * aSing / h))) (by field_simp; ring) (by gcongr)))
    (by
      have h1 := hmode 1
      rw [Int.cast_one, abs_one, hexp1] at h1
      refine h1.trans ?_
      have h2 : Real.exp (-(r / 4 * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc 9 / 4 * (B / h ^ 2) * Real.exp (-(r / 4 * 1))
            * (Real.exp κ₀ * Real.exp (-(aSing / h)))
          ≤ 9 / 4 * (B / h ^ 2) * 1 * (Real.exp κ₀ * Real.exp (-(aSing / h))) := by gcongr
        _ = 9 / 4 * B * Real.exp κ₀ / h ^ 2 * Real.exp (-(aSing / h)) := by ring
        _ ≤ C / h ^ 2 * Real.exp (-(aSing / h)) := by gcongr)
    (by ring) (by ring) (by
      rw [show (1 : ℂ) + (Q⁻¹ - 1) = Q⁻¹ by ring, mul_one, inv_mul_cancel_left₀ hQ0]) h85
  have hU : Uh g h z = -deriv (fun θ => partTh (DS g h z) (0, θ)) 0
      / (2 * ((h : ℂ)⁻¹ * (Real.exp (-(aSing / h)) : ℂ))) := by
    unfold Uh Lh
    push_cast
    rfl
  rw [hU]
  exact hfin

end

end Separatrix.Dynamics
