module

public import Separatrix.Dynamics.Lemma91Core

/-!
# Lemma 8.2 for the solution of (E1): the modes of `Ξ` on the straightened segment

For Lemma 8.2 the function `𝒟 = T^u - T^s` is used in the straightened angle
of `OneAngle`: `X(y, b) = 𝒟(iy, a(y, b))`, `Ξ(y, b) = -h^{-1} ∂_b X(y, b)`. The statements of
Lemma 8.1, items 1–3, are repeated here in the form that is needed below, with the bounds
`O(h/δ)` for the change of the angle.

* `DS`: `𝒟(u, θ) = T(u, θ) + T(-u, -θ)`; `XD`, `XiD`: `X` and `Ξ`.
* `XD_deriv`: `∂_y X = -i (1 + H₀) h^{-1} ∂_b X`.
* `XiD_eq`: **`Ξ(y, b) = (1 + E) ∂_b a · ∂_u 𝒟(iy, a(y, b))`** (item 1 in this form).
* `fcoeff_XiD_transport`: `Ξ_n(y) = Ξ_n(0) e^{(n/h)(y - iW₀(y))}` (item 2).
* `norm_fcoeff_XiD_le`: `|Ξ_n(y)| ≤ C h^{-2} e^{-r|n|/4} e^{-(|n| y_* - n y)/h}` (item 3).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `𝒟(u, θ) = T(u, θ) + T(-u, -θ) = T^u - T^s`. -/
def DS (g : TrigPoly) (h : ℝ) (z : ℂ) (p : ℂ × ℂ) : ℂ :=
  TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z

/-- `X(y, b) = 𝒟(iy, a(y, b))`. -/
def XD (g : TrigPoly) (h : ℝ) (z : ℂ) (a : ℝ → ℂ → ℂ) (y : ℝ) (b : ℂ) : ℂ :=
  DS g h z ((y : ℂ) * I, a y b)

/-- `Ξ(y, b) = -h^{-1} ∂_b X(y, b)`. -/
def XiD (g : TrigPoly) (h : ℝ) (z : ℂ) (a : ℝ → ℂ → ℂ) (y : ℝ) (b : ℂ) : ℂ :=
  -(1 / h : ℂ) * deriv (XD g h z a y) b

/-- `𝒟(u, θ + 2π) = 𝒟(u, θ)`. -/
theorem DS_per (g : TrigPoly) (h : ℝ) (z u θ : ℂ) :
    DS g h z (u, θ + 2 * π) = DS g h z (u, θ) := by
  unfold DS
  simp only
  rw [TSol_periodic]
  have := TSol_periodic g h (-u) (-(θ + 2 * π)) z
  rw [show -(θ + 2 * (π : ℂ)) + 2 * π = -θ by ring] at this
  rw [this]

/-- `𝒟` is analytic at the points `(iy, θ)`, `|y| < a - κ₁ h`, `|Im θ| < σ`. -/
theorem analyticAt_DS {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) {z : ℂ}
    (hz1 : ‖z‖ < R₀ + 1) {y : ℝ} (hy : |y| < aSing - κ₁ * h) {θ : ℂ} (hθ : |θ.im| < σ) :
    AnalyticAt ℂ (DS g h z) ((y : ℂ) * I, θ) := by
  obtain ⟨hGan, -, -⟩ := e1Sol_sliceD hT hz1
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) ((y : ℂ) * I, θ) :=
    hGan _ ⟨seg_mem_D hϱ₂ hy, hθ⟩
  have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) (-(((y : ℂ) * I, θ) : ℂ × ℂ)) := by
    refine hGan _ ⟨?_, ?_⟩
    · change -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
      rw [e]
      exact seg_mem_D hϱ₂ (by rwa [abs_neg])
    · change |(-θ).im| < σ
      rwa [Complex.neg_im, abs_neg]
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => -p) (((y : ℂ) * I, θ) : ℂ × ℂ) := analyticAt_id.neg
  exact h1.add (AnalyticAt.comp (g := fun x : ℂ × ℂ => TSol g h x.1 x.2 z)
    (f := fun p : ℂ × ℂ => -p) (x := (((y : ℂ) * I, θ) : ℂ × ℂ)) h2 h3)

section

variable {g : TrigPoly} {h : ℝ} {z : ℂ} {yS r r' K : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
  {R₀ σ ϱ₁ ϱ₂ κ₁ C_E : ℝ}

/-- Formula (8.2) for `𝒟` on the segment. -/
theorem DS_transport (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁)
    (hϱ₂ : 0 < ϱ₂) (hh : 0 < h) (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) {y : ℝ}
    (hy : |y| < aSing - κ₁ * h) {θ : ℂ} (hθ : |θ.im| < σ) :
    (1 + Ebar (TSol g h) z ((y : ℂ) * I) θ) * partU (DS g h z) ((y : ℂ) * I, θ)
      + (1 / h : ℂ) * partTh (DS g h z) ((y : ℂ) * I, θ) = 0 := by
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have hu' : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    rw [e]
    exact seg_mem_D hϱ₂ (by rwa [abs_neg])
  have h1 := formula_8_2_of_sol hT hϱ₁ hh hκ₁h hz1 (seg_mem_D hϱ₂ hy) hu' (θ := θ) hθ
  have e2 : (1 / h : ℂ) * partTh (DS g h z) ((y : ℂ) * I, θ)
      = partTh (DS g h z) ((y : ℂ) * I, θ) / h := by ring
  rw [e2]
  exact h1

/-- **The transport equation for `X`**: `∂_y X = -i (1 + H₀) h^{-1} ∂_b X`, and `X(y, ·)` is
holomorphic on the strip. -/
theorem XD_deriv (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' ≤ σ)
    {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    HasDerivAt (fun y' : ℝ => XD g h z a y' b)
      (-I * (1 + H₀ y) * (1 / h : ℂ) * deriv (XD g h z a y) b) y ∧
    DifferentiableAt ℂ (XD g h z a y) b := by
  have hyabs : ∀ y ∈ Ioo (-yS) yS, |y| < aSing - κ₁ * h := fun y hy =>
    (abs_lt.mpr ⟨hy.1, hy.2⟩).trans hySlt
  obtain ⟨Xy, Xb, hXy, hXb, heq⟩ := hA.transport (DS g h z) (fun _ _ => 0)
    (fun y hy θ hθ => ⟨(analyticAt_DS hT hϱ₂ hz1 (hyabs y hy)
      (lt_of_lt_of_le hθ hr')).differentiableAt, DS_transport hT hϱ₁ hϱ₂ hh hκ₁h hz1 (hyabs y hy)
        (lt_of_lt_of_le hθ hr')⟩) y hy b hb
  rw [zero_div] at heq
  have hI : I * I = -1 := I_mul_I
  have hXb' : HasDerivAt (XD g h z a y) Xb b := hXb
  refine ⟨?_, hXb'.differentiableAt⟩
  rw [hXb'.deriv]
  refine hXy.congr_deriv ?_
  linear_combination I * heq + Xy * hI

/-- `X(y, b + 2π) = X(y, b)`. -/
theorem XD_per (hA : OneAngle g h z yS r r' K a W₀ H₀) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {b : ℂ}
    (hb : |b.im| < r) : XD g h z a y (b + 2 * π) = XD g h z a y b := by
  have h1 := hA.shift 1 one_pos (fun k hk => absurd (by simp) hk) y hy b hb
  have e : 2 * (π : ℂ) / ((1 : ℕ) : ℂ) = 2 * π := by simp
  rw [e] at h1
  unfold XD
  rw [h1, DS_per]

/-- `|∂_b a(y, b) - 1| ≤ (4K/r) h/δ(y)` and `|∂_b a - 1| ≤ 1/2` for `|Im b| < r/2`. -/
theorem norm_deriv_a_sub_one_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hr : 0 < r) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) {b : ℂ} (hb : |b.im| < r / 2) :
    ‖deriv (a y) b - 1‖ ≤ 4 * K / r * (h / dlt aSing y) ∧ ‖deriv (a y) b - 1‖ ≤ 1 / 2 := by
  have hb' : |b.im| < r := by linarith
  have hd : DifferentiableOn ℂ (fun b => a y b - b) {b : ℂ | |b.im| < r} :=
    (hA.holo y hy).sub differentiableOn_id
  have hda : DifferentiableAt ℂ (a y) b :=
    (hA.holo y hy).differentiableAt ((isOpen_imStrip r).mem_nhds hb')
  have e : deriv (fun b => a y b - b) b = deriv (a y) b - 1 := by
    have := (hda.hasDerivAt.sub (hasDerivAt_id b)).deriv
    exact this
  have hb2 : |b.im| < r - r / 2 := by linarith
  have h1 := norm_deriv_le_strip (ς := r / 2) (by linarith) hd (fun w hw => hA.near_K y hy w hw)
    hb2
  have h2 := norm_deriv_le_strip (ς := r / 2) (by linarith) hd (fun w hw => hA.near y hy w hw) hb2
  rw [e] at h1 h2
  refine ⟨h1.trans (le_of_eq ?_), h2.trans (le_of_eq ?_)⟩
  · field_simp
    ring
  · field_simp
    norm_num

/-- **Lemma 8.1, item 1, in the straightened angle**: `Ξ(y, b) = (1 + E) ∂_b a · ∂_u 𝒟` at
`(iy, a(y, b))`. -/
theorem XiD_eq (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' ≤ σ)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    XiD g h z a y b = (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)) * deriv (a y) b
      * partU (DS g h z) ((y : ℂ) * I, a y b) := by
  have hyabs : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hθ : |(a y b).im| < σ := lt_of_lt_of_le (hA.mem y hy b hb) hr'
  have hd := (analyticAt_DS hT hϱ₂ hz1 hyabs hθ).differentiableAt
  have hda : HasDerivAt (a y) (deriv (a y) b) b :=
    ((hA.holo y hy).differentiableAt ((isOpen_imStrip r).mem_nhds hb)).hasDerivAt
  have hc : HasDerivAt (fun b' : ℂ => (((y : ℂ) * I, a y b') : ℂ × ℂ)) ((0 : ℂ), deriv (a y) b) b :=
    (hasDerivAt_const _ _).prodMk hda
  have hX : HasDerivAt (XD g h z a y)
      (fderiv ℂ (DS g h z) ((y : ℂ) * I, a y b) ((0 : ℂ), deriv (a y) b)) b :=
    HasFDerivAt.comp_hasDerivAt_of_eq b hd.hasFDerivAt hc rfl
  have e1 : fderiv ℂ (DS g h z) ((y : ℂ) * I, a y b) ((0 : ℂ), deriv (a y) b)
      = deriv (a y) b * partTh (DS g h z) ((y : ℂ) * I, a y b) := by
    unfold partTh
    have : ((0 : ℂ), deriv (a y) b) = deriv (a y) b • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [this, map_smul, smul_eq_mul]
  have h1 := DS_transport hT hϱ₁ hϱ₂ hh hκ₁h hz1 hyabs hθ
  unfold XiD
  rw [hX.deriv, e1]
  linear_combination (-deriv (a y) b) * h1

/-- `|Ξ(y, b)| ≤ (9/4) |∂_u 𝒟(iy, a(y, b))|` for `|Im b| < r/2`. -/
theorem norm_XiD_le (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' ≤ σ)
    (hr : 0 < r) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {b : ℂ} (hb : |b.im| < r / 2) :
    ‖XiD g h z a y b‖ ≤ 9 / 4 * ‖partU (DS g h z) ((y : ℂ) * I, a y b)‖ := by
  have hb' : |b.im| < r := by linarith
  rw [XiD_eq hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hy hb', norm_mul, norm_mul]
  have h1 : ‖1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)‖ ≤ 3 / 2 :=
    (norm_add_le _ _).trans (by
      rw [norm_one]
      linarith [hA.E_bound y hy _ (hA.mem y hy b hb')])
  have h2 : ‖deriv (a y) b‖ ≤ 3 / 2 := by
    have h3 := (norm_deriv_a_sub_one_le hA hr hy hb).2
    have h4 := norm_add_le (deriv (a y) b - 1) 1
    rw [sub_add_cancel, norm_one] at h4
    linarith
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc _ ≤ (3 / 2 : ℝ) * (3 / 2) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 9 / 4 := by norm_num

/-- `Ξ(y, ·)` is holomorphic on the strip `|Im b| < r` and has period `2π` there. -/
theorem XiD_holo (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂)
    (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' ≤ σ)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    DifferentiableOn ℂ (XD g h z a y) {b : ℂ | |b.im| < r} ∧
    DifferentiableOn ℂ (XiD g h z a y) {b : ℂ | |b.im| < r} ∧
      ∀ b : ℂ, |b.im| < r → XiD g h z a y (b + 2 * π) = XiD g h z a y b := by
  have hyabs : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hX : DifferentiableOn ℂ (XD g h z a y) {b : ℂ | |b.im| < r} := by
    intro b hb
    have hθ : |(a y b).im| < σ := lt_of_lt_of_le (hA.mem y hy b hb) hr'
    have hda : DifferentiableAt ℂ (a y) b :=
      (hA.holo y hy).differentiableAt ((isOpen_imStrip r).mem_nhds hb)
    exact (DifferentiableAt.comp (g := DS g h z)
      (f := fun b' : ℂ => (((y : ℂ) * I, a y b') : ℂ × ℂ)) b
      (analyticAt_DS hT hϱ₂ hz1 hyabs hθ).differentiableAt
      ((differentiableAt_const _).prodMk hda)).differentiableWithinAt
  refine ⟨hX, (hX.deriv (isOpen_imStrip r)).const_mul _, fun b hb => ?_⟩
  unfold XiD
  rw [deriv_add_two_pi_strip (fun w hw => XD_per hA hy hw) hb]

/-- **Lemma 8.1, item 2, in the straightened angle**: `Ξ_n(y) = Ξ_n(0) e^{(n/h)(y - iW₀(y))}`, and
`Ξ_0 = 0`. -/
theorem fcoeff_XiD_transport (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' < σ)
    (hr : 0 < r) (n : ℤ) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) :
    fcoeff (XiD g h z a y) n
        = fcoeff (XiD g h z a 0) n * cexp (((n / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)) ∧
      fcoeff (XiD g h z a y) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-yS) yS := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {w : ℂ | |w.im| < r} := fun x => by simp [hr]
  have hD := fun y (hy : y ∈ Icc (-yS) yS) => XiD_holo hA hT hϱ₂ hz1 hySlt hr'.le hy
  have hper : ∀ y ∈ Icc (-yS) yS, XD g h z a y ((2 * π : ℝ) : ℂ)
      = XD g h z a y ((0 : ℝ) : ℂ) := by
    intro y hy
    have h1 := XD_per (g := g) (h := h) (z := z) hA hy (b := 0) (by simpa using hr)
    rw [zero_add] at h1
    push_cast
    exact h1
  -- `𝒟` is bounded on the segment
  obtain ⟨M, hM⟩ := DTSol_bounded hT hϱ₂ hz1 hySlt hr'
  obtain ⟨B, hB⟩ := hA.H0_bdd
  have hXn : ∀ y ∈ Ioo (-yS) yS, fcoeff (XD g h z a y) n
      = fcoeff (XD g h z a 0) n * cexp (((n / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)) := by
    intro y hy
    refine eq_mul_cexp_of_transport (X := fun y => fcoeff (XD g h z a y) n) (H₀ := H₀) h0
      hA.W0_zero (fun y' hy' => ?_) hA.W0_deriv hy
    have hd := hasDerivAt_fcoeff_transport (F := XD g h z a)
      (c := fun y => -I * (1 + H₀ y) * (1 / h : ℂ)) (M := M) (Mc := (1 + B) * (1 / h)) hr
      (fun y hy => (hD y (Ioo_subset_Icc_self hy)).1)
      (fun y hy => hper y (Ioo_subset_Icc_self hy))
      (fun y hy w hw => hM y (Ioo_subset_Icc_self hy) (0, a y w)
        (hA.mem y (Ioo_subset_Icc_self hy) w hw).le)
      (fun y hy => by
        have h1 := hB y (Ioo_subset_Icc_self hy)
        have h2 : ‖(1 / h : ℂ)‖ = 1 / h := by
          rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, h2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (norm_add_le _ _).trans (by rw [norm_one]; linarith))
      (fun y hy x => (XD_deriv hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr'.le hy (hreal x)).1) hy' n
    convert hd using 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hXi : ∀ (m : ℤ), ∀ y ∈ Icc (-yS) yS, fcoeff (XiD g h z a y) m
      = -(1 / h : ℂ) * (I * m * fcoeff (XD g h z a y) m) := by
    intro m y hy
    have hX := (hD y hy).1
    have e : fcoeff (XiD g h z a y) m
        = -(1 / h : ℂ) * fcoeff (deriv (XD g h z a y)) m :=
      fcoeff_const_mul (-(1 / h : ℂ)) (deriv (XD g h z a y)) m
    rw [e, fcoeff_deriv_of_periodic (fun x => ((hX.differentiableAt
      ((isOpen_imStrip r).mem_nhds (hreal x))).hasDerivAt).comp_ofReal)
      ((hX.deriv (isOpen_imStrip r)).continuousOn.comp_continuous continuous_ofReal hreal)
      (hper y hy) m]
  constructor
  · rw [hXi n y (Ioo_subset_Icc_self hy), hXi n 0 (Ioo_subset_Icc_self h0), hXn y hy]
    ring
  · rw [hXi 0 y (Ioo_subset_Icc_self hy)]
    simp

end

end Separatrix.Dynamics
