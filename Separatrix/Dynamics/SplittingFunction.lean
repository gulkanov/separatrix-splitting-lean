module

public import Separatrix.Dynamics.PaperSec89

/-!
# The splitting function of the periodic problem and the area of the lobe

An addition to the paper. Lemma 8.2 gives the second derivative of `𝒟(0, θ)` at `θ = 0`. The same
argument gives the whole function on the real axis:

`∂_θ 𝒟(0, θ) = -2 L_h (χ[zg] sin θ + o(1))` uniformly in real `θ`.

Consequently the area between the two manifolds over the interval `[0, π]` between the symmetric
homoclinic points `θ = 0` and `θ = π` is `4 L_h (|χ[zg]| + o(1))`. This is the formula of the last
remark of Appendix A (the agreement with Theorem 2.7 of Baldomá, Fontich, Guardia, Seara).

* `splitting_arith`: the comparison of the exponentials.
* `norm_dth_sub_le`: the estimate for a given change of the angle.
* `splitting_function_TSol`: `|∂_θ 𝒟(0, θ) + 2 L_h U_h(zg) sin θ| ≤ C h L_h`.
* `Main.splitting_function`, `Main.lobe_area`: **the limits**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- The comparison of `P = ∂_θ 𝒟(0, θ)` with `-2L𝒳 sin θ`. Here
`Ξ(b) = X₁ e^{ib} + X₋₁ e^{-ib} + T_b` vanishes at `β₀`, `P d = -h Ξ(b)`, and `b - θ`, `β₀`, `d - 1`
are `O(h)`. -/
theorem splitting_arith {b β₀ d X1 Xm Ξb 𝒳 P : ℂ} {θ h L τ X K D : ℝ} (hh : 0 < h) (hL : 0 < L)
    (hP : P * d = -h * Ξb) (hTb : ‖Ξb - X1 * cexp (I * b) - Xm * cexp (-(I * b))‖ ≤ τ)
    (hT0 : ‖0 - X1 * cexp (I * β₀) - Xm * cexp (-(I * β₀))‖ ≤ τ) (hX1 : h * X1 = -I * 𝒳 * L)
    (hd : ‖d - 1‖ ≤ D * h) (hd2 : ‖d - 1‖ ≤ 1 / 2) (hb : ‖b - θ‖ ≤ K * h) (hβ : ‖β₀‖ ≤ K * h)
    (hKh : K * h ≤ 1 / 3) (hX : ‖𝒳‖ ≤ X) :
    ‖P + 2 * L * 𝒳 * Complex.sin θ‖ ≤ (16 * K * X + 4 * D * X) * h * L + 8 * h * τ := by
  have hK0 : 0 ≤ K * h := (norm_nonneg _).trans hβ
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hT0
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = 0 - X1 * cexp (I * β₀) - Xm * cexp (-(I * β₀)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Ξb - X1 * cexp (I * b) - Xm * cexp (-(I * b)) := ⟨_, rfl⟩
  rw [← hT₀] at hT0
  rw [← hT] at hTb
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = cexp (I * θ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = cexp (-(I * θ)) := ⟨_, rfl⟩
  have hpn : ‖p‖ = 1 := by
    rw [hp, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hqn : ‖q‖ = 1 := by
    rw [hq, show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- the exponentials
  obtain ⟨e₁, he₁⟩ : ∃ e : ℂ, e = cexp (I * (b - θ)) - 1 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℂ, e = cexp (I * (2 * β₀ - (b - θ))) - 1 := ⟨_, rfl⟩
  have hn1 : ‖I * (b - θ)‖ ≤ K * h := by rwa [norm_mul, Complex.norm_I, one_mul]
  have hn2 : ‖I * (2 * β₀ - (b - θ))‖ ≤ 3 * (K * h) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have h1 : ‖e₁‖ ≤ 2 * (K * h) := by
    rw [he₁]
    exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have h2 : ‖e₂‖ ≤ 6 * (K * h) := by
    rw [he₂]
    exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hb1 : cexp (I * b) = p * (1 + e₁) := by
    rw [hp, he₁, add_sub_cancel, ← Complex.exp_add]
    congr 1
    ring
  have hb2 : cexp (I * β₀) * (cexp (I * β₀) * cexp (-(I * b))) = q * (1 + e₂) := by
    rw [hq, he₂, add_sub_cancel, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hE : ‖cexp (I * β₀) * cexp (-(I * b))‖ ≤ 3 := by
    rw [← Complex.exp_add, Complex.norm_exp]
    have h3 : (I * β₀ + -(I * b)).re = (b - θ).im - β₀.im := by
      simp
      ring
    have h4 := (Complex.abs_im_le_norm (b - θ)).trans hb
    have h5 := (Complex.abs_im_le_norm β₀).trans hβ
    rw [h3]
    have h6 : (b - θ).im - β₀.im ≤ 1 := by
      linarith [le_abs_self (b - θ).im, neg_abs_le β₀.im]
    exact (Real.exp_le_exp.mpr h6).trans (by linarith [Real.exp_one_lt_d9])
  have hee : cexp (I * β₀) * cexp (-(I * β₀)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsin : 2 * Complex.sin θ = I * (q - p) := by
    rw [Complex.sin, hp, hq, show -(θ : ℂ) * I = -(I * θ) by ring,
      show (θ : ℂ) * I = I * θ by ring]
    ring
  -- the main identity
  have hXm : Xm = -(X1 * cexp (I * β₀) + T₀) * cexp (I * β₀) := by
    have h3 : Xm * (cexp (I * β₀) * cexp (-(I * β₀)))
        = -(X1 * cexp (I * β₀) + T₀) * cexp (I * β₀) := by
      rw [hT₀]
      ring
    rwa [hee, mul_one] at h3
  have hΞ : Ξb = X1 * (p * (1 + e₁)) - X1 * (q * (1 + e₂))
      - T₀ * (cexp (I * β₀) * cexp (-(I * b))) + T := by
    rw [← hb1, ← hb2, hT, hXm]
    ring
  have hkey : (P + 2 * L * 𝒳 * Complex.sin θ) * d
      = I * 𝒳 * L * (p * e₁ - q * e₂) + I * 𝒳 * L * (p - q) * (1 - d)
        + h * (T₀ * (cexp (I * β₀) * cexp (-(I * b))) - T) := by
    have h3 : 2 * L * 𝒳 * Complex.sin θ = L * 𝒳 * (I * (q - p)) := by
      rw [← hsin]
      ring
    rw [add_mul, hP, hΞ, h3]
    linear_combination (-(p * (1 + e₁)) + q * (1 + e₂)) * hX1
  have hd3 : 1 / 2 ≤ ‖d‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (1 - d)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h3
    linarith
  have hD0 : 0 ≤ D * h := (norm_nonneg _).trans hd
  have b1 : ‖I * 𝒳 * L * (p * e₁ - q * e₂)‖ ≤ X * L * (8 * (K * h)) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hL.le]
    have h3 : ‖p * e₁ - q * e₂‖ ≤ 8 * (K * h) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hpn, hqn]
      linarith
    gcongr
  have b2 : ‖I * 𝒳 * L * (p - q) * (1 - d)‖ ≤ X * L * 2 * (D * h) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hL.le, norm_sub_rev 1 d]
    have h3 : ‖p - q‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hpn, hqn]; norm_num)
    gcongr
  have b3 : ‖(h : ℂ) * (T₀ * (cexp (I * β₀) * cexp (-(I * b))) - T)‖ ≤ h * (4 * τ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have h3 : ‖T₀ * (cexp (I * β₀) * cexp (-(I * b)))‖ ≤ τ * 3 := by
      rw [norm_mul]
      exact mul_le_mul hT0 hE (norm_nonneg _) hτ0
    have h4 := norm_sub_le (T₀ * (cexp (I * β₀) * cexp (-(I * b)))) T
    gcongr
    linarith
  have h3 : ‖P + 2 * L * 𝒳 * Complex.sin θ‖ * ‖d‖
      ≤ X * L * (8 * (K * h)) + X * L * 2 * (D * h) + h * (4 * τ) := by
    rw [← norm_mul, hkey]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
  have h4 : ‖P + 2 * L * 𝒳 * Complex.sin θ‖ * (1 / 2)
      ≤ ‖P + 2 * L * 𝒳 * Complex.sin θ‖ * ‖d‖ :=
    mul_le_mul_of_nonneg_left hd3 (norm_nonneg _)
  have e : (16 * K * X + 4 * D * X) * h * L + 8 * h * τ
      = 2 * (X * L * (8 * (K * h)) + X * L * 2 * (D * h) + h * (4 * τ)) := by ring
  rw [e]
  linarith

section

variable {g : TrigPoly} {h : ℝ} {z : ℂ} {r r' K κ₀ : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
  {R₀ σ ϱ₁ ϱ₂ κ₁ C_E : ℝ}

/-- `∂_θ 𝒟(0, a(0, b)) ∂_b a(0, b) = -h Ξ(0, b)`. -/
theorem partTh_mul_deriv {yS : ℝ} (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hz1 : ‖z‖ < R₀ + 1) (hySlt : yS < aSing - κ₁ * h) (hr' : r' ≤ σ)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    partTh (DS g h z) ((y : ℂ) * I, a y b) * deriv (a y) b = -h * XiD g h z a y b := by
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
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold XiD
  rw [hX.deriv, e1]
  field_simp

/-- **The splitting function for a given change of the angle**:
`|∂_θ 𝒟(0, θ) + 2 L_h 𝒳_h sin θ| ≤ C h L_h` for real `θ`. The assumptions are those of
`norm_Uh_sub_Xh_le`. -/
theorem norm_dth_sub_le (hA : OneAngle g h z (aSing - κ₀ * h) r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : aSing - κ₀ * h < aSing - κ₁ * h)
    (hr' : r' < σ) (hr : 0 < r) (hK : 0 ≤ K) (hyS : 0 < aSing - κ₀ * h) {B X : ℝ}
    (hB : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < r' →
      ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B / h ^ 2)
    (h85z : partU (DS g h z) (0, 0) = 0) (hKh : K * h ≤ 1 / 3) (hX : ‖Xh g h z a‖ ≤ X) (θ : ℝ) :
    ‖partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * Xh g h z a * Complex.sin θ‖
      ≤ (16 * K * X + 16 * K / r * X
          + 8 * (9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀))) * h * Lh h := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have h0o : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := ⟨by linarith, hyS⟩
  have h0I := Ioo_subset_Icc_self h0o
  have hd0 : dlt aSing 0 = aSing := by simp [dlt]
  have hz0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  have hB0 : 0 ≤ B / h ^ 2 := (norm_nonneg _).trans (hB 0 h0I 0 (by
    have h1 := hA.mem 0 h0I 0 (by simpa using hr)
    simpa using lt_of_le_of_lt (abs_nonneg _) h1))
  have hB1 : 0 ≤ B := by
    have := mul_nonneg hB0 (sq_nonneg h)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hc1 : 0 ≤ cConst1 (r / 8) := tsum_nonneg fun n => (Real.exp_pos _).le
  have hha : h / aSing ≤ h := div_le_self hh.le ha1
  obtain ⟨-, β₀, Q, hβim, hβn, -, -, hΞ0, -⟩ :=
    exists_zero_XiD hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr hK hyS h85z
  -- the modes at `y = 0` and the tail of the Fourier series
  obtain ⟨-, hXd, hXp⟩ := XiD_holo hA hT hϱ₂ hz1 hySlt hr'.le h0I
  have hmode : ∀ k : ℤ, ‖fcoeff (XiD g h z a 0) k‖ ≤ 9 / 4 * (B / h ^ 2)
      * Real.exp (-(r / 4 * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * ((aSing - κ₀ * h) / h))) := by
    intro k
    have h1 := norm_fcoeff_XiD_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr hB k h0o
    rwa [mul_zero, sub_zero, mul_div_assoc] at h1
  have hzero := (fcoeff_XiD_transport hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr 0 h0o).2
  obtain ⟨T, hTdef⟩ : ∃ T, T = 9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  have hexp2 : 9 / 4 * (B / h ^ 2) * cConst1 (r / 8)
        * Real.exp (-(2 * ((aSing - κ₀ * h) / h)))
      = T / h ^ 2 * Real.exp (-(2 * aSing / h)) := by
    have h1 : -(2 * ((aSing - κ₀ * h) / h)) = 2 * κ₀ + -(2 * aSing / h) := by
      field_simp
      ring
    rw [h1, Real.exp_add, hTdef]
    ring
  have htail : ∀ b : ℂ, |b.im| < r / 8 →
      ‖XiD g h z a 0 b - fcoeff (XiD g h z a 0) 1 * cexp (I * b)
        - fcoeff (XiD g h z a 0) (-1) * cexp (-(I * b))‖
        ≤ T / h ^ 2 * Real.exp (-(2 * aSing / h)) := by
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
  -- the point `b` with `a(0, b) = θ`
  obtain ⟨b, hb1, hb0⟩ := hA.surj0 θ (by simpa using hr)
  have hbim : |b.im| ≤ r / 24 := by
    have h1 := (Complex.abs_im_le_norm (b - θ)).trans hb1
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  have hbn : ‖b - θ‖ ≤ K * h := by
    have h1 := hA.near_K 0 h0I b (by linarith)
    rw [hb0, hd0, norm_sub_rev] at h1
    exact h1.trans (by gcongr)
  obtain ⟨d1, d2⟩ := norm_deriv_a_sub_one_le hA hr h0I (b := b) (by linarith)
  rw [hd0] at d1
  have hKr : 0 ≤ 4 * K / r := by positivity
  have hP := partTh_mul_deriv hA hT hϱ₂ hh hz1 hySlt hr'.le h0I (b := b) (by linarith)
  rw [hb0, hz0] at hP
  have hL := Lh_pos hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hX1 : h * fcoeff (XiD g h z a 0) 1 = -I * Xh g h z a * Lh h := by
    have e1 : (Real.exp (aSing / h) : ℂ) * (Real.exp (-(aSing / h)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have e2 : (h : ℂ) ^ 2 * (h : ℂ)⁻¹ = h := by field_simp
    unfold Xh Lh
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    calc (h : ℂ) * fcoeff (XiD g h z a 0) 1
        = -(I * I) * ((h : ℂ) ^ 2 * (h : ℂ)⁻¹) * ((Real.exp (aSing / h) : ℂ)
            * (Real.exp (-(aSing / h)) : ℂ)) * fcoeff (XiD g h z a 0) 1 := by
          rw [e1, e2, I_mul_I]
          ring
      _ = _ := by ring
  have hT₀ := htail β₀ (by linarith)
  rw [hΞ0] at hT₀
  have hfin := splitting_arith hh hL hP (htail b (by linarith)) hT₀ hX1
    (d1.trans (by gcongr : 4 * K / r * (h / aSing) ≤ 4 * K / r * h)) d2 hbn hβn hKh hX
  refine hfin.trans ?_
  -- `8 h τ ≤ 8 T h L_h`
  have h1 : Real.exp (-(aSing / h)) ≤ h := by
    have h2 := Real.add_one_le_exp (aSing / h)
    have h3 : 1 / h ≤ Real.exp (aSing / h) := by
      have : 1 / h ≤ aSing / h := by gcongr
      linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hh, ← one_div]
    exact h3
  have h2 : 8 * h * (T / h ^ 2 * Real.exp (-(2 * aSing / h)))
      = 8 * T * Real.exp (-(aSing / h)) * Lh h := by
    have h3 : Real.exp (-(2 * aSing / h)) = Real.exp (-(aSing / h)) * Real.exp (-(aSing / h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold Lh
    rw [h3]
    field_simp
  rw [h2]
  have h4 : 8 * T * Real.exp (-(aSing / h)) * Lh h ≤ 8 * T * h * Lh h := by gcongr
  refine (add_le_add le_rfl h4).trans (le_of_eq ?_)
  rw [← hTdef]
  ring

end

/-- **The splitting function of the periodic problem before the passage to the limit**:
`|∂_θ 𝒟(0, θ) + 2 L_h U_h(zg) sin θ| ≤ C h L_h` for `0 < h < h₁`, `|z| ≤ R₀` and real `θ`. -/
theorem splitting_function_TSol {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ θ : ℝ,
      ‖partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * Uh g h z * Complex.sin θ‖ ≤ C * h * Lh h := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  obtain ⟨κA, K, AE, hK, hOne⟩ := oneAngle_TSol_fix hR₀ hg one_pos (ρ := 1 / 4) (ς := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨κ₂, h₃, C_E, hκ₂1, hh₃, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨h₄, hh₄, h85⟩ := lemma_8_1_item5_TSol hR₀ hg one_pos (ϱ₁ := 1) one_pos one_lt_two
  obtain ⟨κ₀, hκ₀⟩ : ∃ x : ℝ, x = max κA (κ₂ + 1) := ⟨_, rfl⟩
  have hκ1 : κA ≤ κ₀ := hκ₀ ▸ le_max_left _ _
  have hκ2 : κ₂ + 1 ≤ κ₀ := hκ₀ ▸ le_max_right _ _
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨-, -, h₁, hh₁, hOne'⟩ := hOne κ₀ hκ1
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 1 / 4 - 3 * (1 / 32) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; norm_num
  obtain ⟨B, hBdef⟩ : ∃ B, B = 8 * C_E * R₀ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hc1 : 0 ≤ cConst1 (r / 8) := tsum_nonneg fun n => (Real.exp_pos _).le
  obtain ⟨T, hTdef⟩ : ∃ T, T = 9 / 4 * B * cConst1 (r / 8) * Real.exp (2 * κ₀) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  obtain ⟨X, hXdef⟩ : ∃ X, X = 9 / 4 * B * Real.exp κ₀ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C, C = K * (18 + 80 / r) + X + T + T * (32 / r) := ⟨_, rfl⟩
  have hK' : 0 ≤ K * (18 + 80 / r) := by positivity
  have hT' : 0 ≤ T * (32 / r) := by positivity
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  obtain ⟨C₄, hC₄def⟩ : ∃ C₄, C₄ = C * ((1 + C) ^ 3 * C * Real.exp C + C * (3 + 3 * C + C ^ 2))
      + (1 + C) ^ 3 * C / aSing := ⟨_, rfl⟩
  have hC₄ : 0 ≤ C₄ := by rw [hC₄def]; positivity
  refine ⟨16 * K * X + 16 * K / r * X + 8 * T + 2 * C₄,
    min (min (min h₁ h₃) h₄) (min (min 1 (1 / (3 * (K + 1)))) (aSing / (κ₀ + 1))),
    by positivity, by positivity, fun h hh hlt z hz θ => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨⟨l1, l3⟩, l4⟩, ⟨l5, l6⟩, l7⟩ := hlt
  have hKh : K * h ≤ 1 / 3 := by
    rw [lt_div_iff₀ (by positivity)] at l6
    linarith
  have hκa : (κ₀ + 1) * h < aSing := by
    rw [lt_div_iff₀ (by linarith)] at l7
    linarith
  have hyS : 0 < aSing - κ₀ * h := by linarith
  have hT := hsol h hh l3
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hκ02 : κ₂ * h + h ≤ κ₀ * h := by
    have h1 : (κ₂ + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ2 hh.le
    linarith
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by linarith
  obtain ⟨a, W₀, H₀, hA, -⟩ := (hOne' h hh l1).2 z hz
  obtain ⟨-, hzero, hdd⟩ := h85 h hh l4 z hz
  have hBseg : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < 1 / 4 - 1 / 32 →
      ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B / h ^ 2 := by
    intro y hy θ hθ
    have hyabs : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
    have h1 := norm_partU_D_seg_le hT zero_le_one two_pos hCE.le hh hκ₂h
      (lt_of_le_of_lt hyabs hySlt) (θ := θ) (by change |θ.im| < 1; linarith) hz hz1
    refine h1.trans ?_
    have hδ : h ≤ aSing * dlt aSing y := by
      have h2 : h ≤ dlt aSing y := by
        unfold dlt
        linarith
      calc h ≤ dlt aSing y := h2
        _ ≤ aSing * dlt aSing y := le_mul_of_one_le_left (by linarith) ha1
    calc 8 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3 ≤ 8 * C_E * R₀ * h / h ^ 3 := by gcongr
      _ = B / h ^ 2 := by
          rw [hBdef]
          field_simp
  rw [← hrdef] at hA
  have hr' : (1 / 4 - 1 / 32 : ℝ) < 1 := by norm_num
  have hXn := norm_Xh_le hA hT zero_le_one two_pos hh hκ₂h hz1 hySlt hr' hr hyS hBseg
  rw [← hXdef] at hXn
  have hU := norm_Uh_sub_Xh_le hA hT zero_le_one two_pos hh l5.le hκ₂h hz1 hySlt hr' hr hK hyS
    hBseg hzero hdd (C := C) (by linarith) (by rw [← hXdef]; linarith)
    (by rw [← hTdef]; linarith) (by rw [← hTdef]; linarith)
  rw [← hC₄def] at hU
  have h1 := norm_dth_sub_le hA hT zero_le_one two_pos hh hκ₂h hz1 hySlt hr' hr hK hyS hBseg
    hzero hKh hXn θ
  rw [← hTdef] at h1
  have hL := Lh_pos hh
  have hs : ‖Complex.sin θ‖ ≤ 1 := by
    rw [← Complex.ofReal_sin, Complex.norm_real]
    exact Real.abs_sin_le_one θ
  have h2 : ‖2 * Lh h * (Uh g h z - Xh g h z a) * Complex.sin θ‖ ≤ 2 * Lh h * (C₄ * h) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hL.le]
    calc _ ≤ 2 * Lh h * (C₄ * h) * 1 := by gcongr
      _ = _ := mul_one _
  have e : partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * Uh g h z * Complex.sin θ
      = (partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * Xh g h z a * Complex.sin θ)
        + 2 * Lh h * (Uh g h z - Xh g h z a) * Complex.sin θ := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

end Separatrix.Dynamics

namespace Separatrix.Main

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real Interval

/-- **The splitting function of the periodic problem**: for the profile `zg`, uniformly in real `θ`,
`∂_θ 𝒟(0, θ) = -2 L_h (χ[zg] sin θ + o(1))` as `h → 0`. -/
theorem splitting_function {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ θ : ℝ,
      ‖partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * chiStokes g z * Complex.sin θ‖
        ≤ ε * Lh h := by
  obtain ⟨C, h₁, hC, hh₁, H⟩ := splitting_function_TSol hg (R₀ := ‖z‖ + 1) (by positivity)
  have h2 := (Metric.tendsto_nhds.mp (def_8_4 hg z).2) (ε / 4) (by positivity)
  obtain ⟨h₂, hh₂, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h2
  refine ⟨min (min h₁ h₂) (ε / (2 * (C + 1))), lt_min (lt_min hh₁ hh₂) (by positivity),
    fun h hh hlt θ => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hL := Lh_pos hh
  have h4 := H h hh l1 z (by linarith) θ
  have h5 : ‖Uh g h z - chiStokes g z‖ < ε / 4 := by
    have := h3 ⟨hh, l2⟩
    rwa [mem_ofPred_eq, dist_eq_norm] at this
  have h6 : C * h ≤ ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at l3
    linarith
  have hs : ‖Complex.sin θ‖ ≤ 1 := by
    rw [← Complex.ofReal_sin, Complex.norm_real]
    exact Real.abs_sin_le_one θ
  have h7 : ‖2 * Lh h * (Uh g h z - chiStokes g z) * Complex.sin θ‖ ≤ 2 * Lh h * (ε / 4) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hL.le]
    calc _ ≤ 2 * Lh h * (ε / 4) * 1 := by gcongr
      _ = _ := mul_one _
  have e : partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * chiStokes g z * Complex.sin θ
      = (partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * Uh g h z * Complex.sin θ)
        - 2 * Lh h * (Uh g h z - chiStokes g z) * Complex.sin θ := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add h4 h7).trans ?_)
  have h8 : C * h * Lh h ≤ ε / 2 * Lh h := by gcongr
  linarith

/-- **The area of the lobe**: the area between the two manifolds over the interval `[0, π]` between
the symmetric homoclinic points is `∫₀^π |∂_θ 𝒟(0, θ)| dθ = 4 L_h (|χ[zg]| + o(1))`. This is the
formula of the last remark of Appendix A, `𝒜 = 4L_h(|χ[zg]| + o(1))`. -/
theorem lobe_area {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) :
    Tendsto (fun h : ℝ => (∫ θ in (0 : ℝ)..π, ‖partTh (DS g h z) (0, (θ : ℂ))‖) / (4 * Lh h))
      (𝓝[>] 0) (𝓝 ‖chiStokes g z‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, -, -, hsol⟩ := E1_exists (R₀ := ‖z‖ + 1) (by positivity) hg
    one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨h₂, hh₂, H⟩ := splitting_function hg z (half_pos hε)
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (min h₁ h₂) (1 / κ₁) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hL := Lh_pos hh
  have hκh : κ₁ * h < aSing := by
    rw [lt_div_iff₀ (by linarith)] at l3
    linarith [three_half_lt_aSing]
  have hT := hsol h hh l1
  -- the continuity in `θ`
  have hcont : Continuous fun θ : ℝ => partTh (DS g h z) (0, (θ : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h3 := analyticAt_DS hT two_pos (by linarith : ‖z‖ < ‖z‖ + 1 + 1) (y := 0)
      (by rw [abs_zero]; linarith) (θ := (θ : ℂ)) (by simp)
    rw [Complex.ofReal_zero, zero_mul] at h3
    have h4 : ContinuousAt (partTh (DS g h z)) (0, (θ : ℂ)) :=
      (h3.fderiv.continuousAt).clm_apply continuousAt_const
    exact ContinuousAt.comp (f := fun θ : ℝ => (((0 : ℂ), (θ : ℂ)) : ℂ × ℂ)) h4
      (by fun_prop)
  -- the comparison with `2 L_h |χ| sin θ`
  have hsin : ∫ θ in (0 : ℝ)..π, 2 * Lh h * ‖chiStokes g z‖ * Real.sin θ
      = 4 * Lh h * ‖chiStokes g z‖ := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have hdiff : |(∫ θ in (0 : ℝ)..π, ‖partTh (DS g h z) (0, (θ : ℂ))‖)
      - 4 * Lh h * ‖chiStokes g z‖| ≤ ε / 2 * Lh h * π := by
    rw [← hsin, ← intervalIntegral.integral_sub (hcont.norm.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ =>
        2 * Lh h * ‖chiStokes g z‖ * Real.sin θ).intervalIntegrable _ _)]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
      (C := ε / 2 * Lh h) (f := fun θ : ℝ => ‖partTh (DS g h z) (0, (θ : ℂ))‖
        - 2 * Lh h * ‖chiStokes g z‖ * Real.sin θ) (fun θ hθ => by
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
      have h4 := H h hh l2 θ
      have h5 := abs_norm_sub_norm_le (partTh (DS g h z) (0, (θ : ℂ)))
        (-(2 * Lh h * chiStokes g z * Complex.sin θ))
      rw [sub_neg_eq_add, norm_neg] at h5
      have h6 : ‖2 * Lh h * chiStokes g z * Complex.sin θ‖
          = 2 * Lh h * ‖chiStokes g z‖ * Real.sin θ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hL.le, ← Complex.ofReal_sin, Complex.norm_real,
          Real.norm_of_nonneg hs0]
      rw [h6] at h5
      rw [Real.norm_eq_abs]
      exact h5.trans h4)
    rwa [sub_zero, abs_of_pos Real.pi_pos, Real.norm_eq_abs] at h3
  have e : (∫ θ in (0 : ℝ)..π, ‖partTh (DS g h z) (0, (θ : ℂ))‖) / (4 * Lh h) - ‖chiStokes g z‖
      = ((∫ θ in (0 : ℝ)..π, ‖partTh (DS g h z) (0, (θ : ℂ))‖) - 4 * Lh h * ‖chiStokes g z‖)
        / (4 * Lh h) := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : 0 < 4 * Lh h),
    div_lt_iff₀ (by positivity)]
  refine hdiff.trans_lt ?_
  have hpi : π < 4 := by linarith [Real.pi_lt_d2]
  have h9 : 0 < ε * Lh h := by positivity
  nlinarith

end Separatrix.Main
