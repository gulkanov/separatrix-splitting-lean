module

public import Separatrix.Dynamics.Lemma81Modes

/-!
# Lemma 8.1, item 3, for the solution of (E1)

Item 3 of Lemma 8.1: the bound
`|Ξ_k(y)| ≤ C₇ h^{-2} e^{-3ρ₂|k|/4} e^{-(|k|/h)(y_* - y sgn k)}` of the Fourier coefficients of
`Ξ = -h⁻¹ ∂_β X`. As in the paper: `|∂_u 𝒟(iy, θ)| ≤ |ψ₀(iy)|² |E^u - E^s| ≤ C h δ^{-3}`, hence
by item 1 and `|1 + H| ≥ 1/2` the function `Ξ(y₁, ·)` is bounded by `C h^{-2}` on the strip of
width `ρ₂`, `|Ξ_k(y₁)| ≤ C h^{-2} e^{-ρ₂|k|}`, and the transport of item 2 from `y₁` to `y`
gives the factor `e^{(k/h)(y - y₁)} e^{(|k|/h)(|W₀(y)| + |W₀(y₁)|)}`, where
`(|k|/h) · 2 sup |W₀| ≤ ρ₂|k|/4`. Here `y₁` runs over the open interval and the bound at
`y₁ = ±y_*` is obtained in the limit.

* `norm_fcoeff_le_strip`: `|c_k(F)| ≤ M e^{-σ|k|}` when `F` is periodic only on the strip.
* `deriv_add_two_pi_strip`: the derivative of a function periodic on the strip is periodic.
* `partU_D_eq_of_sol`: `∂_u 𝒟 = ψ₀² (E^u - E^s)` (formula (8.2)) for a given solution.
* `norm_psi0_sq_mul_Eu_le`, `norm_partU_D_seg_le`: `|ψ₀(iy)|² |E^u(iy, θ)| ≤ 4 C_E R₀ h/(aδ)³`
  and `|∂_u 𝒟(iy, θ)| ≤ 8 C_E R₀ h/(aδ)³` on the segment.
* `norm_W0_le`: `|W₀(y)| ≤ A_W h²/δ(y)` for the zero mode of `W` when `E₁ = 0`, `H₁ = 0`.
* `lemma_8_1_item3_core`: item 3 for given objects of Lemma 7.2 satisfying item 2.
* `lemma_8_1_item3_TSol`: **Lemma 8.1, item 3**, for the solution of (E1),
  `C₇ = 16 C_E R₀/a³`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- **The decay of the Fourier coefficients** (`norm_fcoeff_le`) for `F` holomorphic, bounded and
`2π`-periodic only on the strip `|Im w| < σ`. -/
theorem norm_fcoeff_le_strip {F : ℂ → ℂ} {σ M : ℝ} (hσ : 0 < σ)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ})
    (hper : ∀ w : ℂ, |w.im| < σ → F (w + 2 * π) = F w)
    (hM : ∀ w : ℂ, |w.im| < σ → ‖F w‖ ≤ M) (k : ℤ) :
    ‖fcoeff F k‖ ≤ M * Real.exp (-(σ * |(k : ℝ)|)) := by
  classical
  set G : ℂ → ℂ := fun w => if |w.im| < σ then F w else 0 with hG
  have hGF : ∀ w : ℂ, |w.im| < σ → G w = F w := fun w hw => by simp [hG, hw]
  have hGper : ∀ w, G (w + 2 * π) = G w := by
    intro w
    have him : (w + 2 * π).im = w.im := by simp
    by_cases hw : |w.im| < σ
    · rw [hGF w hw, hGF _ (by rwa [him]), hper w hw]
    · simp [hG, him, hw]
  have hGd : DifferentiableOn ℂ G {w : ℂ | |w.im| < σ} := hF.congr fun w hw => hGF w hw
  have hGM : ∀ w : ℂ, |w.im| < σ → ‖G w‖ ≤ M := fun w hw => by rw [hGF w hw]; exact hM w hw
  have hc : fcoeff G k = fcoeff F k := by
    unfold fcoeff
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hGF (x : ℂ) (by simpa using hσ)]
  rw [← hc]
  exact norm_fcoeff_le hσ hGd hGper hGM k

/-- The derivative of a function `2π`-periodic on the open strip is `2π`-periodic there. -/
theorem deriv_add_two_pi_strip {F : ℂ → ℂ} {σ : ℝ}
    (hper : ∀ w : ℂ, |w.im| < σ → F (w + 2 * π) = F w) {w : ℂ} (hw : |w.im| < σ) :
    deriv F (w + 2 * π) = deriv F w := by
  have h2 : (fun v => F (v + 2 * π)) =ᶠ[𝓝 w] F := by
    filter_upwards [(isOpen_imStrip σ).mem_nhds hw] with v hv
    exact hper v hv
  rw [← deriv_comp_add_const F (2 * π : ℂ) w, h2.deriv_eq]

/-- **Formula (8.2)**, `∂_u 𝒟 = ψ₀² (E^u - E^s)`, `𝒟(u, θ) = T(u, θ) + T(-u, -θ)`, for a given
solution of (E1) (the first half of `formula_8_2_TSol`). -/
theorem partU_D_eq_of_sol {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hκ₁h : 0 ≤ κ₁ * h)
    {z : ℂ} (hz1 : ‖z‖ < R₀ + 1) {u θ : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hu' : -u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hθ : θ ∈ strip σ) :
    partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (u, θ)
      = psi0 u ^ 2 * (Eu (TSol g h) u θ z - Eu (TSol g h) (-u) (-θ) z) := by
  obtain ⟨hGan, -, hEuG⟩ := e1Sol_sliceD hT hz1
  set G : ℂ × ℂ → ℂ := fun x => TSol g h x.1 x.2 z with hG
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have hm : ((u, θ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := ⟨hu, hθ⟩
  have hm' : ((-u, -θ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := ⟨hu', hθ'⟩
  have hd : DifferentiableAt ℂ G (u, θ) := (hGan _ hm).differentiableAt
  have hd' : DifferentiableAt ℂ G (-(u, θ)) := (hGan _ hm').differentiableAt
  have hD : (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      = fun p => G p + (fun p => G (-p)) p := rfl
  obtain ⟨hnu, -⟩ := partU_neg_comp hd'
  have hd'' : DifferentiableAt ℂ (fun p : ℂ × ℂ => G (-p)) (u, θ) :=
    hd'.comp (u, θ) differentiableAt_id.neg
  have hsU : partU (fun p : ℂ × ℂ => G p + (fun p => G (-p)) p) (u, θ)
      = partU G (u, θ) + partU (fun p => G (-p)) (u, θ) := by
    unfold partU
    rw [fderiv_fun_add hd hd'']
    rfl
  have hneg : -((u, θ) : ℂ × ℂ) = ((-u, -θ) : ℂ × ℂ) := rfl
  rw [hneg] at hnu
  have hc : Complex.cosh u ≠ 0 := cosh_ne_zero_of_D hϱ₁ hκ₁h hu
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hc
  have hE1 := hEuG _ hm
  have hE2 := hEuG _ hm'
  simp only at hE1 hE2
  rw [psi0_neg] at hE2
  have hU1 : partU G (u, θ) = psi0 u ^ 2 * (1 + Eu (TSol g h) u θ z) := by
    rw [hE1]
    field_simp
    ring
  have hU2 : partU G (-u, -θ) = psi0 u ^ 2 * (1 + Eu (TSol g h) (-u) (-θ) z) := by
    rw [hE2]
    field_simp
    ring
  rw [hD, hsU, hnu, hU1, hU2]
  ring

/-- `|ψ₀(iy)|² |E^u(iy, θ)| ≤ 4 C_E R₀ h/(a δ(y))³` on the segment: the factor `|cosh(iy)|²` of
the bound of (E1) on `D^out` cancels `|ψ₀(iy)|² = 4/|cosh(iy)|²`. -/
theorem norm_psi0_sq_mul_Eu_le {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₂ : 0 < ϱ₂) (hCE : 0 ≤ C_E) (hh : 0 ≤ h)
    (hκ₁h : 0 ≤ κ₁ * h) {y : ℝ} (hy : |y| < aSing - κ₁ * h) {θ z : ℂ}
    (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀) :
    ‖psi0 ((y : ℂ) * I)‖ ^ 2 * ‖Eu T ((y : ℂ) * I) θ z‖
      ≤ 4 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  have hmem : ((y : ℂ) * I) ∈ Dout ϱ₂ κ₁ h := by
    rcases seg_mem_D (ϱ₁ := 0) hϱ₂ hy with h' | h'
    · exfalso
      have : ((y : ℂ) * I).re = 0 := by simp
      change ((y : ℂ) * I).re < -0 at h'
      linarith
    · exact h'
  have hb := hT.bound_out _ hmem θ hθ z hz
  have hc : Complex.cosh ((y : ℂ) * I) ≠ 0 := cosh_ne_zero_of_D le_rfl hκ₁h (Or.inr hmem)
  have hcn : 0 < ‖Complex.cosh ((y : ℂ) * I)‖ := norm_pos_iff.mpr hc
  have hpc : ‖psi0 ((y : ℂ) * I)‖ ^ 2 * ‖Complex.cosh ((y : ℂ) * I)‖ ^ 2 = 4 := by
    rw [psi0, norm_div]
    field_simp
    norm_num
  have hden : aSing * dlt aSing y ≤ ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ := by
    have e : ((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2 = ((aSing ^ 2 - y ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hya : |y| < aSing := by linarith
    have hpos : 0 ≤ aSing ^ 2 - y ^ 2 := by nlinarith [abs_nonneg y]
    rw [abs_of_nonneg hpos]
    unfold dlt
    nlinarith [abs_nonneg y]
  have hden0 : 0 < aSing * dlt aSing y := mul_pos ha0 hδ
  calc ‖psi0 ((y : ℂ) * I)‖ ^ 2 * ‖Eu T ((y : ℂ) * I) θ z‖
      ≤ ‖psi0 ((y : ℂ) * I)‖ ^ 2 * (C_E * ‖z‖ * h * ‖Complex.cosh ((y : ℂ) * I)‖ ^ 2
          / ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3) := by gcongr
    _ = C_E * ‖z‖ * h * (‖psi0 ((y : ℂ) * I)‖ ^ 2 * ‖Complex.cosh ((y : ℂ) * I)‖ ^ 2)
          / ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by ring
    _ = 4 * C_E * ‖z‖ * h / ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by rw [hpc]; ring
    _ ≤ 4 * C_E * R₀ * h / ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by gcongr
    _ ≤ 4 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3 := by
        have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans hz
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-- `|∂_u 𝒟(iy, θ)| ≤ 8 C_E R₀ h/(a δ(y))³` on the segment (formula (8.2) and
`norm_psi0_sq_mul_Eu_le` at `(iy, θ)` and `(-iy, -θ)`). -/
theorem norm_partU_D_seg_le {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₁h : 0 ≤ κ₁ * h) {y : ℝ} (hy : |y| < aSing - κ₁ * h)
    {θ z : ℂ} (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀) (hz1 : ‖z‖ < R₀ + 1) :
    ‖partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) ((y : ℂ) * I, θ)‖
      ≤ 8 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3 := by
  have hy' : |(-y)| < aSing - κ₁ * h := by rwa [abs_neg]
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have hu' : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by rw [e]; exact seg_mem_D hϱ₂ hy'
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  rw [partU_D_eq_of_sol hT hϱ₁ hκ₁h hz1 (seg_mem_D hϱ₂ hy) hu' hθ, norm_mul, norm_pow]
  have h1 := norm_psi0_sq_mul_Eu_le hT hϱ₂ hCE hh.le hκ₁h hy hθ hz
  have h2 := norm_psi0_sq_mul_Eu_le hT hϱ₂ hCE hh.le hκ₁h hy' hθ' hz
  have hψ : psi0 ((((-y : ℝ)) : ℂ) * I) = psi0 ((y : ℂ) * I) := by rw [← e, psi0_neg]
  have hd : dlt aSing (-y) = dlt aSing y := by unfold dlt; rw [abs_neg]
  rw [hψ, hd, ← e] at h2
  calc ‖psi0 ((y : ℂ) * I)‖ ^ 2
        * ‖Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖
      ≤ ‖psi0 ((y : ℂ) * I)‖ ^ 2 * (‖Eu (TSol g h) ((y : ℂ) * I) θ z‖
          + ‖Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ 8 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3 := by
        rw [mul_add]
        have e8 : 8 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3
            = 4 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3
              + 4 * C_E * R₀ * h / (aSing * dlt aSing y) ^ 3 := by ring
        rw [e8]
        exact add_le_add h1 h2

/-- **The bound of the zero mode `W₀`** (Lemma 7.2, item 3) for `E₁ = 0` and `H₁ = 0` on the
segment: `|W₀(y)| ≤ (A₀ + 20 A_E²) h²/δ(y)`, `W₀ = (𝒢[-E(1 + H)])₀`. -/
theorem norm_W0_le {ρ a h κ₀ AE A0 : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (a - κ₀ * h) H1)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), H1 k y = 0)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    (ν : ℝ) {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + 0) (oneF + (embF HB + H1))) 0 y‖
      ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / dlt a y := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : 0 ≤ yS := by rw [hySdef]; linarith
  have h0 : FinNorm ρ yS (0 : ℤ × ℤ → ℝ → ℂ) := ⟨fun k => continuous_const, by simp [supY]⟩
  have hsplit := rhs_split hρ hh hκ hyS hEB hHB h0 hH1
  have e : gOp (ν, 1 / h) yS (-convF yS (embF EB + 0) (oneF + (embF HB + H1))) 0 y
      = gMode 0 yS ((-EB - convF1 yS EB HB) 0) y := by
    unfold gOp
    have hl : lamK (ν, 1 / h) 0 = 0 := by simp [lamK]
    rw [hl]
    unfold gMode
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hg0 : gStart 0 yS = 0 := by simp [gStart]
    rw [hg0] at hv
    have hv' : v ∈ Icc (-yS) yS :=
      ordConnected_Icc.uIcc_subset ⟨by linarith, hyS0⟩ hy hv
    rw [hsplit 0 v hv', ← hySdef]
    have hz : ∀ k, H1 k (clampY yS v) = 0 := fun k => hH10 k _ (clampY_mem hyS0 v)
    have hr : rhsFull yS (embF EB) 0 (embF HB) H1 0 v = 0 := by
      simp [rhsFull, convF, hz]
    simp [Pi.add_apply, hr, embF]
  rw [e]
  exact lemma_7_2_item_3_zero_mode hρ hh hκ hyS hEB hA hHB hHBn hmean hy

/-- `X(y₁, b) = 𝒟(iy₁, 𝔞(0, b))` is holomorphic on the strip `|Im b| < ρ - 3ς`, with
`X'(b) = ∂_β (𝒟(iy₁, 𝔞(β)))(0, 1)` at `β = (0, b)`, for an analytic `𝔞` with values in
`𝕋²_{ρ-ς}`. -/
theorem hasDerivAt_X_TSol {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {yS : ℝ} (hySlt : yS < aSing - κ₂ * h) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Icc (-yS) yS) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (hmem : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς))
    (han : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς))) {b : ℂ} (hb : |b.im| < ρ - 3 * ς) :
    HasDerivAt (fun b' => DTSol g h z y₁ (𝔞 (0, b')))
      (fderiv ℂ (fun β => DTSol g h z y₁ (𝔞 β)) ((0 : ℂ), b) ((0 : ℂ), (1 : ℂ))) b := by
  have hr0 : 0 < ρ - 3 * ς := lt_of_le_of_lt (abs_nonneg _) hb
  have hβ : ((0 : ℂ), b) ∈ polyStrip (ρ - 3 * ς) := ⟨by simpa using hr0, hb⟩
  have hα := hmem _ hβ
  have hα2 : |(𝔞 ((0 : ℂ), b)).2.im| < σ / 2 := by linarith [hα.2]
  obtain ⟨L, Dα, -, hDα, -, -⟩ := transport_DTSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hySlt hy₁
    hα2 0
  have hd : DifferentiableAt ℂ (fun β => DTSol g h z y₁ (𝔞 β)) ((0 : ℂ), b) :=
    hDα.differentiableAt.comp _ (han _ hβ).differentiableAt
  have hinr : HasFDerivAt (fun b' : ℂ => ((0 : ℂ), b')) (ContinuousLinearMap.inr ℂ ℂ ℂ) b :=
    (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt
  have hcomp := (hd.hasFDerivAt.comp b hinr).hasDerivAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hcomp
  exact hcomp

/-- **The bound `|Ξ(y₁, b)| ≤ 16 C_E R₀ a^{-3} h^{-2}`** on the strip `|Im b| < ρ - 3ς`, for
`Ξ = -h⁻¹ ∂_b 𝒟(iy₁, 𝔞(0, b))`: by item 1 `∂_u 𝒟 = (1 + H) Ξ`, `|1 + H| ≥ 1/2` and
`|∂_u 𝒟(iy₁, θ)| ≤ 8 C_E R₀ h/(aδ)³`, `δ ≥ κ₀ h ≥ h`. -/
theorem norm_Xi_le_TSol {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {ρ ς κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hκ1 : 1 ≤ κ₀) (hκa : κ₀ * h ≤ aSing) (hySlt : aSing - κ₀ * h < aSing - κ₂ * h)
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hAκ : 40 * AE ≤ κ₀) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hHBn : normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (aSing - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
        (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
          (embF HB) H1) k y = H1 k y)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
      𝔞 β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y₁ (𝔞 β) = β)
    (h𝔞an : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)))
    (h𝔞l : ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y₁ α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y₁ α) = α)
    {b : ℂ} (hb : |b.im| < ρ - 3 * ς) :
    ‖-((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y₁ (𝔞 (0, b'))) b‖
      ≤ 16 * C_E * R₀ / aSing ^ 3 / h ^ 2 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hκ0 : 0 < κ₀ := by linarith
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  set yS := aSing - κ₀ * h with hySdef
  have hyS0 : 0 ≤ yS := by rw [hySdef]; linarith
  have hr0 : 0 < ρ - 3 * ς := lt_of_le_of_lt (abs_nonneg _) hb
  have hβ : ((0 : ℂ), b) ∈ polyStrip (ρ - 3 * ς) := ⟨by simpa using hr0, hb⟩
  have hXd := hasDerivAt_X_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hySlt hρσ hς hy₁
    (fun β hβ' => (h𝔞 β hβ').1) h𝔞an hb
  obtain ⟨hα, hinv⟩ := h𝔞 _ hβ
  set α := 𝔞 ((0 : ℂ), b) with hαdef
  have hbα : α - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y₁ α
      ∈ polyStrip (ρ - 3 * ς) := by
    rw [hinv]
    exact hβ
  have h1 := lemma_8_1_item1_core hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hρ hρσ hς hκ0 hκa hySlt
    hEB hA hAκ hHB hH1 hfixB hfix1 hy₁ h𝔞l h𝔞an hα hbα
  rw [hinv] at h1
  have e1 : fderiv ℂ (fun β => DTSol g h z y₁ (𝔞 β)) ((0 : ℂ), b)
      (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
        = ((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y₁ (𝔞 (0, b'))) b := by
    rw [hXd.deriv]
    have : (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ)) = ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_smul, smul_eq_mul]
  rw [e1] at h1
  -- `|H| ≤ 1/2`
  have hH : ‖evalF (embF HB + H1) y₁ α‖ ≤ 1 / 2 := by
    have hev : evalF (embF HB + H1) y₁ α = evalF (embF HB) y₁ α := by
      unfold evalF
      congr 1
      funext m
      rw [Pi.add_apply, Pi.add_apply, hH10 m y₁ hy₁, add_zero]
    rw [hev]
    have hHB0 := normRj_le_weighted hh hκ0 hκa hHB
    have hHB2 := finNorm_embF hyS0 hHB0.1
    have hn := (norm_evalF_le hHB2.1 hy₁ (by linarith [hα.1] : |α.1.im| ≤ ρ)
      (by linarith [hα.2] : |α.2.im| ≤ ρ)).2
    rw [hHB2.2] at hn
    calc ‖evalF (embF HB) y₁ α‖ ≤ normRj ρ aSing h 0 yS HB := hn
      _ ≤ (κ₀ ^ 1)⁻¹ * normRj ρ aSing h 1 yS HB := hHB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) := by gcongr
      _ ≤ 1 / 2 := by
          rw [pow_one, inv_mul_le_iff₀ hκ0]
          linarith
  have hHn : 1 / 2 ≤ ‖1 + evalF (embF HB + H1) y₁ α‖ := by
    have := norm_sub_le (1 + evalF (embF HB + H1) y₁ α) (evalF (embF HB + H1) y₁ α)
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  -- `|∂_u 𝒟(iy₁, θ)| ≤ 8 C_E R₀ h/(aδ)³`
  have hθ : α.2 ∈ strip σ := by
    change |α.2.im| < σ
    linarith [hα.2]
  have hy₁' : |y₁| < aSing - κ₂ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy₁.1, hy₁.2⟩) hySlt
  have hP := norm_partU_D_seg_le hT hϱ₁.le hϱ₂ hCE hh hκ₂h hy₁' hθ hz hz1
  have hδ : h ≤ dlt aSing y₁ := by
    unfold dlt
    have := abs_le.mpr ⟨hy₁.1, hy₁.2⟩
    nlinarith
  have hP2 : 8 * C_E * R₀ * h / (aSing * dlt aSing y₁) ^ 3
      ≤ 8 * C_E * R₀ / aSing ^ 3 / h ^ 2 := by
    calc 8 * C_E * R₀ * h / (aSing * dlt aSing y₁) ^ 3
        ≤ 8 * C_E * R₀ * h / (aSing * h) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ = 8 * C_E * R₀ / aSing ^ 3 / h ^ 2 := by field_simp
  have hpe : partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      ((y₁ : ℂ) * I, α.2) = (1 + evalF (embF HB + H1) y₁ α)
        * (-((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y₁ (𝔞 (0, b'))) b) := by
    rw [h1]
    ring
  have hn := congrArg norm hpe
  rw [norm_mul] at hn
  calc ‖-((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y₁ (𝔞 (0, b'))) b‖
      ≤ 2 * ‖partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
          ((y₁ : ℂ) * I, α.2)‖ := by
        rw [hn]
        nlinarith [norm_nonneg
          (-((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y₁ (𝔞 (0, b'))) b)]
    _ ≤ 2 * (8 * C_E * R₀ * h / (aSing * dlt aSing y₁) ^ 3) := by gcongr
    _ ≤ 2 * (8 * C_E * R₀ / aSing ^ 3 / h ^ 2) := by gcongr
    _ = 16 * C_E * R₀ / aSing ^ 3 / h ^ 2 := by ring

/-- **The limit `y₁ → ±y_*`** in the transport bound of item 3: if
`c ≤ M e^{(k/h)(y - y₁)}` for all `y₁ ∈ (-y_*, y_*)`, then `c ≤ M e^{-(|k| y_* - k y)/h}`. -/
theorem le_of_transport_bound {c M h yS y : ℝ} {k : ℤ} (hh : 0 < h) (hy : y ∈ Ioo (-yS) yS)
    (hb : ∀ y₁ ∈ Ioo (-yS) yS, c ≤ M * Real.exp ((k / h) * (y - y₁))) :
    c ≤ M * Real.exp (-((|(k : ℝ)| * yS - k * y) / h)) := by
  have hyS_pos : -yS < yS := by linarith [hy.1, hy.2]
  set f : ℝ → ℝ := fun y₁ => M * Real.exp ((k / h) * (y - y₁)) with hf
  have hfc : Continuous f := by
    simp only [hf]
    fun_prop
  rcases le_or_gt 0 k with hk | hk
  · have hkabs : |(k : ℝ)| = k := abs_of_nonneg (by exact_mod_cast hk)
    have hlim : Tendsto f (𝓝[<] yS) (𝓝 (f yS)) :=
      hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ y₁ in 𝓝[<] yS, c ≤ f y₁ := by
      filter_upwards [Ioo_mem_nhdsLT hyS_pos] with y₁ hy₁
      exact hb y₁ hy₁
    have hfin := ge_of_tendsto hlim hev
    have e : (k / h) * (y - yS) = -((|(k : ℝ)| * yS - k * y) / h) := by
      rw [hkabs]
      field_simp
      ring
    simp only [hf, e] at hfin
    exact hfin
  · have hkabs : |(k : ℝ)| = -k := abs_of_neg (by exact_mod_cast hk)
    have hlim : Tendsto f (𝓝[>] (-yS)) (𝓝 (f (-yS))) :=
      hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ y₁ in 𝓝[>] (-yS), c ≤ f y₁ := by
      filter_upwards [Ioo_mem_nhdsGT hyS_pos] with y₁ hy₁
      exact hb y₁ hy₁
    have hfin := ge_of_tendsto hlim hev
    have e : (k / h) * (y - -yS) = -((|(k : ℝ)| * yS - k * y) / h) := by
      rw [hkabs]
      field_simp
      ring
    simp only [hf, e] at hfin
    exact hfin

/-- **Lemma 8.1, item 3, for given objects of Lemma 7.2** (one angle, `ν = 0`, `E₁ = 0`,
`H₁ = 0` on the segment): if the Fourier coefficients of `Ξ(y, ·) = -h⁻¹ ∂_β X(y, ·)`,
`X(y, b) = 𝒟(iy, 𝔞_y(0, b))`, satisfy item 2, then for `y ∈ (-y_*, y_*)`
`|Ξ_k(y)| ≤ C₇ h^{-2} e^{-3ρ₂|k|/4} e^{-(|k| y_* - k y)/h}` with `C₇ = 16 C_E R₀/a³`,
`ρ₂ = ρ - 3ς`, provided `2 A_W/κ₀ ≤ ρ₂/4`, `A_W = A₀ + 20 A_E²`. -/
theorem lemma_8_1_item3_core {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {ρ ς κ₀ AE A0 : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 3 * ς < ρ)
    (hκ1 : 1 ≤ κ₀) (hκa : κ₀ * h ≤ aSing) (hySlt : aSing - κ₀ * h < aSing - κ₂ * h)
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hAκ : 40 * AE ≤ κ₀) (hA0 : 0 ≤ A0)
    (hmean : ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖EBmode (TSol g h) z (aSing - κ₀ * h) 0 v‖ ≤ A0 * (h / dlt aSing v) ^ 2)
    (hκW : 8 * (A0 + 20 * AE ^ 2) ≤ (ρ - 3 * ς) * κ₀) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hHBn : normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (aSing - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
        (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
          (embF HB) H1) k y = H1 k y)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧
      𝔞 y β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β)
    (h𝔞an : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς)))
    (h𝔞l : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 y (α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α)
    (hper : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
      ∀ m : ℤ × ℤ, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m)
    (hΞ : ∀ k : ℤ, ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      fcoeff (fun b => -((1 / h : ℝ) : ℂ)
          * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k
        = fcoeff (fun b => -((1 / h : ℝ) : ℂ)
            * deriv (fun b' => DTSol g h z 0 (𝔞 0 (0, b'))) b) k
          * cexp (((k / h : ℝ) : ℂ) * ((y : ℂ) - I * gOp ((0 : ℝ), 1 / h)
            (aSing - κ₀ * h)
            (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
              (oneF + (embF HB + H1))) 0 y))) :
    ∀ k : ℤ, ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖fcoeff (fun b => -((1 / h : ℝ) : ℂ)
          * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k‖
        ≤ 16 * C_E * R₀ / aSing ^ 3 / h ^ 2 * Real.exp (-(3 / 4 * (ρ - 3 * ς) * |(k : ℝ)|))
          * Real.exp (-((|(k : ℝ)| * (aSing - κ₀ * h) - k * y) / h)) := by
  intro k y hy
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hκ0 : 0 < κ₀ := by linarith
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  set yS := aSing - κ₀ * h with hySdef
  have hyS0 : 0 ≤ yS := by rw [hySdef]; linarith
  set r := ρ - 3 * ς with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set W₀ : ℝ → ℂ := fun y' => gOp ((0 : ℝ), 1 / h) yS
    (-convF yS (embF (EBmode (TSol g h) z yS) + 0) (oneF + (embF HB + H1))) 0 y' with hW₀
  set X : ℝ → ℂ → ℂ := fun y' b => DTSol g h z y' (𝔞 y' (0, b)) with hXdef
  set Xi : ℝ → ℂ → ℂ := fun y' b => -((1 / h : ℝ) : ℂ) * deriv (X y') b with hXidef
  set M₁ := 16 * C_E * R₀ / aSing ^ 3 with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hmem : ∀ b : ℂ, |b.im| < r → ((0 : ℂ), b) ∈ polyStrip r := fun b hb =>
    ⟨by simpa using hr0, hb⟩
  -- `X(y₁, ·)` is holomorphic on the strip
  have hXd : ∀ y₁ ∈ Icc (-yS) yS, ∀ b : ℂ, |b.im| < r →
      HasDerivAt (X y₁)
        (fderiv ℂ (fun β => DTSol g h z y₁ (𝔞 y₁ β)) ((0 : ℂ), b) ((0 : ℂ), (1 : ℂ))) b :=
    fun y₁ hy₁ b hb => hasDerivAt_X_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hySlt hρσ hς hy₁
      (fun β hβ => (h𝔞 y₁ hy₁ β hβ).1) (h𝔞an y₁ hy₁) hb
  -- `|Ξ(y₁, b)| ≤ M₁ h^{-2}` on the strip (item 1 and `|1 + H| ≥ 1/2`)
  have hXi_bound : ∀ y₁ ∈ Icc (-yS) yS, ∀ b : ℂ, |b.im| < r → ‖Xi y₁ b‖ ≤ M₁ / h ^ 2 :=
    fun y₁ hy₁ b hb => norm_Xi_le_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hρ hρσ hς hκ1 hκa hySlt
      hEB hA hAκ hHB hHBn hH1 hfixB hfix1 hH10 hy₁ (h𝔞 y₁ hy₁) (h𝔞an y₁ hy₁) (h𝔞l y₁ hy₁) hb
  -- `|Ξ_k(y₁)| ≤ M₁ h^{-2} e^{-r|k|}`
  have hXk_bound : ∀ y₁ ∈ Icc (-yS) yS,
      ‖fcoeff (Xi y₁) k‖ ≤ M₁ / h ^ 2 * Real.exp (-(r * |(k : ℝ)|)) := by
    intro y₁ hy₁
    have hdiffX : DifferentiableOn ℂ (X y₁) {w : ℂ | |w.im| < r} :=
      fun b hb => (hXd y₁ hy₁ b hb).differentiableAt.differentiableWithinAt
    have hdiff : DifferentiableOn ℂ (Xi y₁) {w : ℂ | |w.im| < r} :=
      (hdiffX.deriv (isOpen_imStrip r)).const_mul _
    have hXper : ∀ w : ℂ, |w.im| < r → X y₁ (w + 2 * π) = X y₁ w := by
      intro w hw
      have h1 := hper y₁ hy₁ _ (hmem w hw) (0, 1)
      have e : ((0 : ℂ), w) + angShift (0, 1) = ((0 : ℂ), w + 2 * π) := by
        ext <;> simp [angShift]
      rw [e] at h1
      simp only [hXdef]
      rw [h1]
      have e2 : 𝔞 y₁ ((0 : ℂ), w) + angShift (0, 1)
          = ((𝔞 y₁ ((0 : ℂ), w)).1, (𝔞 y₁ ((0 : ℂ), w)).2 + 2 * π) := by
        ext <;> simp [angShift]
      rw [e2, DTSol_add_two_pi]
    have hper' : ∀ w : ℂ, |w.im| < r → Xi y₁ (w + 2 * π) = Xi y₁ w := by
      intro w hw
      simp only [hXidef]
      rw [deriv_add_two_pi_strip hXper hw]
    exact norm_fcoeff_le_strip hr0 hdiff hper' (hXi_bound y₁ hy₁) k
  -- `|W₀| ≤ A_W h/κ₀`
  have hW : ∀ v ∈ Icc (-yS) yS, ‖W₀ v‖ ≤ (A0 + 20 * AE ^ 2) * h / κ₀ := by
    intro v hv
    have h1 := norm_W0_le hρ hh hκ0 hκa hEB hA hHB hHBn hH1 hH10 hmean 0 hv
    have hδ : κ₀ * h ≤ dlt aSing v := by
      unfold dlt
      have := abs_le.mpr ⟨hv.1, hv.2⟩
      linarith
    have hAW : 0 ≤ A0 + 20 * AE ^ 2 := by positivity
    calc ‖W₀ v‖ ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / dlt aSing v := h1
      _ ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / (κ₀ * h) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hδ
      _ = (A0 + 20 * AE ^ 2) * h / κ₀ := by field_simp
  -- the transport from `y₁` to `y`
  have hstep : ∀ y₁ ∈ Ioo (-yS) yS, ‖fcoeff (Xi y) k‖
      ≤ M₁ / h ^ 2 * Real.exp (-(3 / 4 * r * |(k : ℝ)|)) * Real.exp ((k / h) * (y - y₁)) := by
    intro y₁ hy₁
    have e : fcoeff (Xi y) k = fcoeff (Xi y₁) k
        * cexp (((k / h : ℝ) : ℂ) * (((y : ℂ) - I * W₀ y) - ((y₁ : ℂ) - I * W₀ y₁))) := by
      have h1 : fcoeff (Xi y) k = fcoeff (Xi 0) k
          * cexp (((k / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)) := hΞ k y hy
      have h2 : fcoeff (Xi y₁) k = fcoeff (Xi 0) k
          * cexp (((k / h : ℝ) : ℂ) * ((y₁ : ℂ) - I * W₀ y₁)) := hΞ k y₁ hy₁
      rw [h1, h2, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    rw [e, norm_mul, Complex.norm_exp]
    have hre : (((k / h : ℝ) : ℂ) * (((y : ℂ) - I * W₀ y) - ((y₁ : ℂ) - I * W₀ y₁))).re
        = (k / h) * (y - y₁) + (k / h) * ((W₀ y).im - (W₀ y₁).im) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, sub_zero]
      ring
    rw [hre]
    have hWy := hW y (Ioo_subset_Icc_self hy)
    have hWy₁ := hW y₁ (Ioo_subset_Icc_self hy₁)
    have him : (k / h) * ((W₀ y).im - (W₀ y₁).im) ≤ r / 4 * |(k : ℝ)| := by
      have h1 : |(W₀ y).im - (W₀ y₁).im| ≤ ‖W₀ y‖ + ‖W₀ y₁‖ :=
        (abs_sub _ _).trans (add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _))
      have h2 : (k / h) * ((W₀ y).im - (W₀ y₁).im) ≤ |(k : ℝ)| / h * (‖W₀ y‖ + ‖W₀ y₁‖) := by
        calc (k / h) * ((W₀ y).im - (W₀ y₁).im)
            ≤ |(k / h) * ((W₀ y).im - (W₀ y₁).im)| := le_abs_self _
          _ = |(k : ℝ)| / h * |(W₀ y).im - (W₀ y₁).im| := by
              rw [abs_mul, abs_div, abs_of_pos hh]
          _ ≤ |(k : ℝ)| / h * (‖W₀ y‖ + ‖W₀ y₁‖) := by gcongr
      have h3 : |(k : ℝ)| / h * (‖W₀ y‖ + ‖W₀ y₁‖)
          ≤ |(k : ℝ)| / h * (2 * ((A0 + 20 * AE ^ 2) * h / κ₀)) := by gcongr; linarith
      have h4 : |(k : ℝ)| / h * (2 * ((A0 + 20 * AE ^ 2) * h / κ₀))
          = |(k : ℝ)| * (2 * (A0 + 20 * AE ^ 2) / κ₀) := by field_simp
      have h5 : 2 * (A0 + 20 * AE ^ 2) / κ₀ ≤ r / 4 := by
        rw [div_le_iff₀ hκ0]
        linarith
      have h6 : |(k : ℝ)| * (2 * (A0 + 20 * AE ^ 2) / κ₀) ≤ |(k : ℝ)| * (r / 4) :=
        mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      linarith
    have hc := hXk_bound y₁ (Ioo_subset_Icc_self hy₁)
    calc ‖fcoeff (Xi y₁) k‖
          * Real.exp ((k / h) * (y - y₁) + (k / h) * ((W₀ y).im - (W₀ y₁).im))
        ≤ M₁ / h ^ 2 * Real.exp (-(r * |(k : ℝ)|))
          * Real.exp ((k / h) * (y - y₁) + r / 4 * |(k : ℝ)|) := by gcongr
      _ = M₁ / h ^ 2 * Real.exp (-(3 / 4 * r * |(k : ℝ)|)) * Real.exp ((k / h) * (y - y₁)) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  -- the limit `y₁ → ±y_*`
  exact le_of_transport_bound hh hy hstep

/-- **Lemma 8.1, item 3, for the solution of (E1)** (one angle, `ν = 0`): there are `κ_S`,
`h₁ > 0` and `C₇ ≥ 0` such that for `κ₀ ≥ κ_S`, `0 < h < h₁` (with the conditions of Lemma 7.2)
and `|z| ≤ R₀`, the objects `H_B`, `H₁ = 0`, `𝔞_y` of Lemma 7.2 for `E = ½ (E^u + E^s)` on the
segment satisfy, for the Fourier coefficients of `Ξ(y, ·) = -h⁻¹ ∂_β X(y, ·)`,
`X(y, b) = 𝒟(iy, 𝔞_y(0, b))`, and `y ∈ (-y_*, y_*)`,
`|Ξ_k(y)| ≤ C₇ h^{-2} e^{-3ρ₂|k|/4} e^{-(|k|/h)(y_* - y sgn k)}`, `ρ₂ = ρ - 3ς`. The condition
`2 A_W/κ₀ ≤ ρ₂/4` of the paper is part of `κ₀ ≥ κ_S`. -/
theorem lemma_8_1_item3_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 3 * ς < ρ) :
    ∃ κS h₁ AE C₇ : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ 0 ≤ C₇ ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h →
      h < h₁ → h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 →
      ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ, ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
          FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          FinNorm ρ (aSing - κ₀ * h) H1 ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
            𝔞 y β ∈ polyStrip (ρ - ς) ∧
            𝔞 y β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
              (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β) ∧
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς))) ∧
          ∀ k : ℤ, ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            ‖fcoeff (fun b => -((1 / h : ℝ) : ℂ)
                * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k‖
              ≤ C₇ / h ^ 2 * Real.exp (-(3 / 4 * (ρ - 3 * ς) * |(k : ℝ)|))
                * Real.exp (-((|(k : ℝ)| * (aSing - κ₀ * h) - k * y) / h)) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  obtain ⟨κS₁, h₁, AE, hh₁, hAE, hmain⟩ := lemma_8_1_item2_TSol hR₀ hg hσ hϱ₁ hϱ hρ hρσ hς hςρ
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  have hr0 : 0 < ρ - 3 * ς := by linarith
  set A0 := (C_E * R₀ / aSing ^ 3) ^ 2 / 2 with hA0
  refine ⟨max (max κS₁ (κ₂ + 1)) (max (max 1 (40 * AE)) (8 * (A0 + 20 * AE ^ 2) / (ρ - 3 * ς))),
    min h₁ h₂, AE, 16 * C_E * R₀ / aSing ^ 3, lt_min hh₁ hh₂, hAE, by positivity, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz
  have hκA := (le_max_left _ _).trans hκ₀
  have hκB := (le_max_right _ _).trans hκ₀
  have hκ1 : κS₁ ≤ κ₀ := (le_max_left _ _).trans hκA
  have hκ2 : κ₂ + 1 ≤ κ₀ := (le_max_right _ _).trans hκA
  have hκ3 : 1 ≤ κ₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκB
  have hκ4 : 40 * AE ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκB
  have hκ5 : 8 * (A0 + 20 * AE ^ 2) / (ρ - 3 * ς) ≤ κ₀ := (le_max_right _ _).trans hκB
  have hκW : 8 * (A0 + 20 * AE ^ 2) ≤ (ρ - 3 * ς) * κ₀ := by
    rw [div_le_iff₀ hr0] at hκ5
    linarith
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hT := hsol h hh hlt₂
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  obtain ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, -, 𝔞, h𝔞, h𝔞an, h𝔞l, -, hper, -,
    -, hXk⟩ := hmain κ₀ hκ1 h hh hlt₁ hh4 hκa hβ z hz
  have hmean : ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖EBmode (TSol g h) z (aSing - κ₀ * h) 0 v‖ ≤ A0 * (h / dlt aSing v) ^ 2 :=
    fun v hv => norm_EBmode_zero_le hg hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hySlt hv
  refine ⟨HB, H1, 𝔞, hHB, hfixB, hbB, hH1, hH10, h𝔞, h𝔞an, ?_⟩
  exact lemma_8_1_item3_core hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hρ hρσ hς hςρ hκ3 hκa hySlt
    hEB hA hκ4 (by positivity) hmean hκW hHB hbB hH1 hfixB hfix1 hH10 h𝔞 h𝔞an h𝔞l hper
    (fun k y hy => (hXk k y hy).2)

end Separatrix.Dynamics
