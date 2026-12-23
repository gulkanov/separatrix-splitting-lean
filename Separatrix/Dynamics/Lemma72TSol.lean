module

public import Separatrix.Dynamics.LabelHoloPhase
public import Separatrix.Dynamics.FourierDecay
public import Separatrix.Dynamics.Background
public import Separatrix.Dynamics.NormsMul
public import Separatrix.Dynamics.Lemma72
public import Separatrix.Dynamics.Lemma72Item4
public import Separatrix.Dynamics.AngleSmooth
public import Separatrix.Dynamics.Lemma72Item5
public import Separatrix.Dynamics.FourierInversion

/-!
# The hypotheses of Lemma 7.2 for the background of the solution of (E1)

In Lemma 8.1 (and in Step 3 of Lemma 9.1) the paper applies Lemma 7.2
(straightening) to `E = ½ (E^u + E^s)` on the segment `u = iy`, `|y| ≤ y_* = a - κ₀ h`, with
`E^s(u, θ) = E^u(-u, -θ)`: "the function `E` on the segment satisfies the assumptions of
Lemma 7.2 with `E₁ = 0`". Here both assumptions are proved for the solution `TSol` of (E1):
`‖E_B‖_{ρ,1} ≤ A_E` with `A_E` independent of `h`, `κ₀` and `z`, and the bound
`|⟨E_B⟩_θ| ≤ A₀ (h/δ)²` of the zero mode. Lemma 7.2, items 1–4 (the background part), follows.

* `TSol_periodic`, `Eu_periodic`, `Ebar`, `Ebar_periodic`: `E` is `2π`-periodic in `θ` (for all
  `θ`: `TSol` is a Fourier series in `θ`).
* `dlt_mul_norm_Eu_iy_le`: on the segment, `δ(y) |E^u(iy, θ)| ≤ C_E R₀ h/a³` (estimate (3.9) with
  `|cosh(iy)| = |cos y| ≤ δ(y)` and `|a² - y²| ≥ a δ(y)`).
* `EBmode`: the Fourier modes `E_k(y)` of `θ ↦ E(iy, θ)` (with `y` clamped to the segment).
* `lemma_7_2_hyp_TSol`: **`‖E_B‖_{ρ,1} ≤ A_E`** (and the modes are continuous and summable).
* `lemma_7_2_background_TSol`: **Lemma 7.2, items 1–2 (background part), for `TSol`**.
* `lemma_7_2_item3_background_TSol`: with it, the bound of item 3 for the non-zero modes of `W`.
* `integral_evalC_eq_zero`, `hasDerivAt_partTh`, `norm_fcoeff_Eu_zero_le`: averaging (3.5) over a
  period, `⟨E^u⟩_θ = -½ ⟨(E^u)²⟩_θ`, hence `|⟨E^u⟩_θ| ≤ sup|E^u|²/2`.
* `fcoeff_zero_Ebar`, `norm_EBmode_zero_le`: **`|⟨E_B⟩_θ(y)| ≤ A₀ (h/δ(y))²`** on the segment.
* `lemma_7_2_item3_TSol`: **Lemma 7.2, items 1–3, background part, for `TSol`** (both bounds of
  item 3).
* `lemma_7_2_item4_TSol`: item 4 (injectivity and the image of the change of angles, the
  analyticity of the inverse `𝔞_y` in `β`) for `TSol` with `E₁ = 0`.
* `lemma_7_2_item4_smooth_TSol`: the class `C¹` of `𝔞_y` in `y` for `TSol`
  (`lemma_7_2_item_4_smooth`).
* `lemma_7_2_item5_pde_TSol`: item 5, the transport equation in the straightened coordinates, for
  `TSol` (`lemma_7_2_item_5_pde`); the passage to (7.7) for `S = 0`, `ν = 0` is
  `lemma_8_1_item2_TSol`.
* `evalF_EBmode_eq_Ebar`: **the function `E` in these statements is `½ (E^u + E^s)` itself**: the
  Fourier series of `EBmode` on the segment equals `E(iy, θ)` for `|Im θ| < σ/2`
  (`eq_tsum_fcoeff`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `TSol` is `2π`-periodic in `θ` for every `θ` (a Fourier series in `θ`). -/
theorem TSol_periodic (g : TrigPoly) (h : ℝ) (u θ z : ℂ) :
    TSol g h u (θ + 2 * π) z = TSol g h u θ z := by
  unfold TSol
  congr 2
  funext k
  rw [show (k : ℂ) * (θ + 2 * π) * I = k * θ * I + (k : ℂ) * (2 * π * I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Eu_periodic (g : TrigPoly) (h : ℝ) (u θ z : ℂ) :
    Eu (TSol g h) u (θ + 2 * π) z = Eu (TSol g h) u θ z := by
  unfold Eu
  rw [show (fun u' => TSol g h u' (θ + 2 * π) z) = (fun u' => TSol g h u' θ z) from
    funext fun u' => TSol_periodic g h u' θ z]

/-- `E = ½ (E^u + E^s)`, `E^s(u, θ) = E^u(-u, -θ)`. -/
def Ebar (T : ℂ → ℂ → ℂ → ℂ) (z u θ : ℂ) : ℂ := (Eu T u θ z + Eu T (-u) (-θ) z) / 2

theorem Ebar_periodic (g : TrigPoly) (h : ℝ) (z u θ : ℂ) :
    Ebar (TSol g h) z u (θ + 2 * π) = Ebar (TSol g h) z u θ := by
  unfold Ebar
  rw [Eu_periodic]
  congr 2
  have := Eu_periodic g h (-u) (-(θ + 2 * π)) z
  rw [show -(θ + 2 * π) + 2 * π = -θ by ring] at this
  exact this.symm

/-- **The weighted bound on the segment**: for `|y| < a - κ₁h`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀`,
`δ(y) |E^u(iy, θ)| ≤ C_E R₀ h/a³` (estimate (3.9) of (E1)). -/
theorem dlt_mul_norm_Eu_iy_le {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₂ : 0 < ϱ₂) (hCE : 0 ≤ C_E) (hh : 0 ≤ h)
    (hκ₁h : 0 ≤ κ₁ * h) (hR₀ : 0 ≤ R₀) {y : ℝ} (hy : |y| < aSing - κ₁ * h) {θ z : ℂ}
    (hθ : θ ∈ strip σ)
    (hz : ‖z‖ ≤ R₀) :
    dlt aSing y * ‖Eu T ((y : ℂ) * I) θ z‖ ≤ C_E * R₀ * h / aSing ^ 3 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hya : |y| < aSing := by linarith
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  have hmem : ((y : ℂ) * I) ∈ Dout ϱ₂ κ₁ h := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, sub_zero, zero_mul]
      linarith
  have hb := hT.bound_out _ hmem θ hθ z hz
  -- `|cosh(iy)| = |cos y| ≤ δ(y)` and `|(iy)² + a²| = a² - y² ≥ a δ(y)`
  have hcosh : ‖Complex.cosh ((y : ℂ) * I)‖ ≤ dlt aSing y := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    have hadef : aSing = π / 2 := rfl
    have e : Real.cos y = Real.sin (aSing - |y|) := by
      rw [← Real.cos_abs, Real.sin_sub, hadef, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [e]
    have hx : 0 ≤ aSing - |y| := by linarith
    have hxπ : aSing - |y| ≤ π := by
      rw [hadef]
      linarith [abs_nonneg y, Real.pi_pos]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
    unfold dlt
    exact Real.sin_le hx
  have hden : aSing * dlt aSing y ≤ ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ := by
    have e : ((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2 = ((aSing ^ 2 - y ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hpos : 0 ≤ aSing ^ 2 - y ^ 2 := by nlinarith [abs_nonneg y]
    rw [abs_of_nonneg hpos]
    unfold dlt
    nlinarith [abs_nonneg y]
  have hden0 : 0 < aSing * dlt aSing y := mul_pos ha0 hδ
  calc dlt aSing y * ‖Eu T ((y : ℂ) * I) θ z‖
      ≤ dlt aSing y * (C_E * ‖z‖ * h * ‖Complex.cosh ((y : ℂ) * I)‖ ^ 2
          / ‖((y : ℂ) * I) ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hb hδ.le
    _ ≤ dlt aSing y * (C_E * R₀ * h * dlt aSing y ^ 2 / (aSing * dlt aSing y) ^ 3) := by
        gcongr
    _ = C_E * R₀ * h / aSing ^ 3 := by
        field_simp

/-- `δ(y) |E(iy, θ)| ≤ C_E R₀ h/a³` for `E = ½ (E^u + E^s)` (both terms on the segment). -/
theorem dlt_mul_norm_Ebar_iy_le {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₂ : 0 < ϱ₂) (hCE : 0 ≤ C_E) (hh : 0 ≤ h)
    (hκ₁h : 0 ≤ κ₁ * h) (hR₀ : 0 ≤ R₀) {y : ℝ} (hy : |y| < aSing - κ₁ * h) {θ z : ℂ}
    (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀) :
    dlt aSing y * ‖Ebar T z ((y : ℂ) * I) θ‖ ≤ C_E * R₀ * h / aSing ^ 3 := by
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have h1 := dlt_mul_norm_Eu_iy_le hT hϱ₂ hCE hh hκ₁h hR₀ hy hθ hz
  have hy' : |(-y)| < aSing - κ₁ * h := by rwa [abs_neg]
  have h2 := dlt_mul_norm_Eu_iy_le hT hϱ₂ hCE hh hκ₁h hR₀ hy' hθ' hz
  have hd : dlt aSing (-y) = dlt aSing y := by unfold dlt; rw [abs_neg]
  have e : ((((-y : ℝ)) : ℂ) * I) = -((y : ℂ) * I) := by push_cast; ring
  rw [hd, e] at h2
  have hδ : 0 ≤ dlt aSing y := by unfold dlt; linarith [abs_nonneg y, hκ₁h]
  unfold Ebar
  rw [norm_div, Complex.norm_ofNat]
  calc dlt aSing y * (‖Eu T ((y : ℂ) * I) θ z + Eu T (-((y : ℂ) * I)) (-θ) z‖ / 2)
      ≤ dlt aSing y * ((‖Eu T ((y : ℂ) * I) θ z‖ + ‖Eu T (-((y : ℂ) * I)) (-θ) z‖) / 2) := by
        gcongr
        exact norm_add_le _ _
    _ = (dlt aSing y * ‖Eu T ((y : ℂ) * I) θ z‖
          + dlt aSing y * ‖Eu T (-((y : ℂ) * I)) (-θ) z‖) / 2 := by ring
    _ ≤ C_E * R₀ * h / aSing ^ 3 := by linarith

theorem abs_clampY_le {yS y : ℝ} (hyS : 0 ≤ yS) : |clampY yS y| ≤ yS :=
  abs_le.mpr (clampY_mem hyS y)

/-- The Fourier modes `E_k(y)` of `θ ↦ E(iy, θ)`, `y` clamped to `[-y_*, y_*]`. -/
def EBmode (T : ℂ → ℂ → ℂ → ℂ) (z : ℂ) (yS : ℝ) (k : ℤ) (y : ℝ) : ℂ :=
  fcoeff (fun θ => Ebar T z ((clampY yS y : ℂ) * I) θ) k

/-- **The hypothesis `‖E_B‖_{ρ,1} ≤ A_E` of Lemma 7.2 for the solution of (E1)**: for `R₀ > 0`,
a profile `g` with zero mean, `σ, ϱ₁ > 0`, `ϱ₂ > ϱ₁` and `0 ≤ ρ < σ/2` there are `κ₁`, `h₁ > 0`
and `A_E ≥ 0` such that for `κ₀ > κ₁`, `0 < h < h₁` with `κ₀ h ≤ a` and `|z| ≤ R₀` the modes
`E_k(y)` of `E = ½ (E^u + E^s)` on the segment `u = iy`, `|y| ≤ y_* = a - κ₀ h`, are continuous,
summable with the weight `e^{ρ|k|} (δ/h)` and `‖E_B‖_{ρ,1} ≤ A_E`. -/
theorem lemma_7_2_hyp_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ : ℝ} (hρσ : ρ < σ / 2) :
    ∃ κ₁ h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κ₁ < κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      κ₀ * h ≤ aSing → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ∧
        normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  obtain ⟨A₁, hA₁⟩ : ∃ x : ℝ, x = C_E * R₀ / aSing ^ 3 := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hr : 0 < σ / 2 - ρ := by linarith
  refine ⟨κ₁, h₁, A₁ * ∑' k : ℤ, Real.exp (-((σ / 2 - ρ) * |(k : ℝ)|)), hh₁,
    mul_nonneg hA₁0 (tsum_nonneg fun k => (Real.exp_pos _).le), ?_⟩
  intro κ₀ hκ₀ h hh hlt hκa z hz
  have hT := hsol h hh hlt
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg (by linarith) hh.le
  set yS := aSing - κ₀ * h with hyS
  have hyS0 : 0 ≤ yS := by rw [hyS]; linarith
  have hySlt : yS < aSing - κ₁ * h := by rw [hyS]; nlinarith
  obtain ⟨hEd, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h hz1
  have hEj := Eu_holo_joint hT hϱ₁.le hκ₁h hz1
  -- the points of the segment lie in `D^out`
  have hseg : ∀ y : ℝ, |y| < aSing - κ₁ * h → ((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    intro y hy
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero]
      linarith
  have hsegneg : ∀ y : ℝ, |y| < aSing - κ₁ * h →
      -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    intro y hy
    have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
    rw [e]
    exact hseg (-y) (by rwa [abs_neg])
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ strip σ := by
    intro x
    change |((x : ℂ)).im| < σ
    simpa using hσ
  have hrealneg : ∀ x : ℝ, -(x : ℂ) ∈ strip σ := by
    intro x
    change |(-(x : ℂ)).im| < σ
    simpa using hσ
  -- continuity of the modes
  have hcont : ∀ k : ℤ, Continuous (EBmode (TSol g h) z yS k) := by
    intro k
    unfold EBmode fcoeff
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    have hcl : Continuous fun p : ℝ × ℝ => clampY yS p.1 := by
      unfold clampY
      fun_prop
    have hin : ∀ p : ℝ × ℝ, |clampY yS p.1| < aSing - κ₁ * h := fun p =>
      lt_of_le_of_lt (abs_clampY_le hyS0) hySlt
    have h1 : Continuous fun p : ℝ × ℝ =>
        Eu (TSol g h) ((clampY yS p.1 : ℂ) * I) (p.2 : ℂ) z := by
      have hcur : Continuous fun p : ℝ × ℝ => (((clampY yS p.1 : ℂ) * I, (p.2 : ℂ)) : ℂ × ℂ) :=
        ((Complex.continuous_ofReal.comp hcl).mul continuous_const).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)
      have h1' := hEc.comp_continuous hcur fun p => ⟨hseg _ (hin p), hreal p.2⟩
      exact h1'
    have h2 : Continuous fun p : ℝ × ℝ =>
        Eu (TSol g h) (-((clampY yS p.1 : ℂ) * I)) (-(p.2 : ℂ)) z := by
      have hcur : Continuous fun p : ℝ × ℝ =>
          ((-((clampY yS p.1 : ℂ) * I), -(p.2 : ℂ)) : ℂ × ℂ) :=
        (((Complex.continuous_ofReal.comp hcl).mul continuous_const).neg).prodMk
          (Complex.continuous_ofReal.comp continuous_snd).neg
      have h2' := hEc.comp_continuous hcur fun p => ⟨hsegneg _ (hin p), hrealneg p.2⟩
      exact h2'
    have h3 : Continuous fun p : ℝ × ℝ => cexp (-(I * k * (p.2 : ℂ))) := by fun_prop
    exact ((h1.add h2).div_const 2).mul h3
  -- the decay of the modes
  have hmode : ∀ k : ℤ, ∀ y ∈ Icc (-yS) yS,
      (dlt aSing y / h) ^ 1 * ‖EBmode (TSol g h) z yS k y‖
        ≤ A₁ * Real.exp (-((σ / 2) * |(k : ℝ)|)) := by
    intro k y hy
    have hyy : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
    have hδ : 0 < dlt aSing y := by unfold dlt; linarith [hκ₁h]
    unfold EBmode
    rw [clampY_of_mem hy, pow_one]
    set F : ℂ → ℂ := fun θ => Ebar (TSol g h) z ((y : ℂ) * I) θ with hF
    have hFd : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ / 2} := by
      intro w hw
      have hw' : |w.im| < σ := by have := hw; change |w.im| < σ / 2 at this; linarith
      have hw1 : (((y : ℂ) * I, w) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ :=
        ⟨hseg y hyy, hw'⟩
      have hw2 : ((-((y : ℂ) * I), -w) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := by
        refine ⟨hsegneg y hyy, ?_⟩
        change |(-w).im| < σ
        rw [Complex.neg_im, abs_neg]
        exact hw'
      have hΩo : IsOpen ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := isOpen_D.prod (isOpen_strip σ)
      have d1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
          (((y : ℂ) * I, w)) := hEj.differentiableAt (hΩo.mem_nhds hw1)
      have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
          ((-((y : ℂ) * I), -w)) := hEj.differentiableAt (hΩo.mem_nhds hw2)
      have c1 : DifferentiableAt ℂ (fun θ : ℂ => (((y : ℂ) * I, θ) : ℂ × ℂ)) w := by fun_prop
      have c2 : DifferentiableAt ℂ (fun θ : ℂ => ((-((y : ℂ) * I), -θ) : ℂ × ℂ)) w := by
        fun_prop
      have e1 := d1.comp w c1
      have e2 := d2.comp w c2
      have e3 : DifferentiableAt ℂ F w := by
        rw [hF]
        unfold Ebar
        exact (e1.add e2).div_const 2
      exact e3.differentiableWithinAt
    have hFper : ∀ w, F (w + 2 * π) = F w := fun w => Ebar_periodic g h z _ w
    have hFM : ∀ w : ℂ, |w.im| < σ / 2 →
        ‖F w‖ ≤ C_E * R₀ * h / aSing ^ 3 / dlt aSing y := by
      intro w hw
      have hw' : w ∈ strip σ := by change |w.im| < σ; linarith
      have := dlt_mul_norm_Ebar_iy_le hT hϱ₂ hCE.le hh.le hκ₁h hR₀.le hyy hw' hz
      rw [le_div_iff₀ hδ, mul_comm]
      exact this
    have hc := norm_fcoeff_le (by linarith) hFd hFper hFM k
    calc dlt aSing y / h * ‖fcoeff F k‖
        ≤ dlt aSing y / h * (C_E * R₀ * h / aSing ^ 3 / dlt aSing y
            * Real.exp (-((σ / 2) * |(k : ℝ)|))) := by gcongr
      _ = A₁ * Real.exp (-((σ / 2) * |(k : ℝ)|)) := by
          rw [hA₁]
          field_simp
  -- summability and the norm
  have hsup : ∀ k : ℤ, supYw aSing h 1 yS (EBmode (TSol g h) z yS k)
      ≤ A₁ * Real.exp (-((σ / 2) * |(k : ℝ)|)) := fun k => supYw_le hyS0 (hmode k)
  have hsup0 : ∀ k : ℤ, 0 ≤ supYw aSing h 1 yS (EBmode (TSol g h) z yS k) := by
    intro k
    refine le_trans ?_ (le_supYw (hcont k) (show (0 : ℝ) ∈ Icc (-yS) yS from ⟨by linarith, hyS0⟩))
    have : 0 ≤ dlt aSing 0 / h := by
      unfold dlt
      rw [abs_zero, sub_zero]
      positivity
    positivity
  have hterm : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|) * supYw aSing h 1 yS (EBmode (TSol g h) z yS k)
      ≤ A₁ * Real.exp (-((σ / 2 - ρ) * |(k : ℝ)|)) := by
    intro k
    calc Real.exp (ρ * |(k : ℝ)|) * supYw aSing h 1 yS (EBmode (TSol g h) z yS k)
        ≤ Real.exp (ρ * |(k : ℝ)|) * (A₁ * Real.exp (-((σ / 2) * |(k : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (hsup k) (Real.exp_pos _).le
      _ = A₁ * Real.exp (-((σ / 2 - ρ) * |(k : ℝ)|)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hsumm : Summable fun k : ℤ => A₁ * Real.exp (-((σ / 2 - ρ) * |(k : ℝ)|)) :=
    (summable_exp_abs_int hr).mul_left A₁
  have hsummR : Summable fun k : ℤ =>
      Real.exp (ρ * |(k : ℝ)|) * supYw aSing h 1 yS (EBmode (TSol g h) z yS k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (hsup0 k)) hterm hsumm
  refine ⟨⟨hcont, hsummR⟩, ?_⟩
  calc normRj ρ aSing h 1 yS (EBmode (TSol g h) z yS)
      = ∑' k : ℤ, Real.exp (ρ * |(k : ℝ)|) * supYw aSing h 1 yS (EBmode (TSol g h) z yS k) := rfl
    _ ≤ ∑' k : ℤ, A₁ * Real.exp (-((σ / 2 - ρ) * |(k : ℝ)|)) :=
        Summable.tsum_le_tsum hterm hsummR hsumm
    _ = A₁ * ∑' k : ℤ, Real.exp (-((σ / 2 - ρ) * |(k : ℝ)|)) := tsum_mul_left

/-- **Lemma 7.2, items 1–2 (the background part), for the solution of (E1)**: under the
conditions of `lemma_7_2_hyp_TSol` with `0 ≤ ρ < σ/2`, for `κ₀ ≥ κ_* = max(κ₁ + 1, 2, 20 A_E)`,
`0 < h < h₁`, `κ₀ h ≤ a` and `|z| ≤ R₀`, the background equation of the straightening,
`H_B = ∂_u 𝒢[-E_B (1 + H_B)]`, has a solution on the segment with `‖H_B‖_{ρ,1} ≤ 20 A_E`, where
`E_B` are the modes of `E = ½ (E^u + E^s)` (`straightening_background`). -/
theorem lemma_7_2_background_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      κ₀ * h ≤ aSing → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE ∧
        ∃ HB : ℤ → ℝ → ℂ, FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE := by
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  refine ⟨max (max (κ₁ + 1) 2) (20 * AE), h₁, AE, hh₁, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hκa z hz
  have hκ1 : κ₁ < κ₀ := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hκ₀)
    linarith
  have hκ2 : 2 ≤ κ₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hκ₀)
  have hκ3 : 20 * AE ≤ κ₀ := (le_max_right _ _).trans hκ₀
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt hκa z hz
  exact ⟨hA, straightening_background hρ hh hκ2 hκa hEB hA hκ3⟩

/-- **Lemma 7.2, item 3 (the bound of the non-zero modes of `W`), background part, for the
solution of (E1)**: for `κ₀ ≥ max(κ_*, 40 A_E)` the solution `H_B` of
`lemma_7_2_background_TSol` gives `‖𝒢[-E_B (1 + H_B)] - (·)₀‖_{ρ,1} ≤ 18 A_E h`
(`lemma_7_2_item_3_background`). -/
theorem lemma_7_2_item3_background_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly}
    (hg : g.MeanZero) {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      κ₀ * h ≤ aSing → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ HB : ℤ → ℝ → ℂ, FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h)
            (gOpNZ h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB))
            ≤ 18 * AE * h := by
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  refine ⟨max (max (κ₁ + 1) 2) (40 * AE), h₁, AE, hh₁, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hκa z hz
  have hκ1 : κ₁ < κ₀ := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hκ₀)
    linarith
  have hκ2 : 2 ≤ κ₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hκ₀)
  have hκ3 : 40 * AE ≤ κ₀ := (le_max_right _ _).trans hκ₀
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt hκa z hz
  obtain ⟨HB, hHB, hfix, hHBn⟩ := straightening_background hρ hh hκ2 hκa hEB hA (by linarith)
  exact ⟨HB, hHB, hfix, hHBn,
    lemma_7_2_item_3_background hρ hh hκ2 hκa hEB hA hHB hHBn hκ3⟩

/-- `∫_0^{2π} e^{inx} dx = 0` for `n ≠ 0`. -/
theorem integral_cexp_int_mul_I {n : ℤ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..2 * π, cexp ((n : ℂ) * (x : ℂ) * I) = 0 := by
  have hc : (n : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) I_ne_zero
  have e : (fun x : ℝ => cexp ((n : ℂ) * (x : ℂ) * I)) = fun x : ℝ => cexp ((n : ℂ) * I * x) := by
    funext x
    ring_nf
  rw [e, integral_exp_mul_complex hc]
  have h2 : cexp ((n : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show (n : ℂ) * I * ((2 * π : ℝ) : ℂ) = n * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [h2]
  simp

/-- `∫_0^{2π} g(x) dx = 0` for a profile with zero mean. -/
theorem integral_evalC_eq_zero {g : TrigPoly} (hg : g.MeanZero) :
    ∫ x in (0 : ℝ)..2 * π, g.evalC x = 0 := by
  unfold TrigPoly.evalC
  rw [intervalIntegral.integral_finsetSum (fun n _ => by
    exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [intervalIntegral.integral_const_mul]
  by_cases hn : n = 0
  · subst hn
    have h0 : g.coeff 0 = 0 := hg
    simp [h0]
  · rw [integral_cexp_int_mul_I hn, mul_zero]

/-- The derivative in `θ` of `G(u, ·)` is `∂_θ G`. -/
theorem hasDerivAt_partTh {G : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hG : DifferentiableAt ℂ G p) :
    HasDerivAt (fun θ => G (p.1, θ)) (partTh G p) p.2 := by
  have hc : HasDerivAt (fun θ : ℂ => ((p.1, θ) : ℂ × ℂ)) ((0 : ℂ), (1 : ℂ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact HasFDerivAt.comp_hasDerivAt_of_eq p.2 hG.hasFDerivAt hc rfl

/-- **The zero mode of `E^u`**: for the solution of (E1) at a point `u ∈ D^loc ∪ D^out` with
`|E^u(u, x)| ≤ M` for real `x`, `|⟨E^u(u, ·)⟩_θ| ≤ M²/2`. Averaging (3.5) over a period:
`ψ₀² (E + E²/2) = ψ₀² z g/2 - h^{-1} ∂_θ T`, `⟨g⟩ = 0`, `⟨∂_θ T⟩ = 0`, so `⟨E⟩ = -½ ⟨E²⟩`. -/
theorem norm_fcoeff_Eu_zero_le {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 ≤ ϱ₁)
    (hκ₁h : 0 ≤ κ₁ * h) (hh : 0 < h) {z u : ℂ} (hz : ‖z‖ < R₀ + 1)
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) {M : ℝ} (hM : ∀ x : ℝ, ‖Eu (TSol g h) u x z‖ ≤ M) :
    ‖fcoeff (fun θ => Eu (TSol g h) u θ z) 0‖ ≤ M ^ 2 / 2 := by
  obtain ⟨hGan, hHJ, hEuG⟩ := e1Sol_sliceD hT hz
  set G : ℂ × ℂ → ℂ := fun x => TSol g h x.1 x.2 z with hG
  have hcD : Complex.cosh u ≠ 0 := cosh_ne_zero_of_D hϱ₁ hκ₁h hu
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hcD
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hreal : ∀ x : ℝ, ((u, (x : ℂ)) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := fun x =>
    ⟨hu, by change |((x : ℂ)).im| < σ; simpa using hσ⟩
  obtain ⟨-, hEc⟩ := Eu_holo_cont hT hϱ₁ hκ₁h hz
  -- the pointwise identity
  have hid : ∀ x : ℝ, psi0 u ^ 2 * (Eu (TSol g h) u x z + Eu (TSol g h) u x z ^ 2 / 2)
      = psi0 u ^ 2 * (z * g.evalC x / 2) - partTh G (u, x) / h := by
    intro x
    have hJ := hHJ _ (hreal x)
    have hE := hEuG _ (hreal x)
    simp only at hJ hE
    have hU : partU G (u, x) = psi0 u ^ 2 * (1 + Eu (TSol g h) u x z) := by
      rw [hE]
      field_simp
      ring
    rw [hU] at hJ
    have e : (psi0 u ^ 2 * (1 + Eu (TSol g h) u x z)) ^ 2 / (2 * psi0 u ^ 2)
        = psi0 u ^ 2 * (1 + Eu (TSol g h) u x z) ^ 2 / 2 := by
      field_simp
    rw [e] at hJ
    linear_combination hJ
  -- continuity of the functions of `x`
  have hEx : Continuous fun x : ℝ => Eu (TSol g h) u x z := by
    have hcur : Continuous fun x : ℝ => ((u, (x : ℂ)) : ℂ × ℂ) :=
      continuous_const.prodMk Complex.continuous_ofReal
    have h' := hEc.comp_continuous hcur hreal
    exact h'
  have hPx : ∀ x : ℝ, HasDerivAt (fun y : ℝ => G (u, (y : ℂ))) (partTh G (u, x)) x := fun x =>
    (hasDerivAt_partTh (hGan _ (hreal x)).differentiableAt).comp_ofReal
  have hPc : Continuous fun x : ℝ => partTh G (u, (x : ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h1 : DifferentiableAt ℂ (fun p => partTh G p) (u, (x : ℂ)) :=
      ((hGan _ (hreal x)).fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    exact ContinuousAt.comp (g := fun p => partTh G p)
      (f := fun y : ℝ => ((u, (y : ℂ)) : ℂ × ℂ)) (x := x) h1.continuousAt
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
  have hgc : Continuous fun x : ℝ => g.evalC x := by
    unfold TrigPoly.evalC
    fun_prop
  -- `∫ ∂_θ T = 0` and `∫ g = 0`
  have hP0 : ∫ x in (0 : ℝ)..2 * π, partTh G (u, (x : ℂ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hPx x)
      (hPc.intervalIntegrable _ _)]
    have := TSol_periodic g h u 0 z
    rw [zero_add] at this
    change TSol g h u ((2 * π : ℝ) : ℂ) z - TSol g h u ((0 : ℝ) : ℂ) z = 0
    push_cast
    rw [this, sub_self]
  have hg0 := integral_evalC_eq_zero hg
  -- `⟨E + E²/2⟩ = 0`
  have hsum : ∫ x in (0 : ℝ)..2 * π,
      (Eu (TSol g h) u x z + Eu (TSol g h) u x z ^ 2 / 2) = 0 := by
    have h1 : ∫ x in (0 : ℝ)..2 * π,
        psi0 u ^ 2 * (Eu (TSol g h) u x z + Eu (TSol g h) u x z ^ 2 / 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun x : ℝ =>
        psi0 u ^ 2 * (z / 2) * g.evalC x - (h : ℂ)⁻¹ * partTh G (u, x)) (fun x _ => by
          simp only
          rw [hid x]
          field_simp)]
      rw [intervalIntegral.integral_sub ((hgc.const_mul _).intervalIntegrable _ _)
        ((hPc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hg0, hP0]
      ring
    rw [intervalIntegral.integral_const_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (pow_ne_zero 2 hψ)
    · exact h
  -- the bound
  have hE2 : ∀ x ∈ Ι (0 : ℝ) (2 * π), ‖Eu (TSol g h) u x z ^ 2 / 2‖ ≤ M ^ 2 / 2 := by
    intro x _
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    have h0 : 0 ≤ ‖Eu (TSol g h) u x z‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 (hM x) 2
    linarith
  have hE2c : Continuous fun x : ℝ => Eu (TSol g h) u x z ^ 2 / 2 := (hEx.pow 2).div_const 2
  have hint : ∫ x in (0 : ℝ)..2 * π, Eu (TSol g h) u x z
      = -∫ x in (0 : ℝ)..2 * π, Eu (TSol g h) u x z ^ 2 / 2 := by
    rw [intervalIntegral.integral_add (hEx.intervalIntegrable _ _)
      (hE2c.intervalIntegrable _ _)] at hsum
    linear_combination hsum
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hE2
  unfold fcoeff
  have e : ∀ x : ℝ, Eu (TSol g h) u (x : ℂ) z * cexp (-(I * ((0 : ℤ) : ℂ) * (x : ℂ)))
      = Eu (TSol g h) u x z := fun x => by simp
  simp_rw [e]
  rw [hint, norm_mul, norm_neg, norm_inv]
  have hπ : 0 < 2 * π := by positivity
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    have e2 : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  rw [hn2]
  rw [sub_zero, abs_of_pos hπ] at hb
  calc (2 * π)⁻¹ * ‖∫ x in (0 : ℝ)..2 * π, Eu (TSol g h) u x z ^ 2 / 2‖
      ≤ (2 * π)⁻¹ * (M ^ 2 / 2 * (2 * π)) := by gcongr
    _ = M ^ 2 / 2 := by field_simp

/-- The zero mode of `E = ½ (E^u + E^s)` is the mean of the zero modes of `E^u(u, ·)` and
`E^u(-u, ·)` (the reflection `θ ↦ -θ` preserves the mean of a periodic function). -/
theorem fcoeff_zero_Ebar (g : TrigPoly) (h : ℝ) (z u : ℂ)
    (hc1 : Continuous fun x : ℝ => Eu (TSol g h) u x z)
    (hc2 : Continuous fun x : ℝ => Eu (TSol g h) (-u) x z) :
    fcoeff (fun θ => Ebar (TSol g h) z u θ) 0
      = (fcoeff (fun θ => Eu (TSol g h) u θ z) 0
        + fcoeff (fun θ => Eu (TSol g h) (-u) θ z) 0) / 2 := by
  have hper : Function.Periodic (fun x : ℝ => Eu (TSol g h) (-u) (x : ℂ) z) (2 * π) := by
    intro x
    change Eu (TSol g h) (-u) (((x + 2 * π : ℝ)) : ℂ) z = Eu (TSol g h) (-u) (x : ℂ) z
    push_cast
    exact Eu_periodic g h (-u) x z
  have hrefl : ∫ x in (0 : ℝ)..2 * π, Eu (TSol g h) (-u) (-(x : ℂ)) z
      = ∫ x in (0 : ℝ)..2 * π, Eu (TSol g h) (-u) (x : ℂ) z := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * π)
      (fun x : ℝ => Eu (TSol g h) (-u) (x : ℂ) z)
    simp only [Complex.ofReal_neg, neg_zero] at h1
    rw [h1]
    have h2 := hper.intervalIntegral_add_eq (-(2 * π)) 0
    rw [neg_add_cancel, zero_add] at h2
    exact h2
  have hc2' : Continuous fun x : ℝ => Eu (TSol g h) (-u) (-(x : ℂ)) z := by
    have := hc2.comp continuous_neg
    simpa [Function.comp_def] using this
  unfold fcoeff Ebar
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2'.intervalIntegrable _ _), hrefl]
  ring

/-- **The zero mode of `E` on the segment**: `|E_0(y)| ≤ A₀ (h/δ(y))²`,
`A₀ = (C_E R₀/a³)²/2` (the hypothesis `|⟨E_B⟩_θ| ≤ A₀ (h/δ)²` of Lemma 7.2). -/
theorem norm_EBmode_zero_le {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₁h : 0 ≤ κ₁ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {yS : ℝ} (hySlt : yS < aSing - κ₁ * h) {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    ‖EBmode (TSol g h) z yS 0 y‖ ≤ (C_E * R₀ / aSing ^ 3) ^ 2 / 2 * (h / dlt aSing y) ^ 2 := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hyy : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  obtain ⟨-, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h hz1
  have hmemD : ∀ w : ℝ, |w| < aSing - κ₁ * h → ((w : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    intro w hw
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero]
      linarith
  have e : (((-y : ℝ)) : ℂ) * I = -((y : ℂ) * I) := by push_cast; ring
  have hm1 := hmemD y hyy
  have hm2 : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    rw [← e]
    exact hmemD (-y) (by rwa [abs_neg])
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ strip σ := fun x => by
    change |((x : ℂ)).im| < σ
    simpa using hσ
  have hcont : ∀ u : ℂ, u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h →
      Continuous fun x : ℝ => Eu (TSol g h) u x z := by
    intro u hu
    have hcur : Continuous fun x : ℝ => ((u, (x : ℂ)) : ℂ × ℂ) :=
      continuous_const.prodMk Complex.continuous_ofReal
    have h' := hEc.comp_continuous hcur fun x => ⟨hu, hreal x⟩
    exact h'
  -- the bounds on the real line
  set M := C_E * R₀ * h / aSing ^ 3 / dlt aSing y with hM
  have hb1 : ∀ x : ℝ, ‖Eu (TSol g h) ((y : ℂ) * I) x z‖ ≤ M := by
    intro x
    have := dlt_mul_norm_Eu_iy_le hT hϱ₂ hCE hh.le hκ₁h hR₀ hyy (hreal x) hz
    rw [hM, le_div_iff₀ hδ, mul_comm]
    exact this
  have hb2 : ∀ x : ℝ, ‖Eu (TSol g h) (-((y : ℂ) * I)) x z‖ ≤ M := by
    intro x
    have hd : dlt aSing (-y) = dlt aSing y := by unfold dlt; rw [abs_neg]
    have := dlt_mul_norm_Eu_iy_le hT hϱ₂ hCE hh.le hκ₁h hR₀ (y := -y) (by rwa [abs_neg])
      (hreal x) hz
    rw [hd, e] at this
    rw [hM, le_div_iff₀ hδ, mul_comm]
    exact this
  have hz1' := norm_fcoeff_Eu_zero_le hg hT hσ hϱ₁.le hκ₁h hh hz1 hm1 hb1
  have hz2' := norm_fcoeff_Eu_zero_le hg hT hσ hϱ₁.le hκ₁h hh hz1 hm2 hb2
  unfold EBmode
  rw [clampY_of_mem hy, fcoeff_zero_Ebar g h z _ (hcont _ hm1) (hcont _ hm2)]
  rw [norm_div, Complex.norm_ofNat]
  have hsum := norm_add_le (fcoeff (fun θ => Eu (TSol g h) ((y : ℂ) * I) θ z) 0)
    (fcoeff (fun θ => Eu (TSol g h) (-((y : ℂ) * I)) θ z) 0)
  have hM2 : M ^ 2 / 2 = (C_E * R₀ / aSing ^ 3) ^ 2 / 2 * (h / dlt aSing y) ^ 2 := by
    rw [hM]
    field_simp
  rw [← hM2]
  linarith

/-- **Lemma 7.2, items 1–3 (the background part, `E₁ = 0`), for the solution of (E1)**: there
are `κ_*`, `h₁ > 0`, `A_E, A₀ ≥ 0` such that for `κ₀ ≥ κ_*`, `0 < h < h₁`, `κ₀ h ≤ a`, `|z| ≤ R₀`
the background equation `H_B = ∂_u 𝒢[-E_B (1 + H_B)]` for `E = ½ (E^u + E^s)` on the segment has
a solution with `‖H_B‖_{ρ,1} ≤ 20 A_E`, the non-zero modes of `W` satisfy
`‖W - W₀‖_{ρ,1} ≤ 18 A_E h`, and the zero mode `|W₀(y)| ≤ (A₀ + 20 A_E²) h²/δ(y)` (item 3 with
`A_W = A₀ + 20 A_E²`; the hypothesis `|⟨E_B⟩_θ| ≤ A₀ (h/δ)²` from `norm_EBmode_zero_le`). -/
theorem lemma_7_2_item3_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) :
    ∃ κS h₁ AE A0 : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ 0 ≤ A0 ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h →
      h < h₁ → κ₀ * h ≤ aSing → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ HB : ℤ → ℝ → ℂ, FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h)
            (gOpNZ h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB))
            ≤ 18 * AE * h ∧
          ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            ‖gMode 0 (aSing - κ₀ * h) ((-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) 0) y‖
              ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / dlt aSing y := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  refine ⟨max (max (κ₁ + 1) (κ₂ + 1)) (max 2 (40 * AE)), min h₁ h₂, AE,
    (C_E * R₀ / aSing ^ 3) ^ 2 / 2, lt_min hh₁ hh₂, hAE, by positivity, ?_⟩
  intro κ₀ hκ₀ h hh hlt hκa z hz
  have hκ1 : κ₁ < κ₀ := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ₀
    linarith
  have hκ2 : κ₂ < κ₀ := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ₀
    linarith
  have hκ3 : 2 ≤ κ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ₀
  have hκ4 : 40 * AE ≤ κ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ₀
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hT := hsol h hh hlt₂
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt₁ hκa z hz
  obtain ⟨HB, hHB, hfix, hHBn⟩ := straightening_background hρ hh hκ3 hκa hEB hA (by linarith)
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  have hmean : ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖EBmode (TSol g h) z (aSing - κ₀ * h) 0 v‖
        ≤ (C_E * R₀ / aSing ^ 3) ^ 2 / 2 * (h / dlt aSing v) ^ 2 :=
    fun v hv => norm_EBmode_zero_le hg hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hySlt hv
  exact ⟨HB, hHB, hfix, hHBn, lemma_7_2_item_3_background hρ hh hκ3 hκa hEB hA hHB hHBn hκ4,
    fun y hy => lemma_7_2_item_3_zero_mode hρ hh (by linarith) hκa hEB hA hHB hHBn hmean hy⟩

/-- A family of finite norm with `‖f‖_ρ ≤ 0` vanishes on the segment. -/
theorem eq_zero_of_normR_le_zero {ρ yS : ℝ} (hyS : 0 ≤ yS) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) (h0 : normR ρ yS f ≤ 0) : ∀ k, ∀ y ∈ Icc (-yS) yS, f k y = 0 := by
  intro k y hy
  have hnn : ∀ k, 0 ≤ Real.exp (ρ * kabs k) * supY yS (f k) :=
    fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hf.cont k))
  have hzero : ∑' k, Real.exp (ρ * kabs k) * supY yS (f k) = 0 :=
    le_antisymm h0 (tsum_nonneg hnn)
  have hs : HasSum (fun k => Real.exp (ρ * kabs k) * supY yS (f k)) 0 := by
    have := hf.summable.hasSum
    rwa [hzero] at this
  have hterm : Real.exp (ρ * kabs k) * supY yS (f k) = 0 :=
    congrFun ((hasSum_zero_iff_of_nonneg hnn).mp hs) k
  have hsup : supY yS (f k) = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  have := le_supY (hf.cont k) hy
  rw [hsup] at this
  exact norm_le_zero_iff.mp this

/-- **Lemma 7.2, item 4, background part (`E₁ = 0`), for the solution of (E1)**: for
`κ₀ ≥ κ_*`, `0 < h < h₁`, `h ≤ 1/4`, `κ₀ h ≤ a`, `18 A_E/κ₀ + 4ah ≤ ς/8`, `|ν| ≤ 1/h`, the change of
angles `𝔟_y : α ↦ α - ω (W - W₀)(y, α)` built from the solution of items 1–2 is injective on
`𝕋²_{ρ-ς}`, every `β ∈ 𝕋²_{ρ-3ς}` has a preimage within `2(18 A_E/κ₀ + 4ah)`,
`|𝔟_y(α) - α| ≤ 18 A_E h/δ(y) + 4ah` on `𝕋²_ρ`, and the inverse `𝔞_y` is analytic on `𝕋²_{ρ-3ς}`
(`lemma_7_2_item_4` with `E₁ = 0`); `‖H_B‖_{ρ,1} ≤ 20 A_E` and `H₁ = 0` on the segment. -/
theorem lemma_7_2_item4_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ν : ℝ, |ν| ≤ 1 / h →
        ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
          FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          FinNorm ρ (aSing - κ₀ * h) H1 ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp (ν, 1 / h) (aSing - κ₀ * h)
              (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
                (embF HB) H1) k y = H1 k y) ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            (∀ α ∈ polyStrip (ρ - ς), ∀ α' ∈ polyStrip (ρ - ς),
              α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α
                = α' - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                  (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α' → α = α') ∧
            (∀ β ∈ polyStrip (ρ - 3 * ς), ∃ α ∈ polyStrip (ρ - ς),
              ‖α - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * aSing * h) ∧
              α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α = β) ∧
            (∀ α ∈ polyStrip ρ, ‖gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖
              ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h) ∧
            ∃ 𝔞 : ℂ × ℂ → ℂ × ℂ,
              (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
                ‖𝔞 β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * aSing * h) ∧
                𝔞 β - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                  (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 β) = β) ∧
              (∀ α ∈ polyStrip (ρ - ς),
                α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                  (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α
                  ∈ polyStrip (ρ - 3 * ς) →
                𝔞 (α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                  (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α) ∧
              AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)) := by
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  refine ⟨max (max (κ₁ + 1) 2) (max (40 * AE) (8 * AE + 1)), h₁, AE, hh₁, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz ν hν
  have hκ1 : κ₁ < κ₀ := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ₀
    linarith
  have hκ2 : 2 ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ₀
  have hκ3 : 40 * AE ≤ κ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ₀
  have hκ4 : 8 * AE + 1 ≤ κ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ₀
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt hκa z hz
  have h0 : FinNorm ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) :=
    ⟨fun k => continuous_const, by simp [supY]⟩
  have hn0 : normR ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) ≤ 0 := by simp [normR, supY]
  have hsmall : AE / κ₀ + 0 ≤ 1 / 8 := by
    rw [add_zero, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hrest⟩ :=
    lemma_7_2_item_4 (ν := ν) hρ hh hh4 hκ2 hκa hEB hA h0 hn0 hκ3 hsmall
      (by positivity) hν hς hβ
  exact ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1,
    eq_zero_of_normR_le_zero (by linarith) hH1 (by linarith), hrest⟩

/-- **Lemma 7.2, item 4, the class `C¹` in `y`, for the solution of (E1)** (`E₁ = 0`): the inverses
`𝔞_y` of the changes of angles, analytic in `β ∈ 𝕋²_{ρ-3ς}`, are of class `C¹` in
`y ∈ (-y_*, y_*)` (`lemma_7_2_item_4_smooth`); `‖H_B‖_{ρ,1} ≤ 20 A_E` and `H₁ = 0` on the
segment. -/
theorem lemma_7_2_item4_smooth_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ν : ℝ, |ν| ≤ 1 / h →
        ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
          FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          FinNorm ρ (aSing - κ₀ * h) H1 ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp (ν, 1 / h) (aSing - κ₀ * h)
              (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
                (embF HB) H1) k y = H1 k y) ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), (∀ β ∈ polyStrip (ρ - 3 * ς),
              𝔞 y β ∈ polyStrip (ρ - ς) ∧
              𝔞 y β - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β) ∧
              AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς))) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              ∀ m : ℤ × ℤ, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
            ∀ β ∈ polyStrip (ρ - 3 * ς), ∃ D : ℝ → ℝ →L[ℝ] ℂ × ℂ,
              (∀ y₀ ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
                HasStrictFDerivAt (fun y => 𝔞 y β) (D y₀) y₀) ∧
              ContinuousOn D (Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) := by
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  refine ⟨max (max (κ₁ + 1) 2) (max (40 * AE) (8 * AE + 1)), h₁, AE, hh₁, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz ν hν
  have hκ1 : κ₁ < κ₀ := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ₀
    linarith
  have hκ2 : 2 ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ₀
  have hκ3 : 40 * AE ≤ κ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ₀
  have hκ4 : 8 * AE + 1 ≤ κ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ₀
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt hκa z hz
  have h0 : FinNorm ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) :=
    ⟨fun k => continuous_const, by simp [supY]⟩
  have hn0 : normR ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) ≤ 0 := by simp [normR, supY]
  have hsmall : AE / κ₀ + 0 ≤ 1 / 8 := by
    rw [add_zero, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hrest⟩ :=
    lemma_7_2_item_4_smooth (ν := ν) hρ hh hh4 hκ2 hκa hEB hA h0 hn0 hκ3 hsmall
      (by positivity) hν hς hβ
  exact ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1,
    eq_zero_of_normR_le_zero (by linarith) hH1 (by linarith), hrest⟩

/-- **Lemma 7.2, item 5 (first half) for the solution of (E1)** (`E₁ = 0`): for every `𝒟`
satisfying `(1 + E)(-i ∂_y 𝒟) + ω · ∂_α 𝒟 = S` on `(-y_*, y_*) × 𝕋²_{ρ-ς}`, the function
`X(y, β) = 𝒟(y, 𝔞_y(β))` satisfies `-i ∂_y X + (1 - i W₀') ω · ∂_β X = S/(1 + E)`
(`lemma_7_2_item_5_pde`); `‖H_B‖_{ρ,1} ≤ 20 A_E` and `H₁ = 0` on the segment. -/
theorem lemma_7_2_item5_pde_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ν : ℝ, |ν| ≤ 1 / h →
        FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ∧
        normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE ∧
        ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
          FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          FinNorm ρ (aSing - κ₀ * h) H1 ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp (ν, 1 / h) (aSing - κ₀ * h)
              (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
                (embF HB) H1) k y = H1 k y) ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip ρ,
            ‖gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
              (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖
                ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h) ∧
          ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), (∀ β ∈ polyStrip (ρ - 3 * ς),
              𝔞 y β ∈ polyStrip (ρ - ς) ∧
              𝔞 y β - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β) ∧
              AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς)) ∧
              (∀ α ∈ polyStrip (ρ - ς),
                α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                  (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
                𝔞 y (α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                  (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α) ∧
              (∀ β ∈ polyStrip (ρ - 3 * ς),
                ‖𝔞 y β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * aSing * h))) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              ∀ m : ℤ × ℤ, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
            ∀ (𝒟 S : ℝ → ℂ × ℂ → ℂ) (L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ)
              (Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ),
              (∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
                HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
                HasFDerivAt (𝒟 y) (Dα y α) α ∧
                (1 + evalF (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0) y α)
                    * (-I * L y α (1, 0))
                  + Dα y α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = S y α) →
              ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
                HasDerivAt (fun y' => gOp (ν, 1 / h) (aSing - κ₀ * h)
                    (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                      (oneF + (embF HB + H1))) 0 y')
                  (I * (embF HB + H1) 0 y) y ∧
                ∃ Xy : ℂ, ∃ DXβ : ℂ × ℂ →L[ℂ] ℂ,
                  HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧
                  HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DXβ β ∧
                  -I * Xy + (1 - I * (I * (embF HB + H1) 0 y))
                      * DXβ ((ν : ℂ), ((1 / h : ℝ) : ℂ))
                    = S y (𝔞 y β) / (1 + evalF (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                      y (𝔞 y β)) := by
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  refine ⟨max (max (κ₁ + 1) 2) (max (40 * AE) (8 * AE + 1)), h₁, AE, hh₁, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz ν hν
  have hκ1 : κ₁ < κ₀ := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ₀
    linarith
  have hκ2 : 2 ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ₀
  have hκ3 : 40 * AE ≤ κ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ₀
  have hκ4 : 8 * AE + 1 ≤ κ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ₀
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt hκa z hz
  have h0 : FinNorm ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) :=
    ⟨fun k => continuous_const, by simp [supY]⟩
  have hn0 : normR ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) ≤ 0 := by simp [normR, supY]
  have hsmall : AE / κ₀ + 0 ≤ 1 / 8 := by
    rw [add_zero, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hrest⟩ :=
    lemma_7_2_item_5_pde (ν := ν) hρ hh hh4 hκ2 hκa hEB hA h0 hn0 hκ3 hsmall
      (by positivity) hν hς hβ
  exact ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1,
    eq_zero_of_normR_le_zero (by linarith) hH1 (by linarith), hrest⟩

/-- **The function `E` of Lemma 7.2 for the solution of (E1) is `½ (E^u + E^s)`**: on the segment
the Fourier series `Σ_k E_k(y) e^{ik·α}` of the modes `EBmode` (`k₁ = 0`) is
`E(iy, α₂) = ½ (E^u(iy, α₂) + E^u(-iy, -α₂))` for `|Im α₂| < σ/2` (`eq_tsum_fcoeff`). -/
theorem evalF_EBmode_eq_Ebar {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₁h : 0 ≤ κ₁ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {yS : ℝ} (hySlt : yS < aSing - κ₁ * h) {y : ℝ} (hy : y ∈ Icc (-yS) yS)
    {α : ℂ × ℂ} (hα : |α.2.im| < σ / 2) :
    evalF (embF (EBmode (TSol g h) z yS)) y α = Ebar (TSol g h) z ((y : ℂ) * I) α.2 := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hyy : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith [hκ₁h]
  have hEj := Eu_holo_joint hT hϱ₁.le hκ₁h hz1
  have hseg : ((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero]
      linarith
  have hsegneg : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
    rw [e]
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      have : |-y| < aSing - κ₁ * h := by rwa [abs_neg]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero]
      linarith
  set F : ℂ → ℂ := fun θ => Ebar (TSol g h) z ((y : ℂ) * I) θ with hF
  -- `F` is analytic, periodic and bounded in the strip `|Im θ| < σ/2`
  have hFd : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ / 2} := by
    intro w hw
    have hw' : |w.im| < σ := by have := hw; change |w.im| < σ / 2 at this; linarith
    have hw1 : (((y : ℂ) * I, w) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := ⟨hseg, hw'⟩
    have hw2 : ((-((y : ℂ) * I), -w) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := by
      refine ⟨hsegneg, ?_⟩
      change |(-w).im| < σ
      rw [Complex.neg_im, abs_neg]
      exact hw'
    have hΩo : IsOpen ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := isOpen_D.prod (isOpen_strip σ)
    have d1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
        (((y : ℂ) * I, w)) := hEj.differentiableAt (hΩo.mem_nhds hw1)
    have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
        ((-((y : ℂ) * I), -w)) := hEj.differentiableAt (hΩo.mem_nhds hw2)
    have c1 : DifferentiableAt ℂ (fun θ : ℂ => (((y : ℂ) * I, θ) : ℂ × ℂ)) w := by fun_prop
    have c2 : DifferentiableAt ℂ (fun θ : ℂ => ((-((y : ℂ) * I), -θ) : ℂ × ℂ)) w := by
      fun_prop
    have e1 := d1.comp w c1
    have e2 := d2.comp w c2
    have e3 : DifferentiableAt ℂ F w := by
      rw [hF]
      unfold Ebar
      exact (e1.add e2).div_const 2
    exact e3.differentiableWithinAt
  have hFper : ∀ w, F (w + 2 * π) = F w := fun w => Ebar_periodic g h z _ w
  have hFM : ∀ w : ℂ, |w.im| < σ / 2 →
      ‖F w‖ ≤ C_E * R₀ * h / aSing ^ 3 / dlt aSing y := by
    intro w hw
    have hw' : w ∈ strip σ := by change |w.im| < σ; linarith
    have := dlt_mul_norm_Ebar_iy_le hT hϱ₂ hCE hh.le hκ₁h hR₀ hyy hw' hz
    rw [le_div_iff₀ hδ, mul_comm]
    exact this
  have hσ' : |α.2.im| < (|α.2.im| + σ / 2) / 2 := by linarith
  have hinv := eq_tsum_fcoeff (by linarith : (0 : ℝ) < σ / 2) hFd hFper hFM
    (by linarith : (|α.2.im| + σ / 2) / 2 < σ / 2)
    (by linarith [abs_nonneg α.2.im] : (0 : ℝ) < (|α.2.im| + σ / 2) / 2) hσ'
  -- the series over `ℤ²` of the embedded modes is the series over `ℤ`
  have hre : evalF (embF (EBmode (TSol g h) z yS)) y α
      = ∑' j : ℤ, EBmode (TSol g h) z yS j y * cexp (j * α.2 * I) := by
    unfold evalF
    rw [← injective_zero_prod.tsum_eq (fun k hk => ?_)]
    · refine tsum_congr fun j => ?_
      simp only [embF_zero_fst, Int.cast_zero, zero_mul, zero_add]
      ring_nf
    · by_contra hne
      have hk1 : k.1 ≠ 0 := fun h0 => hne ⟨k.2, Prod.ext h0.symm rfl⟩
      exact hk (by simp [embF, hk1])
  rw [hre]
  change _ = F α.2
  rw [hinv]
  refine tsum_congr fun j => ?_
  unfold EBmode
  rw [clampY_of_mem hy]

end Separatrix.Dynamics
