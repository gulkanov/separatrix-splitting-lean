module

public import Separatrix.Dynamics.Lemma81Item4

/-!
# The fast entry of the splitting matrix of the periodic problem

A corollary of Lemma 8.1, items 4 and 5, for the solution of (E1) with a
profile `g` of period `2π/N`: `|∂²_θ 𝒟(0, 0)| ≤ C h^{-1} e^{-Na/h}`.

* `N = 1`: the normalized fast entry `U_h(zg) = -∂²_θ 𝒟(0, 0)/(2 L_h)` is bounded uniformly in `h`
  and `|z| ≤ R₀` (Lemma 8.2, items 3–4);
* `N = 2`: `|d_B| ≤ C h^{-1} e^{-2a/h}` for a background of period `π` (Section 10.1, Step 1,
  `d2theta_D_bound_TSol` with `N = 2`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `𝒟(u, θ) = T(u, θ) + T(-u, -θ)` is analytic at the points `(0, θ)`, `|Im θ| < σ`. -/
theorem analyticAt_D_zero {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hκa : κ₁ * h < aSing) {z : ℂ}
    (hz1 : ‖z‖ < R₀ + 1) {θ : ℂ} (hθ : |θ.im| < σ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (0, θ) := by
  obtain ⟨hGan, -, -⟩ := e1Sol_sliceD hT hz1
  have h0 : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have := seg_mem_D (ϱ₁ := ϱ₁) (κ₁ := κ₁) (h := h) hϱ₂ (y := 0) (by simpa using hκa)
    simpa using this
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) (0, θ) := hGan _ ⟨h0, hθ⟩
  have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) (-((0 : ℂ), θ)) := by
    refine hGan _ ⟨?_, ?_⟩
    · change -(0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
      rwa [neg_zero]
    · change |(-θ).im| < σ
      rwa [Complex.neg_im, abs_neg]
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => -p) ((0 : ℂ), θ) := analyticAt_id.neg
  exact h1.add (AnalyticAt.comp (g := fun x : ℂ × ℂ => TSol g h x.1 x.2 z)
    (f := fun p : ℂ × ℂ => -p) (x := ((0 : ℂ), θ)) h2 h3)

/-- **`|∂²_θ 𝒟(0, 0)| ≤ C h^{-1} e^{-Na/h}`** for the solution of (E1) with a profile of period
`2π/N`: by item 5 of Lemma 8.1 `∂²_θ 𝒟 = -h (1 + E) ∂_θ ∂_u 𝒟` at zero, by item 4 at `y = 0`
`|∂_u 𝒟(0, θ)| = 4 |E^u - E^s| ≤ C h^{-2} e^{-Na/h}` on a strip, and Cauchy's inequality. -/
theorem d2theta_D_bound_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) {N : ℕ}
    (hN : 0 < N) (hgN : g.PeriodN N) :
    ∃ h₁ C : ℝ, 0 < h₁ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖deriv (fun θ => partTh (fun p : ℂ × ℂ => TSol g h p.1 p.2 z
        + TSol g h (-p.1) (-p.2) z) (0, θ)) 0‖ ≤ C * (h⁻¹ * Real.exp (-(N * aSing / h))) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  obtain ⟨κS, h₁, AE, C₇, hh₁, hAE, hC₇, h84⟩ := lemma_8_1_item4_TSol hR₀ hg hN hgN
    (σ := 1) one_pos (ϱ₁ := 1) one_pos one_lt_two (ρ := 1 / 4) (ς := 1 / 32) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h₂, hh₂, h85⟩ := lemma_8_1_item5_TSol hR₀ hg (σ := 1) one_pos (ϱ₁ := 1) one_pos
    one_lt_two
  obtain ⟨κ₂, h₃, C_E, hκ₂1, hh₃, hCE, hCEh, hsol⟩ :=
    E1_exists hR₀ hg (σ := 1) one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κ₀, hκ₀⟩ : ∃ x : ℝ, x = max (max κS (κ₂ + 1)) (9216 * AE) := ⟨_, rfl⟩
  have hκ1 : κS ≤ κ₀ := hκ₀ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hκ2 : κ₂ + 1 ≤ κ₀ := hκ₀ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκ3 : 9216 * AE ≤ κ₀ := hκ₀ ▸ le_max_right _ _
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = 4 * (C₇ * aSing ^ 2 * Real.exp (N * (κ₀ + 1))) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨min (min h₁ h₂) (min h₃ (min (1 / 4) (min (aSing / κ₀) (1 / (2048 * aSing))))),
    2 * M * (512 / 5), by positivity, by positivity, ?_⟩
  intro h hh hlt z hz
  have hlt₁ : h < h₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlR := hlt.trans_le (min_le_right _ _)
  have hlt₃ : h < h₃ := hlR.trans_le (min_le_left _ _)
  have hlQ := hlR.trans_le (min_le_right _ _)
  have hh4 : h ≤ 1 / 4 := (hlQ.trans_le (min_le_left _ _)).le
  have hκa : κ₀ * h < aSing := by
    have := hlQ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ hκ0] at this
    linarith
  have hh5 : h * (2048 * aSing) ≤ 1 := by
    have := (hlQ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rwa [le_div_iff₀ (by positivity)] at this
  have hβ : 18 * AE / κ₀ + 4 * aSing * h ≤ 1 / 32 / 8 := by
    have : 18 * AE / κ₀ ≤ 1 / 512 := by
      rw [div_le_iff₀ hκ0]
      linarith
    linarith
  have hT := hsol h hh hlt₃
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hκ₂a : κ₂ * h < aSing :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hh.le) hκa
  obtain ⟨-, -, -, -, -, -, -, -, -, hEE⟩ := h84 κ₀ hκ1 h hh hlt₁ hh4 hκa.le hβ z hz
  obtain ⟨-, -, hdd⟩ := h85 h hh hlt₂ z hz
  set D : ℂ × ℂ → ℂ := fun p => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z with hD
  have hy0 : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) :=
    ⟨by linarith, by linarith⟩
  have hd0 : dlt aSing 0 = aSing := by simp [dlt]
  have hψ : psi0 0 = 2 := by simp [psi0]
  -- the bound of `∂_u 𝒟(0, θ)`
  have hb : ∀ θ : ℂ, |θ.im| < 5 / 64 →
      ‖partU D (0, θ)‖ ≤ M * (1 / h ^ 2 * Real.exp (-(N * aSing / h))) := by
    intro θ hθ
    have h1 := hEE 0 hy0 θ (by norm_num; linarith)
    rw [hd0, Complex.ofReal_zero, zero_mul, neg_zero] at h1
    have hseg : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₂ h := by
      have := seg_mem_D (ϱ₁ := 1) (κ₁ := κ₂) (h := h) two_pos (y := 0) (by simpa using hκ₂a)
      simpa using this
    have h2 := partU_D_eq_of_sol hT zero_le_one hκ₂h hz1 hseg (by rwa [neg_zero])
      (θ := θ) (by change |θ.im| < 1; linarith)
    rw [neg_zero, hψ] at h2
    rw [h2, norm_mul, norm_pow, Complex.norm_ofNat]
    calc (2 : ℝ) ^ 2 * ‖Eu (TSol g h) 0 θ z - Eu (TSol g h) 0 (-θ) z‖
        ≤ 2 ^ 2 * (C₇ * (aSing ^ 2 / h ^ 2) * Real.exp (N * (κ₀ + 1))
            * Real.exp (-(N * aSing / h))) := by gcongr
      _ = M * (1 / h ^ 2 * Real.exp (-(N * aSing / h))) := by
          rw [hM]
          ring
  have hdiff : DifferentiableOn ℂ (fun θ => partU D (0, θ)) {θ : ℂ | |θ.im| < 5 / 64} := by
    intro θ hθ
    have hθ' : |θ.im| < 1 := lt_trans hθ (by norm_num)
    have h1 := (analyticAt_D_zero hT two_pos hκ₂a hz1 hθ').fderiv.differentiableAt
    exact (DifferentiableAt.comp (g := partU D) (f := fun θ : ℂ => (((0 : ℂ), θ) : ℂ × ℂ)) θ
      (h1.clm_apply (differentiableAt_const _))
      ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  have hC := norm_deriv_le_strip (ς := 5 / 128) (by norm_num) hdiff hb (w := 0) (by simp; norm_num)
  -- `|E^u(0, 0)| ≤ 1`
  have hE0 : ‖Eu (TSol g h) 0 0 z‖ ≤ 1 := by
    have h1 := dlt_mul_norm_Eu_iy_le hT two_pos hCE.le hh.le hκ₂h hR₀.le (y := 0)
      (by simpa using hκ₂a) (θ := 0) (by change |(0 : ℂ).im| < 1; simp) hz
    rw [hd0, Complex.ofReal_zero, zero_mul] at h1
    have h2 : C_E * R₀ * h / aSing ^ 3 ≤ 1 := by
      have h3 : C_E * R₀ * h ≤ C_E * R₀ * h₃ := by gcongr
      have h4 : (1 : ℝ) ≤ aSing ^ 3 := one_le_pow₀ ha1
      rw [div_le_one (by positivity)]
      linarith
    have h5 : ‖Eu (TSol g h) 0 0 z‖ ≤ aSing * ‖Eu (TSol g h) 0 0 z‖ :=
      le_mul_of_one_le_left (norm_nonneg _) ha1
    linarith
  rw [hdd, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have h1E : ‖1 + Eu (TSol g h) 0 0 z‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_one]
    linarith)
  calc h * ‖1 + Eu (TSol g h) 0 0 z‖ * ‖deriv (fun θ => partU D (0, θ)) 0‖
      ≤ h * 2 * (M * (1 / h ^ 2 * Real.exp (-(N * aSing / h))) / (5 / 128 / 2)) := by gcongr
    _ = 2 * M * (256 / 5) * (h⁻¹ * Real.exp (-(N * aSing / h))) := by
        field_simp
        ring
    _ ≤ 2 * M * (512 / 5) * (h⁻¹ * Real.exp (-(N * aSing / h))) := by
        gcongr
        norm_num

end Separatrix.Dynamics
