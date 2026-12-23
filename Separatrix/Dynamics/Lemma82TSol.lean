module

public import Separatrix.Dynamics.Lemma82Core
public import Separatrix.Dynamics.Lemma81Cor

/-!
# Lemma 8.2 for the solution of (E1): estimates uniform in `h` and `z`

* `lemma_8_2_item1_TSol`: **Lemma 8.2, item 1**, `|h² ∂_u 𝒟(iy, θ)| ≤ C₈ e^{-δ(y)/h}`, that is,
  `|h² ∂_u 𝒟(i(a - xh), θ)| ≤ C₈ e^{-x}` for `y = a - xh ≥ 0`.
* `lemma_8_2_core_TSol`: **Lemma 8.2, items 3 and 4, before the passage to the limit**:
  `|𝒳_h| ≤ C₈`, `|U_h(zg) - 𝒳_h| ≤ C₈ h` and formula (8.10)
  `|𝒳_h - i e^x (h² ∂_u 𝒟(i(a - xh), ·))^{[1]}| ≤ C₈/x`, uniformly in `h < h₁` and `|z| ≤ R₀`.
* `Uh_approx_TSol`: the consequence without `𝒳_h`,
  `|U_h(zg) - i e^x (h² ∂_u 𝒟(i(a - xh), ·))^{[1]}| ≤ C₈ (h + 1/x)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `|ψ₀(iy)| = 2/cos y ≤ π/δ(y)`, `δ(y) = a - |y|`. -/
theorem norm_psi0_iy_le {y : ℝ} (hy : |y| < aSing) :
    ‖psi0 ((y : ℂ) * I)‖ ≤ π / dlt aSing y := by
  have hpi : aSing = π / 2 := rfl
  have hπ := Real.pi_pos
  have hδ : 0 < dlt aSing y := by
    unfold dlt
    linarith
  have h1 : 2 / π * dlt aSing y ≤ Real.cos y := by
    have h2 := Real.mul_le_sin (x := dlt aSing y) hδ.le (by
      unfold dlt
      rw [hpi]
      linarith [abs_nonneg y])
    have h3 : Real.sin (dlt aSing y) = Real.cos y := by
      unfold dlt
      rw [hpi, Real.sin_pi_div_two_sub, Real.cos_abs]
    rwa [h3] at h2
  have hcosh : Complex.cosh ((y : ℂ) * I) = (Real.cos y : ℂ) := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hcos0 : 0 < Real.cos y := lt_of_lt_of_le (by positivity) h1
  rw [psi0, hcosh, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hcos0.le, div_le_div_iff₀ hcos0 hδ]
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h1
  linarith

/-- **Lemma 8.2, item 1, for the solution of (E1)**: there are `κ₆`, `h₁`, `C₈` such that for
`0 < h < h₁`, `|z| ≤ R₀`, `|y| ≤ a - κ₆ h` and `|Im θ| < (ρ - 3ς)/2`
`|∂_u 𝒟(iy, θ)| ≤ C₈ h^{-2} e^{-δ(y)/h}`. -/
theorem lemma_8_2_item1_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ κ₆ h₁ C₈ : ℝ, 0 < κ₆ ∧ 0 < h₁ ∧ 0 ≤ C₈ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ y : ℝ, |y| ≤ aSing - κ₆ * h → ∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
        ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ C₈ / h ^ 2 * Real.exp (-(dlt aSing y / h)) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hπ := Real.pi_pos
  obtain ⟨κS, h₁, AE, C₇, hh₁, hAE, hC₇, h84⟩ := lemma_8_1_item4_TSol hR₀ hg one_pos
    (fun k hk => absurd (by simp) hk : g.PeriodN 1) hσ (ϱ₁ := 1) one_pos one_lt_two
    (ρ := ρ) (ς := ς) (by linarith) hρσ hς hςρ
  obtain ⟨κ₂, h₃, C_E, hκ₂1, hh₃, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κ₀, hκ₀⟩ : ∃ x : ℝ, x = max (max κS (κ₂ + 1)) (288 * AE / ς) := ⟨_, rfl⟩
  have hκ1 : κS ≤ κ₀ := hκ₀ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hκ2 : κ₂ + 1 ≤ κ₀ := hκ₀ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκ3 : 288 * AE ≤ κ₀ * ς := by
    have h1 : 288 * AE / ς ≤ κ₀ := hκ₀ ▸ le_max_right _ _
    rwa [div_le_iff₀ hς] at h1
  have hκ0 : 0 < κ₀ := by linarith
  refine ⟨κ₀ + 1, min (min h₁ h₃) (min (1 / 4) (min (aSing / κ₀) (ς / (64 * aSing)))),
    π ^ 2 * C₇ * Real.exp (κ₀ + 1), by linarith, by positivity, by positivity, ?_⟩
  intro h hh hlt z hz y hy θ hθ
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₁ : h < h₁ := hlA.trans_le (min_le_left _ _)
  have hlt₃ : h < h₃ := hlA.trans_le (min_le_right _ _)
  have hh4 : h ≤ 1 / 4 := (hlB.trans_le (min_le_left _ _)).le
  have hlC := hlB.trans_le (min_le_right _ _)
  have hκa : κ₀ * h ≤ aSing := by
    have h1 := (hlC.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ hκ0] at h1
    linarith
  have hhς : h * (64 * aSing) ≤ ς := by
    have h1 := (hlC.trans_le (min_le_right _ _)).le
    rwa [le_div_iff₀ (by positivity)] at h1
  have hβ : 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 := by
    have h1 : 18 * AE / κ₀ ≤ ς / 16 := by
      rw [div_le_iff₀ hκ0]
      linarith
    linarith
  have hT := hsol h hh hlt₃
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hy1 : |y| < aSing - κ₀ * h := by linarith
  have hy2 : |y| < aSing - κ₂ * h := by
    have h1 : κ₂ * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right (by linarith) hh.le
    linarith
  have hya : |y| < aSing := by linarith
  have hδ : 0 < dlt aSing y := by
    unfold dlt
    linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, hEE⟩ := h84 κ₀ hκ1 h hh hlt₁ hh4 hκa hβ z hz
  have h1 := hEE y (abs_lt.mp hy1) θ hθ
  rw [Nat.cast_one, one_mul, one_mul] at h1
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have hu' : -((y : ℂ) * I) ∈ Dloc 1 ∪ Dout 2 κ₂ h := by
    rw [e]
    exact seg_mem_D two_pos (by rwa [abs_neg])
  have h2 := partU_D_eq_of_sol hT zero_le_one hκ₂h hz1 (seg_mem_D two_pos hy2) hu' (θ := θ)
    (by change |θ.im| < σ; linarith)
  have hψ := norm_psi0_iy_le hya
  change ‖partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
    ((y : ℂ) * I, θ)‖ ≤ _
  rw [h2, norm_mul, norm_pow]
  calc ‖psi0 ((y : ℂ) * I)‖ ^ 2 * _
      ≤ (π / dlt aSing y) ^ 2 * (C₇ * (dlt aSing y ^ 2 / h ^ 2) * Real.exp (κ₀ + 1)
          * Real.exp (-(dlt aSing y / h))) := by gcongr
    _ = π ^ 2 * C₇ * Real.exp (κ₀ + 1) / h ^ 2 * Real.exp (-(dlt aSing y / h)) := by
        field_simp

/-- `|𝒳_h| ≤ (9/4) B e^{κ₀}` if `|∂_u 𝒟(iy, θ)| ≤ B/h²` for `|y| ≤ a - κ₀ h` (Lemma 8.1(3) with
`k = 1`, `y = 0`). -/
theorem norm_Xh_le {g : TrigPoly} {h : ℝ} {z : ℂ} {r r' K κ₀ : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
    {R₀ σ ϱ₁ ϱ₂ κ₁ C_E : ℝ} (hA : OneAngle g h z (aSing - κ₀ * h) r r' K a W₀ H₀)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) (hz1 : ‖z‖ < R₀ + 1) (hySlt : aSing - κ₀ * h < aSing - κ₁ * h)
    (hr' : r' < σ) (hr : 0 < r) (hyS : 0 < aSing - κ₀ * h) {B : ℝ}
    (hB : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < r' →
      ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B / h ^ 2) :
    ‖Xh g h z a‖ ≤ 9 / 4 * B * Real.exp κ₀ := by
  have h0o : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := ⟨by linarith, hyS⟩
  have h0I := Ioo_subset_Icc_self h0o
  have hB0 : 0 ≤ B / h ^ 2 := (norm_nonneg _).trans (hB 0 h0I 0 (by
    have h1 := hA.mem 0 h0I 0 (by simpa using hr)
    simpa using lt_of_le_of_lt (abs_nonneg _) h1))
  have h1 := norm_fcoeff_XiD_le hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' hr hB 1 h0o
  rw [Int.cast_one, abs_one, mul_zero, sub_zero, one_mul] at h1
  have h2 : Real.exp (-(r / 4 * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : Real.exp (aSing / h) * Real.exp (-((aSing - κ₀ * h) / h)) = Real.exp κ₀ := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold Xh
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc h ^ 2 * Real.exp (aSing / h) * ‖fcoeff (XiD g h z a 0) 1‖
      ≤ h ^ 2 * Real.exp (aSing / h) * (9 / 4 * (B / h ^ 2) * 1
          * Real.exp (-((aSing - κ₀ * h) / h))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 9 / 4 * B * (Real.exp (aSing / h) * Real.exp (-((aSing - κ₀ * h) / h))) := by
        field_simp
    _ = 9 / 4 * B * Real.exp κ₀ := by rw [h3]

/-- **Lemma 8.2, items 3 and 4, before the passage to the limit, for the solution of (E1)**:
there are `κ₀, K, κ₆, h₁, C₈` such that for `0 < h < h₁`, `|z| ≤ R₀` and the change of the angle
`a` of Lemma 7.2: `|𝒳_h| ≤ C₈`, `|U_h(zg) - 𝒳_h| ≤ C₈ h`, and for `κ₆ ≤ x ≤ a/h` (the paper has
`κ₀ + 2 ≤ x` in item 1; here the threshold `κ₆` is a possibly larger constant)
`|h² ∂_u 𝒟(i(a - xh), θ)| ≤ C₈ e^{-x}` and formula (8.10) holds with the error `C₈/x`. -/
theorem lemma_8_2_core_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ κ₀ K κ₆ h₁ C₈ AE κ₂ C_E : ℝ, 0 < κ₆ ∧ 0 < h₁ ∧ 0 ≤ C₈ ∧ 2 ≤ κ₀ ∧ 40 * AE ≤ κ₀ ∧
      0 ≤ κ₂ ∧ κ₂ < κ₀ ∧ ∀ h : ℝ, 0 < h → h < h₁ → κ₀ * h < aSing ∧
      E1Sol g R₀ σ 1 2 κ₂ C_E h (TSol g h) ∧
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∃ (a : ℝ → ℂ → ℂ) (W₀ H₀ : ℝ → ℂ),
        OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K a W₀ H₀ ∧
        AngleFix g h z κ₀ ρ ς AE (a 0) ∧
        ‖Xh g h z a‖ ≤ C₈ ∧ ‖Uh g h z - Xh g h z a‖ ≤ C₈ * h ∧
        ∀ x : ℝ, κ₆ ≤ x → x * h ≤ aSing →
          (∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
            ‖(h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)‖
              ≤ C₈ * Real.exp (-x)) ∧
          ‖Xh g h z a - I * (Real.exp x : ℂ) * fcoeff (fun θ => (h : ℂ) ^ 2
              * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) 1‖ ≤ C₈ / x := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hr : 0 < ρ - 3 * ς := by linarith
  obtain ⟨κA, K, AE, hK, hOne⟩ := oneAngle_TSol_fix hR₀ hg hσ hρσ hς hςρ
  obtain ⟨κB, h₂, C₁, hκB, hh₂, hC₁, hitem1⟩ := lemma_8_2_item1_TSol hR₀ hg hσ hρσ hς hςρ
  obtain ⟨κ₂, h₃, C_E, hκ₂1, hh₃, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨h₄, hh₄, h85⟩ := lemma_8_1_item5_TSol hR₀ hg hσ (ϱ₁ := 1) one_pos one_lt_two
  obtain ⟨κ₀, hκ₀⟩ : ∃ x : ℝ, x = max κA (κ₂ + 1) := ⟨_, rfl⟩
  have hκ1 : κA ≤ κ₀ := hκ₀ ▸ le_max_left _ _
  have hκ2 : κ₂ + 1 ≤ κ₀ := hκ₀ ▸ le_max_right _ _
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨hκA2, hκA4, h₁, hh₁, hOne'⟩ := hOne κ₀ hκ1
  obtain ⟨r, hrdef⟩ : ∃ r, r = ρ - 3 * ς := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = 8 * C_E * R₀ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hc1 : 0 ≤ cConst1 (r / 8) := tsum_nonneg fun n => (Real.exp_pos _).le
  rw [← hrdef] at hr
  -- the constants of item 4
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
  obtain ⟨C₅, hC₅def⟩ : ∃ C₅, C₅ = C₁ * K * (11 / 2 + 14 / r) := ⟨_, rfl⟩
  have hC₅ : 0 ≤ C₅ := by rw [hC₅def]; positivity
  refine ⟨κ₀, K, max κB (max (κ₀ + 1) (max K 1)),
    min (min (min h₁ h₂) (min h₃ h₄)) (min 1 (aSing / (κ₀ + 1))), X + C₁ + C₄ + C₅,
    AE, κ₂, C_E, lt_of_lt_of_le hκB (le_max_left _ _), by positivity, by positivity, hκA2, hκA4,
    by linarith, by linarith, ?_⟩
  intro h hh hlt
  have hκa' : κ₀ * h < aSing := by
    have h1 := (hlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  refine ⟨hκa', hsol h hh (((hlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)).trans_le
    (min_le_left _ _)), ?_⟩
  intro z hz
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₁ : h < h₁ := (hlA.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := (hlA.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hlt₃ : h < h₃ := (hlA.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hlt₄ : h < h₄ := (hlA.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hh1 : h ≤ 1 := (hlB.trans_le (min_le_left _ _)).le
  have hκa : (κ₀ + 1) * h < aSing := by
    have h1 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  have hyS : 0 < aSing - κ₀ * h := by linarith
  have hT := hsol h hh hlt₃
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hκ02 : κ₂ * h + h ≤ κ₀ * h := by
    have h1 : (κ₂ + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ2 hh.le
    linarith
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by linarith
  obtain ⟨a, W₀, H₀, hA, hfix⟩ := (hOne' h hh hlt₁).2 z hz
  obtain ⟨-, hzero, hdd⟩ := h85 h hh hlt₄ z hz
  -- the bound of `∂_u 𝒟` on the whole segment
  have hBseg : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < ρ - ς →
      ‖partU (DS g h z) ((y : ℂ) * I, θ)‖ ≤ B / h ^ 2 := by
    intro y hy θ hθ
    have hyabs : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
    have h1 := norm_partU_D_seg_le hT zero_le_one two_pos hCE.le hh hκ₂h
      (lt_of_le_of_lt hyabs hySlt) (θ := θ) (by change |θ.im| < σ; linarith) hz hz1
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
  have hr' : ρ - ς < σ := by linarith
  have hrσ : r ≤ σ := by linarith
  refine ⟨a, W₀, H₀, hrdef ▸ hA, hfix, ?_, ?_, ?_⟩
  · refine (norm_Xh_le hA hT zero_le_one two_pos hh hκ₂h hz1 hySlt hr' hr hyS hBseg).trans ?_
    rw [← hXdef]
    linarith
  · have h1 := norm_Uh_sub_Xh_le hA hT zero_le_one two_pos hh hh1 hκ₂h hz1 hySlt hr' hr hK hyS
      hBseg hzero hdd (C := C) (by linarith) (by rw [← hXdef]; linarith)
      (by rw [← hTdef]; linarith) (by rw [← hTdef]; linarith)
    rw [← hC₄def] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  intro x hx hxa
  have hxB : κB ≤ x := (le_max_left _ _).trans hx
  have hx' := (le_max_right _ _).trans hx
  have hx0' : κ₀ + 1 ≤ x := (le_max_left _ _).trans hx'
  have hxK : K ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx'
  have hx1 : 1 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx'
  have hx0 : 0 < x := by linarith
  have hyx : 0 ≤ aSing - x * h := by linarith
  have hδx : dlt aSing (aSing - x * h) / h = x := by
    unfold dlt
    rw [abs_of_nonneg hyx]
    field_simp
    ring
  have hb1 : ∀ θ : ℂ, |θ.im| < r / 2 →
      ‖partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)‖ ≤ C₁ / h ^ 2 * Real.exp (-x) := by
    intro θ hθ
    have h1 := hitem1 h hh hlt₂ z hz (aSing - x * h) (by
      rw [abs_of_nonneg hyx]
      have h2 : κB * h ≤ x * h := mul_le_mul_of_nonneg_right hxB hh.le
      linarith) θ (by rw [← hrdef]; exact hθ)
    rwa [hδx] at h1
  constructor
  · intro θ hθ
    rw [← hrdef] at hθ
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc h ^ 2 * _ ≤ h ^ 2 * (C₁ / h ^ 2 * Real.exp (-x)) := by
          gcongr
          exact hb1 θ hθ
      _ = C₁ * Real.exp (-x) := by field_simp
      _ ≤ (X + C₁ + C₄ + C₅) * Real.exp (-x) := by
          gcongr
          linarith
  · have hyI : aSing - x * h ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := by
      have h2 : (κ₀ + 1) * h ≤ x * h := mul_le_mul_of_nonneg_right hx0' hh.le
      constructor <;> linarith
    have h1 := Xh_via_D hA hT zero_le_one two_pos hh hκ₂h hz1 hySlt hr' hr hrσ hK hx0 hxK hxa hyI
      hb1
    rw [← hC₅def] at h1
    refine h1.trans ?_
    gcongr
    linarith

/-- **The normalized fast entry through `∂_u 𝒟` near the singularity**: for `κ₆ ≤ x ≤ a/h`
`|U_h(zg) - i e^x (h² ∂_u 𝒟(i(a - xh), ·))^{[1]}| ≤ C₈ (h + 1/x)`, uniformly in `h < h₁` and
`|z| ≤ R₀`; moreover `|h² ∂_u 𝒟(i(a - xh), θ)| ≤ C₈ e^{-x}` and `|U_h(zg)| ≤ C₈`. -/
theorem Uh_approx_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ κ₆ h₁ C₈ : ℝ, 0 < κ₆ ∧ 0 < h₁ ∧ 0 ≤ C₈ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖Uh g h z‖ ≤ C₈ ∧ ∀ x : ℝ, κ₆ ≤ x → x * h ≤ aSing →
        (∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
          ‖(h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)‖
            ≤ C₈ * Real.exp (-x)) ∧
        ‖Uh g h z - I * (Real.exp x : ℂ) * fcoeff (fun θ => (h : ℂ) ^ 2
            * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) 1‖ ≤ C₈ * (h + 1 / x) := by
  obtain ⟨κ₀, K, κ₆, h₁, C₈, AE, κ₂, C_E, hκ₆, hh₁, hC₈, -, -, -, -, hmain⟩ :=
    lemma_8_2_core_TSol hR₀ hg hσ hρσ hς hςρ
  refine ⟨κ₆, min h₁ 1, 2 * C₈, hκ₆, by positivity, by positivity, fun h hh hlt z hz => ?_⟩
  have hh1 : h ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
  obtain ⟨a, W₀, H₀, -, -, hX, hUX, hx⟩ :=
    (hmain h hh (hlt.trans_le (min_le_left _ _))).2.2 z hz
  constructor
  · calc ‖Uh g h z‖ = ‖(Uh g h z - Xh g h z a) + Xh g h z a‖ := by rw [sub_add_cancel]
      _ ≤ C₈ * h + C₈ := (norm_add_le _ _).trans (add_le_add hUX hX)
      _ ≤ 2 * C₈ := by nlinarith
  intro x hx6 hxa
  have hx0 : 0 < x := by linarith
  obtain ⟨h1, h2⟩ := hx x hx6 hxa
  constructor
  · intro θ hθ
    refine (h1 θ hθ).trans ?_
    have := Real.exp_pos (-x)
    nlinarith
  · obtain ⟨F, hF⟩ : ∃ F, F = I * (Real.exp x : ℂ) * fcoeff (fun θ => (h : ℂ) ^ 2
        * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) 1 := ⟨_, rfl⟩
    rw [← hF] at h2 ⊢
    have h3 : 0 ≤ C₈ * (h + 1 / x) := by positivity
    calc ‖Uh g h z - F‖ = ‖(Uh g h z - Xh g h z a) + (Xh g h z a - F)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ C₈ * h + C₈ / x := (norm_add_le _ _).trans (add_le_add hUX h2)
      _ = C₈ * (h + 1 / x) := by ring
      _ ≤ 2 * C₈ * (h + 1 / x) := by linarith

end Separatrix.Dynamics
