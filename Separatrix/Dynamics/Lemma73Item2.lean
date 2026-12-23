module

public import Separatrix.Dynamics.AngleInverse
public import Separatrix.Dynamics.Hessian
public import Separatrix.Dynamics.AngleSmooth

/-!
# Lemma 7.3, item 2, for the change of angles of Lemma 7.2

Item 2 of Lemma 7.3: `F = (det ∂_α 𝔟₀(0))² det ∂²_β X(0, β₀)`,
`β₀ = 𝔟₀(0)`, `X(0, β) = 𝒟(0, 𝔞₀(β))`, and `∂_α 𝔟₀ = Id + O(h)`, `|Im β₀| ≤ C h`. The proof in the
paper: `∂_α 𝒟(0, 0) = 0`, `𝒟(0, α) = X(0, 𝔟₀(α))` and `∂_α 𝔟₀` is invertible, so
`∂_β X(0, β₀) = 0`, and only the term `(∂_α 𝔟₀)ᵀ ∂²_β X (∂_α 𝔟₀)` remains in the second derivative
of the composite function (`det_hessM_comp_critical`); the estimates of `𝔟₀` follow from items 3
and 4 of Lemma 7.2 and Cauchy's inequality. Here this is proved for the actual inverse `𝔞` of
`𝔟 = id - g` given by `angle_change_inverse`, for any function `𝒟₀ = 𝒟(0, ·)` analytic at `0`
with `∂_α 𝒟₀(0) = 0`.

* `hessM_congr`: the Hessian depends only on the germ.
* `angle_analyticOnNhd`: `g` is analytic on `𝕋²_{ρ-ς}` (Osgood's lemma).
* `lemma_7_3_item2`: **Lemma 7.3, item 2**: `∂_β X(β₀) = 0`,
  `det ∂²𝒟₀(0) = (det ∂𝔟(0))² det ∂²X(β₀)`, `|β₀| ≤ ε` and `‖∂_α g(0)‖ ≤ 4ε/ς` (so
  `∂_α 𝔟₀ = Id + O(ε)`; with `ε = 18 A_E h/a + 4ah` at `y = 0` from `lemma_7_2_item_4` this is
  `Id + O(h)`).
* `lemma_7_3_item2_of_7_2`: **Lemma 7.3, item 2, for the solution of Lemma 7.2, items 1–2**, at
  `y = 0` with `ε₀ = 18 A_E h/a + 4ah`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- The Hessian depends only on the germ of the function. -/
theorem hessM_congr {f g : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (h : f =ᶠ[𝓝 x] g) : hessM f x = hessM g x := by
  unfold hessM
  rw [h.fderiv.fderiv_eq]

/-- Under the assumptions of `angle_change` the function `g` is analytic on `𝕋²_{ρ-ς}`. -/
theorem angle_analyticOnNhd {g : ℂ × ℂ → ℂ × ℂ} {ρ ς ε : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => g (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => g (α₁, w)) {w : ℂ | |w.im| < ρ})
    (hb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ ε) : AnalyticOnNhd ℂ g (polyStrip (ρ - ς)) := by
  obtain ⟨hL, -, -⟩ := angle_change hς hε hg1 hg2 hb
  have hLip : LipschitzOnWith (1 / 2) g (polyStrip (ρ - ς)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have := hL x hx y hy
    norm_num at this ⊢
    exact this
  refine analyticOnNhd_of_separately (isOpen_polyStrip _) hLip.continuousOn ?_ ?_
  · intro p hp
    have hp' : |p.1.im| < ρ ∧ |p.2.im| < ρ := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact (hg1 p.2 hp'.2).differentiableAt ((isOpen_strip ρ).mem_nhds hp'.1)
  · intro p hp
    have hp' : |p.1.im| < ρ ∧ |p.2.im| < ρ := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact (hg2 p.1 hp'.1).differentiableAt ((isOpen_strip ρ).mem_nhds hp'.2)

/-- **Lemma 7.3, item 2.** Let `g` satisfy the assumptions of `angle_change` with `4ς < ρ`, let
`𝔞` be the analytic inverse of `𝔟 = id - g` given by `angle_change_inverse`, and let `𝒟₀` be
analytic at `0` with `∂𝒟₀(0) = 0`. Then for `X = 𝒟₀ ∘ 𝔞` and `β₀ = 𝔟(0)`: `∂X(β₀) = 0`,
`det ∂²𝒟₀(0) = (det ∂𝔟(0))² det ∂²X(β₀)`, `|β₀| ≤ ε` (so `|Im β₀| ≤ ε`) and
`‖∂g(0)‖ ≤ 4ε/ς` (so `∂𝔟(0) = Id - ∂g(0) = Id + O(ε)`). -/
theorem lemma_7_3_item2 {g : ℂ × ℂ → ℂ × ℂ} {ρ ς ε : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    (hρς : 4 * ς < ρ)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => g (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => g (α₁, w)) {w : ℂ | |w.im| < ρ})
    (hb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ ε) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞2 : ∀ α ∈ polyStrip (ρ - ς), α - g α ∈ polyStrip (ρ - 3 * ς) → 𝔞 (α - g α) = α)
    (h𝔞3 : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)))
    {D : ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hcrit : fderiv ℂ D 0 = 0) :
    fderiv ℂ (D ∘ 𝔞) (0 - g 0) = 0 ∧
    (hessM D 0).det
      = (jacM (fun α => α - g α) 0).det ^ 2 * (hessM (D ∘ 𝔞) (0 - g 0)).det ∧
    ‖(0 : ℂ × ℂ) - g 0‖ ≤ ε ∧ ‖fderiv ℂ g 0‖ ≤ 4 * ε / ς := by
  have hρ1 : 0 < ρ - ς := by linarith
  have h0 : (0 : ℂ × ℂ) ∈ polyStrip (ρ - ς) := ⟨by simpa using hρ1, by simpa using hρ1⟩
  have h0ρ : (0 : ℂ × ℂ) ∈ polyStrip ρ :=
    ⟨by simp only [Prod.fst_zero, zero_im, abs_zero]; linarith,
      by simp only [Prod.snd_zero, zero_im, abs_zero]; linarith⟩
  have hb0 := hb 0 h0ρ
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hb0
  have hn : ‖(0 : ℂ × ℂ) - g 0‖ ≤ ε := by rw [zero_sub, norm_neg]; exact hb0
  -- `β₀ = 𝔟(0) ∈ 𝕋²_{ρ-3ς}`
  have hβ0 : (0 : ℂ × ℂ) - g 0 ∈ polyStrip (ρ - 3 * ς) := by
    have e1 : |((0 : ℂ × ℂ) - g 0).1.im| ≤ ε :=
      (abs_im_le_norm _).trans ((norm_fst_le _).trans hn)
    have e2 : |((0 : ℂ × ℂ) - g 0).2.im| ≤ ε :=
      (abs_im_le_norm _).trans ((norm_snd_le _).trans hn)
    exact ⟨by linarith, by linarith⟩
  have h𝔞0 : 𝔞 (0 - g 0) = 0 := h𝔞2 0 h0 hβ0
  have hgA := angle_analyticOnNhd hς hε hg1 hg2 hb
  -- `𝒟₀ = (𝒟₀ ∘ 𝔞) ∘ 𝔟` near `0`
  have hbA : AnalyticAt ℂ (fun α => α - g α) 0 := analyticAt_id.sub (hgA 0 h0)
  have hev : D =ᶠ[𝓝 0] (D ∘ 𝔞) ∘ (fun α => α - g α) := by
    have h1 : polyStrip (ρ - ς) ∈ 𝓝 (0 : ℂ × ℂ) := (isOpen_polyStrip _).mem_nhds h0
    have h2 : ∀ᶠ α in 𝓝 (0 : ℂ × ℂ), α - g α ∈ polyStrip (ρ - 3 * ς) :=
      hbA.continuousAt.preimage_mem_nhds ((isOpen_polyStrip _).mem_nhds hβ0)
    filter_upwards [h1, h2] with α hα hα'
    simp only [Function.comp_apply, h𝔞2 α hα hα']
  -- `X = 𝒟₀ ∘ 𝔞` is analytic at `β₀` and critical there
  have hD' : AnalyticAt ℂ D (𝔞 (0 - g 0)) := by rw [h𝔞0]; exact hD
  have hXa : AnalyticAt ℂ (D ∘ 𝔞) (0 - g 0) := hD'.comp (h𝔞3 _ hβ0)
  have hcritX : fderiv ℂ (D ∘ 𝔞) (0 - g 0) = 0 := by
    rw [fderiv_comp _ hD'.differentiableAt (h𝔞3 _ hβ0).differentiableAt, h𝔞0, hcrit,
      ContinuousLinearMap.zero_comp]
  refine ⟨hcritX, ?_, hn, ?_⟩
  · rw [hessM_congr hev]
    exact det_hessM_comp_critical hXa.contDiffAt hbA.contDiffAt hcritX
  · -- Cauchy's inequality: `g` is `4ε/ς`-Lipschitz on `𝕋²_{ρ-ς}`
    have hc : 0 ≤ 4 * ε / ς := div_nonneg (by linarith) hς.le
    have hLip : LipschitzOnWith (Real.toNNReal (4 * ε / ς)) g (polyStrip (ρ - ς)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hc]
      exact lipschitz_polyStrip hς hg1 hg2 hb hx hy
    have := (hgA 0 h0).differentiableAt.hasFDerivAt.le_of_lipschitzOn
      ((isOpen_polyStrip _).mem_nhds h0) hLip
    rwa [Real.coe_toNNReal _ hc] at this

/-- **Lemma 7.3, item 2, for the solution of Lemma 7.2, items 1–2**, at `y = 0`: with
`ε₀ = 18 A_E h/a + 4ah` (item 4 at `δ(0) = a`) the point `β₀ = 𝔟₀(0)` satisfies `|β₀| ≤ ε₀`,
`‖∂_α g₀(0)‖ ≤ 4ε₀/ς` (so `∂_α 𝔟₀ = Id + O(h)`), and for every `𝒟₀` analytic at `0` with
`∂𝒟₀(0) = 0` the function `X = 𝒟₀ ∘ 𝔞₀` is critical at `β₀` and
`det ∂²𝒟₀(0) = (det ∂𝔟₀(0))² det ∂²X(β₀)`. -/
theorem lemma_7_3_item2_of_7_2 {ρ a h κ₀ ν AE εE ς : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ h ^ 2)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * h ≤ ς / 8)
    (hρς : 4 * ς < ρ) :
    ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
      FinNormj ρ a h 1 (a - κ₀ * h) HB ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) ∧
      normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE ∧
      FinNorm ρ (a - κ₀ * h) H1 ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
          = H1 k y) ∧
      normR ρ (a - κ₀ * h) H1 ≤ 4 * εE ∧
      ∃ 𝔞 : ℂ × ℂ → ℂ × ℂ, AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)) ∧
        (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
          𝔞 β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) 0 (𝔞 β) = β) ∧
        ‖(0 : ℂ × ℂ) - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) 0 0‖
          ≤ 18 * AE * (h / a) + 4 * a * h ∧
        ‖fderiv ℂ (gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) 0) 0‖
          ≤ 4 * (18 * AE * (h / a) + 4 * a * h) / ς ∧
        ∀ D : ℂ × ℂ → ℂ, AnalyticAt ℂ D 0 → fderiv ℂ D 0 = 0 →
          fderiv ℂ (D ∘ 𝔞) (0 - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) 0 0) = 0 ∧
          (hessM D 0).det
            = (jacM (fun α => α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) 0 α)
                0).det ^ 2
              * (hessM (D ∘ 𝔞) (0 - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) 0 0)).det := by
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hitem⟩ :=
    lemma_7_2_item_4 (ν := ν) hρ hh hh4 hκ hyS hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  refine ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, ?_⟩
  have hκ0 : 0 < κ₀ := by linarith
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have ha : 0 < a := by nlinarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  have h0 : (0 : ℝ) ∈ Icc (-yS) yS := ⟨by linarith, hyS0⟩
  obtain ⟨-, -, hgδ, 𝔞, h𝔞1, h𝔞2, h𝔞3⟩ := hitem 0 h0
  set X := WnzFam h yS ν EB HB E1 H1 with hXdef
  have hdlt : dlt a 0 = a := by simp [dlt]
  -- `|g₀| ≤ ε₀` on `𝕋²_ρ`, `ε₀ ≤ ς/8`
  set ε₀ := 18 * AE * (h / a) + 4 * a * h with hε₀
  have hb0 : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X 0 α‖ ≤ ε₀ := fun α hα => by
    have := hgδ α hα
    rwa [hdlt] at this
  have hε₀8 : ε₀ ≤ ς / 8 := by
    have e1 : h / a ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ ha hκ0]
      linarith
    have e2 : 18 * AE * (h / a) ≤ 18 * AE / κ₀ := by
      rw [div_eq_mul_one_div (18 * AE) κ₀]
      exact mul_le_mul_of_nonneg_left e1 (by linarith)
    linarith
  -- `X` has finite norm
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ0 hyS hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hrBc).1).1
  have hEB2 := finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hEB).1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF EB) E1 (embF HB) H1) := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  obtain ⟨hXn, -, -⟩ :=
    gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h yS ν EB HB E1 H1)
  obtain ⟨hg1, hg2⟩ := gAngle_sep (h := h) (ν := ν) hXn h0
  -- the bounds, from `lemma_7_3_item2` with `𝒟₀ = 0`
  obtain ⟨-, -, hn0, hfd⟩ := lemma_7_3_item2 hς hε₀8 hρς hg1 hg2 hb0 h𝔞2 h𝔞3
    (D := fun _ => (0 : ℂ)) analyticAt_const (by simp)
  refine ⟨𝔞, h𝔞3, fun β hβ' => ⟨(h𝔞1 β hβ').1, (h𝔞1 β hβ').2.2⟩, hn0, hfd, fun D hD hcrit => ?_⟩
  obtain ⟨hc, hdet, -, -⟩ := lemma_7_3_item2 hς hε₀8 hρς hg1 hg2 hb0 h𝔞2 h𝔞3 hD hcrit
  exact ⟨hc, hdet⟩

end Separatrix.Dynamics
