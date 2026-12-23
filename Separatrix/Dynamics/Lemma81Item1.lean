module

public import Separatrix.Dynamics.Lemma81Straight

/-!
# Lemma 8.1, item 1, for the solution of (E1)

Item 1 of Lemma 8.1: `∂_u 𝒟(iy, θ) = (1 + H(y, θ)) Ξ(y, 𝔟_y(θ))`,
`Ξ = -h^{-1} ∂_β X`, `X(y, β) = 𝒟(iy, 𝔞_y(β))`. The proof used here needs no Fourier coefficients:
near `α`, `𝒟(y, ·) = X(y, ·) ∘ 𝔟_y`, so `ω · ∂_α 𝒟 = ∂_β X((1 - ∂_α g) ω)`; by (7.4)
`(1 - ∂_α g) ω = (1 + E)(1 + H) ω`; and by (8.2) `(1 + E) ∂_u 𝒟 + ω · ∂_α 𝒟 = 0`. Hence
`∂_u 𝒟 = -(1 + H) ω · ∂_β X = (1 + H) Ξ` with `Ξ = -ω · ∂_β X` (for `ν = 0`,
`Ξ = -h^{-1} ∂_{β₂} X`).

* `angA_omega`: **`(1 - ∂_α g) ω = (1 + E)(1 + H) ω`** for the solution of Lemma 7.2, items 1–2.
* `lemma_8_1_item1_core`: item 1 for given `H_B`, `H₁` and an analytic left inverse `𝔞` of `𝔟_y`.
* `lemma_8_1_item1_TSol`: **Lemma 8.1, item 1**, for the solution of (E1).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **`(1 - ∂_α g) ω = (1 + E)(1 + H) ω`** (equation (7.4) for `g_y = ω (W - W₀)`), for the
solution of Lemma 7.2, items 1–2, on the segment and `𝕋²_{ρ'}`, `ρ' < ρ`. -/
theorem angA_omega {ρ ρ' a h κ₀ ν : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ' < ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
        = H1 k y)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ') :
    (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α)
        (((ν : ℂ), ((1 / h : ℝ) : ℂ)) : ℂ × ℂ)
      = ((1 + evalF (embF EB + E1) y α) * (1 + evalF (embF HB + H1) y α))
        • (((ν : ℂ), ((1 / h : ℝ) : ℂ)) : ℂ × ℂ) := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have h1 : |α.1.im| ≤ ρ' := hα.1.le
  have h2 : |α.2.im| ≤ ρ' := hα.2.le
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hEB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1).1
  have hHB0 := normRj_le_weighted hh hκ hyS hHB
  have hHB2 := (finNorm_embF hyS0 hHB0.1).1
  have hE := (FinNorm.add hyS0 hEB2 hE1).1
  have hH := (FinNorm.add hyS0 hHB2 hH1).1
  have hfix := lemma_7_2_item_1 hρ hh hκ hyS hEB hHB hE1 hH1 hfixB hfix1
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ hyS hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hrBc).1).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2).1 hH1).1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF EB) E1 (embF HB) H1) :=
    FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  set ωv : ℂ × ℂ := ((ν : ℂ), ((1 / h : ℝ) : ℂ)) with hωv
  obtain ⟨-, hV⟩ := evalF_lam_gOp hρ hρ' hyS0 (ν, 1 / h) hE hH hfix hy h1 h2
  have hXn := (gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h yS ν EB HB E1 H1)).1
  have hsum : Summable fun k : ℤ × ℤ =>
      (WnzFam h yS ν EB HB E1 H1 k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) • angLin k :=
    Summable.of_norm_bounded (hXn.summable.mul_left (ρ - ρ')⁻¹)
      fun k => norm_dEvalF_term_le hρ' hXn hy h1 h2 k
  have hDω : dEvalF (WnzFam h yS ν EB HB E1 H1) y α ωv
      = 1 - (1 + evalF (embF EB + E1) y α) * (1 + evalF (embF HB + H1) y α) := by
    rw [← hV]
    have hm := (ContinuousLinearMap.apply ℂ ℂ ωv).map_tsum hsum
    simp only [ContinuousLinearMap.apply_apply] at hm
    unfold dEvalF
    rw [hm]
    refine tsum_congr fun k => ?_
    rw [smul_apply, angLin_apply, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk
      simp [lamK]
    · rw [wnzFam_eq_gOp hρ hh hκ hyS hEB hHB hE1 hH1 ν hk hy, hωv]
      simp only [lamK]
      push_cast
      ring
  have hA : angA h ν (WnzFam h yS ν EB HB E1 H1) y α ωv
      = ((ν : ℂ) * dEvalF (WnzFam h yS ν EB HB E1 H1) y α ωv,
        ((1 / h : ℝ) : ℂ) * dEvalF (WnzFam h yS ν EB HB E1 H1) y α ωv) := by
    simp only [angA, ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul]
  rw [sub_apply, ContinuousLinearMap.id_apply, hA, hDω]
  ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hωv]
    ring
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, hωv]
    ring

/-- **Lemma 8.1, item 1, for given objects of Lemma 7.2**: for the solution `H_B`, `H₁` of
Lemma 7.2, items 1–2, for `E = ½ (E^u + E^s)` (`E₁ = 0`), a point `y` of the segment and an
analytic map `𝔞` with `𝔞(𝔟_y(α)) = α`, at `α ∈ 𝕋²_{ρ-ς}` with `𝔟_y(α) ∈ 𝕋²_{ρ-3ς}`
`∂_u 𝒟(iy, α₂) = -(1 + H(y, α)) ω · ∂_β (𝒟(iy, 𝔞(β)))|_{β = 𝔟_y(α)}`. -/
theorem lemma_8_1_item1_core {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {ρ ς κ₀ AE ν : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) (hς : 0 < ς) (hκ0 : 0 < κ₀)
    (hκa : κ₀ * h ≤ aSing) (hySlt : aSing - κ₀ * h < aSing - κ₂ * h)
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hAκ : 40 * AE ≤ κ₀) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB) (hH1 : FinNorm ρ (aSing - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp (ν, 1 / h) (aSing - κ₀ * h)
        (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
          (embF HB) H1) k y = H1 k y)
    {y : ℝ} (hy : y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞2 : ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α)
    (h𝔞3 : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς))) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip (ρ - ς))
    (hbα : α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς)) :
    partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
        ((y : ℂ) * I, α.2)
      = (1 + evalF (embF HB + H1) y α)
        * -(fderiv ℂ (fun β => DTSol g h z y (𝔞 β))
            (α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
              (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α)
            ((ν : ℂ), ((1 / h : ℝ) : ℂ))) := by
  have h0 : FinNorm ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) :=
    ⟨fun k => continuous_const, by simp [supY]⟩
  have hn0 : normR ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) ≤ 0 := by simp [normR, supY]
  set yS := aSing - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  set X := WnzFam h yS ν (EBmode (TSol g h) z yS) HB 0 H1 with hXdef
  -- the modes of `X` have finite norm
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt aSing y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hHB0 := normRj_le_weighted hh hκ0 hκa hHB
  have hrBc : FinNormj ρ aSing h 1 yS
      (-(EBmode (TSol g h) z yS) - convF1 yS (EBmode (TSol g h) z yS) HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ0 hκa hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hκa hrBc).1).1
  have hEB2 := finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hκa hEB).1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF (EBmode (TSol g h) z yS)) 0 (embF HB) H1) := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 h0 hB).1
  have hXn := (gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc
    (wnzFam_eq h yS ν (EBmode (TSol g h) z yS) HB 0 H1)).1
  -- the transport equation (8.2) for `𝒟`
  have hα2 : |α.2.im| < σ / 2 := by linarith [hα.2]
  obtain ⟨L, Dα, -, hDα, hL10, htr⟩ := transport_DTSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz
    hySlt hy hα2 ν
  -- `𝒟(y, ·) = X(y, ·) ∘ 𝔟_y` near `α`
  have hb : HasFDerivAt (fun α' => α' - gAngle h ν X y α')
      (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X y α) α :=
    (hasFDerivAt_id α).sub (hasFDerivAt_gAngle hς hXn hy hα)
  have hev : DTSol g h z y =ᶠ[𝓝 α]
      (fun β' => DTSol g h z y (𝔞 β')) ∘ (fun α' => α' - gAngle h ν X y α') := by
    filter_upwards [(isOpen_polyStrip _).mem_nhds hα,
      hb.continuousAt.preimage_mem_nhds ((isOpen_polyStrip _).mem_nhds hbα)] with α' h1 h2
    simp only [Function.comp_apply, h𝔞2 α' h1 h2]
  have h𝔞β : 𝔞 (α - gAngle h ν X y α) = α := h𝔞2 α hα hbα
  have hXd : DifferentiableAt ℂ (fun β' => DTSol g h z y (𝔞 β')) (α - gAngle h ν X y α) := by
    have hD' : DifferentiableAt ℂ (DTSol g h z y) (𝔞 (α - gAngle h ν X y α)) := by
      rw [h𝔞β]
      exact hDα.differentiableAt
    exact hD'.comp _ (h𝔞3 _ hbα).differentiableAt
  have hcomp : HasFDerivAt (DTSol g h z y)
      ((fderiv ℂ (fun β' => DTSol g h z y (𝔞 β')) (α - gAngle h ν X y α)).comp
        (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X y α)) α := by
    have h' := hXd.hasFDerivAt.comp α hb
    exact h'.congr_of_eventuallyEq hev
  have hDαeq := hDα.unique hcomp
  -- `(1 - ∂_α g) ω = (1 + E)(1 + H) ω`
  have hAω := angA_omega hρ (by linarith : ρ - ς < ρ) hh hκ0 hκa hEB hHB h0 hH1 hfixB hfix1 hy hα
  -- `1 + E ≠ 0`
  have h1E : 1 + evalF (embF (EBmode (TSol g h) z yS) + 0) y α ≠ 0 := by
    have hE := FinNorm.add hyS0 hEB2.1 h0
    have hn := (norm_evalF_le hE.1 hy (by linarith [hα.1]) (by linarith [hα.2])).2
    have hAB : normR ρ yS (embF (EBmode (TSol g h) z yS)) ≤ AE / κ₀ := by
      rw [hEB2.2]
      calc normRj ρ aSing h 0 yS (EBmode (TSol g h) z yS)
          ≤ (κ₀ ^ 1)⁻¹ * normRj ρ aSing h 1 yS (EBmode (TSol g h) z yS) :=
            (normRj_le_weighted hh hκ0 hκa hEB).2
        _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
        _ = AE / κ₀ := by rw [pow_one]; ring
    have hsum := hE.2
    intro hz0
    have h1 : evalF (embF (EBmode (TSol g h) z yS) + 0) y α = -1 := by
      linear_combination hz0
    rw [h1, norm_neg, norm_one] at hn
    have : AE / κ₀ ≤ 1 / 40 := by
      rw [div_le_iff₀ hκ0]
      linarith
    linarith
  rw [hDαeq, ContinuousLinearMap.comp_apply, hAω, map_smul, smul_eq_mul, hL10] at htr
  have hII : -I * (I * partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      ((y : ℂ) * I, α.2)) = partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      ((y : ℂ) * I, α.2) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hII] at htr
  apply mul_left_cancel₀ h1E
  linear_combination htr


/-- **Lemma 8.1, item 1, for the solution of (E1)**: on the segment, for `α ∈ 𝕋²_{ρ-ς}` with
`β = 𝔟_y(α) ∈ 𝕋²_{ρ-3ς}`, `∂_u 𝒟(iy, α₂) = (1 + H(y, α)) Ξ(y, β)` with
`Ξ(y, β) = -ω · ∂_β X(y, β)`, `X(y, ·) = 𝒟(iy, 𝔞_y(·))`, `𝒟 = T^u - T^s` (for `ν = 0` this is
`Ξ = -h^{-1} ∂_{β₂} X` of the paper). Here `H = H_B + H₁` is the solution of Lemma 7.2, items
1–2, with `‖H_B‖_{ρ,1} ≤ 20 A_E` and `H₁ = 0` on the segment (`E₁ = 0`), so `H = H_B`. -/
theorem lemma_8_1_item1_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ν : ℝ, |ν| ≤ 1 / h →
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
          ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∃ 𝔞 : ℂ × ℂ → ℂ × ℂ,
            AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)) ∧
            (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
              𝔞 β - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 β) = β) ∧
            ∀ α ∈ polyStrip (ρ - ς),
              α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α
                ∈ polyStrip (ρ - 3 * ς) →
              partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
                  ((y : ℂ) * I, α.2)
                = (1 + evalF (embF HB + H1) y α)
                  * -(fderiv ℂ (fun β => DTSol g h z y (𝔞 β))
                      (α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α)
                      ((ν : ℂ), ((1 / h : ℝ) : ℂ))) := by
  obtain ⟨κ₁, h₁, AE, hh₁, hAE, hyp⟩ := lemma_7_2_hyp_TSol hR₀ hg hσ hϱ₁ hϱ hρσ
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  refine ⟨max (max (max (κ₁ + 1) 2) (max (40 * AE) (8 * AE + 1))) (κ₂ + 1), min h₁ h₂, AE,
    lt_min hh₁ hh₂, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz ν hν
  have hκA := (le_max_left _ _).trans hκ₀
  have hκ1 : κ₁ < κ₀ := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hκA
    linarith
  have hκ2 : 2 ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκA
  have hκ3 : 40 * AE ≤ κ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκA
  have hκ4 : 8 * AE + 1 ≤ κ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκA
  have hκ5 : κ₂ + 1 ≤ κ₀ := (le_max_right _ _).trans hκ₀
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hT := hsol h hh hlt₂
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨hEB, hA⟩ := hyp κ₀ hκ1 h hh hlt₁ hκa z hz
  have h0 : FinNorm ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) :=
    ⟨fun k => continuous_const, by simp [supY]⟩
  have hn0 : normR ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) ≤ 0 := by simp [normR, supY]
  have hsmall : AE / κ₀ + 0 ≤ 1 / 8 := by
    rw [add_zero, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hitem⟩ :=
    lemma_7_2_item_4 (ν := ν) hρ hh hh4 hκ2 hκa hEB hA h0 hn0 hκ3 hsmall (by positivity) hν hς hβ
  refine ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1,
    eq_zero_of_normR_le_zero (by linarith) hH1 (by linarith), fun y hy => ?_⟩
  obtain ⟨-, -, -, 𝔞, h𝔞1, h𝔞2, h𝔞3⟩ := hitem y hy
  refine ⟨𝔞, h𝔞3, fun β hβ' => ⟨(h𝔞1 β hβ').1, (h𝔞1 β hβ').2.2⟩, fun α hα hbα => ?_⟩
  exact lemma_8_1_item1_core hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hρ hρσ hς hκ0 hκa hySlt hEB
    hA hκ3 hHB hH1 hfixB hfix1 hy h𝔞2 h𝔞3 hα hbα

end Separatrix.Dynamics
