module

public import Separatrix.Dynamics.Lemma72
public import Separatrix.Dynamics.AngleChange
public import Separatrix.Dynamics.AngleInverse

/-!
# Lemma 7.2, item 4 from items 1–3

The function `g_y(α) = ω (W - W₀)(y, α)` is built from the
coefficients of `W - W₀` given by items 1–3 (`WnzFam`, `gAngle`). By the bounds of item 3,
`|g_y| ≤ 18 A_E h/δ(y) + 4a ε_E/h ≤ 18 A_E/κ₀ + 4ah` on `𝕋²_ρ` for `|ν| ≤ 1/h` and
`ε_E ≤ h²`, and `g_y` is analytic in each angle; `angle_change` and `angle_change_inverse` then
give item 4 (except the smoothness of `𝔞_y` in `y`).

* `norm_evalF_split`: `|Σ_k (embF B + C)_k(y) e^{ik·α}| ≤ (h/δ(y)) ‖B‖_{ρ,1} + ‖C‖_ρ` on `𝕋²_ρ`.
* `lemma_7_2_item_4_eta`, `lemma_7_2_item_4`: **Lemma 7.2, item 4** for the solution of
  items 1–2: for every `y` on
  the segment the map `𝔟_y(α) = α - ω (W - W₀)(y, α)` is injective on `𝕋²_{ρ - ς}`, and every
  `β ∈ 𝕋²_{ρ - 3ς}` is `𝔟_y(α)` with `|α - β| ≤ 2(18 A_E/κ₀ + 4ah)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- The coefficients of `W - W₀` for the solution of items 1–2: `(W_B - W_{B,0})` embedded,
plus the nonzero modes of `W - W_B = 𝒢[-E_B H₁ - E_1 (1 + H_B + H₁)]`. -/
def WnzFam (h yS ν : ℝ) (EB HB : ℤ → ℝ → ℂ) (E1 H1 : ℤ × ℤ → ℝ → ℂ) : ℤ × ℤ → ℝ → ℂ :=
  embF (gOpNZ h yS (-EB - convF1 yS EB HB))
    + fun k => if k = 0 then 0 else gOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1) k

/-- `g_y(α) = ω (W - W₀)(y, α)` with `ω = (ν, 1/h)`. -/
def gAngle (h ν : ℝ) (X : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ × ℂ :=
  ((ν : ℂ) * evalF X y α, ((1 / h : ℝ) : ℂ) * evalF X y α)

/-- Removing the zero mode keeps the norm finite and does not increase it. -/
theorem finNorm_dropZero {ρ yS : ℝ} (hyS : 0 ≤ yS) {C : ℤ × ℤ → ℝ → ℂ} (hC : FinNorm ρ yS C) :
    FinNorm ρ yS (fun k => if k = 0 then 0 else C k) ∧
      normR ρ yS (fun k => if k = 0 then 0 else C k) ≤ normR ρ yS C := by
  have hc : ∀ k, Continuous ((fun k => if k = 0 then 0 else C k) k) := fun k => by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact continuous_const
    · simp only [hk, ↓reduceIte]
      exact hC.cont k
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS ((fun k => if k = 0 then 0 else C k) k)
      ≤ Real.exp (ρ * kabs k) * supY yS (C k) := fun k => by
    gcongr
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact supY_le hyS fun y _ => by simpa using supY_nonneg hyS (hC.cont 0)
    · simp only [hk, ↓reduceIte]
      exact le_refl _
  have hnn : ∀ k, 0 ≤ Real.exp (ρ * kabs k) * supY yS ((fun k => if k = 0 then 0 else C k) k) :=
    fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hc k))
  have hs := hC.summable.of_nonneg_of_le hnn hle
  exact ⟨⟨hc, hs⟩, hs.tsum_le_tsum hle hC.summable⟩

/-- `|Σ_k (embF B + C)_k(y) e^{ik·α}| ≤ (h/δ(y)) ‖B‖_{ρ,1} + ‖C‖_ρ` for `|Im α_i| ≤ ρ`. -/
theorem norm_evalF_split {ρ a h κ₀ : ℝ} (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a)
    {B : ℤ → ℝ → ℂ} {C : ℤ × ℤ → ℝ → ℂ} (hB : FinNormj ρ a h 1 (a - κ₀ * h) B)
    (hC : FinNorm ρ (a - κ₀ * h) C) {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h))
    {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) :
    FinNorm ρ (a - κ₀ * h) (embF B + C) ∧
      ‖evalF (embF B + C) y α‖
        ≤ h / dlt a y * normRj ρ a h 1 (a - κ₀ * h) B + normR ρ (a - κ₀ * h) C := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hB0 := (normRj_le_weighted hh hκ hyS hB).1
  have hBe := (finNorm_embF hyS0 hB0).1
  have hX := (FinNorm.add hyS0 hBe hC).1
  refine ⟨hX, ?_⟩
  have hδ : 0 < dlt a y := lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hy)
  -- the one-angle part
  set u : ℤ × ℤ → ℝ := fun k => Real.exp (ρ * kabs k) * ‖embF B k y‖ with hu
  set u1 : ℤ → ℝ := fun k₂ => Real.exp (ρ * |(k₂ : ℝ)|) * ‖B k₂ y‖ with hu1
  have hu1b : ∀ k₂, u1 k₂ ≤ h / dlt a y * (Real.exp (ρ * |(k₂ : ℝ)|) * supYw a h 1 yS (B k₂)) :=
    fun k₂ => by
    have hs := le_supYw (a := a) (h := h) (j := 1) (hB.cont k₂) hy
    rw [pow_one] at hs
    have : ‖B k₂ y‖ ≤ h / dlt a y * supYw a h 1 yS (B k₂) := by
      calc ‖B k₂ y‖ = h / dlt a y * (dlt a y / h * ‖B k₂ y‖) := by field_simp
        _ ≤ h / dlt a y * supYw a h 1 yS (B k₂) := by gcongr
    calc u1 k₂ = Real.exp (ρ * |(k₂ : ℝ)|) * ‖B k₂ y‖ := rfl
      _ ≤ Real.exp (ρ * |(k₂ : ℝ)|) * (h / dlt a y * supYw a h 1 yS (B k₂)) := by gcongr
      _ = h / dlt a y * (Real.exp (ρ * |(k₂ : ℝ)|) * supYw a h 1 yS (B k₂)) := by ring
  have hsu1 : Summable u1 :=
    (hB.summable.mul_left (h / dlt a y)).of_nonneg_of_le
      (fun k₂ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hu1b
  have hzero : ∀ x ∉ Set.range (fun k₂ : ℤ => ((0 : ℤ), k₂)), u x = 0 := fun x hx => by
    have hx1 : x.1 ≠ 0 := fun h => hx ⟨x.2, Prod.ext h.symm rfl⟩
    simp [hu, embF_of_ne B hx1]
  have hcomp : (u ∘ fun k₂ : ℤ => ((0 : ℤ), k₂)) = u1 := by
    funext k₂
    simp [hu, hu1, embF_zero_fst, kabs]
  have hsu : Summable u := by
    rw [← injective_zero_prod.summable_iff hzero, hcomp]
    exact hsu1
  have htu : ∑' k, u k ≤ h / dlt a y * normRj ρ a h 1 yS B := by
    rw [← injective_zero_prod.tsum_eq (fun x hx => by
      by_contra hc
      exact hx (hzero x hc)), show (fun c : ℤ => u ((0 : ℤ), c)) = u1 from hcomp, normRj,
      ← tsum_mul_left]
    exact hsu1.tsum_le_tsum hu1b (hB.summable.mul_left _)
  -- the term bound
  set v : ℤ × ℤ → ℝ := fun k => Real.exp (ρ * kabs k) * supY yS (C k) with hv
  have hterm : ∀ k : ℤ × ℤ, ‖(embF B + C) k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖
      ≤ u k + v k := fun k => by
    rw [norm_mul, mul_comm]
    calc ‖cexp (I * (k.1 * α.1 + k.2 * α.2))‖ * ‖(embF B + C) k y‖
        ≤ Real.exp (ρ * kabs k) * (‖embF B k y‖ + ‖C k y‖) := by
          gcongr
          · exact norm_cexp_le h1 h2
          · exact norm_add_le _ _
      _ ≤ Real.exp (ρ * kabs k) * (‖embF B k y‖ + supY yS (C k)) := by
          gcongr
          exact le_supY (hC.cont k) hy
      _ = u k + v k := by rw [hu, hv]; ring
  have hsv : Summable v := hC.summable
  have hs : Summable fun k : ℤ × ℤ => ‖(embF B + C) k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖ :=
    (hsu.add hsv).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖evalF (embF B + C) y α‖
      ≤ ∑' k, ‖(embF B + C) k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, (u k + v k) := hs.tsum_le_tsum hterm (hsu.add hsv)
    _ = ∑' k, u k + ∑' k, v k := hsu.tsum_add hsv
    _ ≤ h / dlt a y * normRj ρ a h 1 yS B + normR ρ yS C := by
        rw [normR]
        exact add_le_add htu le_rfl

theorem continuous_gOpNZ {h yS : ℝ} {f : ℤ → ℝ → ℂ} (hf : ∀ k, Continuous (f k)) (k : ℤ) :
    Continuous (gOpNZ h yS f k) := by
  unfold gOpNZ
  split_ifs
  · exact continuous_const
  · exact continuous_gMode (hf k)

/-- **Lemma 7.2, item 4** for the solution of items 1–2 (`h ≤ 1/4`, `|ν| ≤ 1/h`, `ε_E ≤ η h`,
`η ≤ 1/4`, `ε_β = 18 A_E/κ₀ + 4aη ≤ ς/8`): for every `y` on the segment the map
`𝔟_y(α) = α - ω (W - W₀)(y, α)` is injective on `𝕋²_{ρ - ς}`, and every `β ∈ 𝕋²_{ρ - 3ς}` is
`𝔟_y(α)` for some `α ∈ 𝕋²_{ρ - ς}` with `|α - β| ≤ 2 ε_β`; on `𝕋²_ρ`
`|𝔟_y(α) - α| = |g_y(α)| ≤ 18 A_E h/δ(y) + 4aη` (in the max norm); the inverse `𝔞_y` of `𝔟_y`
on `𝕋²_{ρ - 3ς}` is analytic there (`angle_change_inverse`). The
solution `H = H_B + H₁` of items 1–2 satisfies the bounds of
item 2, `‖H_B‖_{ρ,1} ≤ 20 A_E` and `‖H₁‖_ρ ≤ 4 ε_E`, which single it out.
The paper has `η = h` (`lemma_7_2_item_4`). -/
theorem lemma_7_2_item_4_eta {ρ a h κ₀ ν AE εE ς η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hη4 : η ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ}
    {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ η * h)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8) :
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
      ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        (∀ α ∈ polyStrip (ρ - ς), ∀ α' ∈ polyStrip (ρ - ς),
          α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α
            = α' - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α' → α = α') ∧
        (∀ β ∈ polyStrip (ρ - 3 * ς), ∃ α ∈ polyStrip (ρ - ς),
          ‖α - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * η) ∧
          α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α = β) ∧
        (∀ α ∈ polyStrip ρ, ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
          ≤ 18 * AE * (h / dlt a y) + 4 * a * η) ∧
        ∃ 𝔞 : ℂ × ℂ → ℂ × ℂ,
          (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
            ‖𝔞 β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * η) ∧
            𝔞 β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 β) = β) ∧
          (∀ α ∈ polyStrip (ρ - ς),
            α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α ∈ polyStrip (ρ - 3 * ς) →
            𝔞 (α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α) = α) ∧
          AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)) := by
  have hκ0 : 0 < κ₀ := by linarith
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hya : yS ≤ a := by rw [hySdef]; nlinarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  have hε0 : 0 ≤ εE := (normR_nonneg hyS0 hE1).trans hε
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1⟩ :=
    lemma_7_2_items_1_2 (ν := ν) hρ hh hκ hyS hEB hA hE1 hε hAκ hsmall
  refine ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, fun y hy => ?_⟩
  -- the background part `W_B - W_{B,0}`
  set rB := -EB - convF1 yS EB HB with hrB
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  have hrBc : FinNormj ρ a h 1 yS rB :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ0 hyS hEB hHB0.1).1
  have hWBc : FinNormj ρ a h 1 yS (gOpNZ h yS rB) :=
    ⟨continuous_gOpNZ hrBc.cont, (lemma_7_1_ii hh hκ hyS (by norm_num) hrBc).1⟩
  have hWB : normRj ρ a h 1 yS (gOpNZ h yS rB) ≤ 18 * AE * h :=
    lemma_7_2_item_3_background hρ hh hκ hyS hEB hA hHB hbB hAκ
  -- the weak part `W - W_B`
  have hEB2 := finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hEB).1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hAB : normR ρ yS (embF EB) ≤ AE / κ₀ := by
    rw [hEB2.2]
    calc normRj ρ a h 0 yS EB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS EB :=
          (normRj_le_weighted hh hκ0 hyS hEB).2
      _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
      _ = AE / κ₀ := by rw [pow_one]; ring
  have hHBn : normR ρ yS (embF HB) ≤ 20 * (AE / κ₀) := by
    rw [hHB2.2]
    calc normRj ρ a h 0 yS HB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS HB := hHB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) := by gcongr
      _ = 20 * (AE / κ₀) := by rw [pow_one]; ring
  have h24 : 24 * (AE / κ₀) + 4 * εE ≤ 1 := by
    have h1 : AE / κ₀ ≤ 1 / 40 := by
      rw [div_le_iff₀ hκ0]
      linarith
    have h2 : εE ≤ 1 / 16 := hεh.trans (by nlinarith)
    linarith
  have hW1 := lemma_7_2_item_3_weak hρ hyS0 hya (ν, 1 / h) hEB2.1 hE1 hHB2.1 hH1 hAB hε hHBn
    hb1 h24
  set rF := rhsFull yS (embF EB) E1 (embF HB) H1 with hrF
  have hrFc : FinNorm ρ yS rF := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  have hGc := (lemma_7_1_i hyS0 (ν, 1 / h) hrFc).1
  have hdrop := finNorm_dropZero hyS0 hGc
  -- the bound of `g_y`
  set X := WnzFam h yS ν EB HB E1 H1 with hX
  have hδ : κ₀ * h ≤ dlt a y := dlt_pos_of_mem hy
  have hδpos : 0 < dlt a y := lt_of_lt_of_le (by positivity) hδ
  have hsplit : ∀ α : ℂ × ℂ, |α.1.im| ≤ ρ → |α.2.im| ≤ ρ →
      FinNorm ρ yS X ∧ ‖evalF X y α‖ ≤ h / dlt a y * (18 * AE * h) + 4 * a * εE := by
    intro α h1 h2
    obtain ⟨hXc, hXb⟩ := norm_evalF_split hh hκ0 hyS hWBc hdrop.1 hy h1 h2
    refine ⟨hXc, hXb.trans ?_⟩
    have hhd : 0 ≤ h / dlt a y := div_nonneg hh.le hδpos.le
    exact add_le_add (mul_le_mul_of_nonneg_left hWB hhd) (hdrop.2.trans hW1)
  obtain ⟨hXc, -⟩ := hsplit (0, 0) (by simp; linarith) (by simp; linarith)
  set εβ := 18 * AE / κ₀ + 4 * a * η with hεβ
  have hgb : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ εβ := fun α hα => by
    have he := (hsplit α hα.1.le hα.2.le).2
    have hnu : ‖(ν : ℂ)‖ ≤ 1 / h := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hih : ‖((1 / h : ℝ) : ℂ)‖ = 1 / h := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbase : 1 / h * ‖evalF X y α‖ ≤ εβ := by
      calc 1 / h * ‖evalF X y α‖ ≤ 1 / h * (h / dlt a y * (18 * AE * h) + 4 * a * εE) := by
            gcongr
        _ = 18 * AE * (h / dlt a y) + 4 * a * (εE / h) := by field_simp
        _ ≤ 18 * AE * (1 / κ₀) + 4 * a * η := by
            have e1 : h / dlt a y ≤ 1 / κ₀ := by
              rw [div_le_div_iff₀ hδpos hκ0]
              linarith
            have e2 : εE / h ≤ η := by
              rw [div_le_iff₀ hh]
              exact hεh
            have ha : 0 ≤ a := hyS0.trans hya
            gcongr
        _ = εβ := by rw [hεβ]; ring
    rw [gAngle, Prod.norm_mk, max_le_iff, norm_mul, norm_mul]
    constructor
    · calc ‖(ν : ℂ)‖ * ‖evalF X y α‖ ≤ 1 / h * ‖evalF X y α‖ := by gcongr
        _ ≤ εβ := hbase
    · rw [hih]
      exact hbase
  have hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X y (w, α₂)) {w : ℂ | |w.im| < ρ} := by
    intro α₂ h2
    have hd := differentiableOn_evalF_fst hXc hy h2.le
    exact (hd.const_mul _).prodMk (hd.const_mul _)
  have hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X y (α₁, w)) {w : ℂ | |w.im| < ρ} := by
    intro α₁ h1
    have hd := differentiableOn_evalF_snd hXc hy h1.le
    exact (hd.const_mul _).prodMk (hd.const_mul _)
  have hgδ : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ 18 * AE * (h / dlt a y) + 4 * a * η :=
    fun α hα => by
    have he := (hsplit α hα.1.le hα.2.le).2
    have hnu : ‖(ν : ℂ)‖ ≤ 1 / h := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hih : ‖((1 / h : ℝ) : ℂ)‖ = 1 / h := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbase : 1 / h * ‖evalF X y α‖ ≤ 18 * AE * (h / dlt a y) + 4 * a * η := by
      calc 1 / h * ‖evalF X y α‖ ≤ 1 / h * (h / dlt a y * (18 * AE * h) + 4 * a * εE) := by
            gcongr
        _ = 18 * AE * (h / dlt a y) + 4 * a * (εE / h) := by field_simp
        _ ≤ 18 * AE * (h / dlt a y) + 4 * a * η := by
            have e2 : εE / h ≤ η := by
              rw [div_le_iff₀ hh]
              exact hεh
            have ha : 0 ≤ a := hyS0.trans hya
            gcongr
    rw [gAngle, Prod.norm_mk, max_le_iff, norm_mul, norm_mul]
    constructor
    · calc ‖(ν : ℂ)‖ * ‖evalF X y α‖ ≤ 1 / h * ‖evalF X y α‖ := by gcongr
        _ ≤ 18 * AE * (h / dlt a y) + 4 * a * η := hbase
    · rw [hih]
      exact hbase
  obtain ⟨-, hinj, hsurj⟩ := angle_change hς hβ hg1 hg2 hgb
  obtain ⟨𝔞, h𝔞1, h𝔞2, h𝔞3⟩ := angle_change_inverse hς hβ hg1 hg2 hgb
  exact ⟨hinj, hsurj, hgδ, 𝔞, h𝔞1, h𝔞2, h𝔞3⟩

/-- **Lemma 7.2, item 4**, as in the paper: `ε_E ≤ h²`, `ε_β = 18 A_E/κ₀ + 4ah ≤ ς/8`, and
`|𝔟_y(α) - α| = |g_y(α)| ≤ 18 A_E h/δ(y) + 4ah` (in the max norm; the paper's bound
`36 A_E h/δ(y) + 8ah` follows): `lemma_7_2_item_4_eta` with `η = h`. -/
theorem lemma_7_2_item_4 {ρ a h κ₀ ν AE εE ς : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ h ^ 2)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * h ≤ ς / 8) :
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
      ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        (∀ α ∈ polyStrip (ρ - ς), ∀ α' ∈ polyStrip (ρ - ς),
          α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α
            = α' - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α' → α = α') ∧
        (∀ β ∈ polyStrip (ρ - 3 * ς), ∃ α ∈ polyStrip (ρ - ς),
          ‖α - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * h) ∧
          α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α = β) ∧
        (∀ α ∈ polyStrip ρ, ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
          ≤ 18 * AE * (h / dlt a y) + 4 * a * h) ∧
        ∃ 𝔞 : ℂ × ℂ → ℂ × ℂ,
          (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
            ‖𝔞 β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * h) ∧
            𝔞 β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 β) = β) ∧
          (∀ α ∈ polyStrip (ρ - ς),
            α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α ∈ polyStrip (ρ - 3 * ς) →
            𝔞 (α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α) = α) ∧
          AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)) :=
  lemma_7_2_item_4_eta hρ hh hh4 hh4 hκ hyS hEB hA hE1 hε hAκ hsmall (by rwa [← sq]) hν hς hβ

end Separatrix.Dynamics
