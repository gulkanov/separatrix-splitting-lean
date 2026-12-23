module

public import Separatrix.Dynamics.Background

/-!
# Lemma 7.2, items 1 and 2: assembling the background and the full problem

Functions of the angle `θ = α₂` alone are the families
supported on the modes `(0, k₂)` (`embF`). With `ω = (ν, 1/h)` the operator `∂_u 𝒢` and the
product commute with this embedding, and the background solution `H_B` and the solution `H₁` of
the full problem give `H = H_B + H₁`.

* `embF`: the embedding; `finNorm_embF`: `‖embF f‖_ρ = ‖f‖_ρ` (the index `0` of the weighted
  norms); `dUgOp_embF`: `∂_u 𝒢 (embF f) = embF (∂_u 𝒢 f)`; `convF_embF`:
  `embF f · embF g = embF (f g)`.
* `lemma_7_2_item_3_background`, `lemma_7_2_item_3_weak`, `lemma_7_2_item_3_zero_mode`: the
  bounds of item 3 for the coefficients: `‖W_B - W_{B,0}‖_{ρ,1} ≤ 18 A_E h`,
  `‖W - W_B‖_ρ ≤ 4 a ε_E` and `|W_{B,0}(y)| ≤ A_W h²/δ(y)`, `A_W = A₀ + 20 A_E²`.
* `lemma_7_2_item_1`: **item 1**: `H = H_B + H₁` solves `H = ∂_u 𝒢[-E (1 + H)]` on the
  segment (`dUgOp_congr`: `∂_u 𝒢` sees only the values on the segment; bilinearity of the
  product, `convF_oneF`).
* `lemma_7_2_items_1_2`: **Lemma 7.2, items 1 and 2** at the level of the Fourier
  coefficients: for `E = E_B + E_1` with `‖E_B‖_{ρ,1} ≤ A_E`, `‖E_1‖_ρ ≤ ε_E`,
  `κ₀ ≥ max(2, 40 A_E)` and `A_E/κ₀ + ε_E ≤ 1/8` there are `H_B` (one angle) and `H₁` with
  `‖H_B‖_{ρ,1} ≤ 20 A_E`, `‖H₁‖_ρ ≤ 4 ε_E`, `H_B = ∂_u 𝒢[-E_B (1 + H_B)]` and
  `H₁ = ∂_u 𝒢[-E_B H₁ - E_1 (1 + H_B + H₁)]` on the segment.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- The embedding of functions of the angle `θ = α₂`: `(embF f)_{(k₁, k₂)} = f_{k₂}` for
`k₁ = 0` and `0` otherwise. -/
def embF (f : ℤ → ℝ → ℂ) : ℤ × ℤ → ℝ → ℂ := fun k => if k.1 = 0 then f k.2 else 0

theorem embF_zero_fst (f : ℤ → ℝ → ℂ) (k₂ : ℤ) : embF f (0, k₂) = f k₂ := by
  simp [embF]

theorem embF_of_ne (f : ℤ → ℝ → ℂ) {k : ℤ × ℤ} (hk : k.1 ≠ 0) : embF f k = 0 := by
  simp [embF, hk]

theorem injective_zero_prod : Function.Injective fun k₂ : ℤ => ((0 : ℤ), k₂) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- `‖embF f‖_ρ = ‖f‖_ρ` (the index `0` of the one-angle norms). -/
theorem finNorm_embF {ρ a h yS : ℝ} (hyS : 0 ≤ yS) {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h 0 yS f) :
    FinNorm ρ yS (embF f) ∧ normR ρ yS (embF f) = normRj ρ a h 0 yS f := by
  have hc : ∀ k, Continuous (embF f k) := fun k => by
    unfold embF
    split_ifs
    · exact hf.cont k.2
    · exact continuous_const
  have hsup0 : ∀ u : ℝ → ℂ, supYw a h 0 yS u = supY yS u := fun u => by
    simp [supYw, supY]
  set F : ℤ × ℤ → ℝ := fun k => Real.exp (ρ * kabs k) * supY yS (embF f k) with hF
  have hzero : ∀ x ∉ Set.range (fun k₂ : ℤ => ((0 : ℤ), k₂)), F x = 0 := fun x hx => by
    have hx1 : x.1 ≠ 0 := fun h => hx ⟨x.2, Prod.ext h.symm rfl⟩
    have : supY yS (embF f x) = 0 := by
      rw [embF_of_ne f hx1]
      exact le_antisymm (supY_le hyS fun y _ => by simp) (supY_nonneg hyS continuous_const)
    simp only [hF, this, mul_zero]
  have hcomp : (F ∘ fun k₂ : ℤ => ((0 : ℤ), k₂))
      = fun k₂ : ℤ => Real.exp (ρ * |(k₂ : ℝ)|) * supYw a h 0 yS (f k₂) := by
    funext k₂
    simp only [Function.comp, hF, embF_zero_fst, hsup0, kabs]
    simp
  have hsF : Summable F := by
    rw [← injective_zero_prod.summable_iff hzero, hcomp]
    exact hf.summable
  refine ⟨⟨hc, hsF⟩, ?_⟩
  change ∑' k, F k = _
  rw [← injective_zero_prod.tsum_eq (fun x hx => by
    by_contra h
    exact hx (hzero x h)), normRj]
  exact congrArg tsum hcomp

theorem gMode_zero_fun (lam yS y : ℝ) : gMode lam yS (fun _ => 0) y = 0 := by
  simp [gMode]

/-- `∂_u 𝒢` commutes with the embedding for `ω = (ν, 1/h)`. -/
theorem dUgOp_embF {ν h yS : ℝ} (f : ℤ → ℝ → ℂ) :
    dUgOp (ν, 1 / h) yS (embF f) = embF (dUgOp1 h yS f) := by
  funext k y
  by_cases hk : k.1 = 0
  · have hl : lamK (ν, 1 / h) k = (k.2 : ℝ) / h := by
      simp only [lamK, hk, Int.cast_zero, zero_mul, zero_add]
      ring
    simp only [dUgOp, gOp, hl, embF, hk, ↓reduceIte, dUgOp1]
  · simp [dUgOp, gOp, embF, hk, gMode]

/-- The product commutes with the embedding. -/
theorem convF_embF {yS : ℝ} (f g : ℤ → ℝ → ℂ) :
    convF yS (embF f) (embF g) = embF (convF1 yS f g) := by
  funext k y
  by_cases hk : k.1 = 0
  · rw [show embF (convF1 yS f g) k = convF1 yS f g k.2 by simp [embF, hk]]
    simp only [convF, convF1]
    set G : ℤ × ℤ → ℂ := fun l => embF f l (clampY yS y) * embF g (k - l) (clampY yS y)
      with hG
    have hzero : Function.support G ⊆ Set.range (fun k₂ : ℤ => ((0 : ℤ), k₂)) := by
      intro l hl
      by_contra hr
      have hl1 : l.1 ≠ 0 := fun h => hr ⟨l.2, Prod.ext h.symm rfl⟩
      exact hl (by simp [hG, embF_of_ne f hl1])
    rw [← injective_zero_prod.tsum_eq hzero]
    congr 1
    funext l₂
    simp only [hG, embF, Prod.fst_sub, Prod.snd_sub, hk, sub_self, ↓reduceIte]
  · have h1 : embF (convF1 yS f g) k = 0 := embF_of_ne _ hk
    rw [h1, Pi.zero_apply]
    simp only [convF]
    have hz : (fun l : ℤ × ℤ => embF f l (clampY yS y) * embF g (k - l) (clampY yS y))
        = fun _ => 0 := by
      funext l
      by_cases hl : l.1 = 0
      · have : (k - l).1 ≠ 0 := by simp [Prod.fst_sub, hl, hk]
        simp [embF_of_ne g this]
      · simp [embF_of_ne f hl]
    rw [hz, tsum_zero]

/-- **Lemma 7.2, items 1 and 2** (at the level of the Fourier coefficients on the segment
`|y| ≤ y_* = a - κ₀ h`, `ω = (ν, 1/h)`): let `E = E_B + E_1` with `E_B` a function of `θ` alone,
`‖E_B‖_{ρ,1} ≤ A_E`, `‖E_1‖_ρ ≤ ε_E`, and let `κ₀ ≥ 2`, `40 A_E ≤ κ₀`, `A_E/κ₀ + ε_E ≤ 1/8`.
Then there are `H_B` (a function of `θ`) and `H₁` with
`H_B = ∂_u 𝒢[-E_B (1 + H_B)]`, `‖H_B‖_{ρ,1} ≤ 20 A_E`,
`H₁ = ∂_u 𝒢[-E_B H₁ - E_1 (1 + H_B + H₁)]`, `‖H₁‖_ρ ≤ 4 ε_E`. -/
theorem lemma_7_2_items_1_2 {ρ a h κ₀ ν AE εE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) :
    ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
      FinNormj ρ a h 1 (a - κ₀ * h) HB ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) ∧
      normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE ∧
      FinNorm ρ (a - κ₀ * h) H1 ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
          = H1 k y) ∧
      normR ρ (a - κ₀ * h) H1 ≤ 4 * εE := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  -- the background
  obtain ⟨HB, hHB, hfixB, hboundB⟩ :=
    straightening_background hρ hh hκ hyS hEB hA (by linarith)
  -- the embedded background
  have hEB0 := normRj_le_weighted hh hκ0 hyS hEB
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  obtain ⟨hEB2, hEB2n⟩ := finNorm_embF hyS0 hEB0.1
  obtain ⟨hHB2, hHB2n⟩ := finNorm_embF hyS0 hHB0.1
  have hAB : normR ρ (a - κ₀ * h) (embF EB) ≤ AE / κ₀ := by
    rw [hEB2n]
    calc normRj ρ a h 0 (a - κ₀ * h) EB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 (a - κ₀ * h) EB :=
          hEB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
      _ = AE / κ₀ := by rw [pow_one]; ring
  have hHBn : normR ρ (a - κ₀ * h) (embF HB) ≤ 1 / 2 := by
    rw [hHB2n]
    calc normRj ρ a h 0 (a - κ₀ * h) HB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 (a - κ₀ * h) HB :=
          hHB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) := by gcongr
      _ ≤ 1 / 2 := by
          rw [pow_one, inv_mul_le_iff₀ hκ0]
          linarith
  -- the full problem
  obtain ⟨H1, hH1, hfix1, hbound1⟩ := straightening_full hρ hyS0 (ν, 1 / h) hEB2 hE1 hHB2
    hAB hε (by linarith) hHBn
  exact ⟨HB, H1, hHB, hfixB, hboundB, hH1, hfix1, hbound1⟩

/-! ## Item 3: the bounds for `W` -/

theorem normRj_sub_le {ρ a h yS : ℝ} {j : ℕ} (hyS : 0 ≤ yS)
    (hw : ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j) {f g : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j yS f) (hg : FinNormj ρ a h j yS g) :
    normRj ρ a h j yS (f - g) ≤ normRj ρ a h j yS f + normRj ρ a h j yS g := by
  have hsub := FinNormj.sub hyS hw hf hg
  have hle : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS ((f - g) k)
      ≤ Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS (f k)
        + Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS (g k) := fun k => by
    rw [← mul_add]
    gcongr
    refine supYw_le hyS fun y hy => ?_
    calc (dlt a y / h) ^ j * ‖(f - g) k y‖ = (dlt a y / h) ^ j * ‖f k y - g k y‖ := rfl
      _ ≤ (dlt a y / h) ^ j * (‖f k y‖ + ‖g k y‖) := by
          gcongr
          · exact hw y hy
          · exact norm_sub_le _ _
      _ = (dlt a y / h) ^ j * ‖f k y‖ + (dlt a y / h) ^ j * ‖g k y‖ := by ring
      _ ≤ supYw a h j yS (f k) + supYw a h j yS (g k) :=
          add_le_add (le_supYw (hf.cont k) hy) (le_supYw (hg.cont k) hy)
  rw [normRj, normRj, normRj, ← hf.summable.tsum_add hg.summable]
  exact hsub.summable.tsum_le_tsum hle (hf.summable.add hg.summable)

/-- **Lemma 7.2, item 3, the nonzero modes of the background**:
`‖W_B - W_{B,0}‖_{ρ,1} ≤ 9h ‖E_B (1 + H_B)‖_{ρ,1} ≤ 18 A_E h` for
`W_B = 𝒢[-E_B (1 + H_B)]`. -/
theorem lemma_7_2_item_3_background {ρ a h κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hAκ : 40 * AE ≤ κ₀) :
    normRj ρ a h 1 (a - κ₀ * h)
        (gOpNZ h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB)) ≤ 18 * AE * h := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  have hp := prod_weighted hρ hh hκ0 hyS hEB hHB0.1
  have hn := FinNormj.neg hEB
  have hR := FinNormj.sub hyS0 hw hn.1 hp.1
  have hRn : normRj ρ a h 1 (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) ≤ 2 * AE := by
    calc normRj ρ a h 1 (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB)
        ≤ normRj ρ a h 1 (a - κ₀ * h) (-EB)
          + normRj ρ a h (1 + 0) (a - κ₀ * h) (convF1 (a - κ₀ * h) EB HB) :=
          normRj_sub_le hyS0 hw hn.1 hp.1
      _ ≤ AE + AE * ((κ₀ ^ 1)⁻¹ * (20 * AE)) := by
          rw [hn.2]
          refine add_le_add hA (hp.2.trans ?_)
          have h0 := normRj_nonneg hyS0 hw hHB0.1
          have h1 := normRj_nonneg hyS0 hw hEB
          gcongr
          exact hHB0.2.trans (by gcongr)
      _ ≤ 2 * AE := by
          have : (κ₀ ^ 1)⁻¹ * (20 * AE) ≤ 1 := by
            rw [pow_one, inv_mul_le_iff₀ hκ0]
            linarith
          nlinarith
  calc normRj ρ a h 1 (a - κ₀ * h) (gOpNZ h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB))
      ≤ 9 * h * normRj ρ a h 1 (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) :=
        (lemma_7_1_ii hh hκ hyS (by norm_num) hR).2.1
    _ ≤ 9 * h * (2 * AE) := by gcongr
    _ = 18 * AE * h := by ring

/-- **Lemma 7.2, item 3, the weak part**: `‖W - W_B‖_ρ ≤ 4 a ε_E` for
`W - W_B = 𝒢[-E_B H₁ - E_1 (1 + H_B + H₁)]`, if `‖E_B‖_ρ ≤ A`, `‖H_B‖_ρ ≤ 20A`, `‖E_1‖_ρ ≤ ε`,
`‖H₁‖_ρ ≤ 4ε`, `24 A + 4ε ≤ 1` and `y_* ≤ a`. -/
theorem lemma_7_2_item_3_weak {ρ yS a A ε : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) (hya : yS ≤ a)
    (ω : ℝ × ℝ) {EB E1 HB H1 : ℤ × ℤ → ℝ → ℂ} (hEB : FinNorm ρ yS EB)
    (hE1 : FinNorm ρ yS E1) (hHB : FinNorm ρ yS HB) (hH1 : FinNorm ρ yS H1)
    (hA : normR ρ yS EB ≤ A) (hε : normR ρ yS E1 ≤ ε) (hHBn : normR ρ yS HB ≤ 20 * A)
    (hH1n : normR ρ yS H1 ≤ 4 * ε) (hsmall : 24 * A + 4 * ε ≤ 1) :
    normR ρ yS (gOp ω yS (rhsFull yS EB E1 HB H1)) ≤ 4 * a * ε := by
  obtain ⟨hone, hone'⟩ := finNorm_oneF (ρ := ρ) hyS
  have hε0 : 0 ≤ ε := (normR_nonneg hyS hE1).trans hε
  have hA0 : 0 ≤ A := (normR_nonneg hyS hEB).trans hA
  have p1 := lemma_7_1_prod hρ hyS hEB hH1
  have hB1 := FinNorm.add hyS hone hHB
  have hB2 := FinNorm.add hyS hB1.1 hH1
  have p2 := lemma_7_1_prod hρ hyS hE1 hB2.1
  have hn := FinNorm.neg p1.1
  have hR := FinNorm.sub hyS hn.1 p2.1
  have hRn : normR ρ yS (rhsFull yS EB E1 HB H1) ≤ 2 * ε := by
    have hs := (FinNorm.add hyS hn.1 (FinNorm.neg p2.1).1).2
    rw [hn.2, (FinNorm.neg p2.1).2, ← sub_eq_add_neg] at hs
    have hB2n : normR ρ yS (oneF + HB + H1) ≤ 1 + 20 * A + 4 * ε :=
      hB2.2.trans (by linarith [hB1.2])
    have h0 := normR_nonneg hyS hB2.1
    have h1 := normR_nonneg hyS hH1
    calc normR ρ yS (rhsFull yS EB E1 HB H1)
        ≤ normR ρ yS (convF yS EB H1) + normR ρ yS (convF yS E1 (oneF + HB + H1)) := hs
      _ ≤ A * (4 * ε) + ε * (1 + 20 * A + 4 * ε) := by
          refine add_le_add (p1.2.trans ?_) (p2.2.trans ?_)
          · exact mul_le_mul hA hH1n h1 hA0
          · exact mul_le_mul hε hB2n h0 hε0
      _ = ε * (1 + 24 * A + 4 * ε) := by ring
      _ ≤ ε * 2 := by gcongr; linarith
      _ = 2 * ε := by ring
  calc normR ρ yS (gOp ω yS (rhsFull yS EB E1 HB H1))
      ≤ 2 * yS * normR ρ yS (rhsFull yS EB E1 HB H1) := (lemma_7_1_i hyS ω hR).2.1
    _ ≤ 2 * a * (2 * ε) := by
        have h0 : 0 ≤ normR ρ yS (rhsFull yS EB E1 HB H1) := normR_nonneg hyS hR
        have ha : 0 ≤ a := hyS.trans hya
        gcongr
    _ = 4 * a * ε := by ring

/-- The zero-mode bound with the hypotheses only on `[0, y]`. -/
theorem zero_mode_bound_seg_nonneg {W W' : ℝ → ℂ} {a h A : ℝ} (hW0 : W 0 = 0) {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y < a)
    (hd : ∀ v ∈ Icc 0 y, HasDerivAt W (W' v) v)
    (hb : ∀ v ∈ Icc 0 y, ‖W' v‖ ≤ A * (h / (a - v)) ^ 2) (hA : 0 ≤ A * h ^ 2) :
    ‖W y‖ ≤ A * h ^ 2 / (a - y) := by
  have ha : 0 < a := lt_of_le_of_lt hy0 hy
  set c := A * h ^ 2 with hc
  have hne : ∀ v ∈ Icc 0 y, a - v ≠ 0 := fun v hv => by
    have := hv.2
    linarith
  have hB' : ∀ v ∈ Icc 0 y, HasDerivAt (fun v => c / (a - v) - c / a) (c / (a - v) ^ 2) v :=
    fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => a - v) (-1) v := (hasDerivAt_id v).const_sub a
    have h2 := (hasDerivAt_const v c).div h1 (hne v hv)
    have h3 := h2.sub_const (c / a)
    refine h3.congr_deriv ?_
    field_simp
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := y)
    (f := W) (f' := W') (B := fun v => c / (a - v) - c / a) (B' := fun v => c / (a - v) ^ 2)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
    (by simp [hW0])
    (fun v hv => (hB' v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hB' v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
    (fun v hv => by
      have := hb v (Ico_subset_Icc_self hv)
      rw [div_pow] at this
      calc ‖W' v‖ ≤ A * (h ^ 2 / (a - v) ^ 2) := this
        _ = c / (a - v) ^ 2 := by rw [hc]; ring)
    ⟨hy0, le_refl y⟩
  calc ‖W y‖ ≤ c / (a - y) - c / a := key
    _ ≤ c / (a - y) := by
        have : 0 ≤ c / a := div_nonneg hA ha.le
        linarith

/-- **Lemma 7.2, item 3, the zero mode of the background**: if `|⟨E_B⟩_θ(v)| ≤ A₀ (h/δ(v))²`,
`‖E_B‖_{ρ,1} ≤ A_E` and `‖H_B‖_{ρ,1} ≤ 20 A_E`, then the zero mode
`W_{B,0}(y) = i ∫_0^y (-E_B (1 + H_B))_0(v) dv` of `W_B = 𝒢[-E_B (1 + H_B)]` satisfies
`|W_{B,0}(y)| ≤ A_W h²/δ(y)` with `A_W = A₀ + 20 A_E²`. -/
theorem lemma_7_2_item_3_zero_mode {ρ a h κ₀ AE A0 : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖gMode 0 (a - κ₀ * h) ((-EB - convF1 (a - κ₀ * h) EB HB) 0) y‖
      ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / dlt a y := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  have hEB0 := (normRj_le_weighted hh hκ hyS hEB).1
  have hHB0 := (normRj_le_weighted hh hκ hyS hHB).1
  set f : ℝ → ℂ := (-EB - convF1 yS EB HB) 0 with hf
  have hfc : Continuous f :=
    (FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ hyS hEB hHB0).1).cont 0
  -- `|f(v)| ≤ A_W (h/δ(v))²` on the segment
  have hexp1 : ∀ m : ℤ, 1 ≤ Real.exp (ρ * |(m : ℝ)|) := fun m =>
    Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))
  have hsa : ∀ l, 0 ≤ supYw a h 1 yS (EB l) := fun l =>
    le_trans (mul_nonneg (hw 0 ⟨by linarith, hyS0⟩) (norm_nonneg _))
      (le_supYw (hEB.cont l) (y := 0) ⟨by linarith, hyS0⟩)
  have hsb : ∀ l, 0 ≤ supYw a h 1 yS (HB l) := fun l =>
    le_trans (mul_nonneg (hw 0 ⟨by linarith, hyS0⟩) (norm_nonneg _))
      (le_supYw (hHB.cont l) (y := 0) ⟨by linarith, hyS0⟩)
  have hsumA : Summable fun l => supYw a h 1 yS (EB l) :=
    hEB.summable.of_nonneg_of_le hsa fun l => le_mul_of_one_le_left (hsa l) (hexp1 l)
  have hbB : ∀ m, supYw a h 1 yS (HB m) ≤ normRj ρ a h 1 yS HB := fun m =>
    (le_mul_of_one_le_left (hsb m) (hexp1 m)).trans
      (hHB.summable.le_tsum m fun j _ => mul_nonneg (Real.exp_pos _).le (hsb j))
  have htA : ∑' l, supYw a h 1 yS (EB l) ≤ normRj ρ a h 1 yS EB :=
    hsumA.tsum_le_tsum (fun l => le_mul_of_one_le_left (hsa l) (hexp1 l)) hEB.summable
  have hfb : ∀ v ∈ Icc (-yS) yS, ‖f v‖ ≤ (A0 + 20 * AE ^ 2) * (h / dlt a v) ^ 2 := by
    intro v hv
    have hd := dlt_pos_of_mem hv
    have hδ : 0 < dlt a v := lt_of_lt_of_le (by positivity) hd
    have hcl : clampY yS v = v := clampY_of_mem hv
    have hpt : ∀ {u : ℝ → ℂ}, Continuous u → ‖u v‖ ≤ h / dlt a v * supYw a h 1 yS u :=
      fun {u} hu => by
      have h1 := le_supYw (a := a) (h := h) (j := 1) hu hv
      rw [pow_one] at h1
      calc ‖u v‖ = h / dlt a v * (dlt a v / h * ‖u v‖) := by field_simp
        _ ≤ h / dlt a v * supYw a h 1 yS u := by gcongr
    have hterms := summable_convF1_terms hρ hyS0 hEB0 hHB0 0 v
    have hconv : ‖convF1 yS EB HB 0 v‖ ≤ (h / dlt a v) ^ 2 * (AE * (20 * AE)) := by
      simp only [convF1]
      have hle : ∀ l, ‖EB l (clampY yS v) * HB (0 - l) (clampY yS v)‖
          ≤ (h / dlt a v) ^ 2 * (normRj ρ a h 1 yS HB * supYw a h 1 yS (EB l)) := fun l => by
        rw [hcl, norm_mul]
        calc ‖EB l v‖ * ‖HB (0 - l) v‖
            ≤ (h / dlt a v * supYw a h 1 yS (EB l)) * (h / dlt a v * supYw a h 1 yS (HB (0 - l))) :=
              mul_le_mul (hpt (hEB.cont l)) (hpt (hHB.cont _)) (norm_nonneg _)
                (mul_nonneg (div_nonneg hh.le hδ.le) (hsa l))
          _ ≤ (h / dlt a v * supYw a h 1 yS (EB l)) * (h / dlt a v * normRj ρ a h 1 yS HB) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbB _)
                (div_nonneg hh.le hδ.le)) (mul_nonneg (div_nonneg hh.le hδ.le) (hsa l))
          _ = (h / dlt a v) ^ 2 * (normRj ρ a h 1 yS HB * supYw a h 1 yS (EB l)) := by ring
      have hsr : Summable fun l => (h / dlt a v) ^ 2
          * (normRj ρ a h 1 yS HB * supYw a h 1 yS (EB l)) :=
        (hsumA.mul_left _).mul_left _
      calc ‖∑' l, EB l (clampY yS v) * HB (0 - l) (clampY yS v)‖
          ≤ ∑' l, ‖EB l (clampY yS v) * HB (0 - l) (clampY yS v)‖ :=
            norm_tsum_le_tsum_norm hterms.norm
        _ ≤ ∑' l, (h / dlt a v) ^ 2 * (normRj ρ a h 1 yS HB * supYw a h 1 yS (EB l)) :=
            hterms.norm.tsum_le_tsum hle hsr
        _ = (h / dlt a v) ^ 2 * (normRj ρ a h 1 yS HB * ∑' l, supYw a h 1 yS (EB l)) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ (h / dlt a v) ^ 2 * (20 * AE * AE) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hHBn (htA.trans hA) (tsum_nonneg hsa) (by positivity)
        _ = (h / dlt a v) ^ 2 * (AE * (20 * AE)) := by ring
    calc ‖f v‖ = ‖-EB 0 v - convF1 yS EB HB 0 v‖ := rfl
      _ ≤ ‖-EB 0 v‖ + ‖convF1 yS EB HB 0 v‖ := norm_sub_le _ _
      _ = ‖EB 0 v‖ + ‖convF1 yS EB HB 0 v‖ := by rw [norm_neg]
      _ ≤ A0 * (h / dlt a v) ^ 2 + (h / dlt a v) ^ 2 * (AE * (20 * AE)) :=
          add_le_add (hmean v hv) hconv
      _ = (A0 + 20 * AE ^ 2) * (h / dlt a v) ^ 2 := by ring
  -- the zero mode
  have hW0 : gMode 0 yS f 0 = 0 := by simp [gMode, gStart]
  have hderiv : ∀ v, HasDerivAt (gMode 0 yS f) (I * f v) v := fun v => by
    have := hasDerivAt_gMode (lam := 0) (yS := yS) hfc v
    simpa using this
  have hAW : 0 ≤ (A0 + 20 * AE ^ 2) * h ^ 2 := by
    have := (norm_nonneg _).trans (hfb 0 ⟨by linarith, hyS0⟩)
    have hpos : 0 < (h / dlt a 0) ^ 2 := by
      have hd := dlt_pos_of_mem (a := a) (h := h) (κ₀ := κ₀) (v := 0) ⟨by linarith, hyS0⟩
      have : 0 < dlt a 0 := lt_of_lt_of_le (by positivity) hd
      positivity
    have h1 : 0 ≤ A0 + 20 * AE ^ 2 := nonneg_of_mul_nonneg_left this hpos
    positivity
  have hδy : dlt a y = a - |y| := rfl
  rw [hδy]
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]
    refine zero_mode_bound_seg_nonneg (W' := fun v => I * f v) hW0 hy0
      (by linarith [hy.2, mul_pos hκ hh]) (fun v _ => hderiv v) (fun v hv => ?_) hAW
    have hvI : v ∈ Icc (-yS) yS := ⟨by linarith [hv.1], by linarith [hv.2, hy.2]⟩
    rw [norm_mul, Complex.norm_I, one_mul]
    have := hfb v hvI
    rwa [show dlt a v = a - v by simp [dlt, abs_of_nonneg hv.1]] at this
  · rw [abs_of_neg hy0]
    set W : ℝ → ℂ := fun v => gMode 0 yS f (-v) with hWdef
    have hWd : ∀ v, HasDerivAt W ((-1 : ℝ) • (I * f (-v))) v := fun v =>
      (hderiv (-v)).scomp v (hasDerivAt_neg v)
    have key := zero_mode_bound_seg_nonneg (W := W) (W' := fun v => (-1 : ℝ) • (I * f (-v)))
      (a := a) (h := h) (A := A0 + 20 * AE ^ 2)
      (by simpa [hWdef] using hW0) (y := -y) (by linarith) (by linarith [hy.1, mul_pos hκ hh])
      (fun v _ => hWd v) (fun v hv => ?_) hAW
    · simpa [hWdef] using key
    · have hvI : -v ∈ Icc (-yS) yS := ⟨by linarith [hv.2, hy.1], by linarith [hv.1]⟩
      rw [norm_smul, norm_neg, norm_one, one_mul, norm_mul, Complex.norm_I, one_mul]
      have := hfb (-v) hvI
      rwa [show dlt a (-v) = a - v by simp [dlt, abs_of_nonneg hv.1]] at this

/-! ## Item 1: `H = H_B + H₁` solves the full equation -/

/-- `𝒢` depends only on the values on the segment. -/
theorem gMode_congr {lam yS : ℝ} (hyS : 0 ≤ yS) {f g : ℝ → ℂ}
    (hfg : ∀ v ∈ Icc (-yS) yS, f v = g v) {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    gMode lam yS f y = gMode lam yS g y := by
  unfold gMode
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hv' : v ∈ Icc (-yS) yS := Set.uIcc_subset_Icc (gStart_mem hyS) hy hv
  simp only [hfg v hv']

theorem dUgOp_congr {ω : ℝ × ℝ} {yS : ℝ} (hyS : 0 ≤ yS) {f g : ℤ × ℤ → ℝ → ℂ}
    (hfg : ∀ k, ∀ v ∈ Icc (-yS) yS, f k v = g k v) (k : ℤ × ℤ) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) : dUgOp ω yS f k y = dUgOp ω yS g k y := by
  simp only [dUgOp, gOp]
  rw [hfg k y hy, gMode_congr hyS (hfg k) hy]

theorem dUgOp_add {ω : ℝ × ℝ} {yS : ℝ} {f g : ℤ × ℤ → ℝ → ℂ} (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k)) : dUgOp ω yS (f + g) = dUgOp ω yS f + dUgOp ω yS g := by
  have h1 : f + g = f - (-g) := by abel
  rw [h1, dUgOp_sub (g := -g) hf (fun k => (hg k).neg)]
  have h2 : dUgOp ω yS (-g) = -dUgOp ω yS g := by
    have h3 : -g = 0 - g := by abel
    have hz : dUgOp ω yS (0 : ℤ × ℤ → ℝ → ℂ) = 0 := by
      funext k y
      simp [dUgOp, gOp, gMode]
    rw [h3, dUgOp_sub (f := 0) (fun k => continuous_const) hg, hz, zero_sub]
  rw [h2, sub_neg_eq_add]

theorem convF_add_left {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) {A B C : ℤ × ℤ → ℝ → ℂ}
    (hA : FinNorm ρ yS A) (hB : FinNorm ρ yS B) (hC : FinNorm ρ yS C) :
    convF yS (A + B) C = convF yS A C + convF yS B C := by
  funext k y
  simp only [Pi.add_apply, convF, add_mul]
  rw [(summable_convF_terms hρ hyS hA hC k y).tsum_add (summable_convF_terms hρ hyS hB hC k y)]

theorem convF_add_right {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) {A B C : ℤ × ℤ → ℝ → ℂ}
    (hA : FinNorm ρ yS A) (hB : FinNorm ρ yS B) (hC : FinNorm ρ yS C) :
    convF yS A (B + C) = convF yS A B + convF yS A C := by
  funext k y
  simp only [Pi.add_apply, convF, mul_add]
  rw [(summable_convF_terms hρ hyS hA hB k y).tsum_add (summable_convF_terms hρ hyS hA hC k y)]

theorem convF_oneF {yS : ℝ} (A : ℤ × ℤ → ℝ → ℂ) (k : ℤ × ℤ) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) : convF yS A oneF k y = A k y := by
  simp only [convF]
  rw [tsum_eq_single k fun l hl => by
    have : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
    simp [oneF, this]]
  simp [oneF, clampY_of_mem hy]

theorem embF_add (f g : ℤ → ℝ → ℂ) : embF (f + g) = embF f + embF g := by
  funext k y
  by_cases hk : k.1 = 0 <;> simp [embF, hk]

theorem embF_neg (f : ℤ → ℝ → ℂ) : embF (-f) = -embF f := by
  funext k y
  by_cases hk : k.1 = 0 <;> simp [embF, hk]

theorem embF_sub (f g : ℤ → ℝ → ℂ) : embF (f - g) = embF f - embF g := by
  rw [sub_eq_add_neg, embF_add, embF_neg, ← sub_eq_add_neg]

/-- **Lemma 7.2, item 1** at the level of the Fourier coefficients: if `H_B` and `H₁` solve the
background and the full problem on the segment, then `H = H_B + H₁` solves
`H = ∂_u 𝒢[-E (1 + H)]` there, `E = E_B + E_1` (with `ω = (ν, 1/h)`). -/
theorem lemma_7_2_item_1 {ρ a h κ₀ ν : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
        = H1 k y) :
    ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp (ν, 1 / h) (a - κ₀ * h)
          (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) k y
        = (embF HB + H1) k y := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hEB0 := (normRj_le_weighted hh hκ hyS hEB).1
  have hHB0 := (normRj_le_weighted hh hκ hyS hHB).1
  have hEB2 := (finNorm_embF hyS0 hEB0).1
  have hHB2 := (finNorm_embF hyS0 hHB0).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2).1 hH1).1
  have hpB := prod_weighted hρ hh hκ hyS hEB hHB0
  set rB := -EB - convF1 yS EB HB with hrB
  have hrBc : FinNormj ρ a h 1 yS rB :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 hpB.1
  -- the right-hand side splits on the segment
  have hsplit : ∀ k, ∀ y ∈ Icc (-yS) yS,
      (-convF yS (embF EB + E1) (oneF + (embF HB + H1))) k y
        = (embF rB + rhsFull yS (embF EB) E1 (embF HB) H1) k y := by
    intro k y hy
    have e1 : oneF + (embF HB + H1) = oneF + embF HB + H1 := by abel
    rw [e1, convF_add_left hρ hyS0 hEB2 hE1 hB]
    rw [convF_add_right hρ hyS0 hEB2 (FinNorm.add hyS0 hone hHB2).1 hH1,
      convF_add_right hρ hyS0 hEB2 hone hHB2, convF_embF]
    simp only [rhsFull, hrB, embF_sub, embF_neg, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      convF_oneF _ k hy]
    ring
  -- `∂_u 𝒢` of the split right-hand side
  have hcB : ∀ k, Continuous (embF rB k) := (finNorm_embF hyS0
    (normRj_le_weighted hh hκ hyS hrBc).1).1.cont
  have hcF : ∀ k, Continuous (rhsFull yS (embF EB) E1 (embF HB) H1 k) := fun k => by
    have p1 := (lemma_7_1_prod hρ hyS0 hEB2 hH1).1
    have p2 := (lemma_7_1_prod hρ hyS0 hE1 hB).1
    exact (FinNorm.sub hyS0 (FinNorm.neg p1).1 p2).cont k
  intro k y hy
  rw [dUgOp_congr hyS0 hsplit k hy, dUgOp_add hcB hcF, Pi.add_apply, dUgOp_embF,
    Pi.add_apply, hfix1 k y hy]
  congr 1
  by_cases hk : k.1 = 0
  · simp only [embF, hk, ↓reduceIte]
    exact hfixB k.2 y hy
  · simp [embF, hk]

end Separatrix.Dynamics
