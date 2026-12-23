module

public import Separatrix.Dynamics.StraightTools
public import Separatrix.Dynamics.TwoDet
public import Separatrix.Dynamics.Lemma81Item4

/-!
# Lemma 7.2 (the straightening lemma) in the paper's form

Section 7.2. The five items of Lemma 7.2 for two angles, for one and the same solution,
at the level of functions of `(y, α)`.

* `WcF`: the Fourier coefficients of `W = 𝒢[-E (1 + H)]`; `evalF_WcF_split`: `W = W₀ + (W - W₀)`.
* `bMap`: the map `𝔟_y(α) = α - ω (W - W₀)(y, α)` (formula (7.6)).
* `straight_unique`: the solution of `H = ∂_u 𝒢[-E (1 + H)]` is unique; `WcF_eq_zero_of_period`: if
  `E` has the period `2π/N` in `θ`, then so does `W` (used in Lemma 7.3, item 3).
* `Straightening`: the conclusions of the lemma, items 1–5; `Straightening.a_shift`.
* `lemma_7_2_eta`: the lemma for `ε_E ≤ ηh`, `18 A_E/κ₀ + 4aη ≤ ς/8`; `lemma_7_2`: **Lemma 7.2**
  with the constants of the paper.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

/-- The Fourier coefficients of `W = 𝒢[-E (1 + H)]`, `E = E_B + E_1`, `H = H_B + H₁`. -/
def WcF (h ν yS : ℝ) (EB HB : ℤ → ℝ → ℂ) (E1 H1 : ℤ × ℤ → ℝ → ℂ) : ℤ × ℤ → ℝ → ℂ :=
  gOp (ν, 1 / h) yS (-convF yS (embF EB + E1) (oneF + (embF HB + H1)))

/-- **The map `𝔟_y`** of item 4 (formula (7.6)): `𝔟_y(α) = α - ω (W - W₀)(y, α)`,
`ω = (ν, 1/h)`. -/
def bMap (ν h : ℝ) (W : ℝ → ℂ × ℂ → ℂ) (W₀ : ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ × ℂ :=
  α - ((ν : ℂ) * (W y α - W₀ y), ((1 / h : ℝ) : ℂ) * (W y α - W₀ y))

section

variable {ρ a h κ₀ ν AE A0 εE : ℝ} {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}

/-- The families of items 1–2 have finite norms. -/
theorem straight_norms (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a)
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1) :
    FinNorm ρ (a - κ₀ * h) (embF EB + E1) ∧ FinNorm ρ (a - κ₀ * h) (embF HB + H1) ∧
      FinNorm ρ (a - κ₀ * h) (WcF h ν (a - κ₀ * h) EB HB E1 H1) ∧
      FinNorm ρ (a - κ₀ * h) (embF (-EB - convF1 (a - κ₀ * h) EB HB)) ∧
      FinNorm ρ (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hEB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1).1
  have hHB0 := normRj_le_weighted hh hκ hyS hHB
  have hHB2 := (finNorm_embF hyS0 hHB0.1).1
  have hE := (FinNorm.add hyS0 hEB2 hE1).1
  have hH := (FinNorm.add hyS0 hHB2 hH1).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ hyS hEB hHB0.1).1
  have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2).1 hH1).1
  exact ⟨hE, hH, (lemma_7_1_i hyS0 (ν, 1 / h) (FinNorm.neg (lemma_7_1_prod hρ hyS0 hE
    (FinNorm.add hyS0 hone hH).1).1).1).1,
    (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hrBc).1).1,
    FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1⟩

/-- `W(y, α) = W₀(y) + (W - W₀)(y, α)`, where `W - W₀` is the family `WnzFam` of item 4. -/
theorem evalF_WcF_split (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a)
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ)
    (h2 : |α.2.im| ≤ ρ) :
    evalF (WcF h ν (a - κ₀ * h) EB HB E1 H1) y α - WcF h ν (a - κ₀ * h) EB HB E1 H1 0 y
      = evalF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α := by
  obtain ⟨-, -, hWc, -, -⟩ := straight_norms (ν := ν) hρ hh hκ hyS hEB hHB hE1 hH1
  have hs := (norm_evalF_le hWc hy h1 h2).1.of_norm
  have e1 : evalF (WcF h ν (a - κ₀ * h) EB HB E1 H1) y α
      = WcF h ν (a - κ₀ * h) EB HB E1 H1 0 y + ∑' k : ℤ × ℤ, (if k = 0 then 0
        else WcF h ν (a - κ₀ * h) EB HB E1 H1 k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) := by
    unfold evalF
    rw [hs.tsum_eq_add_tsum_ite 0]
    simp
  rw [e1, add_sub_cancel_left]
  unfold evalF
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simp [WnzFam, embF, gOpNZ]
  · rw [ite_eq_right hk, wnzFam_eq_gOp hρ hh hκ hyS hEB hHB hE1 hH1 ν hk hy]
    rfl

/-- **Item 3, the nonzero modes**: `|W - W₀| ≤ 18 A_E h²/δ(y) + 4a ε_E` on `𝕋²_ρ`. -/
theorem norm_evalF_wnz_le (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a)
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hε4 : εE ≤ 1 / 16)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (a - κ₀ * h) H1) (hH1n : normR ρ (a - κ₀ * h) H1 ≤ 4 * εE)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ)
    (h2 : |α.2.im| ≤ ρ) :
    ‖evalF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
      ≤ 18 * AE * (h ^ 2 / dlt a y) + 4 * a * εE := by
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨-, -, -, -, hrFc⟩ := straight_norms (ν := ν) hρ hh hκ0 hyS hEB hHB hE1 hH1
  have hWB := lemma_7_2_item_3_background hρ hh hκ hyS hEB hA hHB hHBn hAκ
  have hEB0 := normRj_le_weighted hh hκ0 hyS hEB
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  have hHBp := prod_weighted hρ hh hκ0 hyS hEB hHB0.1
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hya : yS ≤ a := by rw [hySdef]; nlinarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 hHBp.1
  have hWBc : FinNormj ρ a h 1 yS (gOpNZ h yS (-EB - convF1 yS EB HB)) :=
    ⟨continuous_gOpNZ hrBc.cont, (lemma_7_1_ii hh hκ hyS (by norm_num) hrBc).1⟩
  have hEB2 := finNorm_embF hyS0 hEB0.1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hAB : normR ρ yS (embF EB) ≤ AE / κ₀ := by
    rw [hEB2.2]
    calc normRj ρ a h 0 yS EB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS EB := hEB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
      _ = AE / κ₀ := by rw [pow_one]; ring
  have hHBn2 : normR ρ yS (embF HB) ≤ 20 * (AE / κ₀) := by
    rw [hHB2.2]
    calc normRj ρ a h 0 yS HB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS HB := hHB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) := by gcongr
      _ = 20 * (AE / κ₀) := by rw [pow_one]; ring
  have h24 : 24 * (AE / κ₀) + 4 * εE ≤ 1 := by
    have h1 : AE / κ₀ ≤ 1 / 40 := by
      rw [div_le_iff₀ hκ0]
      linarith
    linarith
  have hW1 := lemma_7_2_item_3_weak hρ hyS0 hya (ν, 1 / h) hEB2.1 hE1 hHB2.1 hH1 hAB hε hHBn2
    hH1n h24
  have hdrop := finNorm_dropZero hyS0 (lemma_7_1_i hyS0 (ν, 1 / h) hrFc).1
  obtain ⟨-, hXb⟩ := norm_evalF_split hh hκ0 hyS hWBc hdrop.1 hy h1 h2
  have hδpos : 0 < dlt a y := lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hy)
  have hhd : 0 ≤ h / dlt a y := div_nonneg hh.le hδpos.le
  refine (hXb.trans (add_le_add (mul_le_mul_of_nonneg_left hWB hhd) (hdrop.2.trans hW1))).trans
    (le_of_eq ?_)
  ring

end

/-! ## Uniqueness and the period `2π/N` -/

theorem normR_congr {ρ yS : ℝ} {f g : ℤ × ℤ → ℝ → ℂ}
    (h : ∀ k, ∀ y ∈ Icc (-yS) yS, f k y = g k y) : normR ρ yS f = normR ρ yS g := by
  unfold normR supY
  refine tsum_congr fun k => ?_
  congr 1
  exact iSup_congr fun y => by rw [h k y y.property]

/-- **The solution of `H = ∂_u 𝒢[-E (1 + H)]` is unique** on the segment if `2‖E‖_ρ < 1`. -/
theorem straight_unique {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) (ω : ℝ × ℝ)
    {E H H' : ℤ × ℤ → ℝ → ℂ} (hE : FinNorm ρ yS E) (hEn : 2 * normR ρ yS E < 1)
    (hH : FinNorm ρ yS H) (hH' : FinNorm ρ yS H')
    (hfix : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (-convF yS E (oneF + H)) k y = H k y)
    (hfix' : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (-convF yS E (oneF + H')) k y = H' k y) :
    ∀ k, ∀ y ∈ Icc (-yS) yS, H k y = H' k y := by
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS
  have h1 := (FinNorm.add hyS hone hH).1
  have h1' := (FinNorm.add hyS hone hH').1
  have hD := FinNorm.sub hyS hH hH'
  have p := lemma_7_1_prod hρ hyS hE hD
  have pn := FinNorm.neg p.1
  have r1 := (FinNorm.neg (lemma_7_1_prod hρ hyS hE h1).1).1
  have r2 := (FinNorm.neg (lemma_7_1_prod hρ hyS hE h1').1).1
  have e1 : -convF yS E (oneF + H) - -convF yS E (oneF + H') = -convF yS E (H - H') := by
    have e2 := convF_sub_right hρ hyS hE h1 h1'
    have e3 : oneF + H - (oneF + H') = H - H' := by abel
    rw [e3] at e2
    rw [← e2]
    abel
  have e4 : ∀ k, ∀ y ∈ Icc (-yS) yS, (H - H') k y = dUgOp ω yS (-convF yS E (H - H')) k y := by
    intro k y hy
    rw [← e1, dUgOp_sub r1.cont r2.cont, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      hfix k y hy, hfix' k y hy]
  have hn0 := normR_nonneg hyS hD
  have hn : normR ρ yS (H - H') ≤ 2 * (normR ρ yS E * normR ρ yS (H - H')) := by
    calc normR ρ yS (H - H') = normR ρ yS (dUgOp ω yS (-convF yS E (H - H'))) := normR_congr e4
      _ ≤ 2 * normR ρ yS (-convF yS E (H - H')) := (lemma_7_1_i hyS ω pn.1).2.2.2
      _ ≤ 2 * (normR ρ yS E * normR ρ yS (H - H')) := by
          rw [pn.2]
          exact mul_le_mul_of_nonneg_left p.2 (by norm_num)
  have hzero : normR ρ yS (H - H') ≤ 0 := by nlinarith
  intro k y hy
  have h2 := hD.summable.le_tsum k fun j _ =>
    mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hD.cont j))
  have h3 : Real.exp (ρ * kabs k) * supY yS ((H - H') k) ≤ 0 := h2.trans hzero
  have h4 : supY yS ((H - H') k) ≤ 0 := by
    by_contra h5
    exact absurd h3 (not_le.mpr (mul_pos (Real.exp_pos _) (not_le.mp h5)))
  have h5 := norm_le_zero_iff.mp ((le_supY (hD.cont k) hy).trans h4)
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h5
  exact h5

/-- Keeping the modes with `N ∣ k₂`. -/
def projN2 (N : ℕ) (f : ℤ × ℤ → ℝ → ℂ) (k : ℤ × ℤ) (y : ℝ) : ℂ :=
  if (N : ℤ) ∣ k.2 then f k y else 0

theorem finNorm_projN2 {ρ yS : ℝ} (hyS : 0 ≤ yS) (N : ℕ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) : FinNorm ρ yS (projN2 N f) := by
  have hc : ∀ k, Continuous (projN2 N f k) := by
    intro k
    unfold projN2
    split_ifs
    · exact hf.cont k
    · exact continuous_const
  refine ⟨hc, hf.summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hc k))) fun k => ?_⟩
  refine mul_le_mul_of_nonneg_left (supY_le hyS fun y hy => ?_) (Real.exp_pos _).le
  unfold projN2
  split_ifs
  · exact le_supY (hf.cont k) hy
  · rw [norm_zero]
    exact supY_nonneg hyS (hf.cont k)

/-- If the modes of `E` and `H` vanish unless `N ∣ k₂`, then so do those of `E (1 + H)`. -/
theorem convF_eq_zero_of_period {yS : ℝ} (hyS : 0 ≤ yS) {N : ℕ} {E H : ℤ × ℤ → ℝ → ℂ}
    (hE : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → ∀ y ∈ Icc (-yS) yS, E k y = 0)
    (hH : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → ∀ y ∈ Icc (-yS) yS, H k y = 0) {k : ℤ × ℤ}
    (hk : ¬(N : ℤ) ∣ k.2) (y : ℝ) : (-convF yS E (oneF + H)) k y = 0 := by
  have hy := clampY_mem hyS y
  rw [Pi.neg_apply, Pi.neg_apply, neg_eq_zero]
  unfold convF
  rw [← tsum_zero (α := ℂ) (β := ℤ × ℤ)]
  refine tsum_congr fun l => ?_
  by_cases hl : (N : ℤ) ∣ l.2
  · have hkl : ¬(N : ℤ) ∣ (k - l).2 := fun h => hk (by
      have h1 := dvd_add h hl
      rwa [Prod.snd_sub, sub_add_cancel] at h1)
    have h0 : k - l ≠ 0 := fun h => hkl (by
      rw [h]
      exact dvd_zero _)
    rw [Pi.add_apply, Pi.add_apply, hH _ hkl _ hy]
    simp [oneF, h0]
  · rw [hE l hl _ hy, zero_mul]

/-- **The solution of items 1–2 has the period of `E`**: if `E_k = 0` unless `N ∣ k₂`, then
`H_k = 0` and `W_k = 0` unless `N ∣ k₂`. -/
theorem H_eq_zero_of_period {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) (ω : ℝ × ℝ) {N : ℕ}
    {E H : ℤ × ℤ → ℝ → ℂ} (hE : FinNorm ρ yS E) (hEn : 2 * normR ρ yS E < 1)
    (hH : FinNorm ρ yS H)
    (hfix : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (-convF yS E (oneF + H)) k y = H k y)
    (hE0 : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → ∀ y ∈ Icc (-yS) yS, E k y = 0) {k : ℤ × ℤ}
    (hk : ¬(N : ℤ) ∣ k.2) : ∀ y ∈ Icc (-yS) yS, H k y = 0 := by
  have hP0 : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → ∀ y ∈ Icc (-yS) yS, projN2 N H k y = 0 :=
    fun k hk y _ => ite_eq_right hk
  have hPfix : ∀ k, ∀ y ∈ Icc (-yS) yS,
      dUgOp ω yS (-convF yS E (oneF + projN2 N H)) k y = projN2 N H k y := by
    intro k y hy
    by_cases hk : (N : ℤ) ∣ k.2
    · -- the mode `k` of the right-hand side does not change
      have e : (-convF yS E (oneF + projN2 N H)) k = (-convF yS E (oneF + H)) k := by
        funext v
        have hv := clampY_mem hyS v
        rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, neg_inj]
        unfold convF
        refine tsum_congr fun l => ?_
        by_cases hl : (N : ℤ) ∣ l.2
        · have hkl : (N : ℤ) ∣ (k - l).2 := by
            rw [Prod.snd_sub]
            exact dvd_sub hk hl
          rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
          unfold projN2
          rw [ite_eq_left hkl]
        · rw [hE0 l hl _ hv, zero_mul, zero_mul]
      have h1 := hfix k y hy
      unfold dUgOp gOp at h1 ⊢
      rw [e, h1]
      unfold projN2
      rw [ite_eq_left hk]
    · have e : (-convF yS E (oneF + projN2 N H)) k = fun _ => 0 :=
        funext fun v => convF_eq_zero_of_period hyS hE0 hP0 hk v
      unfold dUgOp gOp
      rw [e, gMode_zero_fun, hP0 k hk y hy]
      simp
  intro y hy
  rw [straight_unique hρ hyS ω hE hEn hH (finNorm_projN2 hyS N hH) hfix hPfix k y hy]
  exact hP0 k hk y hy

/-- `c_k(F) = 0` unless `N ∣ k₂` for a function of period `2π/N` in the second angle. -/
theorem cK_eq_zero_of_shift {F : ℂ × ℂ → ℂ} {N : ℕ} (hN : 0 < N)
    (hper : ∀ x : ℝ × ℝ, F (x.1, x.2 + 2 * π) = F (x.1, x.2))
    (hshift : ∀ x : ℝ × ℝ, F (x.1, x.2 + 2 * π / N) = F (x.1, x.2)) {k : ℤ × ℤ}
    (hk : ¬(N : ℤ) ∣ k.2) : cK F k = 0 := by
  unfold cK
  rw [fcoeff2_eq]
  have h1 : ∀ s : ℂ, (∀ x : ℝ × ℝ, F (x.1, x.2 + s) = F (x.1, x.2)) → ∀ x₂ : ℝ,
      fcoeff (fun w₁ => F (w₁, (x₂ : ℂ) + s)) k.1 = fcoeff (fun w₁ => F (w₁, x₂)) k.1 := by
    intro s hs x₂
    unfold fcoeff
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only
    rw [hs (x, x₂)]
  exact lemma_8_1_item4_first hN (h1 _ hper) (h1 _ hshift) hk

/-! ## Item 5: the Fourier coefficients of `X(y, β) = 𝒟(y, 𝔞_y(β))` -/

/-- **Lemma 7.2, item 5: equations (7.7), (7.8)** for `X(y, β) = 𝒟(y, 𝔞_y(β))` from the transport
equation in the straightened coordinates. Here `W₀' = i H₀`, `S̃ = S/(1 + E)` at `(y, 𝔞_y(β))` and
`λ_k = k · ω`. -/
theorem straight_coeffs {ρ yS ν h r₁ r : ℝ} (hr : 0 < r) (hr₁ : r₁ < ρ)
    {E 𝒟 S : ℝ → ℂ × ℂ → ℂ} {W₀ H₀ : ℝ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ} (H : SolTr ρ yS ν h E 𝒟 S)
    (hEc : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => E p.1 p.2) (Ioo (-yS) yS ×ˢ polyStrip ρ))
    (hEp : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ, ∀ m, E y (α + angShift m) = E y α)
    (hE0 : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ, 1 + E y α ≠ 0)
    (hW00 : W₀ 0 = 0) (hW₀ : ∀ y ∈ Ioo (-yS) yS, HasDerivAt W₀ (I * H₀ y) y)
    (hH₀ : ContinuousOn H₀ (Ioo (-yS) yS))
    (h𝔞m : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, 𝔞 y β ∈ polyStrip r₁)
    (h𝔞a : ∀ y ∈ Ioo (-yS) yS, AnalyticOnNhd ℂ (𝔞 y) (polyStrip r))
    (h𝔞s : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, ∀ m, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m)
    (hpde : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, ∃ Xy : ℂ, ∃ DXβ : ℂ × ℂ →L[ℂ] ℂ,
      HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧ HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DXβ β ∧
      -I * Xy + (1 - I * (I * H₀ y)) * DXβ ((ν : ℂ), ((1 / h : ℝ) : ℂ))
        = S y (𝔞 y β) / (1 + E y (𝔞 y β))) (k : ℤ × ℤ) :
    (∀ y ∈ Ioo (-yS) yS, HasDerivAt (fun y => cK (fun β => 𝒟 y (𝔞 y β)) k)
      ((lamK (ν, 1 / h) k : ℂ) * (1 - I * deriv W₀ y) * cK (fun β => 𝒟 y (𝔞 y β)) k
        + I * cK (fun β => S y (𝔞 y β) / (1 + E y (𝔞 y β))) k) y) ∧
    ∀ y ∈ Ioo (-yS) yS, cK (fun β => 𝒟 0 (𝔞 0 β)) k
      = cK (fun β => 𝒟 y (𝔞 y β)) k * cexp (-((lamK (ν, 1 / h) k : ℂ) * ((y : ℂ) - I * W₀ y)))
        - I * ∫ v in (0)..y, cexp (-((lamK (ν, 1 / h) k : ℂ) * ((v : ℂ) - I * W₀ v)))
          * cK (fun β => S v (𝔞 v β) / (1 + E v (𝔞 v β))) k := by
  -- the source `S/(1 + E)` is continuous and periodic
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℂ × ℂ → ℂ, T = fun y α => S y α / (1 + E y α) := ⟨_, rfl⟩
  have hTe : ∀ y α, S y α / (1 + E y α) = T y α := fun y α => by rw [hT]
  simp only [hTe] at hpde ⊢
  have hTc : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => T p.1 p.2) (Ioo (-yS) yS ×ˢ polyStrip ρ) := by
    rw [hT]
    exact (H.continuousOn_S hEc).div (continuousOn_const.add hEc) fun p hp => hE0 p.1 hp.1 p.2 hp.2
  have hTp : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ, ∀ m, T y (α + angShift m) = T y α := by
    intro y hy α hα m
    rw [hT]
    simp only
    rw [H.periodic_S hEp y hy α hα m, hEp y hy α hα m]
  have hrr : ∀ α ∈ polyStrip r₁, α ∈ polyStrip ρ := fun α hα => ⟨hα.1.trans hr₁, hα.2.trans hr₁⟩
  have hreal : ∀ y ∈ Ioo (-yS) yS, Continuous fun x : ℝ × ℝ => 𝔞 y (x.1, x.2) := fun y hy =>
    (h𝔞a y hy).continuousOn.comp_continuous (by fun_prop) fun x => real_mem_polyStrip hr x
  have hTreal : ∀ y ∈ Ioo (-yS) yS, Continuous fun x : ℝ × ℝ => T y (𝔞 y (x.1, x.2)) := by
    intro y hy
    have h1 : Continuous fun x : ℝ × ℝ => ((y, 𝔞 y (x.1, x.2)) : ℝ × (ℂ × ℂ)) :=
      continuous_const.prodMk (hreal y hy)
    exact hTc.comp_continuous h1 fun x => ⟨hy, hrr _ (h𝔞m y hy _ (real_mem_polyStrip hr x))⟩
  -- bounds on compact subintervals
  have hbd : ∀ y₁ y₂ : ℝ, Icc y₁ y₂ ⊆ Ioo (-yS) yS → ∃ B, ∀ y ∈ Icc y₁ y₂, ∀ α ∈ polyStrip r₁,
      ‖𝒟 y α‖ ≤ B ∧ ‖T y α‖ ≤ B := by
    intro y₁ y₂ hJ
    obtain ⟨B₁, hB₁⟩ := exists_bound_periodic hr₁ hJ H.smooth.continuousOn H.periodic
    obtain ⟨B₂, hB₂⟩ := exists_bound_periodic hr₁ hJ hTc hTp
    exact ⟨max B₁ B₂, fun y hy α hα => ⟨(hB₁ y hy α hα).trans (le_max_left _ _),
      (hB₂ y hy α hα).trans (le_max_right _ _)⟩⟩
  -- equation (7.7)
  have hode : ∀ y ∈ Ioo (-yS) yS, HasDerivAt (fun y => cK (fun β => 𝒟 y (𝔞 y β)) k)
      ((lamK (ν, 1 / h) k : ℂ) * (1 - I * (I * H₀ y)) * cK (fun β => 𝒟 y (𝔞 y β)) k
        + I * cK (fun β => T y (𝔞 y β)) k) y := by
    intro y hy
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hy
    have hJ : Icc (y - δ / 2) (y + δ / 2) ⊆ Ioo (-yS) yS := fun v hv => hδ (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    obtain ⟨B, hB⟩ := hbd _ _ hJ
    obtain ⟨Bc, hBc⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH₀.mono hJ)
    have hsub : ∀ v ∈ Ioo (y - δ / 2) (y + δ / 2), v ∈ Icc (y - δ / 2) (y + δ / 2) :=
      fun v hv => Ioo_subset_Icc_self hv
    have h1 := hasDerivAt_cK_transport (X := fun y β => 𝒟 y (𝔞 y β))
      (c := fun y => -I * (1 - I * (I * H₀ y))) (s := fun y β => I * T y (𝔞 y β))
      (ω := ((ν : ℂ), ((1 / h : ℝ) : ℂ))) (y₁ := y - δ / 2) (y₂ := y + δ / 2) (r := r) (M := B)
      (Mc := 1 + Bc) (Ms := B) hr
      (fun v hv => ((H.holo v (hJ (hsub v hv))).comp (h𝔞a v (hJ (hsub v hv))).differentiableOn
        fun β hβ => hrr _ (h𝔞m v (hJ (hsub v hv)) β hβ)))
      (fun v hv β hβ => by
        have h2 := h𝔞s v (hJ (hsub v hv)) β hβ (1, 0)
        have e : β + angShift (1, 0) = (β.1 + 2 * π, β.2) := by
          ext <;> simp [angShift]
        rw [e] at h2
        rw [h2, H.periodic v (hJ (hsub v hv)) _ (hrr _ (h𝔞m v (hJ (hsub v hv)) β hβ))])
      (fun v hv β hβ => by
        have h2 := h𝔞s v (hJ (hsub v hv)) β hβ (0, 1)
        have e : β + angShift (0, 1) = (β.1, β.2 + 2 * π) := by
          ext <;> simp [angShift]
        rw [e] at h2
        rw [h2, H.periodic v (hJ (hsub v hv)) _ (hrr _ (h𝔞m v (hJ (hsub v hv)) β hβ))])
      (fun v hv β hβ => (hB v (hsub v hv) _ (h𝔞m v (hJ (hsub v hv)) β hβ)).1)
      (fun v hv => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        exact add_le_add le_rfl (hBc v (hsub v hv)))
      (fun v hv => continuous_const.mul (hTreal v (hJ (hsub v hv))))
      (fun v hv x => by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (hB v (hsub v hv) _ (h𝔞m v (hJ (hsub v hv)) _ (real_mem_polyStrip hr x))).2)
      (fun v hv x => by
        obtain ⟨Xy, DXβ, h2, h3, h4⟩ := hpde v (hJ (hsub v hv)) _ (real_mem_polyStrip hr x)
        refine h2.congr_deriv ?_
        rw [h3.fderiv, ← h4]
        linear_combination Xy * Complex.I_sq)
      (y := y) ⟨by linarith, by linarith⟩ k
    refine h1.congr_deriv ?_
    simp only
    rw [cK_const_mul]
    unfold lamK
    push_cast
    linear_combination (-(1 - I * (I * H₀ y)) * ((k.1 : ℂ) * ν + k.2 * (1 / h))
      * cK (fun β => 𝒟 y (𝔞 y β)) k) * Complex.I_sq
  constructor
  · intro y hy
    rw [(hW₀ y hy).deriv]
    exact hode y hy
  · intro y hy
    have h0 : (0 : ℝ) ∈ Ioo (-yS) yS := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    have hJ : [[0, y]] ⊆ Ioo (-yS) yS := (convex_Ioo _ _).ordConnected.uIcc_subset h0 hy
    obtain ⟨B, hB⟩ := hbd (0 ⊓ y) (0 ⊔ y) hJ
    exact xk_transport_of_bound (W' := fun v => I * H₀ v) (Ms := B) hW00
      (fun v hv => hode v (hJ hv)) (fun v hv => hW₀ v (hJ hv)) (fun v hv =>
        norm_cK_le (hTreal v (hJ hv)) (fun x =>
          (hB v hv _ (h𝔞m v (hJ hv) _ (real_mem_polyStrip hr x))).2) k)

/-! ## Lemma 7.2 -/

/-- **The conclusions of Lemma 7.2** on the segment `u = iy`, `|y| ≤ y_* = a - κ₀h`, for the given
function `E(y, α)`. The functions are: `W(y, α)`, its zero mode `W₀(y)`, the coefficients `H_B`,
`H₁` of `H = ∂_u W = H_B + H₁` and the inverses `𝔞_y` of the maps `𝔟_y`. -/
structure Straightening (ρ a h κ₀ ν AE A0 εE ς η : ℝ) (E : ℝ → ℂ × ℂ → ℂ) (HB : ℤ → ℝ → ℂ)
    (H1 : ℤ × ℤ → ℝ → ℂ) (W : ℝ → ℂ × ℂ → ℂ) (W₀ : ℝ → ℂ) (𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ) : Prop where
  /-- Item 1: `W(y, ·)` is analytic in `𝕋²_ρ` and `2π`-periodic. -/
  W_analytic : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), AnalyticOnNhd ℂ (W y) (polyStrip ρ)
  W_periodic : ∀ y α m, W y (α + angShift m) = W y α
  /-- Item 1: `∂_u W = H`, that is, `∂_y W = iH`. -/
  W_deriv : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
    HasDerivAt (fun y' => W y' α) (I * evalF (embF HB + H1) y α) y
  /-- Item 1: `H` is continuous, so `W` is of class `C¹` in `y`. -/
  H_continuous : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => evalF (embF HB + H1) p.1 p.2)
    (Icc (-(a - κ₀ * h)) (a - κ₀ * h) ×ˢ polyStrip ρ)
  /-- Item 1, equation (7.4): `(1 + E)(1 + H) + ω · ∂_α W = 1`. -/
  W_eq : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
    (1 + E y α) * (1 + evalF (embF HB + H1) y α)
      + fderiv ℂ (W y) α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 1
  /-- Item 2: `H_B` depends only on `(y, θ)`, `‖H_B‖_{ρ,1} ≤ 20 A_E`. -/
  HB_bound : FinNormj ρ a h 1 (a - κ₀ * h) HB ∧ normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE
  /-- Item 2: `‖H₁‖_ρ ≤ 4 ε_E`. -/
  H1_bound : FinNorm ρ (a - κ₀ * h) H1 ∧ normR ρ (a - κ₀ * h) H1 ≤ 4 * εE
  /-- Item 3: `W₀(y)` is the zero mode of `W(y, ·)`. -/
  W0_eq : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), W₀ y = cK (W y) 0
  W0_zero : W₀ 0 = 0
  W0_deriv : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), DifferentiableAt ℝ W₀ y
  /-- Item 3, formula (7.5): `|W₀(y)| ≤ A_W h²/δ(y) + 4a ε_E`, `A_W = A₀ + 20 A_E²`. -/
  W0_bound : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
    ‖W₀ y‖ ≤ (A0 + 20 * AE ^ 2) * (h ^ 2 / dlt a y) + 4 * a * εE
  /-- Item 3, formula (7.5): `|W(y, α) - W₀(y)| ≤ 18 A_E h²/δ(y) + 4a ε_E`. -/
  W_bound : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
    ‖W y α - W₀ y‖ ≤ 18 * AE * (h ^ 2 / dlt a y) + 4 * a * εE
  /-- Item 4: `𝔟_y` is injective on `𝕋²_{ρ₁}`, `ρ₁ = ρ - ς`. -/
  b_inj : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), InjOn (bMap ν h W W₀ y) (polyStrip (ρ - ς))
  /-- Item 4: the image contains `𝕋²_{ρ₂}`, `ρ₂ = ρ - 3ς`, and `𝔞_y` is the inverse map. -/
  a_inverse : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
    𝔞 y β ∈ polyStrip (ρ - ς) ∧ bMap ν h W W₀ y (𝔞 y β) = β
  /-- Item 4: `𝔞_y` is analytic in `β` and commutes with the shifts by `2π m`. -/
  a_analytic : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
    AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς))
  a_periodic : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m,
    𝔞 y (β + angShift m) = 𝔞 y β + angShift m
  /-- Item 4: `𝔞_y(β)` is of class `C¹` in `y`. -/
  a_smooth : ∀ β ∈ polyStrip (ρ - 3 * ς),
    ContDiffOn ℝ 1 (fun y => 𝔞 y β) (Ioo (-(a - κ₀ * h)) (a - κ₀ * h))
  /-- Item 4: `|𝔟_y(α) - α| ≤ 18 A_E h/δ(y) + 4aη` (the paper has `36 A_E h/δ(y) + 8ah`). -/
  b_bound : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
    ‖bMap ν h W W₀ y α - α‖ ≤ 18 * AE * (h / dlt a y) + 4 * a * η
  /-- By uniqueness: if `E` has the period `2π/N` in `θ`, then so does `W`. -/
  W_shift : ∀ N : ℕ, 0 < N → (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      E y (α.1, α.2 + 2 * π / N) = E y α) → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α,
        W y (α + ((0 : ℂ), 2 * (π : ℂ) / N)) = W y α
  /-- Item 5: for every solution `𝒟` of `(1 + E) ∂_u 𝒟 + ω · ∂_α 𝒟 = S` the Fourier coefficients of
  `X(y, β) = 𝒟(y, 𝔞_y(β))` satisfy equation (7.7),
  `X_k' = λ_k (1 - i W₀') X_k + i S̃_k`, `S̃(y, β) = (S/(1 + E))(y, 𝔞_y(β))`, and formula (7.8). -/
  transport : ∀ 𝒟 S : ℝ → ℂ × ℂ → ℂ, SolTr ρ (a - κ₀ * h) ν h E 𝒟 S → ∀ k : ℤ × ℤ,
    (∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), HasDerivAt (fun y => cK (fun β => 𝒟 y (𝔞 y β)) k)
      ((lamK (ν, 1 / h) k : ℂ) * (1 - I * deriv W₀ y) * cK (fun β => 𝒟 y (𝔞 y β)) k
        + I * cK (fun β => S y (𝔞 y β) / (1 + E y (𝔞 y β))) k) y) ∧
    ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), cK (fun β => 𝒟 0 (𝔞 0 β)) k
      = cK (fun β => 𝒟 y (𝔞 y β)) k * cexp (-((lamK (ν, 1 / h) k : ℂ) * ((y : ℂ) - I * W₀ y)))
        - I * ∫ v in (0)..y, cexp (-((lamK (ν, 1 / h) k : ℂ) * ((v : ℂ) - I * W₀ v)))
          * cK (fun β => S v (𝔞 v β) / (1 + E v (𝔞 v β))) k

/-- If `E` has the period `2π/N` in `θ`, then the maps `𝔞_y` commute with this shift. -/
theorem Straightening.a_shift {ρ a h κ₀ ν AE A0 εE ς η : ℝ} {E : ℝ → ℂ × ℂ → ℂ} {HB : ℤ → ℝ → ℂ}
    {H1 : ℤ × ℤ → ℝ → ℂ} {W : ℝ → ℂ × ℂ → ℂ} {W₀ : ℝ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞) {N : ℕ} (hN : 0 < N)
    (hE : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      E y (α.1, α.2 + 2 * π / N) = E y α) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    𝔞 y (β + ((0 : ℂ), 2 * (π : ℂ) / N)) = 𝔞 y β + ((0 : ℂ), 2 * (π : ℂ) / N) := by
  have hs : (2 * (π : ℂ) / N).im = 0 := by
    rw [show (2 * (π : ℂ) / N) = ((2 * π / N : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_im _
  have hsh : ∀ {r : ℝ} {γ : ℂ × ℂ}, γ ∈ polyStrip r →
      γ + ((0 : ℂ), 2 * (π : ℂ) / N) ∈ polyStrip r := by
    intro r γ hγ
    constructor
    · simpa using hγ.1
    · rw [Prod.snd_add, Complex.add_im, hs, add_zero]
      exact hγ.2
  obtain ⟨h1, h2⟩ := H.a_inverse y hy β hβ
  obtain ⟨h3, h4⟩ := H.a_inverse y hy _ (hsh hβ)
  refine H.b_inj y hy h3 (hsh h1) ?_
  rw [h4]
  unfold bMap at h2 ⊢
  rw [H.W_shift N hN hE y hy, add_sub_right_comm, h2]

/-- `f(y, ·)` is analytic on `𝕋²_ρ` for a family of finite norm. -/
theorem analyticOnNhd_evalF {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) : AnalyticOnNhd ℂ (fun α => evalF f y α) (polyStrip ρ) := by
  refine analyticOnNhd_of_differentiableOn (isOpen_polyStrip ρ) fun α hα => ?_
  obtain ⟨ρ', h1, h2⟩ := exists_between (max_lt hα.1 hα.2)
  exact (hasFDerivAt_evalF_angle h2 hf hy (α := α) ⟨(le_max_left _ _).trans_lt h1,
    (le_max_right _ _).trans_lt h1⟩).differentiableAt.differentiableWithinAt

/-- `|E| ≤ 1/8` on the segment, so `1 + E ≠ 0`. -/
theorem straight_E_small {ρ a h κ₀ AE εE : ℝ} {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ} (hh : 0 < h)
    (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB)
    (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE) (hE1 : FinNorm ρ (a - κ₀ * h) E1)
    (hε : normR ρ (a - κ₀ * h) E1 ≤ εE) (hsmall : AE / κ₀ + εE ≤ 1 / 8) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ)
    (h2 : |α.2.im| ≤ ρ) : ‖evalF (embF EB + E1) y α‖ ≤ 1 / 8 := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hEB0 := normRj_le_weighted hh hκ hyS hEB
  have hEB2 := finNorm_embF hyS0 hEB0.1
  have hE := FinNorm.add hyS0 hEB2.1 hE1
  refine ((norm_evalF_le hE.1 hy h1 h2).2.trans hE.2).trans ?_
  have hAB : normR ρ (a - κ₀ * h) (embF EB) ≤ AE / κ₀ := by
    rw [hEB2.2]
    calc normRj ρ a h 0 (a - κ₀ * h) EB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 (a - κ₀ * h) EB := hEB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
      _ = AE / κ₀ := by rw [pow_one]; ring
  linarith

/-- **Lemma 7.2 (straightening)** for `ε_E ≤ ηh`, `η ≤ 1/4`, `18 A_E/κ₀ + 4aη ≤ ς/8`. -/
theorem lemma_7_2_eta {ρ a h κ₀ ν AE A0 εE ς η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (hη4 : η ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ η * h)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hςρ : 3 * ς < ρ)
    (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8) :
    ∃ (HB : ℤ → ℝ → ℂ) (H1 : ℤ × ℤ → ℝ → ℂ) (W : ℝ → ℂ × ℂ → ℂ) (W₀ : ℝ → ℂ)
      (𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ),
      Straightening ρ a h κ₀ ν AE A0 εE ς η (evalF (embF EB + E1)) HB H1 W W₀ 𝔞 := by
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hgb, 𝔞, h𝔞, h𝔞s, hpde⟩ :=
    lemma_7_2_item_5_pde_eta (ν := ν) hρ hh hh4 hη4 hκ hyS hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  obtain ⟨hE, hH, hWc, hrBe, hrFc⟩ := straight_norms (ν := ν) hρ hh hκ0 hyS hEB hHB hE1 hH1
  have hfix := lemma_7_2_item_1 hρ hh hκ0 hyS hEB hHB hE1 hH1 hfixB hfix1
  have hε4 : εE ≤ 1 / 16 := hεh.trans (by nlinarith)
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hAE0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  have hle : ∀ {r : ℝ}, r ≤ ρ → ∀ α ∈ polyStrip r, |α.1.im| ≤ ρ ∧ |α.2.im| ≤ ρ :=
    fun hr α hα => ⟨hα.1.le.trans hr, hα.2.le.trans hr⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℂ × ℂ → ℂ,
    W = fun y α => evalF (WcF h ν (a - κ₀ * h) EB HB E1 H1) y α := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ → ℂ, W₀ = fun y => WcF h ν (a - κ₀ * h) EB HB E1 H1 0 y :=
    ⟨_, rfl⟩
  have hsplit : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α : ℂ × ℂ, |α.1.im| ≤ ρ → |α.2.im| ≤ ρ →
      W y α - W₀ y = evalF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α := by
    intro y hy α h1 h2
    rw [hW, hW₀]
    exact evalF_WcF_split hρ hh hκ0 hyS hEB hHB hE1 hH1 hy h1 h2
  have hbg : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α : ℂ × ℂ, |α.1.im| ≤ ρ → |α.2.im| ≤ ρ →
      bMap ν h W W₀ y α = α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α := by
    intro y hy α h1 h2
    unfold bMap gAngle
    rw [hsplit y hy α h1 h2]
  -- the derivative of `W₀`
  have hr0 : (0 : ℂ × ℂ) ∈ polyStrip (ρ - 3 * ς) := by
    constructor <;> simpa using hςρ
  have hW₀d : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h),
      HasDerivAt W₀ (I * (embF HB + H1) 0 y) y := by
    intro y hy
    rw [hW₀]
    exact (hpde (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun y _ α _ =>
      ⟨hasFDerivAt_const _ _, hasFDerivAt_const _ _, by simp⟩) y hy 0 hr0).1
  have hW00 : W₀ 0 = 0 := by
    rw [hW₀]
    have hl : lamK (ν, 1 / h) 0 = 0 := by simp [lamK]
    simp only [WcF, gOp, hl]
    simp [gMode, gStart]
  -- the modes of `W - W₀` and their derivatives
  obtain ⟨hXn, hX'n, hXd⟩ :=
    gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h (a - κ₀ * h) ν EB HB E1 H1)
  have hb : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖ ≤ 18 * AE / κ₀ + 4 * a * η := by
    intro y hy α hα
    have hδ : κ₀ * h ≤ dlt a y := dlt_pos_of_mem hy
    have hδpos : 0 < dlt a y := lt_of_lt_of_le (by positivity) hδ
    have e1 : h / dlt a y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ hδpos hκ0]
      linarith
    calc ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
        ≤ 18 * AE * (h / dlt a y) + 4 * a * η := hgb y hy α hα
      _ ≤ 18 * AE * (1 / κ₀) + 4 * a * η :=
          add_le_add_left (mul_le_mul_of_nonneg_left e1 (by linarith)) _
      _ = 18 * AE / κ₀ + 4 * a * η := by ring
  have h𝔞' : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧
        𝔞 y β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 y β) = β :=
    fun y hy β hβ' => (h𝔞 y hy).1 β hβ'
  have hEs : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      1 + evalF (embF EB + E1) y α ≠ 0 := by
    intro y hy α hα h0
    have h1 := straight_E_small hh hκ0 hyS hEB hA hE1 hε hsmall hy (hle le_rfl α hα).1
      (hle le_rfl α hα).2
    rw [show evalF (embF EB + E1) y α = -1 by linear_combination h0, norm_neg, norm_one] at h1
    norm_num at h1
  have hcl : ∀ {f : ℤ × ℤ → ℝ → ℂ}, FinNorm ρ (a - κ₀ * h) f →
      ContinuousOn (fun p : ℝ × (ℂ × ℂ) => evalF f p.1 p.2)
        (Icc (-(a - κ₀ * h)) (a - κ₀ * h) ×ˢ polyStrip ρ) := fun hf =>
    (continuousOn_evalF hf).mono (prod_mono le_rfl fun α hα => hle le_rfl α hα)
  refine ⟨HB, H1, W, W₀, 𝔞, ?_⟩
  exact
    { W_analytic := fun y hy => by
        rw [hW]
        exact analyticOnNhd_evalF hWc hy
      W_periodic := fun y α m => by
        rw [hW]
        exact evalF_add_angShift _ y α m
      W_deriv := fun y hy α hα => by
        obtain ⟨ρ', h1, h2⟩ := exists_between (max_lt hα.1 hα.2)
        rw [hW]
        exact (lemma_7_2_item_1_fun hρ h2 hyS0 (ν, 1 / h) hE hH hfix hy
          ((le_max_left _ _).trans_lt h1) ((le_max_right _ _).trans_lt h1)).1
      H_continuous := hcl hH
      W_eq := fun y hy α hα => by
        obtain ⟨ρ', h1, h2⟩ := exists_between (max_lt hα.1 hα.2)
        obtain ⟨-, k1, k2, k3⟩ := lemma_7_2_item_1_fun hρ h2 hyS0 (ν, 1 / h) hE hH hfix hy
          ((le_max_left _ _).trans_lt h1) ((le_max_right _ _).trans_lt h1)
        have h3 := (analyticOnNhd_evalF hWc (Ioo_subset_Icc_self hy) α hα).differentiableAt
        have e1 := (hasDerivAt_dir2_fst (x := α.1) (θ := α.2) h3).unique k1
        have e2 := (hasDerivAt_dir2_snd (x := α.1) (θ := α.2) h3).unique k2
        have e3 : (((ν : ℂ), ((1 / h : ℝ) : ℂ)) : ℂ × ℂ)
            = (ν : ℂ) • ((1 : ℂ), (0 : ℂ)) + ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
          ext <;> simp
        refine Eq.trans ?_ k3
        congr 1
        rw [hW, e3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        unfold dir2 at e1 e2
        rw [← e1, ← e2]
      HB_bound := ⟨hHB, hbB⟩
      H1_bound := ⟨hH1, hb1⟩
      W0_eq := fun y hy => by
        rw [hW, hW₀]
        exact (cK_evalF hρ hWc hy 0).symm
      W0_zero := hW00
      W0_deriv := fun y hy => (hW₀d y hy).differentiableAt
      W0_bound := fun y hy => by
        rw [hW₀, ← mul_div_assoc]
        exact norm_W0_full_le_dlt hρ hh hh4 hκ hyS hEB hA hE1 hε hAκ hε4 hHB hbB hH1 hb1 hmean hy
      W_bound := fun y hy α hα => by
        rw [hsplit y hy α (hle le_rfl α hα).1 (hle le_rfl α hα).2]
        exact norm_evalF_wnz_le hρ hh hκ hyS hEB hA hE1 hε hAκ hε4 hHB hbB hH1 hb1 hy
          (hle le_rfl α hα).1 (hle le_rfl α hα).2
      b_inj := fun y hy α hα α' hα' he => by
        obtain ⟨hg1, hg2⟩ := gAngle_sep (h := h) (ν := ν) hXn hy
        have h1 := hle (by linarith : ρ - ς ≤ ρ) α hα
        have h2 := hle (by linarith : ρ - ς ≤ ρ) α' hα'
        rw [hbg y hy α h1.1 h1.2, hbg y hy α' h2.1 h2.2] at he
        exact (angle_change hς hβ hg1 hg2 (hb y hy)).2.1 α hα α' hα' he
      a_inverse := fun y hy β hβ' => by
        obtain ⟨h1, h2⟩ := h𝔞' y hy β hβ'
        have h3 := hle (by linarith : ρ - ς ≤ ρ) _ h1
        exact ⟨h1, by rw [hbg y hy _ h3.1 h3.2, h2]⟩
      a_analytic := fun y hy => (h𝔞 y hy).2.1
      a_periodic := h𝔞s
      a_smooth := fun β hβ' => by
        have h1 := fun y₀ hy₀ => (angle_inverse_hasStrictFDerivAt_y hς hβ hXn hX'n
          (fun k y _ => hXd k y) hb h𝔞' (y₀ := y₀) hy₀ hβ').hasFDerivAt
        have h2 := angle_inverse_deriv_continuousOn hς hβ hXn hX'n (fun k y _ => hXd k y) hb h𝔞' hβ'
        rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioo,
          contDiffOn_zero]
        exact ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt, by simp,
          h2.congr fun y hy => (h1 y hy).fderiv⟩
      b_bound := fun y hy α hα => by
        rw [hbg y hy α (hle le_rfl α hα).1 (hle le_rfl α hα).2, sub_sub_cancel_left, norm_neg]
        exact hgb y hy α hα
      W_shift := fun N hN hEN y hy α => by
        have hEn : 2 * normR ρ (a - κ₀ * h) (embF EB + E1) < 1 := by
          have hEB0 := normRj_le_weighted hh hκ0 hyS hEB
          have hEB2 := finNorm_embF hyS0 hEB0.1
          have h1 := (FinNorm.add hyS0 hEB2.1 hE1).2
          have h2 : normR ρ (a - κ₀ * h) (embF EB) ≤ AE / κ₀ := by
            rw [hEB2.2]
            calc normRj ρ a h 0 (a - κ₀ * h) EB
                ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 (a - κ₀ * h) EB := hEB0.2
              _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
              _ = AE / κ₀ := by rw [pow_one]; ring
          linarith
        have hE0 : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
            (embF EB + E1) k y = 0 := by
          intro k hk y hy
          rw [← cK_evalF hρ hE hy k]
          refine cK_eq_zero_of_shift hN (fun x => ?_) (fun x => ?_) hk
          · have h1 := evalF_add_angShift (embF EB + E1) y ((x.1 : ℂ), (x.2 : ℂ)) (0, 1)
            have e : ((x.1 : ℂ), (x.2 : ℂ)) + angShift (0, 1) = ((x.1 : ℂ), (x.2 : ℂ) + 2 * π) := by
              ext <;> simp [angShift]
            rwa [e] at h1
          · exact hEN y hy _ (real_mem_polyStrip (by linarith) x)
        rw [hW]
        refine evalF_add_two_pi_div hN (fun k hk => ?_) α
        have hH0 : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
            (embF HB + H1) k y = 0 := fun k hk =>
          H_eq_zero_of_period hρ hyS0 (ν, 1 / h) hE hEn hH hfix hE0 hk
        have e : (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) k = fun _ => 0 :=
          funext fun v => convF_eq_zero_of_period hyS0 hE0 hH0 hk v
        unfold WcF gOp
        rw [e, gMode_zero_fun]
      transport := fun 𝒟 S h𝒟 k => by
        have hsub := Ioo_subset_Icc_self (a := -(a - κ₀ * h)) (b := a - κ₀ * h)
        exact straight_coeffs (H₀ := (embF HB + H1) 0) (r₁ := ρ - ς) (by linarith) (by linarith) h𝒟
          ((hcl hE).mono (prod_mono hsub le_rfl))
          (fun y _ α _ m => evalF_add_angShift _ y α m) (fun y hy α hα => hEs y (hsub hy) α hα)
          hW00 hW₀d (hH.cont 0).continuousOn (fun y hy β hβ' => (h𝔞' y (hsub hy) β hβ').1)
          (fun y hy => (h𝔞 y (hsub hy)).2.1) (fun y hy => h𝔞s y (hsub hy)) (fun y hy β hβ' => by
            have h1 : ∀ α ∈ polyStrip (ρ - ς), α ∈ polyStrip ρ := fun α hα =>
              ⟨by linarith [hα.1], by linarith [hα.2]⟩
            obtain ⟨-, Xy, DXβ, h2, h3, h4⟩ := hpde 𝒟 S
              (fun y α => fderiv ℝ (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (y, α))
              (fun y α => fderiv ℂ (𝒟 y) α) (fun y hy α hα => ⟨h𝒟.hasFDerivAt hy (h1 α hα),
                h𝒟.hasFDerivAt_angle hy (h1 α hα), by
                  have h5 := h𝒟.eq y hy α (h1 α hα)
                  rwa [(h𝒟.partials hy (h1 α hα)).1.deriv] at h5⟩) y hy β hβ'
            exact ⟨Xy, DXβ, h2, h3, h4⟩) k }

/-- **Lemma 7.2 (straightening)** with the conditions of the paper: `0 < ς < ρ/4`,
`κ₀ ≥ max{2, 40 A_E, 576 A_E/ς}`, `h < min{1/4, ς/(128a)}`, `|ν| ≤ 1/h` (the paper has
`|ν| ≤ ν₀h` and `h < ν₀^{-1/2}`), `‖E_B‖_{ρ,1} ≤ A_E`, `|⟨E_B⟩_θ(y)| ≤ A₀ (h/δ(y))²`,
`‖E_1‖_ρ ≤ ε_E ≤ h²`, and `y_* = a - κ₀h ≥ 0`. The conclusions are those of `Straightening` with
`η = h`. -/
theorem lemma_7_2 {ρ a h κ₀ ν AE A0 εE ς : ℝ} (hς : 0 < ς) (hςρ : ς < ρ / 4) (hh : 0 < h)
    (ha : 0 < a) (hκ : max 2 (max (40 * AE) (576 * AE / ς)) ≤ κ₀)
    (hh5 : h < min (1 / 4) (ς / (128 * a))) (hν : |ν| ≤ 1 / h) (hyS : κ₀ * h ≤ a)
    {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE) (hεh : εE ≤ h ^ 2) :
    ∃ (HB : ℤ → ℝ → ℂ) (H1 : ℤ × ℤ → ℝ → ℂ) (W : ℝ → ℂ × ℂ → ℂ) (W₀ : ℝ → ℂ)
      (𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ),
      Straightening ρ a h κ₀ ν AE A0 εE ς h (evalF (embF EB + E1)) HB H1 W W₀ 𝔞 := by
  rw [max_le_iff, max_le_iff] at hκ
  obtain ⟨hκ2, hκ40, hκς⟩ := hκ
  rw [lt_min_iff] at hh5
  obtain ⟨hh4, hha⟩ := hh5
  have hκ0 : 0 < κ₀ := by linarith
  rw [lt_div_iff₀ (by positivity)] at hha
  rw [div_le_iff₀ hς] at hκς
  have h1 : 18 * AE / κ₀ ≤ ς / 32 := by
    rw [div_le_iff₀ hκ0]
    linarith
  have h2 : AE / κ₀ ≤ 1 / 40 := by
    rw [div_le_iff₀ hκ0]
    linarith
  exact lemma_7_2_eta (by linarith) hh hh4.le hh4.le hκ2 hyS hEB hA hmean hE1 hε hκ40
    (by nlinarith) (by rwa [← sq]) hν hς (by linarith) (by nlinarith)

end Separatrix.Dynamics
