module

public import Separatrix.Dynamics.AngleSmooth

/-!
# `g_y = ω (W - W₀)` (Lemma 7.2, items 1 and 4)

In item 4 of the straightening lemma the change of angles is
`𝔟_y(α) = α - ω (W - W₀)(y, α)` with the function `W = 𝒢[-E(1 + H)]` of item 1. In the
formalization of item 4 the function `g_y = gAngle h ν (WnzFam …) y` is built from the
coefficients of the background and the weak part separately (`WnzFam`). Here it is shown that
this is the same object: on the segment the modes `WnzFam_k`, `k ≠ 0`, are the modes of
`W = 𝒢[-E(1 + H)]` with `E = E_B + E_1`, `H = H_B + H_1`, and
`g_y(α) = ω (W(y, α) - W₀(y))`.

* `gMode_add`: `𝒢` is additive on a mode.
* `rhs_split`: on the segment `-E(1 + H) = embF r_B + r_F` (the splitting used in the proof of
  `lemma_7_2_item_1`).
* `wnzFam_eq_gOp`: `WnzFam_k = W_k` for `k ≠ 0` on the segment.
* `gAngle_eq_W_sub_W0`: **`g_y(α) = ω (W(y, α) - W₀(y))`** on the segment and `𝕋²_ρ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

theorem gMode_add {lam yS : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    gMode lam yS (f + g) y = gMode lam yS f y + gMode lam yS g y := by
  have h1 : Continuous fun v : ℝ => cexp (lam * (y - v)) * f v := by fun_prop
  have h2 : Continuous fun v : ℝ => cexp (lam * (y - v)) * g v := by fun_prop
  unfold gMode
  rw [← mul_add, ← intervalIntegral.integral_add (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [Pi.add_apply]
  ring

/-- On the segment the right-hand side `-E(1 + H)` of item 1, `E = E_B + E_1`,
`H = H_B + H_1`, splits as `embF r_B + r_F`, `r_B = -E_B - E_B H_B`,
`r_F = -E_B H_1 - E_1 (1 + H_B + H_1)`. -/
theorem rhs_split {ρ a h κ₀ : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a)
    {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1) :
    ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) k y
        = (embF (-EB - convF1 (a - κ₀ * h) EB HB)
          + rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hEB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1).1
  have hHB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hHB).1).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2).1 hH1).1
  intro k y hy
  have e1 : oneF + (embF HB + H1) = oneF + embF HB + H1 := by abel
  rw [e1, convF_add_left hρ hyS0 hEB2 hE1 hB]
  rw [convF_add_right hρ hyS0 hEB2 (FinNorm.add hyS0 hone hHB2).1 hH1,
    convF_add_right hρ hyS0 hEB2 hone hHB2, convF_embF]
  simp only [rhsFull, embF_sub, embF_neg, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
    convF_oneF _ k hy]
  ring

/-- **The modes of `W - W₀` in item 4 are the nonzero modes of `W = 𝒢[-E(1 + H)]`** of item 1,
on the segment. -/
theorem wnzFam_eq_gOp {ρ a h κ₀ : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1) (ν : ℝ)
    {k : ℤ × ℤ} (hk : k ≠ 0) {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    WnzFam h (a - κ₀ * h) ν EB HB E1 H1 k y
      = gOp (ν, 1 / h) (a - κ₀ * h)
          (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) k y := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hHB0 := (normRj_le_weighted hh hκ hyS hHB).1
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ hyS hEB hHB0).1
  have hc1 : Continuous (embF (-EB - convF1 yS EB HB) k) :=
    (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hrBc).1).1.cont k
  have hEB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1).1
  have hHB2 := (finNorm_embF hyS0 hHB0).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2).1 hH1).1
  have hc2 : Continuous (rhsFull yS (embF EB) E1 (embF HB) H1 k) := by
    have p1 := (lemma_7_1_prod hρ hyS0 hEB2 hH1).1
    have p2 := (lemma_7_1_prod hρ hyS0 hE1 hB).1
    exact (FinNorm.sub hyS0 (FinNorm.neg p1).1 p2).cont k
  rw [wnzFam_eq]
  simp only [hk, ↓reduceIte, Pi.add_apply, gOp]
  rw [← gMode_add hc1 hc2]
  exact gMode_congr hyS0 (fun v hv => (rhs_split hρ hh hκ hyS hEB hHB hE1 hH1 k v hv).symm) hy

/-- **`g_y(α) = ω (W(y, α) - W₀(y))`**: the function `g_y` of item 4 is `ω` times the function
`W = 𝒢[-E(1 + H)]` of item 1 without its zero mode `W₀(y)`, on the segment and `𝕋²_ρ`. -/
theorem gAngle_eq_W_sub_W0 {ρ a h κ₀ : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1) (ν : ℝ)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ)
    (h2 : |α.2.im| ≤ ρ) :
    gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α
      = ((ν : ℂ) * (evalF (gOp (ν, 1 / h) (a - κ₀ * h)
            (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1)))) y α
          - gOp (ν, 1 / h) (a - κ₀ * h)
            (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y),
        ((1 / h : ℝ) : ℂ) * (evalF (gOp (ν, 1 / h) (a - κ₀ * h)
            (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1)))) y α
          - gOp (ν, 1 / h) (a - κ₀ * h)
            (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y)) := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  set W := gOp (ν, 1 / h) yS (-convF yS (embF EB + E1) (oneF + (embF HB + H1))) with hWdef
  -- `W` has finite norm
  have hEB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1).1
  have hHB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hHB).1).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hE := (FinNorm.add hyS0 hEB2 hE1).1
  have hr : FinNorm ρ yS (-convF yS (embF EB + E1) (oneF + (embF HB + H1))) :=
    (FinNorm.neg (lemma_7_1_prod hρ hyS0 hE
      (FinNorm.add hyS0 hone (FinNorm.add hyS0 hHB2 hH1).1).1).1).1
  have hW : FinNorm ρ yS W := (lemma_7_1_i hyS0 (ν, 1 / h) hr).1
  have hs := (norm_evalF_le hW hy h1 h2).1.of_norm
  -- `Σ_k (W - W₀)_k e^{ik·α} = W(y, α) - W₀(y)`
  have he : evalF (WnzFam h yS ν EB HB E1 H1) y α = evalF W y α - W 0 y := by
    unfold evalF
    rw [hs.tsum_eq_add_tsum_ite 0]
    have hc0 : cexp (I * (((0 : ℤ × ℤ).1 : ℂ) * α.1 + ((0 : ℤ × ℤ).2 : ℂ) * α.2)) = 1 := by
      simp
    rw [hc0, mul_one, add_sub_cancel_left]
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      rw [wnzFam_eq]
      simp
    · simp only [hk, ↓reduceIte]
      rw [wnzFam_eq_gOp hρ hh hκ hyS hEB hHB hE1 hH1 ν hk hy]
  rw [gAngle, he]

end Separatrix.Dynamics
