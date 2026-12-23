module

public import Separatrix.Dynamics.TwoFourier
public import Separatrix.Dynamics.Lemma73Item2
public import Separatrix.Dynamics.Lemma72Item5

/-!
# Lemma 7.3 for two angles: the determinant is exponentially small

The problem with the weak term. Lemma 7.2 (items 1–5) for two angles gives the change of
angles `𝔟_y` and the transport equation with coefficients independent of the angles. Together with
the bound of the zero mode `W₀` (item 3) and `det_hessM_le` this gives Lemma 7.3 with `N = 1`:
`|det ∂²_α 𝒟(0, 0)| ≤ C B² e^{-y_*/h}`, `y_* = a - κ₀ h`, for a solution `𝒟` of the transport
equation `(1 + E) ∂_u 𝒟 + ω · ∂_α 𝒟 = 0` on the segment `u = iy`, `|y| ≤ y_*`, bounded by `B`.

* `norm_W0_full_le_dlt`: the zero mode, `|W₀(y)| ≤ A_W h²/δ(y) + 4a ε_E` (formula (7.5));
  `norm_W0_full_le`: `|W₀(y)| ≤ A_W h/κ₀ + 4a ε_E` on the segment.
* `norm_det_jacM_le`: `|det ∂_α 𝔟₀(0)| ≤ 5/2`.
* `det_of_transport`: **Lemma 7.3 with `N = 1`** for abstract `E = E_B + E_1` and `𝒟`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Laplace
open scoped Real

/-- **The bound of the zero mode `W₀`** (Lemma 7.2, item 3) for `E = E_B + E_1`:
`|W₀(y)| ≤ A_W h²/δ(y) + 4a ε_E` on the segment, `A_W = A₀ + 20 A_E²`. -/
theorem norm_W0_full_le_dlt {ρ a h κ₀ ν AE A0 εE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hε4 : εE ≤ 1 / 16)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (a - κ₀ * h) H1) (hH1n : normR ρ (a - κ₀ * h) H1 ≤ 4 * εE)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y‖
      ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / dlt a y + 4 * a * εE := by
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨yS, hySdef⟩ : ∃ x, x = a - κ₀ * h := ⟨_, rfl⟩
  rw [← hySdef] at hEB hA hE1 hε hHB hHBn hH1 hH1n hmean hy ⊢
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hyS' : κ₀ * h ≤ a := hyS
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 (by rw [← hySdef]; exact hy)).le
  have hAE0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  have hEB' : FinNormj ρ a h 1 (a - κ₀ * h) EB := hySdef ▸ hEB
  have hHB' : FinNormj ρ a h 1 (a - κ₀ * h) HB := hySdef ▸ hHB
  have hEBw := normRj_le_weighted hh hκ0 hyS hEB'
  have hHBw := normRj_le_weighted hh hκ0 hyS hHB'
  rw [← hySdef] at hEBw hHBw
  have hEB2 := finNorm_embF hyS0 hEBw.1
  have hHB2 := finNorm_embF hyS0 hHBw.1
  have hEBn : normR ρ yS (embF EB) ≤ AE / κ₀ := by
    rw [hEB2.2]
    refine hEBw.2.trans ?_
    rw [pow_one, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hHBn2 : normR ρ yS (embF HB) ≤ 20 * (AE / κ₀) := by
    rw [hHB2.2]
    refine hHBw.2.trans ?_
    calc (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS HB ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) :=
          mul_le_mul_of_nonneg_left hHBn (by positivity)
      _ = 20 * (AE / κ₀) := by rw [pow_one]; ring
  have hAκ' : AE / κ₀ ≤ 1 / 40 := by
    rw [div_le_div_iff₀ hκ0 (by norm_num)]
    linarith
  have hweak := lemma_7_2_item_3_weak (a := a) hρ hyS0 (by rw [hySdef]; nlinarith) (ν, 1 / h)
    hEB2.1 hE1 hHB2.1 hH1 hEBn hε hHBn2 hH1n (by linarith)
  -- the families on the right-hand side
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) := by
    have h1 := prod_weighted hρ hh hκ0 hyS hEB' (hySdef ▸ hHBw.1)
    rw [← hySdef] at h1
    exact FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 h1.1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF EB) E1 (embF HB) H1) := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  have hsplit := rhs_split hρ hh hκ0 hyS hEB' hHB' (hySdef ▸ hE1) (hySdef ▸ hH1)
  rw [← hySdef] at hsplit
  have hl : lamK (ν, 1 / h) 0 = 0 := by simp [lamK]
  have hg0 : gStart 0 yS = 0 := by simp [gStart]
  have e : gOp (ν, 1 / h) yS (-convF yS (embF EB + E1) (oneF + (embF HB + H1))) 0 y
      = gMode 0 yS ((-EB - convF1 yS EB HB) 0) y
        + gMode 0 yS (rhsFull yS (embF EB) E1 (embF HB) H1 0) y := by
    have h1 := gMode_add (lam := 0) (yS := yS) (hrBc.cont 0) (hrFc.cont 0) y
    rw [← h1]
    unfold gOp
    rw [hl]
    unfold gMode
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [hg0] at hv
    have hv' : v ∈ Icc (-yS) yS :=
      ordConnected_Icc.uIcc_subset ⟨by linarith, hyS0⟩ hy hv
    rw [hsplit 0 v hv']
    simp [Pi.add_apply, embF]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h1 := lemma_7_2_item_3_zero_mode (A0 := A0) hρ hh hκ0 hyS hEB' (hySdef ▸ hA) hHB'
      (hySdef ▸ hHBn) (hySdef ▸ hmean) (hySdef ▸ hy)
    rw [← hySdef] at h1
    exact h1
  · have hG := (lemma_7_1_i hyS0 (ν, 1 / h) hrFc).1
    have h1 : gMode 0 yS (rhsFull yS (embF EB) E1 (embF HB) H1 0) y
        = gOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1) 0 y := by
      unfold gOp
      rw [hl]
    rw [h1]
    have h2 : ‖gOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1) 0 y‖
        ≤ normR ρ yS (gOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1)) := by
      have h3 := hG.summable.le_tsum 0 fun k _ =>
        mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS0 (hG.cont k))
      have h4 : kabs 0 = 0 := by simp [kabs]
      rw [h4, mul_zero, Real.exp_zero, one_mul] at h3
      exact (le_supY (hG.cont 0) hy).trans h3
    exact h2.trans hweak

/-- `|W₀(y)| ≤ A_W h/κ₀ + 4a ε_E` on the segment, where `δ(y) ≥ κ₀ h`. -/
theorem norm_W0_full_le {ρ a h κ₀ ν AE A0 εE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hε4 : εE ≤ 1 / 16)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (a - κ₀ * h) H1) (hH1n : normR ρ (a - κ₀ * h) H1 ≤ 4 * εE)
    (hA0 : 0 ≤ A0)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y‖
      ≤ (A0 + 20 * AE ^ 2) * h / κ₀ + 4 * a * εE := by
  refine (norm_W0_full_le_dlt (ν := ν) hρ hh hh4 hκ hyS hEB hA hE1 hε hAκ hε4 hHB hHBn hH1 hH1n
    hmean hy).trans (add_le_add ?_ le_rfl)
  have hκ0 : 0 < κ₀ := by linarith
  have hAW : 0 ≤ A0 + 20 * AE ^ 2 := by positivity
  calc (A0 + 20 * AE ^ 2) * h ^ 2 / dlt a y ≤ (A0 + 20 * AE ^ 2) * h ^ 2 / (κ₀ * h) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (dlt_pos_of_mem hy)
    _ = (A0 + 20 * AE ^ 2) * h / κ₀ := by field_simp

/-- `|det ∂_α 𝔟(x)| ≤ 5/2` for `𝔟 = id - g`, `‖g'(x)‖ ≤ 1/2`. -/
theorem norm_det_jacM_le {g : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ} (hg : DifferentiableAt ℂ g x)
    (hb : ‖fderiv ℂ g x‖ ≤ 1 / 2) : ‖(jacM (fun α => α - g α) x).det‖ ≤ 5 / 2 := by
  have hf : fderiv ℂ (fun α => α - g α) x = ContinuousLinearMap.id ℂ (ℂ × ℂ) - fderiv ℂ g x :=
    ((hasFDerivAt_id x).sub hg.hasFDerivAt).fderiv
  have hen : ∀ j : Fin 2, ‖e2 j‖ = 1 := by
    intro j
    fin_cases j <;> simp [e2, Prod.norm_def]
  have hv : ∀ j : Fin 2, ‖fderiv ℂ g x (e2 j)‖ ≤ 1 / 2 := fun j => by
    have := (fderiv ℂ g x).le_opNorm (e2 j)
    rw [hen j, mul_one] at this
    exact this.trans hb
  have hent : ∀ i j : Fin 2, ‖jacM (fun α => α - g α) x i j‖
      ≤ (if i = j then 1 else 0) + 1 / 2 := by
    intro i j
    have h1 := (norm_fst_le _).trans (hv j)
    have h2 := (norm_snd_le _).trans (hv j)
    unfold jacM
    rw [hf]
    simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq, Prod.fst_sub, Prod.snd_sub]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false, zero_ne_one,
        one_ne_zero, zero_add] <;>
      refine (norm_sub_le _ _).trans ?_ <;> simp [e2] <;> simp [e2] at h1 h2 <;> linarith
  rw [Matrix.det_fin_two]
  have h00 := hent 0 0
  have h01 := hent 0 1
  have h10 := hent 1 0
  have h11 := hent 1 1
  norm_num at h00 h01 h10 h11
  calc _ ≤ ‖jacM (fun α => α - g α) x 0 0‖ * ‖jacM (fun α => α - g α) x 1 1‖
        + ‖jacM (fun α => α - g α) x 0 1‖ * ‖jacM (fun α => α - g α) x 1 0‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ 3 / 2 * (3 / 2) + 1 / 2 * (1 / 2) := by gcongr
    _ = 5 / 2 := by norm_num

/-- **Lemma 7.3 with `N = 1`** for two angles. Let `E = E_B + E_1` satisfy the hypotheses of
Lemma 7.2 on the segment `|y| ≤ y_* = a - κ₀ h` with `‖E_1‖ ≤ ηh` for a small `η` (the paper has
`‖E_1‖ ≤ h²`), let `𝒟(y, α)` be differentiable on
`(-y_*, y_*) × 𝕋²_{ρ-ς}`, complex differentiable in `α`, bounded by `B`, `2π`-periodic in the fast
angle, and `(1 + E)(-i ∂_y 𝒟) + ω · ∂_α 𝒟 = 0`, `ω = (ν, 1/h)`. If `∂_α 𝒟(0, 0) = 0` and `κ₀` is
large enough and `h` small enough (the explicit conditions below), then
`|det ∂²_α 𝒟(0, 0)| ≤ 25/4 C(ρ - 3ς) B² e^{-y_*/h}`. -/
theorem det_of_transport {ρ a h κ₀ ν AE A0 εE ς B η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hη4 : η ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h < a) {EB : ℤ → ℝ → ℂ}
    {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ η * h)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8) (hρς : 4 * ς < ρ)
    (hA0 : 0 ≤ A0)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    (hκW : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) (h8a : 8 * a * η ≤ 1)
    (hν' : |ν| * (a + h) ≤ (ρ - 3 * ς) / 2)
    (hε₀ : 18 * AE * (h / a) + 4 * a * η ≤ (ρ - 3 * ς) / 16)
    (hL : (ρ - 3 * ς) / 2 + 2 ≤ (a - κ₀ * h) / h)
    {𝒟 : ℝ → ℂ × ℂ → ℂ} {L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ}
    {Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ}
    (hpde : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
      HasFDerivAt (𝒟 y) (Dα y α) α ∧
      (1 + evalF (embF EB + E1) y α) * (-I * L y α (1, 0))
        + Dα y α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0)
    (hB : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟 y α‖ ≤ B)
    (hper : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      𝒟 y (α.1, α.2 + 2 * π) = 𝒟 y α)
    (hcrit : fderiv ℂ (𝒟 0) 0 = 0) :
    ‖(hessM (𝒟 0) 0).det‖
      ≤ 25 / 4 * cDet (ρ - 3 * ς) * B ^ 2 * Real.exp (-((a - κ₀ * h) / h)) := by
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hgb, 𝔞, h𝔞, h𝔞per, hitem⟩ :=
    lemma_7_2_item_5_pde_eta (ν := ν) hρ hh hh4 hη4 hκ hyS.le hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  have hW0le := fun (y : ℝ) (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) =>
    norm_W0_full_le (ν := ν) hρ hh hh4 hκ hyS.le hEB hA hE1 hε hAκ (hεh.trans (by nlinarith))
      hHB hbB hH1 hb1 hA0 hmean hy
  obtain ⟨r, hr⟩ : ∃ r, r = ρ - 3 * ς := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  rw [← hr] at hν' hε₀ hL ⊢
  have hySp : 0 < a - κ₀ * h := by linarith
  have h0I : (0 : ℝ) ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hySp⟩
  have h0Ic := Ioo_subset_Icc_self h0I
  have ha0 : 0 < a := by nlinarith
  have hAE0 : 0 ≤ AE := by
    have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
      fun y hy => (wpow_pos hh hκ0 hy).le
    exact (normRj_nonneg hySp.le hw hEB).trans hA
  -- `X(y, β) = 𝒟(y, 𝔞_y(β))`
  have hpdeX := hitem 𝒟 (fun _ _ => 0) L Dα hpde
  have h𝔞m : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      𝔞 y β ∈ polyStrip (ρ - ς) := fun y hy β hβ' =>
    ((h𝔞 y (Ioo_subset_Icc_self hy)).1 β (hr ▸ hβ')).1
  have hXper : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      𝒟 y (𝔞 y (β.1, β.2 + 2 * π)) = 𝒟 y (𝔞 y β) := by
    intro y hy β hβ'
    have h1 := h𝔞per y (Ioo_subset_Icc_self hy) β (hr ▸ hβ') (0, 1)
    have e : β + angShift (0, 1) = (β.1, β.2 + 2 * π) := by ext <;> simp [angShift]
    have e' : 𝔞 y β + angShift (0, 1) = ((𝔞 y β).1, (𝔞 y β).2 + 2 * π) := by
      ext <;> simp [angShift]
    rw [e, e'] at h1
    rw [h1]
    exact hper y hy _ (h𝔞m y hy β hβ')
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -(a - κ₀ * h))
    (b := a - κ₀ * h)).exists_bound_of_continuousOn (f := fun y => (embF HB + H1) 0 y) (by
      have h1 : Continuous fun y => (embF HB + H1) 0 y := by
        have h2 : (fun y => (embF HB + H1) 0 y) = fun y => HB 0 y + H1 0 y := by
          funext y
          simp [embF]
        rw [h2]
        exact (hHB.cont 0).add (hH1.cont 0)
      exact h1.continuousOn)
  have h00r : (0 : ℂ × ℂ) ∈ polyStrip r := ⟨by simpa using hr0, by simpa using hr0⟩
  -- the Fourier coefficients of `X(0, β₁, ·)`
  have hfc := fun (β₁ : ℂ) (hβ₁ : |β₁.im| < r / 2) (n : ℤ) =>
    fcoeff_slow_bound (X := fun y β => 𝒟 y (𝔞 y β)) (H₀ := fun y => (embF HB + H1) 0 y)
      (W₀ := fun y => gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y)
      (yS := a - κ₀ * h) (ν := ν) (B := B) (MH := MH) hr0 hySp hh
      (fun y hy β hβ' => hB y hy _ (h𝔞m y hy β hβ')) hXper
      (fun y hy β hβ' => by
        obtain ⟨-, Xy, DX, h1, h2, h3⟩ := hpdeX y hy β (hr ▸ hβ')
        refine ⟨Xy, DX, h1, h2, ?_⟩
        rw [zero_div] at h3
        rw [← h3]
        linear_combination ((embF HB + H1) 0 y * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ))) * I_mul_I)
      (by simp [gOp, gMode, lamK, gStart])
      (fun y hy => (hpdeX y hy 0 (hr ▸ h00r)).1)
      (fun y hy => by
        refine (hW0le y (Ioo_subset_Icc_self hy)).trans ?_
        have h1 : (A0 + 20 * AE ^ 2) * h / κ₀ ≤ h / 2 := by
          rw [div_le_iff₀ hκ0]
          nlinarith
        have h2 : 4 * a * εE ≤ h / 2 := by
          calc 4 * a * εE ≤ 4 * a * (η * h) := by gcongr
            _ = (8 * a * η) * h / 2 := by ring
            _ ≤ 1 * h / 2 := by gcongr
            _ = h / 2 := by ring
        linarith)
      (fun y hy => hMH y (Ioo_subset_Icc_self hy))
      (by
        refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ν)).trans hν'
        have : 0 ≤ κ₀ * h := by positivity
        linarith) hβ₁ n
  -- `𝒟(0, ·)` and `X(0, ·)` are analytic
  have h𝒟an : AnalyticOnNhd ℂ (𝒟 0) (polyStrip (ρ - ς)) := by
    refine osgood2 (isOpen_polyStrip _) (fun α hα =>
      (hpde 0 h0I α hα).2.1.continuousAt.continuousWithinAt) (fun α hα => ?_) (fun α hα => ?_)
    · exact (hasDerivAt_dir2_fst (hpde 0 h0I α hα).2.1.differentiableAt).differentiableAt
    · exact (hasDerivAt_dir2_snd (hpde 0 h0I α hα).2.1.differentiableAt).differentiableAt
  have h𝔞0an : AnalyticOnNhd ℂ (𝔞 0) (polyStrip r) := hr ▸ (h𝔞 0 h0Ic).2.1
  have hXan : AnalyticOnNhd ℂ (fun β => 𝒟 0 (𝔞 0 β)) (polyStrip r) := fun β hβ' =>
    (h𝒟an _ (h𝔞m 0 h0I β hβ')).comp (h𝔞0an β hβ')
  -- item 2: `det ∂²𝒟₀(0) = (det ∂𝔟₀)² det ∂²X(β₀)`
  have hdlt : dlt a 0 = a := by simp [dlt]
  obtain ⟨X, hXdef⟩ : ∃ X, X = WnzFam h (a - κ₀ * h) ν EB HB E1 H1 := ⟨_, rfl⟩
  have hb0 : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X 0 α‖ ≤ 18 * AE * (h / a) + 4 * a * η := by
    intro α hα
    have := hgb 0 h0Ic α hα
    rwa [hdlt, ← hXdef] at this
  have hε₀8 : 18 * AE * (h / a) + 4 * a * η ≤ ς / 8 := by
    have e1 : h / a ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ ha0 hκ0]
      linarith
    have e2 : 18 * AE * (h / a) ≤ 18 * AE / κ₀ := by
      rw [div_eq_mul_one_div (18 * AE) κ₀]
      exact mul_le_mul_of_nonneg_left e1 (by linarith)
    linarith
  have hsep : (∀ α₂ : ℂ, |α₂.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X 0 (w, α₂)) {w : ℂ | |w.im| < ρ}) ∧
      ∀ α₁ : ℂ, |α₁.im| < ρ →
        DifferentiableOn ℂ (fun w => gAngle h ν X 0 (α₁, w)) {w : ℂ | |w.im| < ρ} := by
    have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
      fun y hy => (wpow_pos hh hκ0 hy).le
    have hHB0 := normRj_le_weighted hh hκ0 hyS.le hHB
    have hrBc := FinNormj.sub hySp.le hw (FinNormj.neg hEB).1
      (prod_weighted hρ hh hκ0 hyS.le hEB hHB0.1).1
    have hrBe := (finNorm_embF hySp.le (normRj_le_weighted hh hκ0 hyS.le hrBc).1).1
    have hEB2 := finNorm_embF hySp.le (normRj_le_weighted hh hκ0 hyS.le hEB).1
    have hHB2 := finNorm_embF hySp.le hHB0.1
    have hrFc : FinNorm ρ (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) := by
      obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hySp.le
      have hB' := (FinNorm.add hySp.le (FinNorm.add hySp.le hone hHB2.1).1 hH1).1
      exact FinNorm.sub hySp.le (FinNorm.neg (lemma_7_1_prod hρ hySp.le hEB2.1 hH1).1).1
        (lemma_7_1_prod hρ hySp.le hE1 hB').1
    obtain ⟨hXn, -, -⟩ := gOp2_nz_facts hySp.le (ν, 1 / h) hrBe hrFc
      (wnzFam_eq h (a - κ₀ * h) ν EB HB E1 H1)
    rw [hXdef]
    exact gAngle_sep (h := h) (ν := ν) hXn h0Ic
  have h0ρ : (0 : ℂ × ℂ) ∈ polyStrip (ρ - ς) := by
    have : 0 < ρ - ς := by linarith
    exact ⟨by simpa using this, by simpa using this⟩
  obtain ⟨-, hdet, hn0, hfd⟩ := lemma_7_3_item2 hς hε₀8 hρς hsep.1 hsep.2 hb0
    (𝔞 := 𝔞 0) (fun α hα h1 => by
      rw [hXdef] at h1 ⊢
      exact (h𝔞 0 h0Ic).2.2.1 α hα h1) (h𝔞 0 h0Ic).2.1 (h𝒟an 0 h0ρ) hcrit
  -- `β₀ ∈ 𝕋²_{r/8}`
  have hβ₀ : (0 : ℂ × ℂ) - gAngle h ν X 0 0 ∈ polyStrip (r / 8) := by
    have h1 := (norm_fst_le _).trans (hn0.trans hε₀)
    have h2 := (norm_snd_le _).trans (hn0.trans hε₀)
    exact ⟨lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h1) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h2) (by linarith)⟩
  have hHess := det_hessM_le (X₀ := fun β => 𝒟 0 (𝔞 0 β)) (L := (a - κ₀ * h) / h) (B := B) hr0
    hXan (fun β hβ' => hB 0 h0I _ (h𝔞m 0 h0I β hβ')) (fun β hβ' => hXper 0 h0I β hβ') hL
    (fun β₁ hβ₁ n => by
      refine (hfc β₁ hβ₁ n).trans (le_of_eq ?_)
      rw [mul_div_assoc]) hβ₀
  have hg0 : DifferentiableAt ℂ (gAngle h ν X 0) 0 :=
    (angle_analyticOnNhd hς hε₀8 hsep.1 hsep.2 hb0 0 h0ρ).differentiableAt
  have hjac := norm_det_jacM_le hg0 (hfd.trans (by
    rw [div_le_iff₀ hς]
    linarith))
  rw [hdet, norm_mul, norm_pow]
  calc ‖(jacM (fun α => α - gAngle h ν X 0 α) 0).det‖ ^ 2
        * ‖(hessM (𝒟 0 ∘ 𝔞 0) (0 - gAngle h ν X 0 0)).det‖
      ≤ (5 / 2) ^ 2 * (cDet r * B ^ 2 * Real.exp (-((a - κ₀ * h) / h))) := by
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hjac 2) hHess (norm_nonneg _)
          (by norm_num)
    _ = _ := by ring

end Separatrix.Dynamics
