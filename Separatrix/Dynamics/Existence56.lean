module

public import Separatrix.Dynamics.Continuation
public import Separatrix.Dynamics.Endpoint

/-!
# Lemma 5.3, item 1: the perturbed solution exists on `[-t_*, 0]`

The paper closes the proof of Lemma 5.3, item 1, "by continuity":
the condition `|ε| ≤ c₃ δ(u₀)^Λ` keeps `|δq|` small, so the perturbed solution exists on the whole
segment `[-t_*, 0]` and satisfies (5.15). Here the formal version of this argument. The
right-hand side of (5.6) is evaluated at the point cut off radially towards the background,
`|Q - q_B| ≤ 1/2`, `|W - v_B| ≤ M_v`; the cut-off system is globally Lipschitz and bounded, so it
has a solution on the whole segment (the Picard–Lindelöf theorem of Mathlib). By
`lemma_5_3_item1_gen` this solution satisfies estimate (5.18); hence it never reaches the
boundary of the cut-off, and it solves system (5.6).

* `discRetr_sub_le`: the radial retraction does not increase the distance to the center.
* `hasDerivAt_prod_fst_of`, `hasDerivAt_prod_snd_of`: the components of a derivative in `ℂ × ℂ`.
* `perturbed_exists`: **the perturbed solution exists on `[-t_*, 0]`** under the assumptions of
  `lemma_5_3_item1` (the background `(q_B, v_B)` solves (5.6) with `V = 0`), starting at
  `(q_B(-t_*), v₁)`, and it satisfies estimate (5.18).
* `lemma_5_3_item1_final`: **estimate (5.15)** from (5.18), the initial deviation `c₂ε` and
  `v₀ = c_V ε`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric
open scoped NNReal

/-- The radial retraction does not increase the distance to the center. -/
theorem discRetr_sub_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    ‖discRetr c ρ u - c‖ ≤ ‖u - c‖ := by
  have hm : 0 < max ρ ‖u - c‖ := lt_max_of_lt_left hρ
  have hs0 : 0 ≤ ρ / max ρ ‖u - c‖ := by positivity
  have hs1 : ρ / max ρ ‖u - c‖ ≤ 1 := (div_le_one hm).mpr (le_max_left _ _)
  simp only [discRetr, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
  calc ρ / max ρ ‖u - c‖ * ‖u - c‖ ≤ 1 * ‖u - c‖ :=
        mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
    _ = ‖u - c‖ := one_mul _

theorem hasDerivAt_prod_fst_of {α : ℝ → ℂ × ℂ} {α' : ℂ × ℂ} {t : ℝ} (h : HasDerivAt α α' t) :
    HasDerivAt (fun s => (α s).1) α'.1 t := by
  have := h.hasFDerivAt.fst.hasDerivAt
  simpa using this

theorem hasDerivAt_prod_snd_of {α : ℝ → ℂ × ℂ} {α' : ℂ × ℂ} {t : ℝ} (h : HasDerivAt α α' t) :
    HasDerivAt (fun s => (α s).2) α'.2 t := by
  have := h.hasFDerivAt.snd.hasDerivAt
  simpa using this

/-- **Lemma 5.3, item 1: the perturbed solution exists on `[-t_*, 0]`.** Under the assumptions of
`lemma_5_3_item1` on the background `(q_B, v_B)` (a solution of (5.6) with `V = 0`) and with
`ϖ`, `V` continuous and bounded on the whole line, system (5.6) has a solution `(q, v)` on
`[-t_*, 0]` with `q(-t_*) = q_B(-t_*)`, `v(-t_*) = v₁`, and it satisfies estimate (5.18). -/
theorem perturbed_exists {qB vB ϖ V : ℝ → ℂ} {tS δ ϖ₀ v₀ ϑ S₁ V₁ : ℝ} {CS Λ' : ℕ} {v₁ : ℂ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (htS1 : 1 ≤ δ + tS)
    (hϖc : Continuous ϖ) (hVc : Continuous V)
    (hcqB : ContinuousOn qB (Icc (-tS) 0)) (hcvB : ContinuousOn vB (Icc (-tS) 0))
    (hdqB : ∀ t ∈ Ico (-tS) 0,
      HasDerivWithinAt qB (vB t + ϖ t * Complex.sin (qB t)) (Ici t) t)
    (hdvB : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt vB (Complex.sin (qB t)
      - ϖ t * Complex.cos (qB t) * (vB t + ϖ t * Complex.sin (qB t))) (Ici t) t)
    (hϖ : ∀ t, ‖ϖ t‖ ≤ ϖ₀) (hV : ∀ t, ‖V t‖ ≤ v₀)
    (hfar : ∀ t ∈ Ico (-tS) (δ - 1), SB qB t ≤ S₁ ∧ ‖vB t‖ ≤ V₁)
    (hΛ1 : (δ + tS) * (2 * ϖ₀ * S₁)
      + (δ + tS) ^ 2 * (2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2) ≤ Λ')
    (hΛ2 : 3 * ϖ₀ * S₁ * (δ + tS) ≤ Λ') (hΛ3 : 3 * S₁ * (δ + tS) ^ 2 ≤ 2 * Λ')
    (hnear : ∀ t ∈ Ico (δ - 1) 0, SB qB t ≤ CS / (δ - t) ^ 2 ∧ ‖vB t‖ ≤ 8 / (δ - t))
    (hϑ : ϖ₀ ≤ ϑ * δ) (hϑ1 : ϑ ≤ 1) (hκ : ϑ * (18 * CS + 7 * CS ^ 2) ≤ 1)
    (hsmall : ((δ + tS) * ‖v₁ - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
      * (1 / δ) ^ (2 * CS + 1) - 2 * v₀ < 1 / 2) :
    ∃ q v : ℝ → ℂ, q (-tS) = qB (-tS) ∧ v (-tS) = v₁ ∧
      (∀ t ∈ Icc (-tS) 0, HasDerivAt q (v t + ϖ t * Complex.sin (q t)) t ∧
        HasDerivAt v ((1 + V t) * Complex.sin (q t)
          - ϖ t * Complex.cos (q t) * (v t + ϖ t * Complex.sin (q t))) t) ∧
      ∀ t ∈ Icc (-tS) 0, ‖q t - qB t‖ + (δ - t) * ‖v t - vB t‖ + 2 * v₀
        ≤ ((δ + tS) * ‖v₁ - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
          * (1 / δ) ^ (2 * CS + 1) := by
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ 0)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV 0)
  have htS : 0 ≤ tS := by linarith
  have hdt : 0 < δ + tS := by linarith
  -- the bound (5.18) and the radius of the cut-off in `v`
  obtain ⟨K₀, hK₀⟩ : ∃ K : ℝ, K = ((δ + tS) * ‖v₁ - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
      * (1 / δ) ^ (2 * CS + 1) := ⟨_, rfl⟩
  rw [← hK₀] at hsmall ⊢
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]
    exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hdt.le (norm_nonneg _))
      (by linarith)) (pow_nonneg hdt.le _)) (pow_nonneg (by positivity) _)
  obtain ⟨Mv, hMvdef⟩ : ∃ M : ℝ, M = K₀ / δ + 1 := ⟨_, rfl⟩
  have hMv0 : 0 < Mv := by
    have := div_nonneg hK₀0 hδ.le
    linarith
  -- the clamped time
  set τ : ℝ → ℝ := fun t => max (-tS) (min 0 t) with hτ
  have hτc : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτmem : ∀ t, τ t ∈ Icc (-tS) 0 := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hτid : ∀ t ∈ Icc (-tS) 0, τ t = t := fun t ht => by
    simp only [hτ, min_eq_right ht.2, max_eq_right ht.1]
  have hqBc : Continuous fun t => qB (τ t) := hcqB.comp_continuous hτc hτmem
  have hvBc : Continuous fun t => vB (τ t) := hcvB.comp_continuous hτc hτmem
  -- the bound of the background
  obtain ⟨RB, hRB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcqB.prodMk hcvB)
  have hqB : ∀ t ∈ Icc (-tS) 0, ‖qB t‖ ≤ max RB 0 := fun t ht =>
    ((norm_fst_le _).trans (hRB t ht)).trans (le_max_left _ _)
  have hvB : ∀ t ∈ Icc (-tS) 0, ‖vB t‖ ≤ max RB 0 := fun t ht =>
    ((norm_snd_le _).trans (hRB t ht)).trans (le_max_left _ _)
  obtain ⟨R', hR'⟩ : ∃ R : ℝ, R = max RB 0 + Mv + 1 := ⟨_, rfl⟩
  have hR'0 : 0 ≤ R' := by
    rw [hR']
    have := le_max_right RB 0
    linarith
  -- the cut-off and the field
  set P : ℝ → ℂ × ℂ → ℂ × ℂ := fun t y =>
    (discRetr (qB (τ t)) (1 / 2) y.1, discRetr (vB (τ t)) Mv y.2) with hP
  have hPR : ∀ t y, ‖P t y‖ ≤ R' := by
    intro t y
    have h1 := discRetr_mem (c := qB (τ t)) (by norm_num : (0 : ℝ) < 1 / 2) y.1
    have h2 := discRetr_mem (c := vB (τ t)) hMv0 y.2
    have hq := hqB (τ t) (hτmem t)
    have hv := hvB (τ t) (hτmem t)
    rw [norm_prod_le_iff]
    constructor
    · have h3 := norm_le_insert' (discRetr (qB (τ t)) (1 / 2) y.1) (qB (τ t))
      change ‖discRetr (qB (τ t)) (1 / 2) y.1‖ ≤ R'
      rw [hR']
      linarith
    · have h3 := norm_le_insert' (discRetr (vB (τ t)) Mv y.2) (vB (τ t))
      change ‖discRetr (vB (τ t)) Mv y.2‖ ≤ R'
      rw [hR']
      linarith
  have hPlip : ∀ t y z, ‖P t y - P t z‖ ≤ 2 * ‖y - z‖ := by
    intro t y z
    have hy1 := norm_fst_le (y - z)
    have hy2 := norm_snd_le (y - z)
    rw [Prod.fst_sub] at hy1
    rw [Prod.snd_sub] at hy2
    rw [norm_prod_le_iff]
    constructor
    · have h := discRetr_lip (c := qB (τ t)) (by norm_num : (0 : ℝ) < 1 / 2) y.1 z.1
      change ‖discRetr (qB (τ t)) (1 / 2) y.1 - discRetr (qB (τ t)) (1 / 2) z.1‖
        ≤ 2 * ‖y - z‖
      linarith
    · have h := discRetr_lip (c := vB (τ t)) hMv0 y.2 z.2
      change ‖discRetr (vB (τ t)) Mv y.2 - discRetr (vB (τ t)) Mv z.2‖ ≤ 2 * ‖y - z‖
      linarith
  set f : ℝ → ℂ × ℂ → ℂ × ℂ := fun t y => F56 ϖ V t (P t y) with hf
  have hMb0 : 0 ≤ M56 ϖ₀ v₀ R' := (norm_nonneg _).trans (norm_F56_le hϖ hV 0 (hPR 0 0))
  have hLb0 : 0 ≤ L56 ϖ₀ v₀ R' := by
    unfold L56
    have hS := Real.exp_pos R'
    have := mul_nonneg hϖ0 hS.le
    have h2 := mul_nonneg this (add_nonneg hR'0 this)
    have h3 := mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 + ϖ₀ * Real.exp R')
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + v₀) hS.le
    linarith
  have hfb : ∀ t y, ‖f t y‖ ≤ M56 ϖ₀ v₀ R' := fun t y => norm_F56_le hϖ hV t (hPR t y)
  set Knn : ℝ≥0 := ⟨2 * L56 ϖ₀ v₀ R', by positivity⟩ with hKnn
  have hflip : ∀ t, LipschitzWith Knn (f t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := norm_F56_sub_le hϖ hV t (hPR t y) (hPR t z)
    have h2 := mul_le_mul_of_nonneg_left (hPlip t y z) hLb0
    change ‖F56 ϖ V t (P t y) - F56 ϖ V t (P t z)‖ ≤ 2 * L56 ϖ₀ v₀ R' * ‖y - z‖
    linarith
  have hfc : ∀ y, Continuous fun t => f t y := by
    intro y
    have hP1 : Continuous fun t => discRetr (qB (τ t)) (1 / 2) y.1 :=
      continuous_discRetr hqBc continuous_const continuous_const fun _ => by norm_num
    have hP2 : Continuous fun t => discRetr (vB (τ t)) Mv y.2 :=
      continuous_discRetr hvBc continuous_const continuous_const fun _ => hMv0
    change Continuous fun t => F56 ϖ V t (discRetr (qB (τ t)) (1 / 2) y.1,
      discRetr (vB (τ t)) Mv y.2)
    unfold F56
    fun_prop
  -- the Picard–Lindelöf theorem on `[-t_* - 1, 1]`
  set Lnn : ℝ≥0 := ⟨M56 ϖ₀ v₀ R', hMb0⟩ with hLnn
  set a : ℝ≥0 := ⟨M56 ϖ₀ v₀ R' * (tS + 2), mul_nonneg hMb0 (by linarith)⟩ with ha
  have ht₀ : (-tS : ℝ) ∈ Icc (-tS - 1) 1 := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof f (⟨-tS, ht₀⟩ : Icc (-tS - 1) 1) (qB (-tS), v₁) a 0 Lnn Knn := by
    refine ⟨fun t _ => (hflip t).lipschitzOnWith, fun x _ => (hfc x).continuousOn,
      fun t _ x _ => hfb t x, ?_⟩
    have hLv : (Lnn : ℝ) = M56 ϖ₀ v₀ R' := rfl
    have hav : (a : ℝ) = M56 ϖ₀ v₀ R' * (tS + 2) := rfl
    have h0 : ((⟨-tS, ht₀⟩ : Icc (-tS - 1) 1) : ℝ) = -tS := rfl
    rw [hLv, hav, NNReal.coe_zero, sub_zero, h0]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hMb0
  obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α (-tS) = (qB (-tS), v₁) := hα0
  have hαD : ∀ t ∈ Icc (-tS) 0, HasDerivAt α (f t (α t)) t := fun t ht =>
    (hαd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  -- the components and the cut-off points
  have hqd : ∀ t ∈ Icc (-tS) 0, HasDerivAt (fun s => (α s).1)
      (discRetr (vB t) Mv (α t).2 + ϖ t * Complex.sin (discRetr (qB t) (1 / 2) (α t).1)) t := by
    intro t ht
    have h := hasDerivAt_prod_fst_of (hαD t ht)
    have e : f t (α t) = F56 ϖ V t (discRetr (qB t) (1 / 2) (α t).1,
        discRetr (vB t) Mv (α t).2) := by
      simp only [hf, hP, hτid t ht]
    rw [e] at h
    exact h
  have hvd : ∀ t ∈ Icc (-tS) 0, HasDerivAt (fun s => (α s).2)
      ((1 + V t) * Complex.sin (discRetr (qB t) (1 / 2) (α t).1)
        - ϖ t * Complex.cos (discRetr (qB t) (1 / 2) (α t).1)
          * (discRetr (vB t) Mv (α t).2
            + ϖ t * Complex.sin (discRetr (qB t) (1 / 2) (α t).1))) t := by
    intro t ht
    have h := hasDerivAt_prod_snd_of (hαD t ht)
    have e : f t (α t) = F56 ϖ V t (discRetr (qB t) (1 / 2) (α t).1,
        discRetr (vB t) Mv (α t).2) := by
      simp only [hf, hP, hτid t ht]
    rw [e] at h
    exact h
  have hcq : ContinuousOn (fun s => (α s).1) (Icc (-tS) 0) := fun t ht =>
    (hqd t ht).continuousAt.continuousWithinAt
  have hcv : ContinuousOn (fun s => (α s).2) (Icc (-tS) 0) := fun t ht =>
    (hvd t ht).continuousAt.continuousWithinAt
  have hq0 : (α (-tS)).1 = qB (-tS) := by rw [hα0']
  have hv0' : (α (-tS)).2 = v₁ := by rw [hα0']
  -- estimate (5.18) for the cut-off solution
  have hbound := lemma_5_3_item1_gen (q := fun s => (α s).1) (v := fun s => (α s).2)
    (Q := fun s => discRetr (qB s) (1 / 2) (α s).1) (W := fun s => discRetr (vB s) Mv (α s).2)
    hδ hδ1 htS1 hcqB hcvB hcq hcv hdqB hdvB
    (fun t ht => (hqd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hvd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _ _ => ⟨discRetr_mem (by norm_num) _, discRetr_sub_le (by norm_num) _⟩)
    (fun t _ => discRetr_sub_le hMv0 _) hq0 (fun t _ => hϖ t) (fun t _ => hV t) hϖ0 hv0
    hfar hΛ1 hΛ2 hΛ3 hnear hϑ hϑ1 hκ (by rw [hv0', ← hK₀]; exact hsmall)
  have hK : ∀ t ∈ Icc (-tS) 0, ‖(α t).1 - qB t‖ + (δ - t) * ‖(α t).2 - vB t‖ + 2 * v₀ ≤ K₀ := by
    intro t ht
    have h := hbound t ht
    rw [hv0', ← hK₀] at h
    exact h
  -- the cut-off is never active
  have hQq : ∀ t ∈ Icc (-tS) 0, discRetr (qB t) (1 / 2) (α t).1 = (α t).1 := by
    intro t ht
    have h := hK t ht
    have hdt' : 0 ≤ (δ - t) * ‖(α t).2 - vB t‖ :=
      mul_nonneg (by linarith [ht.2]) (norm_nonneg _)
    exact discRetr_of_mem (by norm_num) (by linarith)
  have hWv : ∀ t ∈ Icc (-tS) 0, discRetr (vB t) Mv (α t).2 = (α t).2 := by
    intro t ht
    have h := hK t ht
    have hdt' : δ ≤ δ - t := by linarith [ht.2]
    have hq' := norm_nonneg ((α t).1 - qB t)
    have hvv := norm_nonneg ((α t).2 - vB t)
    have h1 : δ * ‖(α t).2 - vB t‖ ≤ K₀ := by nlinarith
    have h2 : ‖(α t).2 - vB t‖ ≤ K₀ / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    exact discRetr_of_mem hMv0 (by rw [hMvdef]; linarith)
  refine ⟨fun s => (α s).1, fun s => (α s).2, hq0, hv0', fun t ht => ⟨?_, ?_⟩, hK⟩
  · have h := hqd t ht
    rw [hQq t ht, hWv t ht] at h
    exact h
  · have h := hvd t ht
    rw [hQq t ht, hWv t ht] at h
    exact h


/-- **Estimate (5.15)** (Lemma 5.3, item 1, final form): if estimate (5.18) holds, the initial
deviation is `|v(-t_*) - v_B(-t_*)| ≤ c₂ ε` (Lemma 5.2(2) and (5.14)) and `v₀ = c_V ε`, then with
`C₃ = ((δ + t_*) c₂ + 2c_V)(δ + t_*)^{Λ'}`: `|q - q_B| ≤ C₃ ε δ^{-Λ}` and
`|v - v_B| ≤ C₃ ε δ^{-Λ}/d(t)`, `d(t) = δ - t`. -/
theorem lemma_5_3_item1_final {qB vB q v : ℝ → ℂ} {tS δ v₀ c₂ cV ε : ℝ} {Λ' Λ : ℕ}
    (hδ : 0 < δ) (htS : 0 ≤ tS) (hε : 0 ≤ ε) (hv₀ : v₀ = cV * ε)
    (hW : ∀ t ∈ Icc (-tS) 0, ‖q t - qB t‖ + (δ - t) * ‖v t - vB t‖ + 2 * v₀
      ≤ ((δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ' * (1 / δ) ^ Λ)
    (hv : ‖v (-tS) - vB (-tS)‖ ≤ c₂ * ε) (hcV : 0 ≤ cV) :
    ∀ t ∈ Icc (-tS) 0,
      ‖q t - qB t‖ ≤ ((δ + tS) * c₂ + 2 * cV) * (δ + tS) ^ Λ' * ε * (1 / δ) ^ Λ ∧
      ‖v t - vB t‖ ≤ ((δ + tS) * c₂ + 2 * cV) * (δ + tS) ^ Λ' * ε * (1 / δ) ^ Λ / (δ - t) := by
  intro t ht
  have hdt : 0 < δ + tS := by linarith
  have hd : 0 < δ - t := by linarith [ht.2]
  have hP : 0 ≤ (δ + tS) ^ Λ' * (1 / δ) ^ Λ := mul_nonneg (pow_nonneg hdt.le _)
    (pow_nonneg (by positivity) _)
  have h1 : (δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀ ≤ ((δ + tS) * c₂ + 2 * cV) * ε := by
    rw [hv₀]
    have := mul_le_mul_of_nonneg_left hv hdt.le
    nlinarith
  have h2 := hW t ht
  have h3 : ((δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ' * (1 / δ) ^ Λ
      ≤ ((δ + tS) * c₂ + 2 * cV) * (δ + tS) ^ Λ' * ε * (1 / δ) ^ Λ := by
    have := mul_le_mul_of_nonneg_right h1 hP
    nlinarith
  have hv0 : 0 ≤ v₀ := by rw [hv₀]; positivity
  have hq := norm_nonneg (q t - qB t)
  have hvv := mul_nonneg hd.le (norm_nonneg (v t - vB t))
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hd]
  linarith

end Separatrix.Dynamics
