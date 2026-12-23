module

public import Separatrix.Dynamics.LocalGraph

/-!
# Lemma 6.4, step 1: the local graphs of two decompositions coincide

The paper, proof of Lemma 6.4, step 1: for two decompositions
`K = 1 + z⁽¹⁾g⁽¹⁾ + V⁽¹⁾ = 1 + z⁽²⁾g⁽²⁾ + V⁽²⁾` of the same function, with `ϖ_i` and
`v_i = p - ϖ_i sin q`, the local graphs coincide in the coordinates `(q, p)` (formula (6.9)):
`Γ₁(q_*, α) + ϖ₁(0) sin q_* = Γ₂(q_*, α) + ϖ₂(0) sin q_*` for `|q_*| ≤ q₁/2`.

* `localEq_hasDerivAt_R`: the equations (5.8) give system (5.6) on the ball of radius `r`, for
  solutions continuous on `(-∞, 0]` (the version of `localEq_hasDerivAt` with radius `r`, by
  rescaling).
* `locSol_pendulum`: **the canonical solution of item 1 of Lemma 5.2 solves equation (A)**:
  `q = w₊ + w₋` and `p = v + ϖ sin q` satisfy `q' = p`, `p' = (1 + m + V) sin q`, where `ϖ' = m`.
* `lemma_6_4_step1`: **formula (6.9)** in the abstract form of `LocalAnalytic.lean` (`ϖ_i`, `V_i`
  are functions of time with `ϖ_i' = m_i` and `m₁ + V₁ = m₂ + V₂`, that is, the same
  equation (A)), for `|q_*| ≤ r/4` (the paper: `|q_*| ≤ q₁/2` with `r = 2q₁`). The proof is the
  paper's: the solution of item 1 for the first decomposition is a solution of system (5.6) of
  the second one, it stays in the ball of radius `r`, and the uniqueness of item 1
  (`pendulum_eq_Gamma`) identifies its value `v₂(0)` with `Γ₂(q_*)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology

/-- **The equations (5.8) give system (5.6)** on the ball of radius `r`: the version of
`localEq_hasDerivAt` with radius `r` and a solution continuous on `(-∞, 0]`. -/
theorem localEq_hasDerivAt_R {N : ℝ → C2 → C2} {L r : ℝ} (hr : 0 < r) (hN : LocalHypR N L r)
    {qst : ℂ} {w : ℝ → C2} (hwc : ContinuousOn w (Iic 0))
    (hwb : ∀ s ≤ 0, ‖w s‖ ≤ r * Real.exp (s / 2))
    (hw : ∀ t ≤ 0, LocalEq N qst w t) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun t => (w t).snd) (-(w t).snd + (N t (w t)).snd) t ∧
      HasDerivAt (fun t => (w t).fst) ((w t).fst + (N t (w t)).fst) t := by
  have hr0 : r ≠ 0 := hr.ne'
  -- the rescaled solution, extended by its value at `0` for `s > 0`
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : ℝ → C2, w₁ = fun s => r⁻¹ • w (min s 0) := ⟨_, rfl⟩
  have hw₁c : Continuous w₁ := by
    have hmin : Continuous fun s : ℝ => min s (0 : ℝ) := continuous_id.min continuous_const
    rw [hw₁]
    exact (hwc.comp_continuous hmin fun s => min_le_right s 0).const_smul r⁻¹
  have hw₁b : ∀ s ≤ 0, ‖w₁ s‖ ≤ Real.exp (s / 2) := by
    intro s hs
    rw [hw₁]
    simp only [min_eq_left hs]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
    exact hwb s hs
  have hNeq' : (fun s x => r⁻¹ • N s (r⁻¹⁻¹ • x)) = Nscale N r := by
    funext s x
    simp only [Nscale, inv_inv]
  have hw₁eq : ∀ s ≤ 0, LocalEq (Nscale N r) ((r⁻¹ : ℂ) * qst) w₁ s := by
    intro s hs
    have h := localEq_smul (c := r⁻¹) (inv_ne_zero hr0) (hw s hs)
    rw [hNeq', Complex.ofReal_inv] at h
    refine localEq_congr (fun x hx => ?_) hs h
    rw [hw₁]
    simp only [min_eq_left hx]
  obtain ⟨h1, h2⟩ := localEq_hasDerivAt (localHyp_Nscale hr hN) hw₁c hw₁b hw₁eq ht
  -- near `t < 0`, `w = r • w₁`
  have hrw : ∀ s < 0, w s = r • w₁ s := fun s hs => by
    rw [hw₁]
    simp only [min_eq_left hs.le, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  have hev : ∀ᶠ s in 𝓝 t, w s = r • w₁ s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact hrw s hs
  have hN₁ : N t (w t) = r • Nscale N r t (w₁ t) := by
    rw [Nscale, ← hrw t ht, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  constructor
  · have e1 : (w t).snd = (r : ℂ) * (w₁ t).snd := by rw [hrw t ht, real_smul_C2_snd]
    have e2 : (N t (w t)).snd = (r : ℂ) * (Nscale N r t (w₁ t)).snd := by
      rw [hN₁, real_smul_C2_snd]
    refine ((h1.const_mul (r : ℂ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with s hs
      rw [hs, real_smul_C2_snd]
    · linear_combination e1 - e2
  · have e1 : (w t).fst = (r : ℂ) * (w₁ t).fst := by rw [hrw t ht, real_smul_C2_fst]
    have e2 : (N t (w t)).fst = (r : ℂ) * (Nscale N r t (w₁ t)).fst := by
      rw [hN₁, real_smul_C2_fst]
    refine ((h2.const_mul (r : ℂ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with s hs
      rw [hs, real_smul_C2_fst]
    · linear_combination -e1 - e2

/-- **The canonical solution of Lemma 5.2, item 1, solves equation (A)**: for
`w = locSol (Nconc ϖ V) q_*`, the functions `q = w₊ + w₋` and `p = v + ϖ sin q` satisfy
`q' = p` and `p' = (1 + m + V) sin q` for `t < 0`, where `ϖ' = m`. -/
theorem locSol_pendulum {ϖ m Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : Continuous ϖ) (hVc : Continuous Vf) (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀)
    (hϖ₀ : ϖ₀ ≤ 1 / 2) (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) {qst : ℂ}
    (hq : ‖qst‖ ≤ r / 2) (hϖd : ∀ t, HasDerivAt ϖ (m t) t) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s => qOf (locSol (Nconc ϖ Vf) qst s))
        (vOf (locSol (Nconc ϖ Vf) qst t)
          + ϖ t * Complex.sin (qOf (locSol (Nconc ϖ Vf) qst t))) t ∧
      HasDerivAt (fun s => vOf (locSol (Nconc ϖ Vf) qst s)
          + ϖ s * Complex.sin (qOf (locSol (Nconc ϖ Vf) qst s)))
        ((1 + m t + Vf t) * Complex.sin (qOf (locSol (Nconc ϖ Vf) qst t))) t := by
  obtain ⟨hc, hb, heq, -⟩ := lemma_5_2_item1_canonical hr0 hr hϖc hVc hϖ hV hϖ₀ hsmall hq
  obtain ⟨w, hw⟩ : ∃ w, w = locSol (Nconc ϖ Vf) qst := ⟨_, rfl⟩
  rw [← hw] at hc hb heq ⊢
  have hb' : ∀ s ≤ 0, ‖w s‖ ≤ r * Real.exp (s / 2) := fun s hs =>
    (hb s hs).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  obtain ⟨h1, h2⟩ := localEq_hasDerivAt_R hr0 (localHypR_Nconc hϖc hVc hϖ hV hr hϖ₀) hc hb' heq ht
  have hNf : (Nconc ϖ Vf t (w t)).fst = (NqC ϖ t (w t) + NvC ϖ Vf t (w t)) / 2 := by
    simp only [Nconc, WithLp.toLp_fst]
  have hNs : (Nconc ϖ Vf t (w t)).snd = (NqC ϖ t (w t) - NvC ϖ Vf t (w t)) / 2 := by
    simp only [Nconc, WithLp.toLp_snd]
  have hq' : HasDerivAt (fun s => qOf (w s))
      ((w t).fst + (Nconc ϖ Vf t (w t)).fst + (-(w t).snd + (Nconc ϖ Vf t (w t)).snd)) t :=
    h2.add h1
  have hv' : HasDerivAt (fun s => vOf (w s))
      ((w t).fst + (Nconc ϖ Vf t (w t)).fst - (-(w t).snd + (Nconc ϖ Vf t (w t)).snd)) t :=
    h2.sub h1
  constructor
  · refine hq'.congr_deriv ?_
    rw [hNf, hNs]
    simp only [NqC, vOf, qOf]
    ring
  · have hsin := (Complex.hasDerivAt_sin (qOf (w t))).comp t hq'
    refine (hv'.add ((hϖd t).mul hsin)).congr_deriv ?_
    rw [hNf, hNs]
    simp only [NqC, NvC, vOf, qOf, Function.comp_apply]
    ring

/-- **Lemma 6.4, step 1 (formula (6.9))**: let two decompositions of the same equation (A) be
given by `ϖ₁, V₁` and `ϖ₂, V₂` with `ϖ_i' = m_i` and `m₁ + V₁ = m₂ + V₂`, both under the
assumptions of item 1 of Lemma 5.2 on the ball of radius `r`. Then for `|q_*| ≤ r/4` the local
graphs coincide in the coordinates `(q, p)`:
`Γ₁(q_*) + ϖ₁(0) sin q_* = Γ₂(q_*) + ϖ₂(0) sin q_*`. -/
theorem lemma_6_4_step1 {ϖ₁ ϖ₂ m₁ m₂ V₁ V₂ : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖ₁c : Continuous ϖ₁) (hϖ₂c : Continuous ϖ₂) (hV₁c : Continuous V₁)
    (hV₂c : Continuous V₂) (hϖ₁ : ∀ s, ‖ϖ₁ s‖ ≤ ϖ₀) (hϖ₂ : ∀ s, ‖ϖ₂ s‖ ≤ ϖ₀)
    (hV₁ : ∀ s, ‖V₁ s‖ ≤ v₀) (hV₂ : ∀ s, ‖V₂ s‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20)
    (hϖ₁d : ∀ t, HasDerivAt ϖ₁ (m₁ t) t) (hϖ₂d : ∀ t, HasDerivAt ϖ₂ (m₂ t) t)
    (hK : ∀ t, m₁ t + V₁ t = m₂ t + V₂ t) {qst : ℂ} (hq : ‖qst‖ ≤ r / 4) :
    GammaLoc (Nconc ϖ₁ V₁) qst + ϖ₁ 0 * Complex.sin qst
      = GammaLoc (Nconc ϖ₂ V₂) qst + ϖ₂ 0 * Complex.sin qst := by
  have hq2 : ‖qst‖ ≤ r / 2 := by linarith [norm_nonneg qst]
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ₁ 0)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV₁ 0)
  have hr2 : r ^ 2 ≤ 1 / 40 := by nlinarith
  have hϖs : ϖ₀ ≤ 1 / 180 := by nlinarith
  obtain ⟨hc, hb, heq, -⟩ := lemma_5_2_item1_canonical hr0 hr hϖ₁c hV₁c hϖ₁ hV₁ hϖ₀ hsmall hq2
  have hode := fun t (ht : t < 0) =>
    locSol_pendulum hr0 hr hϖ₁c hV₁c hϖ₁ hV₁ hϖ₀ hsmall hq2 hϖ₁d ht
  have hG : GammaLoc (Nconc ϖ₁ V₁) qst = vOf (locSol (Nconc ϖ₁ V₁) qst 0) := rfl
  obtain ⟨w, hw⟩ : ∃ w, w = locSol (Nconc ϖ₁ V₁) qst := ⟨_, rfl⟩
  rw [← hw] at hc hb heq hode hG
  have hq0 : qOf (w 0) = qst := localEq_q0 (heq 0 le_rfl)
  -- the solution stays in the ball of radius `r` in the variables of the second decomposition
  have hb2 : ∀ t ≤ 0, ‖wQP (fun s => qOf (w s))
      (fun s => vOf (w s) + ϖ₁ s * Complex.sin (qOf (w s))) ϖ₂ t‖ ≤ r * Real.exp (t / 2) := by
    intro t ht
    have h1 : ‖wQP (fun s => qOf (w s))
        (fun s => vOf (w s) + ϖ₁ s * Complex.sin (qOf (w s))) ϖ₂ t‖
        ≤ ‖qOf (w t)‖ + ‖vOf (w t) + (ϖ₁ t - ϖ₂ t) * Complex.sin (qOf (w t))‖ := by
      have h := norm_wQP_le (fun s => qOf (w s))
        (fun s => vOf (w s) + ϖ₁ s * Complex.sin (qOf (w s))) ϖ₂ t
      have e : vOf (w t) + ϖ₁ t * Complex.sin (qOf (w t)) - ϖ₂ t * Complex.sin (qOf (w t))
          = vOf (w t) + (ϖ₁ t - ϖ₂ t) * Complex.sin (qOf (w t)) := by ring
      rw [← e]
      exact h
    have hX : ‖w t‖ ≤ 3 / 8 * r * Real.exp (t / 2) := by
      have h := hb t ht
      have h' : 3 / 2 * ‖qst‖ * Real.exp (t / 2) ≤ 3 / 2 * (r / 4) * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith
    have he : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hwr : ‖w t‖ ≤ r := by nlinarith [Real.exp_pos (t / 2)]
    have hqt : ‖qOf (w t)‖ ≤ ‖w t‖ := norm_qOf_le _
    have hvt : ‖vOf (w t)‖ ≤ ‖w t‖ := norm_vOf_le _
    have hsin := norm_sin_le_of_small (hqt.trans hwr) hr
    have hdiff : ‖ϖ₁ t - ϖ₂ t‖ ≤ 2 * ϖ₀ :=
      (norm_sub_le _ _).trans (by linarith [hϖ₁ t, hϖ₂ t])
    have h3 : ‖(ϖ₁ t - ϖ₂ t) * Complex.sin (qOf (w t))‖
        ≤ 2 * ϖ₀ * ((1 + 3 * r ^ 2) * ‖qOf (w t)‖) := by
      rw [norm_mul]
      exact mul_le_mul hdiff hsin (norm_nonneg _) (by positivity)
    have hk : 2 * ϖ₀ * (1 + 3 * r ^ 2) ≤ 2 / 3 := by nlinarith
    have S2 : 2 * ϖ₀ * (1 + 3 * r ^ 2) * ‖qOf (w t)‖ ≤ 2 / 3 * ‖w t‖ :=
      mul_le_mul hk hqt (norm_nonneg _) (by norm_num)
    have h4 := norm_add_le (vOf (w t)) ((ϖ₁ t - ϖ₂ t) * Complex.sin (qOf (w t)))
    calc _ ≤ ‖qOf (w t)‖ + ‖vOf (w t) + (ϖ₁ t - ϖ₂ t) * Complex.sin (qOf (w t))‖ := h1
      _ ≤ 8 / 3 * ‖w t‖ := by linarith
      _ ≤ 8 / 3 * (3 / 8 * r * Real.exp (t / 2)) := by linarith
      _ = r * Real.exp (t / 2) := by ring
  -- the uniqueness of item 1 for the second decomposition
  have h2 : vOf (w 0) + ϖ₁ 0 * Complex.sin (qOf (w 0)) - ϖ₂ 0 * Complex.sin (qOf (w 0))
      = GammaLoc (Nconc ϖ₂ V₂) (qOf (w 0)) := by
    refine pendulum_eq_Gamma (q := fun s => qOf (w s))
      (p := fun s => vOf (w s) + ϖ₁ s * Complex.sin (qOf (w s))) (ϖ := ϖ₂) (m := m₂)
      (Vf := V₂) hr0 hr hϖ₂c hV₂c hϖ₂ hV₂ hϖ₀ hsmall
      (continuous_qOf.comp_continuousOn hc)
      ((continuous_vOf.comp_continuousOn hc).add (hϖ₁c.continuousOn.mul
        (Complex.continuous_sin.comp_continuousOn (continuous_qOf.comp_continuousOn hc))))
      (fun t ht => ⟨(hode t ht).1, ?_, hϖ₂d t⟩) hb2 (by rw [hq0]; exact hq2)
    have e : (1 : ℂ) + m₂ t + V₂ t = 1 + m₁ t + V₁ t := by linear_combination -(hK t)
    rw [e]
    exact (hode t ht).2
  rw [hq0] at h2
  rw [hG, ← h2]
  ring

end Separatrix.Dynamics
