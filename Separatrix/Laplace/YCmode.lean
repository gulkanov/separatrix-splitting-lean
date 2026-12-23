module

public import Separatrix.Laplace.HatComplex

/-!
# The modes of `Ŷ` and `Q̂` (Section 11.3, Step 2)

The facts about the functions of Definition 1.1 used in Step 2.

* `classA_YC'`, `classA_QC'`: all the functions belong to `𝔸₂` (`𝔸_N ⊆ 𝔸₂` for `N ≥ 2`). In Steps
  2-5 only this is used, for every background whose frequencies are multiples of some `N ≥ 2`
  (`TrigPoly.Gap`).
* `hasDerivAt_intZero`: `∂_s ∫₀ˢ G = G(s)` on `Ω₂`.
* `mode_identity`: `∂_s[(n - s)² Ŷ^{[n]}_{(j)}] = Q̂^{[n]}_{(j)} + 2 (n - s) Ŷ^{[n]}_{(j)}` for
  `s ∈ Ω₂`, `s ≠ 0`, the identity obtained in the paper by differentiating (1.8), (1.9).
* `sq_mul_YC_zero`: `n² Ŷ^{[n]}_{(j)}(0) = M_n δ_{j1}` (here the zero mean of `M` is used).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology MeasureTheory Separatrix.Borel
open scoped Real Interval

/-! ## Membership in `𝔸₂` -/

theorem classA_YC' (M : TrigPoly) (hM : M.Gap) (j : ℕ) (n : ℤ) : ClassA 2 (YC M j n) := by
  obtain ⟨N, hN, hMN⟩ := hM
  exact (classA_YC (by omega) hMN j n).mono (by exact_mod_cast hN)

theorem classA_QC' (M : TrigPoly) (hM : M.Gap) (j : ℕ) (n : ℤ) : ClassA 2 (QC M j n) := by
  obtain ⟨N, hN, hMN⟩ := hM
  exact ((classA_YC_QC (by omega) hMN j).1 n).mono (by exact_mod_cast hN)

/-! ## The derivative of `∫₀ˢ` -/

/-- The derivative of a holomorphic integral over `[0, 1]` depending on a parameter (the proof of
`differentiableOn_integral_param`). -/
theorem hasDerivAt_integral_param {U : Set ℂ} (hU : IsOpen U) {Φ Φ' : ℂ → ℝ → ℂ}
    (hd : ∀ s ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun w => Φ w τ) (Φ' s τ) s)
    (hc : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (U ×ˢ Icc 0 1))
    (hc' : ContinuousOn (fun p : ℂ × ℝ => Φ' p.1 p.2) (U ×ˢ Icc 0 1)) {s₀ : ℂ} (hs₀ : s₀ ∈ U) :
    HasDerivAt (fun s => ∫ τ in (0 : ℝ)..1, Φ s τ) (∫ τ in (0 : ℝ)..1, Φ' s₀ τ) s₀ := by
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  have hKU : Metric.closedBall s₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ U ×ˢ Icc 0 1 :=
    prod_mono ((Metric.closedBall_subset_ball (by linarith)).trans hr) le_rfl
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s₀ (r / 2)).prod
    isCompact_Icc).exists_bound_of_continuousOn (hc'.mono hKU)
  have hslice : ∀ x ∈ U, ContinuousOn (fun τ => Φ x τ) (Icc (0 : ℝ) 1) := fun x hx =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hx, hτ⟩
  have hslice' : ∀ x ∈ U, ContinuousOn (fun τ => Φ' x τ) (Icc (0 : ℝ) 1) := fun x hx =>
    hc'.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hx, hτ⟩
  have hIoc : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := Φ) (F' := Φ') (x₀ := s₀)
    (bound := fun _ => B) (s := Metric.ball s₀ (r / 2)) (Metric.ball_mem_nhds s₀ (by linarith))
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
      fun x hx => by
        rw [hIoc]
        exact ((hslice x (hr hx)).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc)
    ((hslice s₀ hs₀).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [hIoc]
      exact ((hslice' s₀ hs₀).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [hIoc] at ht
      exact hB (x, t) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [hIoc] at ht
      exact hd x (hr (Metric.ball_subset_ball (by linarith) hx)) t (Ioc_subset_Icc_self ht))
  exact key.2

/-- **`∂_s ∫₀ˢ G = G(s)`** for `G` holomorphic on `Ω₂`. -/
theorem hasDerivAt_intZero {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Omega 2)) {s : ℂ}
    (hs : s ∈ Omega 2) : HasDerivAt (intZero G) (G s) s := by
  have hU := isOpen_Omega 2
  have hcG : ContinuousOn G (Omega 2) := hG.continuousOn
  have hdG : ContinuousOn (deriv G) (Omega 2) := (hG.deriv hU).continuousOn
  have hmaps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (Omega 2 ×ˢ Icc 0 1) (Omega 2) :=
    fun p hp => ofReal_mul_mem_Omega two_pos hp.1 hp.2
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (τ : ℂ) * s ∈ Omega 2 := fun τ hτ =>
    ofReal_mul_mem_Omega two_pos hs hτ
  have hdiff : ∀ w ∈ Omega 2, ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun w => G ((τ : ℂ) * w))
      ((τ : ℂ) * deriv G ((τ : ℂ) * w)) w := by
    intro w hw τ hτ
    have h1 : HasDerivAt (fun w : ℂ => (τ : ℂ) * w) (τ : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (τ : ℂ)
    have h2 : HasDerivAt G (deriv G (τ * w)) (τ * w) :=
      ((hG _ (ofReal_mul_mem_Omega two_pos hw hτ)).differentiableAt
        (hU.mem_nhds (ofReal_mul_mem_Omega two_pos hw hτ))).hasDerivAt
    have h3 : HasDerivAt (fun w => G ((τ : ℂ) * w)) (deriv G ((τ : ℂ) * w) * τ) w := h2.comp w h1
    exact h3.congr_deriv (mul_comm _ _)
  have hJ := hasDerivAt_integral_param hU (Φ := fun w τ => G ((τ : ℂ) * w))
    (Φ' := fun w τ => (τ : ℂ) * deriv G ((τ : ℂ) * w)) hdiff
    (hcG.comp continuous_ofReal_mul.continuousOn hmaps)
    (((continuous_ofReal.comp continuous_snd).continuousOn).mul
      (hdG.comp continuous_ofReal_mul.continuousOn hmaps)) hs
  have hprod := (hasDerivAt_id s).mul hJ
  have hval : 1 * (∫ τ in (0 : ℝ)..1, G ((τ : ℂ) * s))
      + s * ∫ τ in (0 : ℝ)..1, (τ : ℂ) * deriv G ((τ : ℂ) * s) = G s := by
    -- `∫₀¹ ∂_τ [τ G(τ s)] dτ = G(s)`
    have hcont1 : ContinuousOn (fun τ : ℝ => G ((τ : ℂ) * s)) (Icc 0 1) :=
      hcG.comp (continuous_ofReal.mul continuous_const).continuousOn hseg
    have hcont2 : ContinuousOn (fun τ : ℝ => (τ : ℂ) * deriv G ((τ : ℂ) * s)) (Icc 0 1) :=
      continuous_ofReal.continuousOn.mul
        (hdG.comp (continuous_ofReal.mul continuous_const).continuousOn hseg)
    have hi1 : IntervalIntegrable (fun τ : ℝ => G ((τ : ℂ) * s)) volume 0 1 :=
      hcont1.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun τ : ℝ => (τ : ℂ) * deriv G ((τ : ℂ) * s)) volume 0 1 :=
      hcont2.intervalIntegrable_of_Icc zero_le_one
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => (τ : ℂ) * G ((τ : ℂ) * s))
        (G ((τ : ℂ) * s) + s * ((τ : ℂ) * deriv G ((τ : ℂ) * s))) τ := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have hτs := hseg τ hτ
      have h1 : HasDerivAt G (deriv G ((τ : ℂ) * s)) ((τ : ℂ) * s) :=
        ((hG _ hτs).differentiableAt (hU.mem_nhds hτs)).hasDerivAt
      have hm : HasDerivAt (fun z : ℂ => z * s) s (τ : ℂ) := hasDerivAt_mul_const s
      have hg : HasDerivAt (fun z : ℂ => G (z * s)) (deriv G ((τ : ℂ) * s) * s) (τ : ℂ) :=
        h1.comp (τ : ℂ) hm
      have hofr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 τ := by
        have h := (hasDerivAt_id τ).ofReal_comp
        rwa [ofReal_one] at h
      have h3 : HasDerivAt (fun y : ℝ => (y : ℂ) * G ((y : ℂ) * s))
          (1 * G ((τ : ℂ) * s) + (τ : ℂ) * (deriv G ((τ : ℂ) * s) * s)) τ :=
        hofr.mul hg.comp_ofReal
      exact h3.congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun τ : ℝ => G ((τ : ℂ) * s) + s * ((τ : ℂ) * deriv G ((τ : ℂ) * s))) volume 0 1 :=
      hi1.add (hi2.const_mul s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_add hi1 (hi2.const_mul s),
      intervalIntegral.integral_const_mul] at hftc
    rw [one_mul, hftc]
    simp
  have he : intZero G = fun w => id w * ∫ τ in (0 : ℝ)..1, G ((τ : ℂ) * w) := rfl
  rw [he, ← hval]
  exact hprod

/-! ## The mode identity -/

/-- `∫₀¹ τ³ q(τ s) dτ = s^{-4} ∫₀ˢ t² Q(t) dt` for `q = dslope Q 0`, `Q(0) = 0`, `s ≠ 0`. -/
theorem avg_dslope_eq' {Q : ℂ → ℂ} (hQ0 : Q 0 = 0) {s : ℂ} (hs : s ≠ 0) :
    avg 3 (dslope Q 0) s = intZero (fun t => t ^ 2 * Q t) s / s ^ 4 := by
  have h1 : avg 3 (dslope Q 0) s = ∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ 2 * Q ((τ : ℂ) * s) / s := by
    rw [avg]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ0 : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.1.ne'
    have hne : (τ : ℂ) * s ≠ 0 := mul_ne_zero hτ0 hs
    rw [dslope_of_ne _ hne, slope_def_field, hQ0, sub_zero, sub_zero]
    field_simp
  have hc : ∫ τ in (0 : ℝ)..1, ((τ : ℂ) * s) ^ 2 * Q ((τ : ℂ) * s)
      = ∫ τ in (0 : ℝ)..1, s ^ 2 * ((τ : ℂ) ^ 2 * Q ((τ : ℂ) * s)) :=
    intervalIntegral.integral_congr fun τ _ => by ring
  have h2 : intZero (fun t => t ^ 2 * Q t) s
      = s ^ 3 * ∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ 2 * Q ((τ : ℂ) * s) := by
    simp only [intZero]
    rw [hc, intervalIntegral.integral_const_mul]
    ring
  rw [h1, h2, intervalIntegral.integral_div]
  generalize (∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ 2 * Q ((τ : ℂ) * s)) = J
  field_simp

theorem hasDerivAt_sub_sq (c s : ℂ) :
    HasDerivAt (fun w => (c - w) ^ 2) (2 * (c - s) * (-1)) s := by
  have h1 : HasDerivAt (fun w : ℂ => c - w) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub c
  have h2 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * (c - s)) (c - s) := by
    simpa using hasDerivAt_pow 2 (c - s)
  exact h2.comp s h1

theorem sq_mul_div_pow_four (a b : ℂ) : a ^ 2 * (b / a ^ 4) = b / a ^ 2 := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · field_simp

theorem int_sub_ne_zero_of_mem_Omega {n : ℤ} (h2 : (2 : ℝ) ≤ |(n : ℝ)|) {s : ℂ}
    (hs : s ∈ Omega 2) : (n : ℂ) - s ≠ 0 := by
  intro h
  have hns : s = (n : ℂ) := (sub_eq_zero.mp h).symm
  have hre := hs (by rw [hns]; simp)
  rw [hns] at hre
  simp only [intCast_re] at hre
  linarith

/-- **The mode identity** `∂_s[(n - s)² Ŷ] - 2 (n - s) Ŷ = Q̂` (Step 2 of Section 11.3), for
`s ∈ Ω₂`, `s ≠ 0`. -/
theorem mode_identity (M : TrigPoly) (hM : M.Gap) (j : ℕ) (n : ℤ) {s : ℂ}
    (hs : s ∈ Omega 2) (hs0 : s ≠ 0) :
    HasDerivAt (fun s => ((n : ℂ) - s) ^ 2 * YC M j n s)
      (QC M j n s + 2 * ((n : ℂ) - s) * YC M j n s) s := by
  have hQA := classA_QC' M hM j n
  obtain ⟨N, hN, hMN⟩ := hM
  by_cases hn : (N : ℤ) ∣ n
  swap
  · obtain ⟨hQ, hY⟩ := YC_QC_eq_zero_of_not_dvd hMN j hn
    have hf : (fun s => ((n : ℂ) - s) ^ 2 * YC M j n s) = fun _ => 0 := by
      funext s
      rw [hY s, mul_zero]
    rw [hf, hQ s, hY s]
    simpa using hasDerivAt_const s (0 : ℂ)
  have hne : n ≠ 0 → (2 : ℝ) ≤ |(n : ℝ)| := fun h0 =>
    le_trans (by exact_mod_cast hN) (le_abs_of_dvd hn h0)
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · -- `j = 0`
      have hY : ∀ s, YC M 0 n s = 0 := fun s => by
        rw [YC]
        simp
      have hQ : QC M 0 n s = 0 := by
        rw [QC_eq']
        simp
      have hf : (fun s => ((n : ℂ) - s) ^ 2 * YC M 0 n s) = fun _ => 0 := by
        funext s
        rw [hY s, mul_zero]
      rw [hf, hQ, hY s]
      simpa using hasDerivAt_const s (0 : ℂ)
    · -- `j = 1`
      have hQ : QC M 1 n s = 0 := by
        rw [QC_eq', show Finset.Ioo 0 1 = (∅ : Finset ℕ) by decide]
        simp
      by_cases hn0 : n = 0
      · have hY : ∀ s, YC M 1 n s = 0 := fun s => by
          rw [YC]
          simp [hn0]
        have hf : (fun s => ((n : ℂ) - s) ^ 2 * YC M 1 n s) = fun _ => 0 := by
          funext s
          rw [hY s, mul_zero]
        rw [hf, hQ, hY s]
        simpa using hasDerivAt_const s (0 : ℂ)
      · set c : ℂ := (n : ℂ) ^ 2 * (M.coeff n : ℂ)
        have hY : ∀ s, YC M 1 n s = c / ((n : ℂ) - s) ^ 4 := fun s => by
          rw [YC]
          simp [hn0, c]
        have hf : (fun s => ((n : ℂ) - s) ^ 2 * YC M 1 n s)
            = fun s => c / ((n : ℂ) - s) ^ 2 := by
          funext s
          rw [hY s, sq_mul_div_pow_four]
        have hns := int_sub_ne_zero_of_mem_Omega (hne hn0) hs
        have hd : HasDerivAt (fun s => ((n : ℂ) - s) ^ 2) (2 * ((n : ℂ) - s) * (-1)) s :=
          hasDerivAt_sub_sq (n : ℂ) s
        have h := (hasDerivAt_const s c).div hd (pow_ne_zero 2 hns)
        rw [hf, hQ, hY s]
        convert h using 1
        field_simp
        ring
  · -- `j ≥ 2`
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    by_cases hn0 : n = 0
    · -- `n = 0`: `Ŷ = s^{-4} ∫₀ˢ t² Q̂`
      subst hn0
      have hG : DifferentiableOn ℂ (fun t => t ^ 2 * QC M j 0 t) (Omega 2) :=
        (hQA.pow_mul 2).diff
      have hI := hasDerivAt_intZero hG hs
      generalize hIdef : intZero (fun t => t ^ 2 * QC M j 0 t) = I at hI
      have hY : ∀ w, w ≠ 0 → YC M j 0 w = I w / w ^ 4 := fun w hw => by
        rw [YC, ← hIdef]
        simp only [hj0, hj1, ↓reduceIte]
        exact avg_dslope_eq' (QC_zero M j 0) hw
      have hev : (fun w => (((0 : ℤ) : ℂ) - w) ^ 2 * YC M j 0 w) =ᶠ[𝓝 s]
          fun w => I w / w ^ 2 := by
        filter_upwards [isOpen_ne.mem_nhds hs0] with w hw
        rw [hY w hw]
        push_cast
        rw [show (0 - w) ^ 2 = w ^ 2 by ring]
        exact sq_mul_div_pow_four w (I w)
      have hd2 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h := hI.div hd2 (pow_ne_zero 2 hs0)
      refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hY s hs0]
      push_cast
      field_simp
      ring
    · -- `n ≠ 0`: `Ŷ = (n - s)^{-4} ∫₀ˢ (n - t)² Q̂`
      have hns := int_sub_ne_zero_of_mem_Omega (hne hn0) hs
      have hG : DifferentiableOn ℂ (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) (Omega 2) := by
        have h := (hQA.sub_mul (n : ℂ)).sub_mul (n : ℂ)
        have e : (fun t => ((n : ℂ) - t) * (((n : ℂ) - t) * QC M j n t))
            = fun t => ((n : ℂ) - t) ^ 2 * QC M j n t := by
          funext t
          ring
        rw [e] at h
        exact h.diff
      have hI := hasDerivAt_intZero hG hs
      generalize hIdef : intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) = I at hI
      have hY : ∀ w, YC M j n w = I w / ((n : ℂ) - w) ^ 4 := fun w => by
        rw [YC, ← hIdef]
        simp only [hj0, hj1, hn0, ↓reduceIte]
      have hf : (fun w => ((n : ℂ) - w) ^ 2 * YC M j n w) = fun w => I w / ((n : ℂ) - w) ^ 2 := by
        funext w
        rw [hY w, sq_mul_div_pow_four]
      have hd : HasDerivAt (fun w => ((n : ℂ) - w) ^ 2) (2 * ((n : ℂ) - s) * (-1)) s :=
        hasDerivAt_sub_sq (n : ℂ) s
      have h := hI.div hd (pow_ne_zero 2 hns)
      rw [hf, hY s]
      convert h using 1
      field_simp
      ring

/-- **`n² Ŷ^{[n]}_{(j)}(0) = M_n δ_{j1}`.** -/
theorem sq_mul_YC_zero (M : TrigPoly) (hM0 : M.MeanZero) (j : ℕ) (n : ℤ) :
    ((n : ℂ) - 0) ^ 2 * YC M j n 0 = if j = 1 then (M.coeff n : ℂ) else 0 := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [YC]
      simp
    · by_cases hn0 : n = 0
      · subst hn0
        have h0 : M.coeff 0 = 0 := hM0
        rw [YC]
        simp [h0]
      · rw [YC]
        have hn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        simp only [one_ne_zero, ↓reduceIte, hn0, sub_zero]
        field_simp
  · have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    by_cases hn0 : n = 0
    · subst hn0
      simp [hj1]
    · rw [YC]
      simp [hj0, hj1, hn0, intZero]

end Separatrix.Laplace
