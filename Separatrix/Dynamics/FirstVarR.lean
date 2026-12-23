module

public import Separatrix.Dynamics.ProfileZR

/-!
# The derivative in the amplitude of the weak part is the first variation

Auxiliary results for Lemma 9.2, item 2. For the background `zM` and the weak part `rp` the
derivative `T_r = ∂_r T|_{r = 0}` of the solution satisfies the linear equation of
`Dynamics/ProfileZR.lean`; it is integrated along the background label trajectory
`(W(0, θ, z)(t), θ + t/h)`, `t ≤ 0`.

* `label_mem_D`: the trajectory stays in `D^loc ∪ D^out`.
* `Jp`: `J_p(θ) = ∫_{-∞}^0 p(θ + t/h) (1 - cos q⁰(W(0, θ, z)(t))) dt`; `Jp_eq_sum`: it is
  `Σ_ℓ p̂_ℓ 𝒫^u_{0, ℓ}(0, 0, θ)`, `𝒫^u` the function of Section 9.
* `Tr_eq_Jp`: **`T_r(0, θ) - T_r(0, 0) = J_p(θ) - J_p(0)`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `a = π/2 > 3/2`. -/
theorem three_half_lt_aSing : 3 / 2 < aSing := by
  unfold aSing
  linarith [Real.pi_gt_three]

section

variable {M p : TrigPoly} {R₀ σ ϱ₁ tS κ h κ₁ Cw : ℝ} {W : ℂ × ℂ × ℂ → ℝ → ℂ}

/-- The background label trajectory with the label `u = 0` stays in `D^loc ∪ D^out`. -/
theorem label_mem_D (hW : IsLabelFam M R₀ σ ϱ₁ tS κ h W) (h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h)
    (hκ₁ : κ₁ * h ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ ≤ R₀) {θ : ℂ} (hθ : θ ∈ strip σ) {t : ℝ}
    (ht : t ≤ 0) : W (0, θ, z) t ∈ Dloc ϱ₁ ∪ Dout (tS + 1) κ₁ h := by
  obtain ⟨-, -, -, hre, htb⟩ := hW.1 0 h0U θ hθ z hz
  rcases le_or_gt t (-tS) with h1 | h1
  · left
    change (W (0, θ, z) t).re < -ϱ₁
    linarith [hre t h1]
  · right
    have h2 : ‖W (0, θ, z) t - 0 - t‖ ≤ 1 / 20 :=
      (htb t ⟨h1.le, ht⟩).trans (min_le_right _ _)
    rw [sub_zero] at h2
    have h3 := (Complex.abs_re_le_norm _).trans h2
    have h4 := (Complex.abs_im_le_norm _).trans h2
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h4
    obtain ⟨h5, h6⟩ := abs_le.mp h3
    have ha := three_half_lt_aSing
    exact ⟨by linarith, by linarith⟩

/-- `J_p(θ) = ∫_{-∞}^0 p(θ + t/h) (1 - cos q⁰(W(0, θ, z)(t))) dt`. -/
def Jp (p : TrigPoly) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (h : ℝ) (z θ : ℂ) : ℂ :=
  ∫ t in Iic (0 : ℝ), p.evalC (θ + t / h) * (1 - cosq0 (W (0, θ, z) t))

/-- The integrand of `𝒫^u_{0, ℓ}(0, 0, θ)` is integrable. -/
theorem integrableOn_Pu (hW : IsLabelFam M R₀ σ ϱ₁ tS κ h W) (h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h)
    (hϱ₁ : 0 < ϱ₁) (htS0 : 0 ≤ tS) {z : ℂ} (hz : ‖z‖ ≤ R₀) {θ : ℂ}
    (hθ : θ ∈ strip σ) (ℓ : ℤ) :
    IntegrableOn (fun t : ℝ => cexp (ℓ * (θ + t / h) * I) * (1 - cosq0 (W (0, θ, z) t)))
      (Iic 0) := by
  obtain ⟨-, hder, hψ, hre, -⟩ := hW.1 0 h0U θ hθ z hz
  have hδ : 0 < dltU 0 := by
    have : dltU 0 = aSing := by simp [dltU]
    rw [this]
    linarith [three_half_lt_aSing]
  have hσ0 : |((0 : ℂ)).im| ≤ σ := by
    rw [Complex.zero_im, abs_zero]
    exact (abs_nonneg _).trans (le_of_lt hθ)
  have e : ∀ t : ℝ, cexp (ℓ * (θ + t / h) * I)
      = cexp (I * (((0 : ℤ) : ℂ) * (0 + 0 * t) + ℓ * (θ + t / h))) := by
    intro t
    congr 1
    push_cast
    ring
  have hG := integrableOn_step1_majorant (A := Real.exp ((|((0 : ℤ) : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4)
      * (8 * (aSing + tS)) ^ 2 / 2)
    (B := 25 / 2 * Real.exp ((|((0 : ℤ) : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4)) hδ htS0
  refine Integrable.mono' hG ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Iic
    have ht0 : t ≤ 0 := ht
    have hc : Complex.cosh (W (0, θ, z) t) ≠ 0 := by
      have h1 := label_mem_D (κ₁ := 0) hW h0U (by rw [zero_mul]; norm_num) hz hθ ht0
      exact cosh_ne_zero_of_D (κ := 0) (h := h) hϱ₁.le (by simp) h1
    have h2 : ContinuousAt (fun t => cosq0 (W (0, θ, z) t)) t :=
      (differentiableAt_cosq0 hc).continuousAt.comp (hder t ht0).continuousAt
    have h3 : ContinuousAt (fun t : ℝ => cexp (ℓ * (θ + t / h) * I)) t := by fun_prop
    exact (h3.mul (continuousAt_const.sub h2)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    rw [e t]
    exact step1_integrand_le (ν₁ := 0) 0 ℓ (h := h) hσ0 (le_of_lt hθ) (by simp) (by simp) hϱ₁ rfl
      hψ hre hδ ht

/-- `J_p(θ) = Σ_ℓ p̂_ℓ 𝒫^u_{0, ℓ}(0, 0, θ)`, and its integrand is integrable. -/
theorem Jp_eq_sum (p : TrigPoly) (hW : IsLabelFam M R₀ σ ϱ₁ tS κ h W)
    (h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h) (hϱ₁ : 0 < ϱ₁) (htS0 : 0 ≤ tS) {z : ℂ}
    (hz : ‖z‖ ≤ R₀) {θ : ℂ} (hθ : θ ∈ strip σ) :
    IntegrableOn (fun t : ℝ => p.evalC (θ + t / h) * (1 - cosq0 (W (0, θ, z) t))) (Iic 0) ∧
      Jp p W h z θ = ∑ ℓ ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff ℓ : ℂ) * Pu_fun W 0 ℓ 0 h z (0, 0, θ) := by
  have hint := fun ℓ : ℤ => integrableOn_Pu hW h0U hϱ₁ htS0 hz hθ ℓ
  have e : ∀ t : ℝ, p.evalC (θ + t / h) * (1 - cosq0 (W (0, θ, z) t))
      = ∑ ℓ ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, (p.coeff ℓ : ℂ)
        * (cexp (ℓ * (θ + t / h) * I) * (1 - cosq0 (W (0, θ, z) t))) := by
    intro t
    unfold TrigPoly.evalC
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  constructor
  · refine (integrable_finsetSum (Finset.Icc (-(p.deg : ℤ)) p.deg)
      fun ℓ _ => (hint ℓ).const_mul (p.coeff ℓ : ℂ)).congr (Eventually.of_forall fun t => ?_)
    exact (e t).symm
  · unfold Jp
    simp_rw [e]
    rw [integral_finsetSum _ fun ℓ _ => (hint ℓ).const_mul (p.coeff ℓ : ℂ)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [integral_const_mul]
    congr 1
    unfold Pu_fun
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    congr 2
    push_cast
    ring

/-- The derivative of `T_r` along the background label trajectory is
`p(θ + t/h) (1 - cos q⁰(W(t)))`. -/
theorem hasDerivAt_Tr_label (H : ZRFacts M p R₀ σ ϱ₁ (tS + 1) κ₁ Cw h) (hϱ₁ : 0 < ϱ₁)
    (hκ₁0 : 0 ≤ κ₁ * h) (hκ₁ : κ₁ * h ≤ 1 / 2) (hW : IsLabelFam M R₀ σ ϱ₁ tS κ h W)
    (h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h) {z : ℂ} (hz : ‖z‖ ≤ R₀) {θ : ℂ} (hθ : θ ∈ strip σ) {t : ℝ}
    (ht : t ≤ 0) :
    HasDerivAt (fun s : ℝ => Tr M p h z (W (0, θ, z) s, θ + s / h, 0))
      (p.evalC (θ + t / h) * (1 - cosq0 (W (0, θ, z) t))) t := by
  have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have hθt : θ + (t : ℂ) / h ∈ strip σ := by
    change |(θ + (t : ℂ) / h).im| < σ
    rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
    exact hθ
  have hD := label_mem_D (κ₁ := κ₁) hW h0U hκ₁ hz hθ ht
  have hder := (hW.1 0 h0U θ hθ z hz).2.1 t ht
  have h1 : AnalyticAt ℂ (Tr M p h z) (W (0, θ, z) t, θ + t / h, 0) :=
    analyticAt_dirD (H.analytic_ur hzb (W (0, θ, z) t, θ + t / h, 0)
      ⟨hD, hθt, mem_ball_self one_pos⟩) (0, 0, 1)
  have hcurve : HasDerivAt (fun s : ℝ => ((W (0, θ, z) s, θ + s / h, 0) : ℂ × ℂ × ℂ))
      (1 + Eu (TSol M h) (W (0, θ, z) t) (θ + t / h) z, 1 / (h : ℂ), 0) t :=
    hder.prodMk ((((hasDerivAt_id (t : ℂ)).comp_ofReal.div_const (h : ℂ)).const_add θ).prodMk
      (hasDerivAt_const _ _))
  have h2 := (h1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcurve
  refine h2.congr_deriv ?_
  have h3 := (Tr_transport H hϱ₁.le hκ₁0 hzb hD hθt).1
  have e : ((1 + Eu (TSol M h) (W (0, θ, z) t) (θ + t / h) z, 1 / (h : ℂ), 0) : ℂ × ℂ × ℂ)
      = (1 + Eu (TSol M h) (W (0, θ, z) t) (θ + t / h) z) • ((1 : ℂ), (0 : ℂ), (0 : ℂ))
        + (1 / (h : ℂ)) • ((0 : ℂ), (1 : ℂ), (0 : ℂ)) := by
    ext <;> simp
  rw [ContinuousLinearMap.coe_restrictScalars', e, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  refine h3.trans ?_
  unfold cosq0
  ring

/-- **`T_r` on the section `u = 0` is the first variation**:
`T_r(0, θ) - T_r(0, 0) = J_p(θ) - J_p(0)`. -/
theorem Tr_eq_Jp (H : ZRFacts M p R₀ σ ϱ₁ (tS + 1) κ₁ Cw h) (hh : 0 < h) (hCw : 0 ≤ Cw)
    (hϱ₁ : 0 < ϱ₁) (htS0 : 0 ≤ tS) (hκ₁0 : 0 ≤ κ₁ * h) (hκ₁ : κ₁ * h ≤ 1 / 2)
    (hW : IsLabelFam M R₀ σ ϱ₁ tS κ h W) (h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h)
    {z : ℂ} (hz : ‖z‖ ≤ R₀)
    (hE : ∀ θ ∈ strip σ, ∀ t ≤ (0 : ℝ),
      ‖Eu (TSol M h) (W (0, θ, z) t) (θ + t / h) z‖ ≤ 1 / 10)
    (hEloc : ∀ u ∈ Dloc ϱ₁, ∀ θ ∈ strip σ, ‖Eu (TSol M h) u θ z‖ ≤ 1 / 10)
    {θ : ℂ} (hθ : θ ∈ strip σ) :
    Tr M p h z (0, θ, 0) - Tr M p h z (0, 0, 0) = Jp p W h z θ - Jp p W h z 0 := by
  have hσ : 0 < σ := lt_of_le_of_lt (abs_nonneg θ.im) hθ
  have h0θ : (0 : ℂ) ∈ strip σ := by
    change |((0 : ℂ)).im| < σ
    simpa using hσ
  have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have him : ∀ (ϑ : ℂ) (t : ℝ), ϑ ∈ strip σ → ϑ + (t : ℂ) / h ∈ strip σ := by
    intro ϑ t hϑ
    change |(ϑ + (t : ℂ) / h).im| < σ
    rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
    exact hϑ
  have hint := fun (ϑ : ℂ) (hϑ : ϑ ∈ strip σ) =>
    (Jp_eq_sum p hW h0U hϱ₁ htS0 hz hϑ).1
  have hftc : ∀ ϑ ∈ strip σ, ∀ L : ℝ, 0 ≤ L →
      Tr M p h z (0, ϑ, 0) - Tr M p h z (W (0, ϑ, z) (-L), ϑ + ((-L : ℝ) : ℂ) / h, 0)
        = ∫ t in (-L)..0, p.evalC (ϑ + t / h) * (1 - cosq0 (W (0, ϑ, z) t)) := by
    intro ϑ hϑ L hL
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := 0)
      (fun t ht => hasDerivAt_Tr_label H hϱ₁ hκ₁0 hκ₁ hW h0U hz hϑ (by
        rw [uIcc_of_le (by linarith)] at ht
        exact ht.2)) (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (hint ϑ hϑ).mono_set Ioc_subset_Iic_self)
    rw [h1, (hW.1 0 h0U ϑ hϑ z hz).1, Complex.ofReal_zero, zero_div, add_zero]
  -- the size of the trajectory
  have hsize : ∀ ϑ ∈ strip σ, ∀ L : ℝ, 0 ≤ L → ‖W (0, ϑ, z) (-L)‖ ≤ 11 / 10 * L := by
    intro ϑ hϑ L hL
    obtain ⟨hW0, hder, -⟩ := hW.1 0 h0U ϑ hϑ z hz
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := W (0, ϑ, z))
      (s := Iic (0 : ℝ)) (C := 11 / 10) (fun t ht => (hder t ht).hasDerivWithinAt)
      (fun t ht => (norm_add_le _ _).trans (by
        rw [norm_one]
        linarith [hE ϑ hϑ t ht])) (convex_Iic 0) (x := 0) (y := -L)
      (by simp) (by simpa using hL)
    rw [hW0, sub_zero, sub_zero, norm_neg, Real.norm_of_nonneg hL] at h1
    exact h1
  -- the constants
  obtain ⟨G, hG⟩ : ∃ G, G = gNorm p σ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ gNorm_nonneg p σ
  obtain ⟨A, hA⟩ : ∃ A, A = 25 * Real.exp (9 / 5 * tS)
      * (2 * Cw * (11 / 5) + h * (G / 2 + 11 / 10 * (2 * Cw)) * ‖θ‖) := ⟨_, rfl⟩
  have hdiff : ∀ L : ℝ, tS ≤ L →
      ‖Tr M p h z (W (0, θ, z) (-L), θ + ((-L : ℝ) : ℂ) / h, 0)
        - Tr M p h z (W (0, 0, z) (-L), 0 + ((-L : ℝ) : ℂ) / h, 0)‖
        ≤ A * Real.exp (-(4 / 5 * L)) := by
    intro L hL
    have hL0 : 0 ≤ L := htS0.trans hL
    obtain ⟨X, hX⟩ : ∃ X, X = ϱ₁ + 1 + 9 / 10 * (L - tS) := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by linarith
    have hXϱ : ϱ₁ + 1 ≤ X := by linarith
    have hreW : ∀ ϑ ∈ strip σ, (W (0, ϑ, z) (-L)).re ≤ -X := by
      intro ϑ hϑ
      have h1 := (hW.1 0 h0U ϑ hϑ z hz).2.2.2.1 (-L) (by linarith)
      linarith
    have hψX : ∀ w : ℂ, w.re ≤ -X → ‖psi0 w‖ ^ 2 ≤ 25 * Real.exp (-2 * X) := by
      intro w hw
      have h1 := norm_psi0_le_of_re_le (u := w) (by linarith)
      have h2 : Real.exp w.re ≤ Real.exp (-X) := Real.exp_le_exp.mpr hw
      calc ‖psi0 w‖ ^ 2 ≤ (5 * Real.exp (-X)) ^ 2 := by
            gcongr
            exact h1.trans (by gcongr)
        _ = 25 * Real.exp (-2 * X) := by
            rw [mul_pow, ← Real.exp_natCast_mul]
            norm_num
    have hlocX : ∀ w : ℂ, w.re ≤ -X → w ∈ Dloc ϱ₁ := fun w hw => by
      change w.re < -ϱ₁
      linarith
    have han : ∀ w : ℂ, w.re ≤ -X → ∀ ϑ ∈ strip σ, AnalyticAt ℂ (Tr M p h z) (w, ϑ, 0) :=
      fun w hw ϑ hϑ => analyticAt_dirD (H.analytic_ur hzb (w, ϑ, 0)
        ⟨Or.inl (hlocX w hw), hϑ, mem_ball_self one_pos⟩) (0, 0, 1)
    have hθL := him θ (-L) hθ
    have h0L := him 0 (-L) h0θ
    -- the change of `u`
    have hstep1 : ‖Tr M p h z (W (0, θ, z) (-L), θ + ((-L : ℝ) : ℂ) / h, 0)
        - Tr M p h z (W (0, 0, z) (-L), θ + ((-L : ℝ) : ℂ) / h, 0)‖
        ≤ 2 * Cw * (25 * Real.exp (-2 * X)) * (11 / 5 * L) := by
      have hd := fun (w : ℂ) (hw : w.re ≤ -X) =>
        hasDerivAt_dirU (han w hw _ hθL).differentiableAt
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun w => Tr M p h z (w, θ + ((-L : ℝ) : ℂ) / h, 0)) (s := {w : ℂ | w.re ≤ -X})
        (C := 2 * Cw * (25 * Real.exp (-2 * X))) (fun w hw => (hd w hw).differentiableAt)
        (fun w hw => by
          rw [(hd w hw).deriv]
          refine ((Tr_transport H hϱ₁.le hκ₁0 hzb (Or.inl (hlocX w hw)) hθL).2
            (hlocX w hw)).trans ?_
          exact mul_le_mul_of_nonneg_left (hψX w hw) (by positivity))
        (convex_halfSpace_re_le _) (x := W (0, 0, z) (-L)) (y := W (0, θ, z) (-L))
        (hreW 0 h0θ) (hreW θ hθ)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ‖W (0, θ, z) (-L) - W (0, 0, z) (-L)‖ ≤ 11 / 10 * L + 11 / 10 * L :=
            (norm_sub_le _ _).trans (add_le_add (hsize θ hθ L hL0) (hsize 0 h0θ L hL0))
        _ = 11 / 5 * L := by ring
    -- the change of `θ`
    have hstep2 : ‖Tr M p h z (W (0, 0, z) (-L), θ + ((-L : ℝ) : ℂ) / h, 0)
        - Tr M p h z (W (0, 0, z) (-L), 0 + ((-L : ℝ) : ℂ) / h, 0)‖
        ≤ h * (G / 2 + 11 / 10 * (2 * Cw)) * (25 * Real.exp (-2 * X)) * ‖θ‖ := by
      obtain ⟨w, hw⟩ : ∃ w, w = W (0, 0, z) (-L) := ⟨_, rfl⟩
      have hwre : w.re ≤ -X := hw ▸ hreW 0 h0θ
      rw [← hw]
      have hd : ∀ ϑ ∈ strip σ, HasDerivAt (fun ϑ' => Tr M p h z (w, ϑ', 0))
          (dirTh (Tr M p h z) (w, ϑ, 0)) ϑ := fun ϑ hϑ =>
        hasDerivAt_dirTh (F := Tr M p h z) (han w hwre ϑ hϑ).differentiableAt
      have hb : ∀ ϑ ∈ strip σ, ‖dirTh (Tr M p h z) (w, ϑ, 0)‖
          ≤ h * (G / 2 + 11 / 10 * (2 * Cw)) * (25 * Real.exp (-2 * X)) := by
        intro ϑ hϑ
        obtain ⟨h1, h2⟩ := Tr_transport H hϱ₁.le hκ₁0 hzb (Or.inl (hlocX w hwre)) hϑ
        have h3 := h2 (hlocX w hwre)
        have h4 := hψX w hwre
        have h5 := hEloc w (hlocX w hwre) ϑ hϑ
        have e : dirTh (Tr M p h z) (w, ϑ, 0) = (h : ℂ) * (p.evalC ϑ * psi0 w ^ 2 / 2
            - (1 + Eu (TSol M h) w ϑ z) * dirD (1, 0, 0) (Tr M p h z) (w, ϑ, 0)) := by
          rw [← h1]
          change dirD (0, 1, 0) (Tr M p h z) (w, ϑ, 0) = _
          field_simp
          ring
        have h6 : ‖1 + Eu (TSol M h) w ϑ z‖ ≤ 11 / 10 := (norm_add_le _ _).trans (by
          rw [norm_one]
          linarith)
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
        calc h * ‖p.evalC ϑ * psi0 w ^ 2 / 2
              - (1 + Eu (TSol M h) w ϑ z) * dirD (1, 0, 0) (Tr M p h z) (w, ϑ, 0)‖
            ≤ h * (G * ‖psi0 w‖ ^ 2 / 2 + 11 / 10 * (2 * Cw * ‖psi0 w‖ ^ 2)) := by
              gcongr
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, hG]
                gcongr
                exact norm_evalC_le p hϑ
              · rw [norm_mul]
                exact mul_le_mul h6 h3 (norm_nonneg _) (by norm_num)
          _ = h * (G / 2 + 11 / 10 * (2 * Cw)) * ‖psi0 w‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun ϑ => Tr M p h z (w, ϑ, 0)) (s := {ϑ : ℂ | |ϑ.im| < σ})
        (C := h * (G / 2 + 11 / 10 * (2 * Cw)) * (25 * Real.exp (-2 * X)))
        (fun ϑ hϑ => (hd ϑ hϑ).differentiableAt)
        (fun ϑ hϑ => by
          rw [(hd ϑ hϑ).deriv]
          exact hb ϑ hϑ) (convex_strip σ) (x := 0 + ((-L : ℝ) : ℂ) / h)
        (y := θ + ((-L : ℝ) : ℂ) / h) h0L hθL
      rwa [show θ + ((-L : ℝ) : ℂ) / h - (0 + ((-L : ℝ) : ℂ) / h) = θ by ring] at h1
    -- together
    have hexpX : Real.exp (-2 * X) ≤ Real.exp (9 / 5 * tS) * Real.exp (-(9 / 5 * L)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hX]
      linarith
    have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have h1exp : 1 ≤ Real.exp L := Real.one_le_exp hL0
    have hsum : Real.exp (-(9 / 5 * L)) * Real.exp L = Real.exp (-(4 / 5 * L)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Tr M p h z (W (0, 0, z) (-L), θ + ((-L : ℝ) : ℂ) / h, 0)) _).trans ?_
    calc _ ≤ 2 * Cw * (25 * Real.exp (-2 * X)) * (11 / 5 * L)
          + h * (G / 2 + 11 / 10 * (2 * Cw)) * (25 * Real.exp (-2 * X)) * ‖θ‖ :=
          add_le_add hstep1 hstep2
      _ = 25 * Real.exp (-2 * X) * (2 * Cw * (11 / 5) * L
          + h * (G / 2 + 11 / 10 * (2 * Cw)) * ‖θ‖ * 1) := by ring
      _ ≤ 25 * (Real.exp (9 / 5 * tS) * Real.exp (-(9 / 5 * L)))
          * (2 * Cw * (11 / 5) * Real.exp L
            + h * (G / 2 + 11 / 10 * (2 * Cw)) * ‖θ‖ * Real.exp L) := by gcongr
      _ = 25 * Real.exp (9 / 5 * tS)
          * (2 * Cw * (11 / 5) + h * (G / 2 + 11 / 10 * (2 * Cw)) * ‖θ‖)
          * (Real.exp (-(9 / 5 * L)) * Real.exp L) := by ring
      _ = A * Real.exp (-(4 / 5 * L)) := by rw [hsum, hA]
  -- the limit `L → ∞`
  have hlim1 : ∀ ϑ ∈ strip σ, Tendsto (fun L : ℝ => ∫ t in (-L)..0,
      p.evalC (ϑ + t / h) * (1 - cosq0 (W (0, ϑ, z) t))) atTop (𝓝 (Jp p W h z ϑ)) :=
    fun ϑ hϑ => intervalIntegral_tendsto_integral_Iic 0 (hint ϑ hϑ) tendsto_neg_atTop_atBot
  have hlim2 : Tendsto (fun L : ℝ => Tr M p h z (W (0, θ, z) (-L), θ + ((-L : ℝ) : ℂ) / h, 0)
      - Tr M p h z (W (0, 0, z) (-L), 0 + ((-L : ℝ) : ℂ) / h, 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop tS).mono hdiff) ?_
    have h1 : Tendsto (fun L : ℝ => 4 / 5 * L) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A
    rwa [mul_zero] at h2
  have hlim3 := ((hlim1 θ hθ).sub (hlim1 0 h0θ)).add hlim2
  rw [add_zero] at hlim3
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim3
  filter_upwards [eventually_ge_atTop 0] with L hL
  rw [← hftc θ hθ L hL, ← hftc 0 h0θ L hL]
  ring

end

end Separatrix.Dynamics
