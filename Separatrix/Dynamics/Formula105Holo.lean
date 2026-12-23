module

public import Separatrix.Dynamics.LabelHoloPhase
public import Separatrix.Dynamics.Lemma91Deriv
public import Separatrix.Dynamics.Formula105
public import Separatrix.Dynamics.LocalAnalytic
public import Separatrix.Dynamics.Osgood

/-!
# The first variation of Section 10.1 is analytic in `α`

`formula_10_5_TSol` assumes that the first variation `E(α)` of Section 10.1,
given by the integrals of `f_E(α + ωt)(1 - cos q)` over the background half-trajectories with the
phase `θ`, is analytic on a closed bidisc. Here this analyticity is proved: the half-trajectories
are holomorphic in the phase (`label_traj_holo_phase_TSol`), the integrals are holomorphic in `x`
and in `θ` separately (differentiation under the integral sign) and continuous (dominated
convergence), hence analytic by Osgood's lemma (`osgood3`).

* `differentiable_evalE`: `f_E` is entire in `(x, θ)`.
* `analyticOnNhd_halfIntegral`: for a family `U_θ(t)` holomorphic in `θ ∈ Θ`, with `cosh U ≠ 0`
  and `|2 cosh^{-2} U_θ(t)| ≤ G(t)`, `G` integrable on `(-∞, 0]`, the integral
  `∫_{-∞}^0 f_E(x + νt, θ + t/h) 2 cosh^{-2} U_θ(t) dt` is analytic on `B(0, r') × Θ`
  (`|Im θ| ≤ r'` on `Θ`).
* `halfTraj_holo_phase_TSol`: the background half-trajectories with the label `0` (`IsHalfTraj`)
  form a family holomorphic in the phase `θ ∈ 𝕋_σ`.
* `firstVarE`, `analyticOnNhd_firstVarE`: the first variation of Section 10.1 on the section
  `u = 0` is analytic on the closed bidisc of radius `r < σ`.
* `formula_10_5_firstVar_TSol`: **formula (10.5) for the first variation of `TSol`**, without the
  hypothesis of analyticity: `H_E = diag(4A_f, 0) + O(h)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- `f_E(x, θ) = Σ_{ℓ even} f̂_{jℓ} e^{i(jx + ℓθ)}` is entire in `(x, θ)`. -/
theorem differentiable_evalE (f : TrigPoly2) :
    Differentiable ℂ (fun p : ℂ × ℂ => f.evalE p.1 p.2) := by
  unfold TrigPoly2.evalE
  fun_prop

/-- **The integral over a half-trajectory is analytic in `(x, θ)`**: let `U_θ(t)`, `t ≤ 0`, be
holomorphic in `θ` on an open set `Θ` with `|Im θ| ≤ r'`, continuous in `t`, with
`cosh U_θ(t) ≠ 0` and `|2 cosh^{-2} U_θ(t)| ≤ G(t)`, `G` integrable on `(-∞, 0]`. Then
`(x, θ) ↦ ∫_{-∞}^0 f_E(x + νt, θ + t/h) 2 cosh^{-2} U_θ(t) dt` (real `ν`, `h`) is analytic on
`B(0, r') × Θ`. -/
theorem analyticOnNhd_halfIntegral (f : TrigPoly2) {ν h r' : ℝ} {Θ : Set ℂ} (hΘ : IsOpen Θ)
    (hΘi : ∀ θ ∈ Θ, |θ.im| ≤ r') {U : ℂ → ℝ → ℂ} {G : ℝ → ℝ}
    (hUh : ∀ t ≤ (0 : ℝ), DifferentiableOn ℂ (fun θ => U θ t) Θ)
    (hUc : ∀ θ ∈ Θ, ∀ t ≤ (0 : ℝ), ContinuousAt (U θ) t)
    (hc : ∀ θ ∈ Θ, ∀ t ≤ (0 : ℝ), Complex.cosh (U θ t) ≠ 0)
    (hG : IntegrableOn G (Iic 0))
    (hb : ∀ θ ∈ Θ, ∀ t ≤ (0 : ℝ), ‖2 * (Complex.cosh (U θ t))⁻¹ ^ 2‖ ≤ G t) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => ∫ t in Iic (0 : ℝ),
      f.evalE (p.1 + ν * t) (p.2 + t / h) * (2 * (Complex.cosh (U p.2 t))⁻¹ ^ 2))
      (ball 0 r' ×ˢ Θ) := by
  have hev := differentiable_evalE f
  -- the bound of the trigonometric part
  have htrig : ∀ p ∈ ball (0 : ℂ) r' ×ˢ Θ, ∀ t : ℝ,
      ‖f.evalE (p.1 + ν * t) (p.2 + t / h)‖ ≤ f.wnorm r' := by
    intro p hp t
    have hx : |(p.1 + (ν : ℂ) * t).im| ≤ r' := by
      have h1 : (p.1 + (ν : ℂ) * t).im = p.1.im := by simp
      rw [h1]
      have h2 := hp.1
      rw [mem_ball, dist_zero_right] at h2
      exact (Complex.abs_im_le_norm _).trans h2.le
    have hθ : |(p.2 + (t : ℂ) / h).im| ≤ r' := by
      have h1 : (p.2 + (t : ℂ) / h).im = p.2.im := by simp [Complex.div_ofReal_im]
      rw [h1]
      exact hΘi p.2 hp.2
    exact norm_evalE_le f hx hθ
  have hbound : ∀ p ∈ ball (0 : ℂ) r' ×ˢ Θ, ∀ t ≤ (0 : ℝ),
      ‖f.evalE (p.1 + ν * t) (p.2 + t / h) * (2 * (Complex.cosh (U p.2 t))⁻¹ ^ 2)‖
        ≤ f.wnorm r' * G t := by
    intro p hp t ht
    rw [norm_mul]
    exact mul_le_mul (htrig p hp t) (hb p.2 hp.2 t ht) (norm_nonneg _) (f.wnorm_nonneg r')
  have hGi : Integrable (fun t => f.wnorm r' * G t) (volume.restrict (Iic 0)) :=
    hG.const_mul _
  have hmeas : ∀ p ∈ ball (0 : ℂ) r' ×ˢ Θ, AEStronglyMeasurable (fun t : ℝ =>
      f.evalE (p.1 + ν * t) (p.2 + t / h) * (2 * (Complex.cosh (U p.2 t))⁻¹ ^ 2))
      (volume.restrict (Iic 0)) := by
    intro p hp
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Iic
    have h1 : ContinuousAt (fun t : ℝ => f.evalE (p.1 + ν * t) (p.2 + t / h)) t :=
      (continuous_evalE_line f p.1 p.2 ν h).continuousAt
    have h2 : ContinuousAt (fun t => Complex.cosh (U p.2 t)) t :=
      Complex.continuous_cosh.continuousAt.comp (hUc p.2 hp.2 t ht)
    have h3 : ContinuousAt (fun t => 2 * (Complex.cosh (U p.2 t))⁻¹ ^ 2) t :=
      continuousAt_const.mul ((h2.inv₀ (hc p.2 hp.2 t ht)).pow 2)
    exact (h1.mul h3).continuousWithinAt
  -- continuity in `(x, θ)`: dominated convergence
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ∫ t in Iic (0 : ℝ),
      f.evalE (p.1 + ν * t) (p.2 + t / h) * (2 * (Complex.cosh (U p.2 t))⁻¹ ^ 2))
      (ball (0 : ℂ) r' ×ˢ Θ) := by
    refine continuousOn_of_dominated hmeas (fun p hp => ?_) hGi ?_
    · exact (ae_restrict_iff' measurableSet_Iic).mpr
        (Eventually.of_forall fun t ht => hbound p hp t ht)
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      intro p hp
      have hUct : ContinuousWithinAt (fun q : ℂ × ℂ => U q.2 t) (ball 0 r' ×ˢ Θ) p :=
        ((hUh t ht).continuousOn p.2 hp.2).comp continuousWithinAt_snd fun q hq => hq.2
      have hcur : Continuous fun q : ℂ × ℂ => ((q.1 + (ν : ℂ) * t, q.2 + (t : ℂ) / h) : ℂ × ℂ) := by
        fun_prop
      have h1' := (hev.continuous.comp hcur).continuousWithinAt (s := ball 0 r' ×ˢ Θ) (x := p)
      have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => f.evalE (q.1 + ν * t) (q.2 + t / h))
          (ball 0 r' ×ˢ Θ) p := h1'
      have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => Complex.cosh (U q.2 t))
          (ball 0 r' ×ˢ Θ) p :=
        Complex.continuous_cosh.continuousAt.comp_continuousWithinAt hUct
      exact h1.mul (continuousWithinAt_const.mul ((h2.inv₀ (hc p.2 hp.2 t ht)).pow 2))
  -- holomorphy in `x`
  have hdx : ∀ θ ∈ Θ, DifferentiableOn ℂ (fun x => ∫ t in Iic (0 : ℝ),
      f.evalE (x + ν * t) (θ + t / h) * (2 * (Complex.cosh (U θ t))⁻¹ ^ 2)) (ball 0 r') := by
    intro θ hθ
    refine differentiableOn_integral_of_bound isOpen_ball
      (fun x hx => hmeas (x, θ) ⟨hx, hθ⟩) hGi ?_ (Eventually.of_forall fun t => ?_)
    · exact (ae_restrict_iff' measurableSet_Iic).mpr
        (Eventually.of_forall fun t ht x hx => hbound (x, θ) ⟨hx, hθ⟩ t ht)
    · intro x _
      have hcur : DifferentiableAt ℂ
          (fun x : ℂ => ((x + (ν : ℂ) * t, θ + (t : ℂ) / h) : ℂ × ℂ)) x := by
        fun_prop
      have h1' := hev.differentiableAt.comp x hcur
      have h1 : DifferentiableAt ℂ (fun x : ℂ => f.evalE (x + ν * t) (θ + t / h)) x := h1'
      exact (h1.mul_const _).differentiableWithinAt
  -- holomorphy in `θ`
  have hdθ : ∀ x ∈ ball (0 : ℂ) r', DifferentiableOn ℂ (fun θ => ∫ t in Iic (0 : ℝ),
      f.evalE (x + ν * t) (θ + t / h) * (2 * (Complex.cosh (U θ t))⁻¹ ^ 2)) Θ := by
    intro x hx
    refine differentiableOn_integral_of_bound hΘ (fun θ hθ => hmeas (x, θ) ⟨hx, hθ⟩) hGi ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Iic).mpr
        (Eventually.of_forall fun t ht θ hθ => hbound (x, θ) ⟨hx, hθ⟩ t ht)
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      intro θ hθ
      have hcur : DifferentiableAt ℂ
          (fun θ : ℂ => ((x + (ν : ℂ) * t, θ + (t : ℂ) / h) : ℂ × ℂ)) θ := by
        fun_prop
      have h1' := hev.differentiableAt.comp θ hcur
      have h1 : DifferentiableAt ℂ (fun θ : ℂ => f.evalE (x + ν * t) (θ + t / h)) θ := h1'
      have h2 : DifferentiableAt ℂ (fun θ => U θ t) θ :=
        (hUh t ht).differentiableAt (hΘ.mem_nhds hθ)
      have h4 : DifferentiableAt ℂ (fun θ => 2 * (Complex.cosh (U θ t))⁻¹ ^ 2) θ :=
        ((h2.ccosh.inv (hc θ hθ t ht)).pow 2).const_mul 2
      exact (h1.mul h4).differentiableWithinAt
  -- Osgood's lemma with a dummy third variable
  obtain ⟨I, hI⟩ : ∃ I : ℂ × ℂ → ℂ, I = fun p => ∫ t in Iic (0 : ℝ),
      f.evalE (p.1 + ν * t) (p.2 + t / h) * (2 * (Complex.cosh (U p.2 t))⁻¹ ^ 2) := ⟨_, rfl⟩
  have hcontI : ContinuousOn I (ball (0 : ℂ) r' ×ˢ Θ) := by
    rw [hI]
    exact hcont
  have hdxI : ∀ θ ∈ Θ, DifferentiableOn ℂ (fun x => I (x, θ)) (ball 0 r') := by
    intro θ hθ
    rw [hI]
    exact hdx θ hθ
  have hdθI : ∀ x ∈ ball (0 : ℂ) r', DifferentiableOn ℂ (fun θ => I (x, θ)) Θ := by
    intro x hx
    rw [hI]
    exact hdθ x hx
  have hF3 : AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => I (q.1, q.2.1))
      (ball (0 : ℂ) r' ×ˢ (Θ ×ˢ univ)) := by
    refine osgood3 (isOpen_ball.prod (hΘ.prod isOpen_univ)) ?_ ?_ ?_ ?_
    · have hmaps : MapsTo (fun q : ℂ × ℂ × ℂ => ((q.1, q.2.1) : ℂ × ℂ))
          (ball (0 : ℂ) r' ×ˢ (Θ ×ˢ univ)) (ball (0 : ℂ) r' ×ˢ Θ) := by
        intro q hq
        exact ⟨hq.1, hq.2.1⟩
      have h' := hcontI.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn hmaps
      exact h'
    · intro q hq
      exact (hdxI q.2.1 hq.2.1).differentiableAt (isOpen_ball.mem_nhds hq.1)
    · intro q hq
      exact (hdθI q.1 hq.1).differentiableAt (hΘ.mem_nhds hq.2.1)
    · intro q _
      exact differentiableAt_const (I (q.1, q.2.1))
  have hIan : AnalyticOnNhd ℂ I (ball (0 : ℂ) r' ×ˢ Θ) := by
    intro p hp
    have hlin : AnalyticAt ℂ (fun p : ℂ × ℂ => ((p.1, p.2, (0 : ℂ)) : ℂ × ℂ × ℂ)) p :=
      analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    have h' := (hF3 _ ⟨hp.1, hp.2, mem_univ _⟩).comp hlin
    exact h'
  rw [hI] at hIan
  exact hIan

/-- **The background half-trajectories with the label `0`, holomorphic in the phase**: for
`R₀ > 0`, a profile `g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there is `h₃ > 0` such that
for `0 < h < h₃` and `|z| ≤ R₀` there is a family `U_θ`, `θ ∈ 𝕋_σ`, of label trajectories of
`TSol` with `U_θ(0) = 0` that are the background half-trajectories (`IsHalfTraj`), with
`|ψ₀(U_θ(t))| ≤ 8(a + t_*)/(a + |t|)` on `[-t_*, 0]`, `Re U_θ(t) ≤ -ϱ₁ - 1 + 0.9 (t + t_*)` for
`t ≤ -t_*`, `|U_θ(t) - t| ≤ 1/20` on `[-t_*, 0]`, `cosh U_θ(t) ≠ 0`, and holomorphic in
`θ ∈ 𝕋_σ` for every `t ≤ 0`. -/
theorem halfTraj_holo_phase_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ : ℝ, 0 < h₃ ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uθ : ℂ → ℝ → ℂ, (∀ θ ∈ strip σ, IsHalfTraj g h θ z (Uθ θ) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (Uθ θ t)‖ ≤ 8 * (aSing + tS) / (aSing + |t|)) ∧
          (∀ t ≤ -tS, (Uθ θ t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          (∀ t ∈ Icc (-tS) 0, ‖Uθ θ t - t‖ ≤ 1 / 20) ∧
          ∀ t ≤ 0, Complex.cosh (Uθ θ t) ≠ 0) ∧
        ∀ t ≤ 0, DifferentiableOn ℂ (fun θ => Uθ θ t) (strip σ) := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  have ha1 : 1 ≤ aSing := one_le_aSing
  obtain ⟨κS, h₄, hh₄, hholo⟩ := label_traj_holo_phase_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨h₅, C', hh₅, hC', hht⟩ := halfTraj_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨h₆, hh₆, huniq⟩ := label_traj_unique_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, hCEh₁, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max κS 1 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := hκ ▸ le_max_right _ _
  have hκS : κS ≤ κ := hκ ▸ le_max_left _ _
  have hκ0 : 0 < κ := by linarith
  have hκ₁0 : 0 < κ₁ := by linarith
  obtain ⟨hs, hsd⟩ : ∃ x : ℝ, x = 1 / (10 * (C' + 1) * (1 + tS)) := ⟨_, rfl⟩
  have hs0 : 0 < hs := by rw [hsd]; positivity
  refine ⟨min (min h₄ h₅) (min (min h₆ h₁) (min (aSing / κ) (min (1 / κ₁) hs))),
    lt_min (lt_min hh₄ hh₅) (lt_min (lt_min hh₆ hh₁)
      (lt_min (by positivity) (lt_min (by positivity) hs0))), ?_⟩
  intro h hh hlt z hz
  have hlt₄ : h < h₄ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₅ : h < h₅ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt₆ : h < h₆ :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlt₁ : h < h₁ :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlta : h < aSing / κ :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hltκ : h < 1 / κ₁ := hlt.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hlts : h < hs := hlt.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hκh : 0 < κ * h := mul_pos hκ0 hh
  have hκah : κ * h ≤ aSing := by
    rw [lt_div_iff₀ hκ0] at hlta
    linarith
  have hκ₁h : κ₁ * h ≤ 1 := by
    rw [lt_div_iff₀ hκ₁0] at hltκ
    linarith
  have hC'h : (C' + 1) * h * (1 + tS) ≤ 1 / 10 := by
    rw [hsd, lt_div_iff₀ (by positivity)] at hlts
    nlinarith
  have hC'h1 : C' * h ≤ 1 / 10 := by nlinarith
  have hCEh : C_E * R₀ * h ≤ 1 / 10 := by
    have : C_E * R₀ * h ≤ C_E * R₀ * h₁ := by
      have : 0 ≤ C_E * R₀ := by positivity
      exact mul_le_mul_of_nonneg_left hlt₁.le this
    linarith
  have hd0 : dltU 0 = aSing := by simp [dltU]
  have h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h := by
    refine ⟨by rw [hd0]; exact hκah, ?_⟩
    rw [hd0]
    simp only [Complex.zero_re, abs_zero]
    positivity
  obtain ⟨Uθ, hprops, hhol⟩ := hholo κ hκS h hh hlt₄ 0 h0U z hz
  refine ⟨Uθ, fun θ hθ => ?_, hhol⟩
  obtain ⟨h0, hd, hψ, hre, htb⟩ := hprops θ hθ
  rw [hd0] at hψ htb
  have htube : ∀ t ∈ Icc (-tS) (0 : ℝ), ‖Uθ θ t - t‖ ≤ 1 / 20 := by
    intro t ht
    have := (htb t ht).trans (min_le_right _ _)
    rwa [sub_zero] at this
  have htail : ∀ t ≤ -tS, (Uθ θ t).re ≤ -ϱ₁ - 1 := by
    intro t ht
    have := hre t ht
    nlinarith
  obtain ⟨U', hU', -, hU'b⟩ := hht h hh hlt₅ θ hθ z hz
  have hU'tube : ∀ t ∈ Icc (-tS) (0 : ℝ), ‖U' t - t‖ ≤ 1 / 10 := by
    intro t ht
    have h1 := hU'b t ht.2
    have habs : |t| ≤ tS := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
    have h2 : C' * h * (1 + |t|) ≤ (C' + 1) * h * (1 + tS) := by
      have : 0 ≤ C' * h := by positivity
      nlinarith
    linarith
  have hU'tail : ∀ t ≤ -tS, (U' t).re ≤ -ϱ₁ - 1 := by
    intro t ht
    have h1 := hU'b t (by linarith)
    have h2 := Complex.re_le_norm (U' t - t)
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    rw [abs_of_nonpos (by linarith : t ≤ 0)] at h1
    have h3 : 0 ≤ C' * h := by positivity
    have h4 : C' * h * (-t - tS) ≤ 1 / 10 * (-t - tS) :=
      mul_le_mul_of_nonneg_right hC'h1 (by linarith)
    nlinarith
  have heq := huniq h hh hlt₆ θ hθ z hz (Uθ θ) U' h0 hU'.zero hd hU'.label
    (fun t ht => (htube t ht).trans (by norm_num)) hU'tube htail hU'tail
  have hlab : ∀ t ≤ (0 : ℝ), ‖Uθ θ t - t‖ ≤ C' * h * (1 + |t|) := by
    intro t ht
    rw [heq t ht]
    exact hU'b t ht
  have hcosh : ∀ t ≤ (0 : ℝ), Complex.cosh (Uθ θ t) ≠ 0 := by
    intro t ht
    rcases le_or_gt (-tS) t with h1 | h1
    · refine cosh_ne_zero_of_D (ϱ₁ := ϱ₁) (ϱ₂ := 2 * tS + 1) (κ := 0) (h := h) hϱ₁.le
        (by simp) (Or.inr ?_)
      have htb' : ‖Uθ θ t - 0 - t‖ ≤ (dltU 0 + |t|) / 8 := by
        have := (htb t ⟨h1, ht⟩).trans (min_le_left _ _)
        rw [hd0]
        have : 0 ≤ aSing + |t| := by positivity
        linarith
      have := lemma_5_1_step1 (κ₁ := 0) (ξ := Uθ θ t - 0 - t) h0U hκh
        (by rw [zero_mul, hd0]; positivity) ht h1 htb'
      rwa [show (0 : ℂ) + (t : ℂ) + (Uθ θ t - 0 - t) = Uθ θ t by ring] at this
    · exact cosh_ne_zero_of_re_ne (by linarith [htail t h1.le])
  exact ⟨halfTraj_core (hsol h hh hlt₁) hϱ₁ hh (by positivity) hκ₁h hCE.le hCEh htS0 hθ hz h0 hd
    hC'h1 hlab (fun t ht => (htube t ht).trans (by norm_num)) htail, hψ, hre, htube, hcosh⟩

/-- **The first variation of Section 10.1** on the section `u = 0`: for `f_E` and the families
`U^u_θ`, `U^m_θ` of label trajectories, `E(x, θ) = ∫_{-∞}^0 f_E(α + ωt)(1 - cos q⁰(U^u_θ(t))) dt
+ ∫_0^∞ f_E(α + ωt)(1 - cos(2π - q⁰(U^m_θ(-t)))) dt`, `α = (x, θ)`, `ω = (ν, 1/h)`. It is defined
directly by these integrals; its identification with the derivative of the generating function with
respect to the amplitude is proved in `Dynamics/TwoVar.lean`. -/
def firstVarE (f : TrigPoly2) (ν h : ℝ) (Uu Um : ℂ → ℝ → ℂ) (p : ℂ × ℂ) : ℂ :=
  (∫ t in Iic (0 : ℝ), f.evalE (p.1 + ν * t) (p.2 + t / h) * (1 - Complex.cos (q0C (Uu p.2 t))))
    + ∫ t in Ioi (0 : ℝ), f.evalE (p.1 + ν * t) (p.2 + t / h)
      * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um p.2 (-t))))

/-- **The first variation is analytic on a closed bidisc**: for a family `U_θ` of background
half-trajectories with the label `0`, holomorphic in `θ ∈ 𝕋_σ` and with the bounds of
`halfTraj_holo_phase_TSol`, the first variation `E` with `U^u_θ = U_θ`, `U^m_θ = U_{-θ}` is analytic
on the closed bidisc of radius `r < σ`. -/
theorem analyticOnNhd_firstVarE {g : TrigPoly} {h σ tS ϱ₁ r : ℝ} {z : ℂ} (f : TrigPoly2) (ν : ℝ)
    (hrσ : r < σ) (htS0 : 0 ≤ tS) (hϱ₁ : 0 < ϱ₁) {Uθ : ℂ → ℝ → ℂ}
    (hprops : ∀ θ ∈ strip σ, IsHalfTraj g h θ z (Uθ θ) ∧
      (∀ t ∈ Icc (-tS) 0, ‖psi0 (Uθ θ t)‖ ≤ 8 * (aSing + tS) / (aSing + |t|)) ∧
      (∀ t ≤ -tS, (Uθ θ t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
      (∀ t ∈ Icc (-tS) 0, ‖Uθ θ t - t‖ ≤ 1 / 20) ∧
      ∀ t ≤ 0, Complex.cosh (Uθ θ t) ≠ 0)
    (hhol : ∀ t ≤ 0, DifferentiableOn ℂ (fun θ => Uθ θ t) (strip σ)) :
    AnalyticOnNhd ℂ (firstVarE f ν h Uθ fun θ => Uθ (-θ)) (closedBall 0 r ×ˢ closedBall 0 r) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  obtain ⟨r', hr'⟩ : ∃ x : ℝ, x = (r + σ) / 2 := ⟨_, rfl⟩
  have hrr' : r < r' := by rw [hr']; linarith
  have hr'σ : r' < σ := by rw [hr']; linarith
  have hball : ∀ θ ∈ ball (0 : ℂ) r', θ ∈ strip σ := by
    intro θ hθ
    rw [mem_ball, dist_zero_right] at hθ
    exact lt_of_le_of_lt (Complex.abs_im_le_norm θ) (hθ.trans hr'σ)
  have hballi : ∀ θ ∈ ball (0 : ℂ) r', |θ.im| ≤ r' := by
    intro θ hθ
    rw [mem_ball, dist_zero_right] at hθ
    exact (Complex.abs_im_le_norm θ).trans hθ.le
  have hballneg : ∀ θ ∈ ball (0 : ℂ) r', -θ ∈ ball (0 : ℂ) r' := by
    intro θ hθ
    rw [mem_ball, dist_zero_right] at hθ ⊢
    rwa [norm_neg]
  -- the majorant
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => if t ≤ -tS then 25 / 2 * Real.exp (31 / 20 * (t + tS))
      else (8 * (aSing + tS)) ^ 2 / 2 / (aSing - t) ^ 2 := ⟨_, rfl⟩
  have hGi : IntegrableOn G (Iic 0) := by
    rw [hG]
    exact integrableOn_step1_majorant (by linarith) htS0
  have hpsi : ∀ u : ℂ, 2 * (Complex.cosh u)⁻¹ ^ 2 = psi0 u ^ 2 / 2 := by
    intro u
    simp only [psi0, div_eq_mul_inv, mul_pow]
    ring
  have hb : ∀ θ ∈ strip σ, ∀ t ≤ (0 : ℝ), ‖2 * (Complex.cosh (Uθ θ t))⁻¹ ^ 2‖ ≤ G t := by
    intro θ hθ t ht
    obtain ⟨-, hψ, hre, -, -⟩ := hprops θ hθ
    rw [hpsi, norm_div, norm_pow, Complex.norm_ofNat, hG]
    rcases le_or_gt t (-tS) with h1 | h1
    · simp only [h1, ↓reduceIte]
      have hreU := hre t h1
      have hreU' : (Uθ θ t).re ≤ -1 := by nlinarith
      have hp := norm_psi0_le_of_re_le hreU'
      have h0 : 0 ≤ ‖psi0 (Uθ θ t)‖ := norm_nonneg _
      have h2 : ‖psi0 (Uθ θ t)‖ ^ 2 ≤ (5 * Real.exp (Uθ θ t).re) ^ 2 := pow_le_pow_left₀ h0 hp 2
      rw [mul_pow, ← Real.exp_natCast_mul] at h2
      push_cast at h2
      have h3 : Real.exp (2 * (Uθ θ t).re) ≤ Real.exp (31 / 20 * (t + tS)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · simp only [not_le.mpr h1, ↓reduceIte]
      have hψt := hψ t ⟨h1.le, ht⟩
      rw [abs_of_nonpos ht] at hψt
      have hdt : 0 < aSing - t := by linarith
      have hle : ‖psi0 (Uθ θ t)‖ ≤ 8 * (aSing + tS) / (aSing - t) := by
        rw [show aSing + -t = aSing - t by ring] at hψt
        exact hψt
      have h0 : 0 ≤ ‖psi0 (Uθ θ t)‖ := norm_nonneg _
      have := pow_le_pow_left₀ h0 hle 2
      rw [div_pow] at this
      calc ‖psi0 (Uθ θ t)‖ ^ 2 / 2 ≤ (8 * (aSing + tS)) ^ 2 / (aSing - t) ^ 2 / 2 := by
            linarith
        _ = (8 * (aSing + tS)) ^ 2 / 2 / (aSing - t) ^ 2 := by ring
  -- the unstable part
  have hIu := analyticOnNhd_halfIntegral f (ν := ν) (h := h) (r' := r') (Θ := ball 0 r')
    isOpen_ball hballi (U := Uθ) (G := G) (fun t ht => (hhol t ht).mono hball)
    (fun θ hθ t ht => ((hprops θ (hball θ hθ)).1.label t ht).continuousAt)
    (fun θ hθ t ht => (hprops θ (hball θ hθ)).2.2.2.2 t ht) hGi
    (fun θ hθ t ht => hb θ (hball θ hθ) t ht)
  -- the stable part, after the substitution `t ↦ -t`
  have hIs := analyticOnNhd_halfIntegral f (ν := -ν) (h := -h) (r' := r') (Θ := ball 0 r')
    isOpen_ball hballi (U := fun θ => Uθ (-θ)) (G := G)
    (fun t ht => (hhol t ht).comp (differentiableOn_neg _) fun θ hθ => hball _ (hballneg θ hθ))
    (fun θ hθ t ht => ((hprops (-θ) (hball _ (hballneg θ hθ))).1.label t ht).continuousAt)
    (fun θ hθ t ht => (hprops (-θ) (hball _ (hballneg θ hθ))).2.2.2.2 t ht) hGi
    (fun θ hθ t ht => hb (-θ) (hball _ (hballneg θ hθ)) t ht)
  -- the first variation equals the sum on the open bidisc
  have hEq : ∀ q ∈ ball (0 : ℂ) r' ×ˢ ball (0 : ℂ) r',
      firstVarE f ν h Uθ (fun θ => Uθ (-θ)) q
        = (∫ t in Iic (0 : ℝ), f.evalE (q.1 + ν * t) (q.2 + t / h)
            * (2 * (Complex.cosh (Uθ q.2 t))⁻¹ ^ 2))
          + ∫ t in Iic (0 : ℝ), f.evalE (q.1 + ((-ν : ℝ) : ℂ) * t) (q.2 + t / ((-h : ℝ) : ℂ))
            * (2 * (Complex.cosh (Uθ (-q.2) t))⁻¹ ^ 2) := by
    intro q hq
    have hq2 := hball q.2 hq.2
    have hq2' := hball _ (hballneg q.2 hq.2)
    unfold firstVarE
    congr 1
    · refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
      rw [(hprops q.2 hq2).1.cos_eq t ht]
    · have hsub := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ => f.evalE (q.1 + ν * t) (q.2 + t / h)
        * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Uθ (-q.2) (-t)))))
      rw [neg_zero] at hsub
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
      have hs0 : s ≤ 0 := hs
      simp only [neg_neg, Complex.ofReal_neg]
      rw [Complex.cos_two_pi_sub, (hprops (-q.2) hq2').1.cos_eq s hs0]
      congr 2
      · ring
      · rw [div_neg, neg_div]
  intro p hp
  have hpW : p ∈ ball (0 : ℂ) r' ×ˢ ball (0 : ℂ) r' := by
    refine ⟨?_, ?_⟩
    · have := hp.1
      rw [mem_closedBall] at this
      rw [mem_ball]
      linarith
    · have := hp.2
      rw [mem_closedBall] at this
      rw [mem_ball]
      linarith
  refine ((hIu p hpW).add (hIs p hpW)).congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hpW] with q hq
  exact (hEq q hq).symm

/-- **Formula (10.5) for the first variation of `TSol`**: for `R₀ > 0`, a profile `g` with zero
mean, `σ, ϱ₁ > 0`, `t_* ≥ ϱ₁ + 2`, `f` and `0 < r < σ`, `ν₀ ≥ 0` there are `h₃ > 0` and `K` such
that for `0 < h < h₃` and `|z| ≤ R₀` the background half-trajectories `U_θ` with the label `0`
(`IsHalfTraj`, with the bounds of Lemma 5.1) form a family holomorphic in `θ ∈ 𝕋_σ`, and for
`|ν| ≤ ν₀h` the first variation
`E = firstVarE f ν h U_θ U_{-θ}` is analytic on the closed bidisc of radius `r` and
`H_E = diag(4A_f, 0) + O(h)`: `|E_11 - 4A_f|, |E_12|, |E_22| ≤ Kh`. The hypothesis of
`formula_10_5_TSol` that `E` is analytic is thus proved. That `firstVarE` is the first variation
of the splitting is proved in `Dynamics/TwoVar.lean`. -/
theorem formula_10_5_firstVar_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (f : TrigPoly2) {r ν₀ : ℝ}
    (hr : 0 < r) (hrσ : r < σ) (hν₀ : 0 ≤ ν₀) :
    ∃ h₃ K : ℝ, 0 < h₃ ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uθ : ℂ → ℝ → ℂ, (∀ θ ∈ strip σ, IsHalfTraj g h θ z (Uθ θ) ∧
          (∀ t ≤ -tS, (Uθ θ t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖Uθ θ t - t‖ ≤ 1 / 20) ∧
        (∀ t ≤ 0, DifferentiableOn ℂ (fun θ => Uθ θ t) (strip σ)) ∧
        ∀ ν : ℝ, |ν| ≤ ν₀ * h →
          AnalyticOnNhd ℂ (firstVarE f ν h Uθ fun θ => Uθ (-θ))
            (closedBall 0 r ×ˢ closedBall 0 r) ∧
          ‖hes11 (firstVarE f ν h Uθ fun θ => Uθ (-θ)) - 4 * (f.Af : ℂ)‖ ≤ K * h ∧
          ‖hes12 (firstVarE f ν h Uθ fun θ => Uθ (-θ))‖ ≤ K * h ∧
          ‖hes22 (firstVarE f ν h Uθ fun θ => Uθ (-θ))‖ ≤ K * h := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨h₅, C, K, hh₅, hC, hex, hmain⟩ := formula_10_5_TSol hR₀ hg hσ hϱ₁ htS f hr hrσ hν₀
  obtain ⟨h₇, hh₇, hfam⟩ := halfTraj_holo_phase_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨h₆, hh₆, huniq⟩ := label_traj_unique_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨hs, hsd⟩ : ∃ x : ℝ, x = 1 / (10 * (C + 1) * (1 + tS)) := ⟨_, rfl⟩
  have hs0 : 0 < hs := by rw [hsd]; positivity
  refine ⟨min (min h₅ h₇) (min h₆ hs), K, lt_min (lt_min hh₅ hh₇) (lt_min hh₆ hs0), ?_⟩
  intro h hh hlt z hz
  have hlt₅ : h < h₅ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₇ : h < h₇ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt₆ : h < h₆ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlts : h < hs := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCh : (C + 1) * h * (1 + tS) ≤ 1 / 10 := by
    rw [hsd, lt_div_iff₀ (by positivity)] at hlts
    nlinarith
  have hCh1 : C * h ≤ 1 / 10 := by nlinarith
  obtain ⟨Uθ, hprops, hhol⟩ := hfam h hh hlt₇ z hz
  -- the label bound with the constant of `formula_10_5_TSol`, by uniqueness
  have hlab : ∀ θ ∈ strip σ, ∀ t ≤ (0 : ℝ), ‖Uθ θ t - t‖ ≤ C * h * (1 + |t|) := by
    intro θ hθ
    obtain ⟨hU, -, hre, htb, -⟩ := hprops θ hθ
    obtain ⟨U', hU', hU'b⟩ := hex h hh hlt₅ θ hθ z hz
    have hU'tube : ∀ t ∈ Icc (-tS) (0 : ℝ), ‖U' t - t‖ ≤ 1 / 10 := by
      intro t ht
      have h1 := hU'b t ht.2
      have habs : |t| ≤ tS := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
      have h2 : C * h * (1 + |t|) ≤ (C + 1) * h * (1 + tS) := by
        have : 0 ≤ C * h := by positivity
        nlinarith
      linarith
    have hU'tail : ∀ t ≤ -tS, (U' t).re ≤ -ϱ₁ - 1 := by
      intro t ht
      have h1 := hU'b t (by linarith)
      have h2 := Complex.re_le_norm (U' t - t)
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      rw [abs_of_nonpos (by linarith : t ≤ 0)] at h1
      have h3 : 0 ≤ C * h := by positivity
      have h4 : C * h * (-t - tS) ≤ 1 / 10 * (-t - tS) :=
        mul_le_mul_of_nonneg_right hCh1 (by linarith)
      nlinarith
    have heq := huniq h hh hlt₆ θ hθ z hz (Uθ θ) U' hU.zero hU'.zero hU.label hU'.label
      (fun t ht => (htb t ht).trans (by norm_num)) hU'tube
      (fun t ht => by nlinarith [hre t ht]) hU'tail
    intro t ht
    rw [heq t ht]
    exact hU'b t ht
  have hneg : ∀ θ ∈ strip σ, -θ ∈ strip σ := by
    intro θ hθ
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  refine ⟨Uθ, fun θ hθ => ⟨(hprops θ hθ).1, (hprops θ hθ).2.2.1, (hprops θ hθ).2.2.2.1⟩, hhol,
    fun ν hν => ?_⟩
  have hE := analyticOnNhd_firstVarE f ν hrσ htS0 hϱ₁ hprops hhol
  exact ⟨hE, hmain h hh hlt₅ z hz Uθ (fun θ => Uθ (-θ))
    (fun θ hθ => ⟨(hprops θ hθ).1, (hprops (-θ) (hneg θ hθ)).1, hlab θ hθ,
      hlab (-θ) (hneg θ hθ)⟩) ν hν _ hE (fun x θ _ _ => rfl)⟩

end Separatrix.Dynamics
