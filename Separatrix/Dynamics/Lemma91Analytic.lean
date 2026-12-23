module

public import Separatrix.Dynamics.LabelAnalytic
public import Separatrix.Dynamics.Lemma91Deriv

/-!
# `𝒫^u` is analytic in `(u, x, θ)`

Step 2 of the proof of Lemma 9.1 differentiates
`𝒫^u(u, α) = ∫_{-∞}^0 φ(α + ωt)(1 - cos q⁰(U(t; u, θ))) dt` in `u` and in `α = (x, θ)`
(equation (9.4)). Here `𝒫^u` is shown to be analytic in `(u, x, θ)` jointly, for the solution
`TSol` of (E1): the integrand is analytic in `(u, x, θ)` (the label trajectory is analytic in
`(u, θ, z)`, `label_traj_analytic_TSol`), and the majorant of Step 1 is uniform on `𝒰°`.

* `analyticOnNhd_integral3`: an integral `∫_s F(q, t) dt` of functions analytic in
  `q ∈ U ⊆ ℂ³`, measurable in `t` and dominated by an integrable `G(t)` uniformly in `q`, is
  analytic on `U` (dominated convergence, differentiation under the integral sign on the complex
  lines, Osgood's lemma).
* `analyticAt_cosq0`: `cos q⁰` is analytic where `cosh u ≠ 0`.
* `lemma_9_1_P_analytic_TSol`: **`𝒫^u(u, x, θ)` is analytic on `𝒰° × 𝕋_σ × 𝕋_σ`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- **An integral of analytic functions with an integrable majorant is analytic**: if `F(q, t)`
is analytic in `q` on an open set `U ⊆ ℂ³` for every `t ∈ s`, measurable in `t` and bounded by
`G(t)`, `G` integrable on `s`, then `q ↦ ∫_s F(q, t) dt` is analytic on `U`. -/
theorem analyticOnNhd_integral3 {U3 : Set (ℂ × ℂ × ℂ)} (hU3 : IsOpen U3)
    {F : ℂ × ℂ × ℂ → ℝ → ℂ} {G : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hFa : ∀ t ∈ s, AnalyticOnNhd ℂ (fun q => F q t) U3)
    (hFm : ∀ q ∈ U3, AEStronglyMeasurable (F q) (volume.restrict s))
    (hG : IntegrableOn G s) (hFb : ∀ q ∈ U3, ∀ t ∈ s, ‖F q t‖ ≤ G t) :
    AnalyticOnNhd ℂ (fun q => ∫ t in s, F q t) U3 := by
  have hbd : ∀ q ∈ U3, ∀ᵐ t ∂(volume.restrict s), ‖F q t‖ ≤ G t := fun q hq =>
    (ae_restrict_iff' hs).mpr (Eventually.of_forall fun t ht => hFb q hq t ht)
  have hcont : ContinuousOn (fun q => ∫ t in s, F q t) U3 :=
    continuousOn_of_dominated hFm hbd hG
      ((ae_restrict_iff' hs).mpr (Eventually.of_forall fun t ht => (hFa t ht).continuousOn))
  -- holomorphy along a complex line `ξ ↦ L(ξ)`
  have hline : ∀ (L : ℂ → ℂ × ℂ × ℂ), (∀ ξ, AnalyticAt ℂ L ξ) → Continuous L →
      ∀ ξ₀, L ξ₀ ∈ U3 → DifferentiableAt ℂ (fun ξ => ∫ t in s, F (L ξ) t) ξ₀ := by
    intro L hLa hLc ξ₀ hξ₀
    have hS : IsOpen (L ⁻¹' U3) := hU3.preimage hLc
    have hd := differentiableOn_integral_of_bound (μ := volume.restrict s) hS
      (F := fun ξ t => F (L ξ) t) (g := G) (fun ξ hξ => hFm (L ξ) hξ) hG
      ((ae_restrict_iff' hs).mpr (Eventually.of_forall fun t ht ξ hξ => hFb (L ξ) hξ t ht))
      ((ae_restrict_iff' hs).mpr (Eventually.of_forall fun t ht ξ hξ =>
        ((hFa t ht _ hξ).comp (hLa ξ)).differentiableAt.differentiableWithinAt))
    exact hd.differentiableAt (hS.mem_nhds hξ₀)
  refine osgood3 hU3 hcont (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · exact hline (fun ξ => (ξ, p.2.1, p.2.2))
      (fun ξ => analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
      (continuous_id.prodMk continuous_const) p.1 hp
  · exact hline (fun η => (p.1, η, p.2.2))
      (fun η => analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) p.2.1 hp
  · exact hline (fun ζ => (p.1, p.2.1, ζ))
      (fun ζ => analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) p.2.2 hp

/-- `cos q⁰ = 1 - ψ₀²/2` is analytic at the points where `cosh u ≠ 0`. -/
theorem analyticAt_cosq0 {w : ℂ} (hw : Complex.cosh w ≠ 0) : AnalyticAt ℂ cosq0 w := by
  have hS : IsOpen {u : ℂ | Complex.cosh u ≠ 0} :=
    isOpen_ne_fun Complex.continuous_cosh continuous_const
  refine DifferentiableOn.analyticAt (s := {u : ℂ | Complex.cosh u ≠ 0}) (fun u hu => ?_)
    (hS.mem_nhds hw)
  exact (differentiableAt_cosq0 hu).differentiableWithinAt

/-- **`𝒫^u` is analytic in `(u, x, θ)`, for any family of background label trajectories**: if
`W(u, θ, z)` has the properties of `label_traj_gen_TSol` on `𝒰^{1/8}_κ × 𝕋_σ × {|z| ≤ R₀}` and is
analytic in `(u, θ, z)` on `𝒰° × 𝕋_σ × B(0, R₀)` for every `t ≤ 0`, then for `|z| < R₀` and complex
`|ν| ≤ ν₁` the function
`𝒫^u(u, x, θ) = ∫_{-∞}^0 e^{i(j(x + νt) + ℓ(θ + t/h))} (1 - cos q⁰(W(u, θ, z)(t))) dt` is
analytic on `𝒰° × 𝕋_σ × 𝕋_σ`. -/
theorem lemma_9_1_P_analytic_of_W {R₀ : ℝ} {g : TrigPoly} {σ ϱ₁ tS : ℝ} (hϱ₁ : 0 < ϱ₁)
    (htS0 : 0 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) {κ h : ℝ}
    (hκh : 0 < κ * h) {W : ℂ × ℂ × ℂ → ℝ → ℂ}
    (hW : (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      W (u₀, θ, z) 0 = u₀ ∧
      (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
        (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
      (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
      (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
      ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)))
    (hWan : ∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t)
      (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀)))
    {z : ℂ} (hz : ‖z‖ < R₀) {ν : ℂ} (hν : ‖ν‖ ≤ ν₁) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => ∫ t in Iic (0 : ℝ),
      cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
        * (1 - cosq0 (W (q.1, q.2.2, z) t)))
      (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ x : ℝ, x = Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4) := ⟨_, rfl⟩
  have hΦ0 : 0 < Φ := by rw [hΦ]; exact Real.exp_pos _
  have hzR : ‖z‖ ≤ R₀ := hz.le
  have hzb : z ∈ ball (0 : ℂ) R₀ := by rwa [mem_ball, dist_zero_right]
  have hU3 : IsOpen (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) :=
    (isOpen_UsetO κ h).prod ((isOpen_strip σ).prod (isOpen_strip σ))
  -- the trajectories avoid the zeros of `cosh`
  have hcosh : ∀ u ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ t ≤ (0 : ℝ),
      Complex.cosh (W (u, θ, z) t) ≠ 0 := by
    intro u hu θ hθ t ht
    obtain ⟨-, -, -, hre, htb⟩ := hW u hu θ hθ z hzR
    rcases le_or_gt (-tS) t with h1 | h1
    · refine cosh_ne_zero_of_D (ϱ₁ := ϱ₁) (ϱ₂ := 2 * tS + 1) (κ := 0) (h := h) hϱ₁.le
        (by simp) (Or.inr ?_)
      have hδ0 : 0 ≤ dltU u := hκh.le.trans hu.1
      have htb' : ‖W (u, θ, z) t - u - t‖ ≤ (dltU u + |t|) / 8 := by
        have := (htb t ⟨h1, ht⟩).trans (min_le_left _ _)
        linarith [abs_nonneg t]
      have := lemma_5_1_step1 (κ₁ := 0) (ξ := W (u, θ, z) t - u - t) hu hκh
        (by rw [zero_mul]; positivity) ht h1 htb'
      rwa [show u + (t : ℂ) + (W (u, θ, z) t - u - t) = W (u, θ, z) t by ring] at this
    · exact cosh_ne_zero_of_re_ne (by linarith [hre t h1.le])
  -- the majorant
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
      if t ≤ -tS then 25 / 2 * Φ * Real.exp (31 / 20 * (t + tS))
      else Φ * (8 * (aSing + tS)) ^ 2 / 2 / (κ * h - t) ^ 2 := ⟨_, rfl⟩
  have hGi : IntegrableOn G (Iic 0) := by
    rw [hG]
    exact integrableOn_step1_majorant hκh htS0
  refine analyticOnNhd_integral3 hU3 measurableSet_Iic (fun t ht => ?_) (fun q hq => ?_) hGi
    (fun q hq t ht => ?_)
  · -- analyticity of the integrand in `q`
    have ht0 : t ≤ 0 := ht
    intro q hq
    have hqU := UsetO_subset κ h hq.1
    have hc := hcosh q.1 hqU q.2.2 hq.2.2 t ht0
    have hmem : ((q.1, q.2.2, z) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀) :=
      ⟨hq.1, hq.2.2, hzb⟩
    have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => ((q.1, q.2.2, z) : ℂ × ℂ × ℂ)) q :=
      analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_const)
    have hWq : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => W (q.1, q.2.2, z) t) q :=
      AnalyticAt.comp (g := fun p => W p t)
        (f := fun q : ℂ × ℂ × ℂ => ((q.1, q.2.2, z) : ℂ × ℂ × ℂ)) (x := q)
        (hWan t ht0 _ hmem) hlin
    have hcos : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => cosq0 (W (q.1, q.2.2, z) t)) q :=
      AnalyticAt.comp (g := cosq0) (f := fun q : ℂ × ℂ × ℂ => W (q.1, q.2.2, z) t) (x := q)
        (analyticAt_cosq0 hc) hWq
    have ha1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) q := analyticAt_fst.comp analyticAt_snd
    have ha2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) q := analyticAt_snd.comp analyticAt_snd
    have hlinE : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ =>
        I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h))) q :=
      analyticAt_const.mul ((analyticAt_const.mul (ha1.add analyticAt_const)).add
        (analyticAt_const.mul (ha2.add analyticAt_const)))
    have hexp : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ =>
        cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))) q := hlinE.cexp
    exact hexp.mul (analyticAt_const.sub hcos)
  · -- measurability: continuity in `t`
    have hqU := UsetO_subset κ h hq.1
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Iic
    have hc := hcosh q.1 hqU q.2.2 hq.2.2 t ht
    have h1 : ContinuousAt (W (q.1, q.2.2, z)) t :=
      ((hW q.1 hqU q.2.2 hq.2.2 z hzR).2.1 t ht).continuousAt
    have h2 : ContinuousAt (fun t => cosq0 (W (q.1, q.2.2, z) t)) t :=
      (differentiableAt_cosq0 hc).continuousAt.comp h1
    have h3 : ContinuousAt (fun t : ℝ =>
        cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))) t := by
      fun_prop
    exact (h3.mul (continuousAt_const.sub h2)).continuousWithinAt
  · -- the bound
    have ht0 : t ≤ 0 := ht
    have hqU := UsetO_subset κ h hq.1
    obtain ⟨-, -, hψ, hre, -⟩ := hW q.1 hqU q.2.2 hq.2.2 z hzR
    have hδ : 0 < dltU q.1 := lt_of_lt_of_le hκh hqU.1
    have hx : |q.2.1.im| ≤ σ := hq.2.1.le
    have hθ : |q.2.2.im| ≤ σ := hq.2.2.le
    have h1 := step1_integrand_le j ℓ (h := h) hx hθ hν hν₁ hϱ₁ hΦ hψ hre hδ ht0
    refine h1.trans ?_
    rw [hG]
    rcases le_or_gt t (-tS) with h2 | h2
    · simp only [h2, ↓reduceIte, le_refl]
    · simp only [not_le.mpr h2, ↓reduceIte]
      have hkt : 0 < κ * h - t := by linarith
      have hle : (κ * h - t) ^ 2 ≤ (dltU q.1 - t) ^ 2 := by
        have : κ * h - t ≤ dltU q.1 - t := by linarith [hqU.1]
        exact pow_le_pow_left₀ hkt.le this 2
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle


/-- **`𝒫^u` is analytic in `(u, x, θ)`** (the solution `TSol` of (E1)): there are `κ_*`, `h₃ > 0`
such that for `κ ≥ κ_*`, `0 < h < h₃` the background label trajectories `W(u, θ, z)` of
`label_traj_analytic_TSol` give, for `|z| < R₀` and complex `|ν| ≤ ν₁`, a function
`𝒫^u(u, x, θ) = ∫_{-∞}^0 e^{i(j(x + νt) + ℓ(θ + t/h))} (1 - cos q⁰(W(u, θ, z)(t))) dt` analytic on
`𝒰° × 𝕋_σ × 𝕋_σ`. -/
theorem lemma_9_1_P_analytic_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
          W (u₀, θ, z) 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
            (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
        (∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t)
          (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀))) ∧
        ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => ∫ t in Iic (0 : ℝ),
            cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
              * (1 - cosq0 (W (q.1, q.2.2, z) t)))
            (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS₁, h₁, hh₁, han⟩ := label_traj_analytic_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨max κS₁ 1, h₁, hh₁, fun κ hκ h hh hlt => ?_⟩
  obtain ⟨W, hW, hWan⟩ := han κ ((le_max_left _ _).trans hκ) h hh hlt
  have hκh : 0 < κ * h := mul_pos (by linarith [(le_max_right κS₁ 1).trans hκ]) hh
  exact ⟨W, hW, hWan, fun z hz ν hν =>
    lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW hWan hz hν⟩

end Separatrix.Dynamics
