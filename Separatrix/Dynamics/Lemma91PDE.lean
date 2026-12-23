module

public import Separatrix.Dynamics.Lemma91Analytic

/-!
# Lemma 9.1, equation (9.4) for the unstable branch

Step 1 of the proof of Lemma 9.1 states that along the background label
trajectory `d/ds 𝒫^u(U(s), α + ωs) = φ(α + ωs)(1 - cos q⁰(U(s)))`, that is, equation (9.4):
`[(1 + E^u) ∂_u + ω · ∂_α] 𝒫^u = ½ ψ₀² φ`. Here this is proved for the solution `TSol` of (E1):
`𝒫^u` is analytic in `(u, x, θ)` (`lemma_9_1_P_analytic_TSol`), the background trajectory with the
label `U(s)` and the phase `θ + s/h` is the shifted trajectory `τ ↦ U(s + τ)` (uniqueness), so
`𝒫^u(U(s), α + ωs) = ∫_{-∞}^s φ(α + ωσ)(1 - cos q⁰(U(σ))) dσ`, and the derivative at `s = 0`
from the left is computed in two ways.

* `hasDerivWithinAt_integral_Iic`: `d/ds ∫_{-∞}^s F = F(0)` at `s = 0` from the left.
* `Eu_along_TSol`: `|E^u| ≤ 1/10` along the label trajectories in the tube of Lemma 5.1.
* `lemma_9_1_eq_9_4_TSol`: **equation (9.4)**:
  `(1 + E^u(u, θ)) ∂_u 𝒫^u + ν ∂_x 𝒫^u + h^{-1} ∂_θ 𝒫^u = φ(x, θ)(1 - cos q⁰(u))` on
  `𝒰° × 𝕋_σ × 𝕋_σ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- **The derivative of `∫_{-∞}^s F` at `s = 0` from the left** is `F(0)`, for `F` integrable and
continuous on `(-∞, 0]`. -/
theorem hasDerivWithinAt_integral_Iic {F : ℝ → ℂ} (hF : IntegrableOn F (Iic 0))
    (hc : ContinuousOn F (Iic 0)) :
    HasDerivWithinAt (fun s => ∫ σ in Iic s, F σ) (F 0) (Iic 0) 0 := by
  have hint : IntervalIntegrable F volume (-1) 0 :=
    (hc.mono Icc_subset_Iic_self).intervalIntegrable_of_Icc (by norm_num)
  have hmeas : StronglyMeasurableAtFilter F (𝓝[Iic 0] 0) :=
    hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Iic 0
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Iic 0) (t := Iic 0) hint hmeas
    (hc 0 (show (0 : ℝ) ∈ Iic 0 from le_rfl))
  have heq : EqOn (fun s => ∫ σ in Iic s, F σ)
      (fun s => (∫ σ in Iic (-1 : ℝ), F σ) + ∫ σ in (-1 : ℝ)..s, F σ) (Iic 0) := by
    intro s hs
    have h1 := intervalIntegral.integral_Iic_sub_Iic
      (hF.mono_set (Iic_subset_Iic.mpr (by norm_num : (-1 : ℝ) ≤ 0)))
      (hF.mono_set (Iic_subset_Iic.mpr hs))
    change ∫ σ in Iic s, F σ = (∫ σ in Iic (-1 : ℝ), F σ) + ∫ σ in (-1 : ℝ)..s, F σ
    rw [← h1]
    ring
  exact (hd.const_add _).congr_of_mem heq (show (0 : ℝ) ∈ Iic 0 from le_rfl)

/-- **`|E^u| ≤ 1/10` along the label trajectories**: there are `κ_*`, `h₃ > 0` such that for
`κ ≥ κ_*`, `0 < h < h₃`, `u₀ ∈ 𝒰^{1/8}_κ`, `|z| ≤ R₀`, every `U` in the tube
`|U(t) - u₀ - t| ≤ d(t)/8` on `[-t_*, 0]` with `Re U ≤ -ϱ₁ - 1` beyond satisfies
`|E^u(U(t), ϑ; z)| ≤ 1/10` for `t ≤ 0` and every phase `ϑ ∈ 𝕋_σ` (Lemma 5.1(3) with
`κ ≥ 32 C₁R₀` on `[-t_*, 0]`, the bound of (E1) in `D^loc` beyond). -/
theorem Eu_along_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ U : ℝ → ℂ,
      (∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) →
      (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1) →
      ∀ ϑ ∈ strip σ, ∀ t ≤ (0 : ℝ), ‖Eu (TSol g h) (U t) ϑ z‖ ≤ 1 / 10 := by
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, hCEh, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨max (max (2 * κ₁) (32 * C₁ * R₀)) 1, h₁, hh₁, ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ z hz U htube htail ϑ hϑ t ht
  have hκ2 : 2 * κ₁ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ32 : 32 * C₁ * R₀ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hκh : 0 < κ * h := mul_pos hκ0 hh
  have hT := hsol h hh hlt
  have hδ : κ * h ≤ dltU u₀ := hu₀.1
  have hκ₁δ : κ₁ * h ≤ dltU u₀ / 2 := by nlinarith
  rcases le_or_gt (-tS) t with h1 | h1
  · have hb := lemma_5_1_item3_point' (ξ := U t - u₀ - t) hT hu₀ hκh hκ₁δ ht h1
      (htube t ⟨h1, ht⟩) hϑ hz hCE.le hh.le
    rw [show u₀ + (t : ℂ) + (U t - u₀ - t) = U t by ring, ← hC₁] at hb
    refine hb.trans ?_
    have hd0 : 0 < dltU u₀ + |t| := lt_of_lt_of_le hκh (hδ.trans (by linarith [abs_nonneg t]))
    have h2 : C₁ * ‖z‖ * h ≤ C₁ * R₀ * h := by gcongr
    have h3 : κ * h ≤ dltU u₀ + |t| := hδ.trans (by linarith [abs_nonneg t])
    calc C₁ * ‖z‖ * h / (dltU u₀ + |t|) ≤ C₁ * R₀ * h / (κ * h) := by
          rw [div_le_div_iff₀ hd0 hκh]
          have : 0 ≤ C₁ * R₀ * h := by positivity
          nlinarith
      _ = C₁ * R₀ / κ := by field_simp
      _ ≤ 1 / 10 := by
          rw [div_le_iff₀ hκ0]
          linarith
  · have hloc : U t ∈ Dloc ϱ₁ := by
      change (U t).re < -ϱ₁
      linarith [htail t h1.le]
    calc ‖Eu (TSol g h) (U t) ϑ z‖ ≤ C_E * ‖z‖ * h := hT.bound_loc _ hloc _ hϑ _ hz
      _ ≤ C_E * R₀ * h₁ := by
          have : 0 ≤ C_E := hCE.le
          have : ‖z‖ * h ≤ R₀ * h₁ := mul_le_mul hz hlt.le hh.le hR₀.le
          nlinarith
      _ ≤ 1 / 10 := hCEh

/-- **Equation (9.4) for the unstable branch, for any family of background label trajectories**:
there are `κ_*`, `h₃ > 0` such that for `κ ≥ κ_*`, `0 < h < h₃` and every family `W(u, θ, z)` with
the properties of `label_traj_gen_TSol`, analytic in `(u, θ, z)`, the function
`𝒫^u(u, x, θ) = ∫_{-∞}^0 e^{i(j(x + νt) + ℓ(θ + t/h))} (1 - cos q⁰(W(u, θ, z)(t))) dt`
(`|z| < R₀`, complex `|ν| ≤ ν₁`) satisfies
`[(1 + E^u(u, θ)) ∂_u + ν ∂_x + h^{-1} ∂_θ] 𝒫^u = e^{i(jx + ℓθ)} (1 - cos q⁰(u))` on
`𝒰° × 𝕋_σ × 𝕋_σ` (`1 - cos q⁰ = ψ₀²/2`). -/
theorem lemma_9_1_eq_9_4_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
          W (u₀, θ, z) 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
            (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) →
        (∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t)
          (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀))) →
        ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          ∀ u ∈ UsetO κ h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            fderiv ℂ (fun q : ℂ × ℂ × ℂ => ∫ t in Iic (0 : ℝ),
              cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
                * (1 - cosq0 (W (q.1, q.2.2, z) t))) (u, x, θ)
              ((1 + Eu (TSol g h) u θ z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
              = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS₂, h₂, hh₂, huniq⟩ := label_traj_gen_unique_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₃, h₃, hh₃, hEu⟩ := Eu_along_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨Φ, hΦ⟩ : ∃ x : ℝ, x = Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4) := ⟨_, rfl⟩
  refine ⟨max κS₂ (max κS₃ 1), min h₂ h₃, lt_min hh₂ hh₃, ?_⟩
  intro κ hκ h hh hlt W hW hWan z hz ν hν u hu x hx θ hθ
  have hκ2 : κS₂ ≤ κ := (le_max_left _ _).trans hκ
  have hκ3 : κS₃ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ4 : 1 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_left _ _)
  have hlt₃ : h < h₃ := hlt.trans_le (min_le_right _ _)
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hPa := lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW hWan hz hν
  have hzR : ‖z‖ ≤ R₀ := hz.le
  have hu' := UsetO_subset κ h hu
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  -- the properties in the form of the uniqueness theorem
  have h8 : ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ' ∈ strip σ, ∀ t ∈ Icc (-tS) (0 : ℝ),
      ‖W (u₀, θ', z) t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8 := by
    intro u₀ hu₀ θ' hθ' t ht
    have hδ0 : 0 ≤ dltU u₀ := hκh.le.trans hu₀.1
    have := ((hW u₀ hu₀ θ' hθ' z hzR).2.2.2.2 t ht).trans (min_le_left _ _)
    linarith [abs_nonneg t]
  have htl : ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ' ∈ strip σ, ∀ t ≤ -tS,
      (W (u₀, θ', z) t).re ≤ -ϱ₁ - 1 := by
    intro u₀ hu₀ θ' hθ' t ht
    linarith [(hW u₀ hu₀ θ' hθ' z hzR).2.2.2.1 t ht]
  obtain ⟨h0, hd, hψ, hre, -⟩ := hW u hu' θ hθ z hzR
  have hEuW : ∀ t ≤ (0 : ℝ), ‖Eu (TSol g h) (W (u, θ, z) t) (θ + t / h) z‖ ≤ 1 / 10 :=
    fun t ht => hEu κ hκ3 h hh hlt₃ u hu' z hzR (W (u, θ, z)) (h8 u hu' θ hθ)
      (htl u hu' θ hθ) _ (hstrip t) t ht
  -- the flow property: the trajectory with the label `U(s)` and the phase `θ + s/h`
  have hflow : ∀ s ≤ (0 : ℝ), W (u, θ, z) s ∈ Uset (1 / 8) κ h →
      ∀ τ ≤ (0 : ℝ), W (W (u, θ, z) s, θ + s / h, z) τ = W (u, θ, z) (s + τ) := by
    intro s hs hws τ hτ
    have hθs := hstrip s
    obtain ⟨g0, gd, -, -, -⟩ := hW _ hws _ hθs z hzR
    have hVd : ∀ τ ≤ (0 : ℝ), HasDerivAt (fun τ => W (u, θ, z) (s + τ))
        (1 + Eu (TSol g h) (W (u, θ, z) (s + τ)) (θ + s / h + τ / h) z) τ := by
      intro τ hτ
      have h' := (hd (s + τ) (by linarith)).comp_const_add s τ
      have e : θ + (((s + τ : ℝ)) : ℂ) / h = θ + (s : ℂ) / h + (τ : ℂ) / h := by
        push_cast
        ring
      rw [e] at h'
      exact h'
    have hVt : ∀ τ ∈ Icc (-tS) (0 : ℝ), ‖W (u, θ, z) (s + τ) - W (u, θ, z) s - τ‖
        ≤ (dltU (W (u, θ, z) s) + |τ|) / 8 := by
      intro τ hτ
      have hδ0 : 0 ≤ dltU (W (u, θ, z) s) := hκh.le.trans hws.1
      have hder : ∀ σ' ∈ Icc (s + τ) s, HasDerivWithinAt (fun σ : ℝ => W (u, θ, z) σ - σ)
          (Eu (TSol g h) (W (u, θ, z) σ') (θ + σ' / h) z) (Icc (s + τ) s) σ' := by
        intro σ' hσ'
        have h1 := hd σ' (by linarith [hσ'.2])
        have h2 := (hasDerivAt_id' σ').ofReal_comp
        have h3 := (h1.sub h2).hasDerivWithinAt (s := Icc (s + τ) s)
        convert h3 using 1
        push_cast
        ring
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder
        (fun σ' hσ' => hEuW σ' (by linarith [hσ'.2])) s ⟨by linarith [hτ.2], le_rfl⟩
      have e : W (u, θ, z) (s + τ) - W (u, θ, z) s - τ
          = -((W (u, θ, z) s - s) - (W (u, θ, z) (s + τ) - ((s + τ : ℝ) : ℂ))) := by
        push_cast
        ring
      rw [e, norm_neg, abs_of_nonpos hτ.2]
      calc _ ≤ 1 / 10 * (s - (s + τ)) := hmv
        _ ≤ (dltU (W (u, θ, z) s) + -τ) / 8 := by linarith [hτ.2]
    exact huniq κ hκ2 h hh hlt₂ _ hws _ hθs z hzR (W (W (u, θ, z) s, θ + s / h, z))
      (fun τ => W (u, θ, z) (s + τ)) g0 (by simp) gd hVd (h8 _ hws _ hθs) hVt
      (htl _ hws _ hθs) (fun τ hτ => htl u hu' θ hθ (s + τ) (by linarith)) τ hτ
  -- `𝒫^u` along the trajectory
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ × ℂ × ℂ → ℂ, P = fun q => ∫ t in Iic (0 : ℝ),
      cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
        * (1 - cosq0 (W (q.1, q.2.2, z) t)) := ⟨_, rfl⟩
  rw [← hPdef] at hPa
  rw [← hPdef]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℂ, F = fun r : ℝ =>
      cexp (I * (j * (x + ν * r) + ℓ * (θ + r / h))) * (1 - cosq0 (W (u, θ, z) r)) := ⟨_, rfl⟩
  have halong : ∀ s ≤ (0 : ℝ), W (u, θ, z) s ∈ Uset (1 / 8) κ h →
      P (W (u, θ, z) s, x + ν * s, θ + s / h) = ∫ σ in Iic s, F σ := by
    intro s hs hws
    have hT := setIntegral_Iic_comp_add F 0 s
    rw [add_zero] at hT
    rw [← hT, hPdef]
    dsimp only
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    rw [hflow s hs hws t ht, hFdef]
    dsimp only
    congr 2
    push_cast
    ring
  -- the left derivative of `∫_{-∞}^s F`
  have hcosh : ∀ t ≤ (0 : ℝ), Complex.cosh (W (u, θ, z) t) ≠ 0 := by
    intro t ht
    rcases le_or_gt (-tS) t with h1 | h1
    · refine cosh_ne_zero_of_D (ϱ₁ := ϱ₁) (ϱ₂ := 2 * tS + 1) (κ := 0) (h := h) hϱ₁.le
        (by simp) (Or.inr ?_)
      have := lemma_5_1_step1 (κ₁ := 0) (ξ := W (u, θ, z) t - u - t) hu' hκh
        (by rw [zero_mul]; exact div_nonneg (hκh.le.trans hu'.1) (by norm_num)) ht h1
        (h8 u hu' θ hθ t ⟨h1, ht⟩)
      rwa [show u + (t : ℂ) + (W (u, θ, z) t - u - t) = W (u, θ, z) t by ring] at this
    · exact cosh_ne_zero_of_re_ne (by linarith [htl u hu' θ hθ t h1.le])
  have hFc : ContinuousOn F (Iic 0) := by
    intro t ht
    rw [hFdef]
    have h1 : ContinuousAt (W (u, θ, z)) t := (hd t ht).continuousAt
    have h2 : ContinuousAt (fun t => cosq0 (W (u, θ, z) t)) t :=
      (differentiableAt_cosq0 (hcosh t ht)).continuousAt.comp h1
    have h3 : ContinuousAt (fun t : ℝ => cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))) t := by
      fun_prop
    exact (h3.mul (continuousAt_const.sub h2)).continuousWithinAt
  have hFi : IntegrableOn F (Iic 0) := by
    have hδ : 0 < dltU u := lt_of_lt_of_le hκh hu'.1
    have hGi := integrableOn_step1_majorant (A := Φ * (8 * (aSing + tS)) ^ 2 / 2)
      (B := 25 / 2 * Φ) hδ htS0
    refine hGi.mono' (hFc.aestronglyMeasurable measurableSet_Iic) ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    rw [hFdef]
    exact step1_integrand_le j ℓ (h := h) hx.le hθ.le hν hν₁ hϱ₁ hΦ hψ hre hδ ht
  have hG := hasDerivWithinAt_integral_Iic hFi hFc
  -- the chain rule along the curve `s ↦ (U(s), x + νs, θ + s/h)`
  have hcurve : HasDerivAt (fun s : ℝ => ((W (u, θ, z) s, x + ν * s, θ + s / h) : ℂ × ℂ × ℂ))
      ((1 + Eu (TSol g h) u θ z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ) 0 := by
    have h1 := hd 0 le_rfl
    rw [h0] at h1
    have h1' : HasDerivAt (W (u, θ, z)) (1 + Eu (TSol g h) u θ z) 0 := by simpa using h1
    have h2 : HasDerivAt (fun s : ℝ => x + ν * (s : ℂ)) ν 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul ν).const_add x
      simpa using this
    have h3 : HasDerivAt (fun s : ℝ => θ + (s : ℂ) / h) (1 / h : ℂ) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.div_const (h : ℂ)).const_add θ
      simpa using this
    exact h1'.prodMk (h2.prodMk h3)
  have hq0 : ((u, x, θ) : ℂ × ℂ × ℂ)
      = ((W (u, θ, z) 0, x + ν * ((0 : ℝ) : ℂ), θ + ((0 : ℝ) : ℂ) / h) : ℂ × ℂ × ℂ) := by
    rw [h0]
    simp
  have hPd : HasFDerivAt P (fderiv ℂ P (u, x, θ)) (u, x, θ) :=
    (hPa _ ⟨hu, hx, hθ⟩).differentiableAt.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hPd.restrictScalars ℝ) hcurve hq0
  have hΨ := hcomp.hasDerivWithinAt (s := Iic 0)
  -- the two derivatives coincide
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), W (u, θ, z) s ∈ UsetO κ h :=
    (hd 0 le_rfl).continuousAt.preimage_mem_nhds
      ((isOpen_UsetO κ h).mem_nhds (by rw [h0]; exact hu))
  have heq_ev : (P ∘ fun s : ℝ => ((W (u, θ, z) s, x + ν * s, θ + s / h) : ℂ × ℂ × ℂ))
      =ᶠ[𝓝[Iic 0] 0] fun s => ∫ σ in Iic s, F σ := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs1 hs2
    exact halong s hs2 (UsetO_subset κ h hs1)
  have hΨ' := hG.congr_of_eventuallyEq heq_ev (halong 0 le_rfl (by rw [h0]; exact hu'))
  have heq := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hΨ hΨ'
  change fderiv ℂ P (u, x, θ) ((1 + Eu (TSol g h) u θ z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ) = _ at heq
  rw [heq, hFdef]
  simp [h0]


/-- **Equation (9.4) for the unstable branch** (the solution `TSol` of (E1)): there are `κ_*`,
`h₃ > 0` such that for `κ ≥ κ_*`, `0 < h < h₃` the background label trajectories `W(u, θ, z)`
give, for `|z| < R₀` and complex `|ν| ≤ ν₁`, the analytic function
`𝒫^u(u, x, θ) = ∫_{-∞}^0 e^{i(j(x + νt) + ℓ(θ + t/h))} (1 - cos q⁰(W(u, θ, z)(t))) dt` with
`[(1 + E^u(u, θ)) ∂_u + ν ∂_x + h^{-1} ∂_θ] 𝒫^u = e^{i(jx + ℓθ)} (1 - cos q⁰(u))` on
`𝒰° × 𝕋_σ × 𝕋_σ` (`1 - cos q⁰ = ψ₀²/2`). -/
theorem lemma_9_1_eq_9_4_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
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
        ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => ∫ t in Iic (0 : ℝ),
            cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
              * (1 - cosq0 (W (q.1, q.2.2, z) t)))
            (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) ∧
          ∀ u ∈ UsetO κ h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            fderiv ℂ (fun q : ℂ × ℂ × ℂ => ∫ t in Iic (0 : ℝ),
              cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
                * (1 - cosq0 (W (q.1, q.2.2, z) t))) (u, x, θ)
              ((1 + Eu (TSol g h) u θ z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
              = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS₁, h₁, hh₁, han⟩ := label_traj_analytic_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₂, h₂, hh₂, heq⟩ := lemma_9_1_eq_9_4_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  refine ⟨max (max κS₁ κS₂) 1, min h₁ h₂, lt_min hh₁ hh₂, fun κ hκ h hh hlt => ?_⟩
  obtain ⟨W, hW, hWan⟩ := han κ ((le_max_left _ _).trans ((le_max_left _ _).trans hκ)) h hh
    (hlt.trans_le (min_le_left _ _))
  have hκh : 0 < κ * h := mul_pos (by linarith [(le_max_right (max κS₁ κS₂) 1).trans hκ]) hh
  exact ⟨W, hW, fun z hz ν hν => ⟨lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW hWan hz hν,
    heq κ ((le_max_right _ _).trans ((le_max_left _ _).trans hκ)) h hh
      (hlt.trans_le (min_le_right _ _)) W hW hWan z hz ν hν⟩⟩

end Separatrix.Dynamics
