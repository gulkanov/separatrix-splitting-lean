module

public import Separatrix.Dynamics.LabelHoloZ

/-!
# The background label trajectory is analytic in `(u₀, θ, z)`

The background label trajectory `U(t; u₀, θ, z)`
(`U' = 1 + E^u(U, θ + t/h; z)`, `U(0) = u₀`) of the solution `TSol` of (E1) is holomorphic in each
of the label `u₀` (`label_traj_holo_TSol`), the phase `θ` (`label_traj_holo_phase_TSol`) and the
amplitude `z` (`label_traj_holo_z_TSol`); the three families coincide by uniqueness
(`label_traj_gen_unique_TSol`). The trajectory is bounded for fixed `t`, so by Osgood's lemma for
bounded functions (`osgood3_of_bounded`) it is analytic in `(u₀, θ, z)` jointly. This is the
analyticity of the background part of the construction in Lemma 5.3 ("analytic in
`(u₀, α, z, ε)`") at `V = 0`.

* `label_traj_norm_le`: `|U(t)| ≤ 2a + t_* + 1 + 1.1 |t|` along a label trajectory with
  `|U - u₀ - t| ≤ 1/20` on `[-t_*, 0]` and `|U'| ≤ 1.1` beyond.
* `label_traj_analytic_TSol`: **the family `U(t; u₀, θ, z)` is analytic on
  `𝒰° × 𝕋_σ × B(0, R₀)` for every `t ≤ 0`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- **A bound of the label trajectory**: if `u₀ ∈ 𝒰^{1/8}_κ` (so `|u₀| ≤ 9a/8`),
`|U(t) - u₀ - t| ≤ 1/20` on `[-t_*, 0]` and `U' = 1 + F(t)` with `|F| ≤ 1/10` for `t ≤ -t_*`, then
`|U(t)| ≤ 2a + t_* + 1 + (11/10)|t|` for `t ≤ 0`. -/
theorem label_traj_norm_le {U : ℝ → ℂ} {F : ℝ → ℂ} {u₀ : ℂ} {κ h tS : ℝ}
    (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh : 0 ≤ κ * h) (htS0 : 0 ≤ tS)
    (htube : ∀ t ∈ Icc (-tS) (0 : ℝ), ‖U t - u₀ - t‖ ≤ 1 / 20)
    (hd : ∀ t ≤ -tS, HasDerivAt U (1 + F t) t) (hF : ∀ t ≤ -tS, ‖F t‖ ≤ 1 / 10) :
    ∀ t ≤ (0 : ℝ), ‖U t‖ ≤ 2 * aSing + tS + 1 + 11 / 10 * |t| := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hδ0 : 0 ≤ dltU u₀ := hκh.trans hu₀.1
  have hu : ‖u₀‖ ≤ 2 * aSing := by
    have h1 := Complex.norm_le_abs_re_add_abs_im u₀
    have h2 := hu₀.2
    have h3 : |u₀.im| ≤ aSing := by
      have : dltU u₀ = aSing - |u₀.im| := rfl
      linarith
    have h4 : dltU u₀ ≤ aSing := by
      have : dltU u₀ = aSing - |u₀.im| := rfl
      linarith [abs_nonneg u₀.im]
    linarith
  have hIcc : ∀ t ∈ Icc (-tS) (0 : ℝ), ‖U t‖ ≤ 2 * aSing + tS + 1 := by
    intro t ht
    have h1 := htube t ht
    have h2 : ‖(t : ℂ)‖ ≤ tS := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ht.2]
      linarith [ht.1]
    calc ‖U t‖ = ‖(U t - u₀ - t) + u₀ + t‖ := by ring_nf
      _ ≤ ‖U t - u₀ - t‖ + ‖u₀‖ + ‖(t : ℂ)‖ := norm_add₃_le
      _ ≤ 2 * aSing + tS + 1 := by linarith
  intro t ht
  rcases le_or_gt (-tS) t with h1 | h1
  · have := hIcc t ⟨h1, ht⟩
    linarith [abs_nonneg t]
  -- the mean value inequality on `[t, -t_*]`
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := U) (f' := fun s => 1 + F s)
    (a := t) (b := -tS) (C := 11 / 10)
    (fun s hs => (hd s hs.2).hasDerivWithinAt)
    (fun s hs => by
      calc ‖1 + F s‖ ≤ ‖(1 : ℂ)‖ + ‖F s‖ := norm_add_le _ _
        _ ≤ 11 / 10 := by rw [norm_one]; linarith [hF s hs.2.le])
    (-tS) ⟨h1.le, le_rfl⟩
  have hS := hIcc (-tS) ⟨le_rfl, by linarith⟩
  have habs : |t| = -t := abs_of_nonpos ht
  calc ‖U t‖ = ‖U (-tS) - (U (-tS) - U t)‖ := by ring_nf
    _ ≤ ‖U (-tS)‖ + ‖U (-tS) - U t‖ := norm_sub_le _ _
    _ ≤ 2 * aSing + tS + 1 + 11 / 10 * |t| := by
        rw [habs]
        nlinarith

/-- **The background label trajectory is analytic in `(u₀, θ, z)`**: for `R₀ > 0`, a profile `g`
with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `κ_*` and `h₃ > 0` such that for
`κ ≥ κ_*` and `0 < h < h₃` there is a family `W(u₀, θ, z)` of label trajectories of `TSol` with
the properties of `label_traj_gen_TSol` (`W(0) = u₀`, the equation for `t ≤ 0`, the tube
`|W - u₀ - t| ≤ min(d/16, 1/20)` on `[-t_*, 0]`, `Re W ≤ -ϱ₁ - 1 + 0.9 (t + t_*)` beyond; by
`label_traj_gen_unique_TSol` they determine it), such that `(u₀, θ, z) ↦ W(u₀, θ, z)(t)` is
analytic on `𝒰° × 𝕋_σ × B(0, R₀)` for every `t ≤ 0`. -/
theorem label_traj_analytic_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
          W (u₀, θ, z) 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
            (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
        ∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t)
          (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀)) := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  obtain ⟨κS₀, h₀, hh₀, hgen⟩ := label_traj_gen_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₁, h₁, hh₁, hu⟩ := label_traj_holo_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₂, h₂, hh₂, hθh⟩ := label_traj_holo_phase_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₃, h₃', hh₃', hzh⟩ := label_traj_holo_z_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₄, h₄, hh₄, huniq⟩ := label_traj_gen_unique_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κ₁, h₅, C_E, -, hh₅, hCE, hCEh, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  refine ⟨max (max κS₀ κS₁) (max (max κS₂ κS₃) (max κS₄ 1)),
    min (min h₀ h₁) (min (min h₂ h₃') (min h₄ h₅)),
    lt_min (lt_min hh₀ hh₁) (lt_min (lt_min hh₂ hh₃') (lt_min hh₄ hh₅)), ?_⟩
  intro κ hκ h hh hlt
  have hκ0 : κS₀ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ1 : κS₁ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκ2 : κS₂ ≤ κ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hκ
  have hκ3 : κS₃ ≤ κ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hκ
  have hκ4 : κS₄ ≤ κ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hκ
  have hκ5 : 1 ≤ κ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hκ
  have hlt₀ : h < h₀ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₁ : h < h₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt₂ : h < h₂ :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlt₃ : h < h₃' :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlt₄ : h < h₄ :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlt₅ : h < h₅ :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hT := hsol h hh hlt₅
  have hR₀' : 0 ≤ R₀ := hR₀.le
  have hCEh' : C_E * R₀ * h ≤ 1 / 10 := by
    have : C_E * R₀ * h ≤ C_E * R₀ * h₅ :=
      mul_le_mul_of_nonneg_left hlt₅.le (by positivity)
    linarith
  -- the family
  have hex : ∀ p : ℂ × ℂ × ℂ, ∃ U : ℝ → ℂ,
      (p.1 ∈ Uset (1 / 8) κ h ∧ p.2.1 ∈ strip σ ∧ ‖p.2.2‖ ≤ R₀) → (U 0 = p.1 ∧
        (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (p.2.1 + t / h) p.2.2) t) ∧
        (∀ t ∈ Icc (-tS) 0, ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (dltU p.1 + |t|)) ∧
        (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
        ∀ t ∈ Icc (-tS) 0, ‖U t - p.1 - t‖ ≤ min ((dltU p.1 + |t|) / 16) (1 / 20)) := by
    intro p
    by_cases hp : p.1 ∈ Uset (1 / 8) κ h ∧ p.2.1 ∈ strip σ ∧ ‖p.2.2‖ ≤ R₀
    · obtain ⟨U, hU⟩ := hgen κ hκ0 h hh hlt₀ p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
      exact ⟨U, fun _ => hU⟩
    · exact ⟨fun _ => p.1, fun h' => absurd h' hp⟩
  choose W hW using hex
  -- every label trajectory with the properties of `label_traj_gen_TSol` is `W`
  have hsame : ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ V : ℝ → ℂ,
      V 0 = u₀ → (∀ s ≤ 0, HasDerivAt V (1 + Eu (TSol g h) (V s) (θ + s / h) z) s) →
      (∀ s ∈ Icc (-tS) 0, ‖V s - u₀ - s‖ ≤ min ((dltU u₀ + |s|) / 16) (1 / 20)) →
      (∀ s ≤ -tS, (V s).re ≤ -ϱ₁ - 1 + 9 / 10 * (s + tS)) →
      ∀ s ≤ 0, W (u₀, θ, z) s = V s := by
    intro u₀ hu₀ θ hθ z hz V hV0 hVd hVt hVr
    obtain ⟨h0, hd, -, hre, htb⟩ := hW (u₀, θ, z) ⟨hu₀, hθ, hz⟩
    have hδ0 : 0 ≤ dltU u₀ := hκh.le.trans hu₀.1
    exact huniq κ hκ4 h hh hlt₄ u₀ hu₀ θ hθ z hz (W (u₀, θ, z)) V h0 hV0 hd hVd
      (fun s hs => (htb s hs).trans ((min_le_left _ _).trans (by linarith [abs_nonneg s])))
      (fun s hs => (hVt s hs).trans ((min_le_left _ _).trans (by linarith [abs_nonneg s])))
      (fun s hs => by linarith [hre s hs]) (fun s hs => by linarith [hVr s hs])
  refine ⟨W, fun u₀ hu₀ θ hθ z hz => hW (u₀, θ, z) ⟨hu₀, hθ, hz⟩, fun t ht => ?_⟩
  have hU3 : IsOpen (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀)) :=
    (isOpen_UsetO κ h).prod ((isOpen_strip σ).prod isOpen_ball)
  have hzR : ∀ z ∈ ball (0 : ℂ) R₀, ‖z‖ ≤ R₀ := fun z hz => by
    rw [mem_ball, dist_zero_right] at hz
    exact hz.le
  refine osgood3_of_bounded hU3 (M := 2 * aSing + tS + 1 + 11 / 10 * |t|) ?_ ?_ ?_ ?_
  · -- the bound
    intro p hp
    have hpU := UsetO_subset κ h hp.1
    obtain ⟨-, hd, -, hre, htb⟩ := hW p ⟨hpU, hp.2.1, hzR _ hp.2.2⟩
    have hstrip : ∀ s : ℝ, p.2.1 + (s : ℂ) / h ∈ strip σ := by
      intro s
      have him : (p.2.1 + (s : ℂ) / h).im = p.2.1.im := by simp [Complex.div_ofReal_im]
      change |(p.2.1 + (s : ℂ) / h).im| < σ
      rw [him]
      exact hp.2.1
    refine label_traj_norm_le hpU hκh.le htS0 (fun s hs => (htb s hs).trans (min_le_right _ _))
      (fun s hs => hd s (by linarith)) (fun s hs => ?_) t ht
    have hloc : W p s ∈ Dloc ϱ₁ := by
      change (W p s).re < -ϱ₁
      linarith [hre s hs]
    calc ‖Eu (TSol g h) (W p s) (p.2.1 + s / h) p.2.2‖ ≤ C_E * ‖p.2.2‖ * h :=
          hT.bound_loc _ hloc _ (hstrip s) _ (hzR _ hp.2.2)
      _ ≤ C_E * R₀ * h := by
          have := hzR _ hp.2.2
          gcongr
      _ ≤ 1 / 10 := hCEh'
  · -- holomorphy in the label
    intro p hp
    obtain ⟨Uf, hUf, hUh⟩ := hu κ hκ1 h hh hlt₁ p.2.1 hp.2.1 p.2.2 (hzR _ hp.2.2)
    have hd : DifferentiableAt ℂ (fun ξ => Uf ξ t) p.1 :=
      (hUh t ht).differentiableAt ((isOpen_UsetO κ h).mem_nhds hp.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_UsetO κ h).mem_nhds hp.1] with ξ hξ
    have hξU := UsetO_subset κ h hξ
    obtain ⟨h0, hd', -, hre, htb⟩ := hUf ξ hξU
    exact hsame ξ hξU p.2.1 hp.2.1 p.2.2 (hzR _ hp.2.2) (Uf ξ) h0 hd' htb hre t ht
  · -- holomorphy in the phase
    intro p hp
    have hpU := UsetO_subset κ h hp.1
    obtain ⟨Uθ, hUθ, hUh⟩ := hθh κ hκ2 h hh hlt₂ p.1 hpU p.2.2 (hzR _ hp.2.2)
    have hd : DifferentiableAt ℂ (fun η => Uθ η t) p.2.1 :=
      (hUh t ht).differentiableAt ((isOpen_strip σ).mem_nhds hp.2.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_strip σ).mem_nhds hp.2.1] with η hη
    obtain ⟨h0, hd', -, hre, htb⟩ := hUθ η hη
    exact hsame p.1 hpU η hη p.2.2 (hzR _ hp.2.2) (Uθ η) h0 hd' htb hre t ht
  · -- holomorphy in the amplitude
    intro p hp
    have hpU := UsetO_subset κ h hp.1
    obtain ⟨Uz, hUz, hUh⟩ := hzh κ hκ3 h hh hlt₃ p.1 hpU p.2.1 hp.2.1
    have hd : DifferentiableAt ℂ (fun ζ => Uz ζ t) p.2.2 :=
      (hUh t ht).differentiableAt (isOpen_ball.mem_nhds hp.2.2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hp.2.2] with ζ hζ
    obtain ⟨h0, hd', -, hre, htb⟩ := hUz ζ (hzR ζ hζ)
    exact hsame p.1 hpU p.2.1 hp.2.1 ζ (hzR ζ hζ) (Uz ζ) h0 hd' htb hre t ht

end Separatrix.Dynamics
