module

public import Separatrix.Dynamics.AngleChange
public import Separatrix.Dynamics.Osgood
public import Separatrix.Dynamics.NormsProps
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# The inverse of the change of angles is analytic (Lemma 7.2, item 4)

Item 4 of the straightening lemma states that the inverse `𝔞_y` of the
change of angles `𝔟_y : α ↦ α - g(α)` is analytic in `β`. Here this is proved for every `g`
satisfying the assumptions of `angle_change` (analytic in each angle on `𝕋²_ρ`,
`|g| ≤ ε ≤ ς/8`). The function `g` is `1/2`-Lipschitz on `𝕋²_{ρ-ς}`, hence continuous, hence
jointly analytic there by Osgood's lemma. The inverse `𝔞` is `2`-Lipschitz on `𝕋²_{ρ-3ς}`, and the
derivative `1 - g'` of `𝔟` is invertible since `‖g'‖ ≤ 1/2`. Hence `𝔞` is complex differentiable
(`HasFDerivAt.of_local_left_inverse`), and by Osgood's lemma again it is analytic.

* `osgood2`: Osgood's lemma in two variables (from `osgood3`).
* `isOpen_polyStrip`: `𝕋²_r` is open.
* `analyticOnNhd_of_separately`: a map `ℂ² → ℂ²` continuous on an open set and holomorphic in
  each variable separately is analytic there.
* `angle_change_inverse`: **the inverse `𝔞` of `𝔟` on `𝕋²_{ρ-3ς}`**: `𝔞(β) ∈ 𝕋²_{ρ-ς}`,
  `|𝔞(β) - β| ≤ 2ε`, `𝔟(𝔞(β)) = β`, `𝔞(𝔟(α)) = α`, and `𝔞` is analytic on `𝕋²_{ρ-3ς}`.

The smoothness of `𝔞_y` in `y` is proved in `Dynamics/AngleSmooth.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- **Osgood's lemma in two variables.** A function continuous on an open set of `ℂ × ℂ` and
holomorphic in each variable separately is analytic there. -/
theorem osgood2 {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun ξ => f (ξ, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun η => f (p.1, η)) p.2) :
    AnalyticOnNhd ℂ f U := by
  have hπc : Continuous fun p : ℂ × ℂ × ℂ => ((p.1, p.2.1) : ℂ × ℂ) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hU' : IsOpen ((fun p : ℂ × ℂ × ℂ => ((p.1, p.2.1) : ℂ × ℂ)) ⁻¹' U) := hU.preimage hπc
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => f (p.1, p.2.1))
      ((fun p : ℂ × ℂ × ℂ => ((p.1, p.2.1) : ℂ × ℂ)) ⁻¹' U) := by
    refine osgood3 hU' (hf.comp hπc.continuousOn fun p hp => hp) ?_ ?_ ?_
    · intro p hp
      exact h1 (p.1, p.2.1) hp
    · intro p hp
      exact h2 (p.1, p.2.1) hp
    · intro p _
      exact differentiableAt_const (f (p.1, p.2.1))
  intro q hq
  have hι : AnalyticAt ℂ (fun q : ℂ × ℂ => ((q.1, q.2, (0 : ℂ)) : ℂ × ℂ × ℂ)) q :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hmem : ((q.1, q.2, (0 : ℂ)) : ℂ × ℂ × ℂ) ∈
      (fun p : ℂ × ℂ × ℂ => ((p.1, p.2.1) : ℂ × ℂ)) ⁻¹' U := hq
  have h' := AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => f (p.1, p.2.1))
    (f := fun q : ℂ × ℂ => ((q.1, q.2, (0 : ℂ)) : ℂ × ℂ × ℂ)) (x := q) (hF _ hmem) hι
  exact h'

/-- `𝕋²_r` is open. -/
theorem isOpen_polyStrip (r : ℝ) : IsOpen (polyStrip r) :=
  ((isOpen_strip r).preimage continuous_fst).inter ((isOpen_strip r).preimage continuous_snd)

/-- A map `ℂ² → ℂ²` continuous on an open set and holomorphic in each variable separately is
analytic there (Osgood's lemma for each component). -/
theorem analyticOnNhd_of_separately {g : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hc : ContinuousOn g U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun ξ => g (ξ, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun η => g (p.1, η)) p.2) :
    AnalyticOnNhd ℂ g U := by
  have hA1 : AnalyticOnNhd ℂ (fun p => (g p).1) U :=
    osgood2 hU (continuous_fst.comp_continuousOn hc) (fun p hp => (h1 p hp).fst)
      (fun p hp => (h2 p hp).fst)
  have hA2 : AnalyticOnNhd ℂ (fun p => (g p).2) U :=
    osgood2 hU (continuous_snd.comp_continuousOn hc) (fun p hp => (h1 p hp).snd)
      (fun p hp => (h2 p hp).snd)
  intro p hp
  have h' := (hA1 p hp).prod (hA2 p hp)
  exact h'

/-- **Lemma 7.2, item 4: the inverse of the change of angles.** Under the assumptions of
`angle_change` there is a map `𝔞` with `𝔞(β) ∈ 𝕋²_{ρ-ς}`, `|𝔞(β) - β| ≤ 2ε` and
`𝔞(β) - g(𝔞(β)) = β` for `β ∈ 𝕋²_{ρ-3ς}`, which inverts `𝔟 : α ↦ α - g(α)` on `𝕋²_{ρ-ς}` and is
analytic on `𝕋²_{ρ-3ς}`. -/
theorem angle_change_inverse {g : ℂ × ℂ → ℂ × ℂ} {ρ ς ε : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => g (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => g (α₁, w)) {w : ℂ | |w.im| < ρ})
    (hb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ ε) :
    ∃ 𝔞 : ℂ × ℂ → ℂ × ℂ,
      (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧ ‖𝔞 β - β‖ ≤ 2 * ε ∧
        𝔞 β - g (𝔞 β) = β) ∧
      (∀ α ∈ polyStrip (ρ - ς), α - g α ∈ polyStrip (ρ - 3 * ς) → 𝔞 (α - g α) = α) ∧
      AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)) := by
  obtain ⟨hL, hinj, hsurj⟩ := angle_change hς hε hg1 hg2 hb
  have hex : ∀ β : ℂ × ℂ, ∃ α : ℂ × ℂ, β ∈ polyStrip (ρ - 3 * ς) →
      α ∈ polyStrip (ρ - ς) ∧ ‖α - β‖ ≤ 2 * ε ∧ α - g α = β := by
    intro β
    by_cases hβ : β ∈ polyStrip (ρ - 3 * ς)
    · obtain ⟨α, hα, h1, h2⟩ := hsurj β hβ
      exact ⟨α, fun _ => ⟨hα, h1, h2⟩⟩
    · exact ⟨β, fun h => absurd h hβ⟩
  choose 𝔞 h𝔞 using hex
  have hS : ∀ {r : ℝ}, r ≤ ρ → ∀ α ∈ polyStrip r, |α.1.im| < ρ ∧ |α.2.im| < ρ :=
    fun hr α hα => ⟨lt_of_lt_of_le hα.1 hr, lt_of_lt_of_le hα.2 hr⟩
  -- `g` is `1/2`-Lipschitz, hence analytic, on `𝕋²_{ρ-ς}`
  have hLip : LipschitzOnWith (1 / 2) g (polyStrip (ρ - ς)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have := hL x hx y hy
    norm_num at this ⊢
    exact this
  have hgA : AnalyticOnNhd ℂ g (polyStrip (ρ - ς)) := by
    refine analyticOnNhd_of_separately (isOpen_polyStrip _) hLip.continuousOn ?_ ?_
    · intro p hp
      have hp' := hS (by linarith) p hp
      exact (hg1 p.2 hp'.2).differentiableAt ((isOpen_strip ρ).mem_nhds hp'.1)
    · intro p hp
      have hp' := hS (by linarith) p hp
      exact (hg2 p.1 hp'.1).differentiableAt ((isOpen_strip ρ).mem_nhds hp'.2)
  -- `𝔞` is `2`-Lipschitz on `𝕋²_{ρ-3ς}`
  have hLa : LipschitzOnWith 2 𝔞 (polyStrip (ρ - 3 * ς)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hgxy := hL (𝔞 x) (h𝔞 x hx).1 (𝔞 y) (h𝔞 y hy).1
    have he : 𝔞 x - 𝔞 y = (x - y) + (g (𝔞 x) - g (𝔞 y)) := by
      linear_combination (h𝔞 x hx).2.2 - (h𝔞 y hy).2.2
    have hn : ‖𝔞 x - 𝔞 y‖ ≤ ‖x - y‖ + 1 / 2 * ‖𝔞 x - 𝔞 y‖ := by
      calc ‖𝔞 x - 𝔞 y‖ = ‖(x - y) + (g (𝔞 x) - g (𝔞 y))‖ := by rw [he]
        _ ≤ ‖x - y‖ + ‖g (𝔞 x) - g (𝔞 y)‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + 1 / 2 * ‖𝔞 x - 𝔞 y‖ := by gcongr
    push_cast
    linarith
  -- `𝔞` is complex differentiable on `𝕋²_{ρ-3ς}`
  have hD : ∀ β ∈ polyStrip (ρ - 3 * ς), DifferentiableAt ℂ 𝔞 β := by
    intro β hβ
    have hα := (h𝔞 β hβ).1
    have hgd := (hgA (𝔞 β) hα).differentiableAt.hasFDerivAt
    have hnorm : ‖fderiv ℂ g (𝔞 β)‖ < 1 := by
      have := hgd.le_of_lipschitzOn ((isOpen_polyStrip _).mem_nhds hα) hLip
      have h2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [h2] at this
      linarith
    set u := Units.oneSub (fderiv ℂ g (𝔞 β)) hnorm with hu
    set f' := ContinuousLinearEquiv.unitsEquiv ℂ (ℂ × ℂ) u with hf'
    have hb' : HasFDerivAt (fun α => α - g α) (f' : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (𝔞 β) := by
      refine ((hasFDerivAt_id (𝔞 β)).sub hgd).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun x => ?_
      rw [hf', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply, hu,
        Units.val_oneSub]
      simp
    have hcont : ContinuousAt 𝔞 β :=
      hLa.continuousOn.continuousAt ((isOpen_polyStrip _).mem_nhds hβ)
    have hev : ∀ᶠ y in 𝓝 β, 𝔞 y - g (𝔞 y) = y :=
      Filter.eventually_of_mem ((isOpen_polyStrip _).mem_nhds hβ) fun y hy => (h𝔞 y hy).2.2
    exact (HasFDerivAt.of_local_left_inverse hcont hb' hev).differentiableAt
  refine ⟨𝔞, h𝔞, fun α hα hb𝔞 => ?_, ?_⟩
  · -- `𝔞 ∘ 𝔟 = id`
    obtain ⟨hm, -, he⟩ := h𝔞 _ hb𝔞
    exact hinj _ hm α hα he
  · -- analyticity by Osgood's lemma
    refine analyticOnNhd_of_separately (isOpen_polyStrip _)
      (fun β hβ => (hD β hβ).continuousAt.continuousWithinAt) ?_ ?_
    · intro p hp
      exact (hD p hp).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const _))
    · intro p hp
      exact (hD p hp).comp p.2 ((differentiableAt_const _).prodMk differentiableAt_id)

end Separatrix.Dynamics
