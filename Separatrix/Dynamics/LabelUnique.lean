module

public import Separatrix.Dynamics.LabelTraj
public import Separatrix.Dynamics.Uniqueness
public import Separatrix.Dynamics.HalfTraj

/-!
# Uniqueness of the background label trajectory with `U(0) = 0`

The paper speaks of *the* background label trajectory `U` with `U(0) = 0`: the solution of
`U' = 1 + E^u(U, θ + t/h)` on `t ≤ 0`. The construction (`label_traj_TSol`) gives a solution that
stays in the tube `|U(t) - t| ≤ 1/10` on `[-t_*, 0]` and in the half-plane `Re U ≤ -ϱ₁ - 1` for
`t ≤ -t_*`. Here it is proved that it is the only such solution: on `[-t_*, 0]` by the uniqueness in
Lemma 5.1 (`lemma_5_1_label_TSol`), and for `t ≤ -t_*` because the field is Lipschitz on the
half-plane (Cauchy's inequality in `D^loc`), with the backward uniqueness theorem for ODEs.

* `Eu_lipschitz_tail`: `u ↦ E^u(u, ϑ)` is Lipschitz on `Re u ≤ -ϱ₁ - 1` with constant
  `2 C_E R₀ h`.
* `label_traj_unique_TSol`: **two label trajectories with `U(0) = 0` and these bounds coincide.**
* `halfTraj_unique_TSol`: the same for two half-trajectories with the properties `IsHalfTraj`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped NNReal

/-- The field `u ↦ E^u(u, ϑ)` of a solution of (E1) is Lipschitz on the half-plane
`Re u ≤ -ϱ₁ - 1` with constant `2 C_E R₀ h` (Cauchy's inequality on the discs of radius `1/2`,
which lie in `D^loc`, where `|E^u| ≤ C_E R₀ h`). -/
theorem Eu_lipschitz_tail {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁h : 0 ≤ κ₁ * h)
    (hCE : 0 ≤ C_E) (hh : 0 ≤ h) {ϑ z : ℂ} (hϑ : ϑ ∈ strip σ) (hz : ‖z‖ ≤ R₀) :
    LipschitzOnWith (Real.toNNReal (2 * (C_E * R₀ * h))) (fun x => Eu T x ϑ z)
      {u : ℂ | u.re ≤ -ϱ₁ - 1} := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  obtain ⟨hGan, -, hEuG⟩ := e1Sol_sliceD hT hz1
  set G : ℂ × ℂ → ℂ := fun x => T x.1 x.2 z with hG
  have hcD : ∀ x ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, Complex.cosh x ≠ 0 :=
    fun x hx => cosh_ne_zero_of_D hϱ₁.le hκ₁h hx
  have hopen : IsOpen (Dloc ϱ₁) := isOpen_lt Complex.continuous_re continuous_const
  -- the field is holomorphic on `D^loc`
  have hd : DifferentiableOn ℂ (fun x => Eu T x ϑ z) (Dloc ϱ₁) := by
    intro x hx
    have hxD : x ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := Or.inl hx
    have h1 : DifferentiableAt ℂ (fun x' => partU G (x', ϑ)) x := by
      have hslice : HasDerivAt (fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
      exact (hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) hGan
        (show ((x, ϑ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ from ⟨hxD, hϑ⟩)
        hslice _).differentiableAt
    have h2 : DifferentiableAt ℂ psi0 x := (hasDerivAt_psi0 (hcD x hxD)).differentiableAt
    have hP0 : psi0 x ≠ 0 := div_ne_zero two_ne_zero (hcD x hxD)
    have hdiff : DifferentiableAt ℂ (fun x => partU G (x, ϑ) / psi0 x ^ 2 - 1) x :=
      (h1.div (h2.pow 2) (pow_ne_zero 2 hP0)).sub (differentiableAt_const _)
    have hev : (fun x => Eu T x ϑ z) =ᶠ[𝓝 x] fun x => partU G (x, ϑ) / psi0 x ^ 2 - 1 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hEuG (y, ϑ) ⟨Or.inl hy, hϑ⟩
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  have hsub : ∀ x : ℂ, x.re ≤ -ϱ₁ - 1 → closedBall x (1 / 2) ⊆ Dloc ϱ₁ := by
    intro x hx y hy
    have h1 := Complex.abs_re_le_norm (y - x)
    rw [Complex.sub_re] at h1
    have h2 : ‖y - x‖ ≤ 1 / 2 := by rw [mem_closedBall, dist_eq_norm] at hy; exact hy
    have h3 := (abs_le.mp (h1.trans h2)).2
    change y.re < -ϱ₁
    linarith
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx => ?_) (fun x hx => ?_)
    (convex_halfSpace_re_le (-ϱ₁ - 1))
  · exact hd.differentiableAt (hopen.mem_nhds (hsub x hx (mem_closedBall_self (by norm_num))))
  · have hdc : DiffContOnCl ℂ (fun x => Eu T x ϑ z) (ball x (1 / 2)) :=
      (hd.mono (closure_ball_subset_closedBall.trans (hsub x hx))).diffContOnCl
    have hbw : ∀ w ∈ sphere x (1 / 2), ‖Eu T w ϑ z‖ ≤ C_E * R₀ * h := fun w hw =>
      (hT.bound_loc w (hsub x hx (sphere_subset_closedBall hw)) ϑ hϑ z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hCE) hh)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdc hbw
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine hcauchy.trans (le_of_eq_of_le ?_ (Real.le_coe_toNNReal _))
    ring

/-- **Uniqueness of the background label trajectory**: for a solution of (E1) (`TSol`) and small
`h`, two solutions `U`, `V` of `U' = 1 + E^u(U, θ + t/h)` on `t ≤ 0` with `U(0) = V(0) = 0`, which
stay in the tube `|U(t) - t| ≤ 1/10` on `[-t_*, 0]` and in the half-plane `Re U ≤ -ϱ₁ - 1` for
`t ≤ -t_*`, coincide. The trajectory of `label_traj_TSol` has these properties, so it is the
background label trajectory of the paper. -/
theorem label_traj_unique_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ : ℝ, 0 < h₃ ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ U V : ℝ → ℂ, U 0 = 0 → V 0 = 0 →
      (∀ t : ℝ, t ≤ 0 → HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) →
      (∀ t : ℝ, t ≤ 0 → HasDerivAt V (1 + Eu (TSol g h) (V t) (θ + t / h) z) t) →
      (∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ 1 / 10) → (∀ t ∈ Icc (-tS) 0, ‖V t - t‖ ≤ 1 / 10) →
      (∀ t : ℝ, t ≤ -tS → (U t).re ≤ -ϱ₁ - 1) → (∀ t : ℝ, t ≤ -tS → (V t).re ≤ -ϱ₁ - 1) →
      ∀ t : ℝ, t ≤ 0 → U t = V t := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  have ha : 0 < aSing := lt_of_lt_of_le one_pos one_le_aSing
  obtain ⟨κ₁', κS, h₂, C₁, hh₂, hC₁, hlab⟩ := lemma_5_1_label_TSol hR₀ hg hσ hϱ₁ htS1 htS0
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ (lt_add_one ϱ₁)
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max κS 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min h₂ (min h₁ (aSing / κ)), lt_min hh₂ (lt_min hh₁ (by positivity)), ?_⟩
  intro h hh hlt θ hθ z hz U V hU0 hV0 hUd hVd hUt hVt hUr hVr
  have hlt₂ : h < h₂ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hlta : h < aSing / κ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 : dltU (0 : ℂ) = aSing := by simp [dltU]
  have hu₀ : (0 : ℂ) ∈ Uset (1 / 8) κ h := by
    refine ⟨?_, ?_⟩
    · rw [hd0]
      rw [lt_div_iff₀ hκ0] at hlta
      linarith
    · rw [hd0, Complex.zero_re, abs_zero]
      positivity
  obtain ⟨W, -, huniq, -⟩ := hlab κ (hκ ▸ le_max_left _ _) h hh hlt₂ 0 hu₀ θ hθ z hz
  -- on `[-t_*, 0]` both coincide with the trajectory of Lemma 5.1
  have htube : ∀ Y : ℝ → ℂ, (∀ t ∈ Icc (-tS) 0, ‖Y t - t‖ ≤ 1 / 10) →
      ∀ t ∈ Icc (-tS) 0, ‖Y t - 0 - t‖ ≤ (dltU 0 + |t|) / 8 := by
    intro Y hY t ht
    rw [sub_zero, hd0]
    have h1 := hY t ht
    have h2 : (1 : ℝ) ≤ aSing := one_le_aSing
    have h3 := abs_nonneg t
    linarith
  have hIcc : ∀ t ∈ Icc (-tS) 0, U t = V t := by
    intro t ht
    rw [huniq U hU0 (fun s hs => hUd s hs.2) (htube U hUt) t ht,
      huniq V hV0 (fun s hs => hVd s hs.2) (htube V hVt) t ht]
  -- for `t ≤ -t_*`: the field is Lipschitz on the half-plane
  intro t ht
  rcases le_or_gt (-tS) t with h1 | h1
  · exact hIcc t ⟨h1, ht⟩
  have hT := hsol h hh hlt₁
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  set S : Set ℂ := {u : ℂ | u.re ≤ -ϱ₁ - 1} with hS
  have hlip : ∀ s ∈ Ioc t (-tS), LipschitzOnWith (Real.toNNReal (2 * (C_E * R₀ * h)))
      (fun u => 1 + Eu (TSol g h) u (θ + s / h) z) S := by
    intro s _ x hx y hy
    have hL := Eu_lipschitz_tail hT hϱ₁ (by positivity) hCE.le hh.le (hstrip s) hz hx hy
    simpa [edist_add_left] using hL
  have hUc : ContinuousOn U (Icc t (-tS)) := fun s hs =>
    (hUd s (hs.2.trans (by linarith))).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc t (-tS)) := fun s hs =>
    (hVd s (hs.2.trans (by linarith))).continuousAt.continuousWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_left
    (v := fun s u => 1 + Eu (TSol g h) u (θ + s / h) z) (s := fun _ => S) hlip hUc
    (fun s hs => (hUd s (hs.2.trans (by linarith))).hasDerivWithinAt)
    (fun s hs => hUr s hs.2) hVc
    (fun s hs => (hVd s (hs.2.trans (by linarith))).hasDerivWithinAt)
    (fun s hs => hVr s hs.2) (hIcc (-tS) ⟨le_rfl, by linarith⟩)
  exact heq ⟨le_rfl, h1.le⟩

/-- **The background half-trajectory is unique**: two label trajectories with the properties
`IsHalfTraj` (for the same `h`, `θ`, `z`) that stay in the tube `|U(t) - t| ≤ 1/10` on `[-t_*, 0]`
and in the half-plane `Re U ≤ -ϱ₁ - 1` for `t ≤ -t_*` coincide. -/
theorem halfTraj_unique_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ : ℝ, 0 < h₃ ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ U V : ℝ → ℂ, IsHalfTraj g h θ z U → IsHalfTraj g h θ z V →
      (∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ 1 / 10) → (∀ t ∈ Icc (-tS) 0, ‖V t - t‖ ≤ 1 / 10) →
      (∀ t : ℝ, t ≤ -tS → (U t).re ≤ -ϱ₁ - 1) → (∀ t : ℝ, t ≤ -tS → (V t).re ≤ -ϱ₁ - 1) →
      ∀ t : ℝ, t ≤ 0 → U t = V t := by
  obtain ⟨h₃, hh₃, huniq⟩ := label_traj_unique_TSol hR₀ hg hσ hϱ₁ htS
  exact ⟨h₃, hh₃, fun h hh hlt θ hθ z hz U V hU hV hUt hVt hUr hVr =>
    huniq h hh hlt θ hθ z hz U V hU.zero hV.zero hU.label hV.label hUt hVt hUr hVr⟩

end Separatrix.Dynamics
