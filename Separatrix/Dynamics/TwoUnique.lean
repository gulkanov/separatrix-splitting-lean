module

public import Separatrix.Dynamics.TwoFirst
public import Separatrix.Dynamics.EuUnique

/-!
# Uniqueness of the solution of the Hamilton–Jacobi equation

The problem with the weak term. Two solutions `F₁`, `F₂` of (6.4) with the same `K` and
`ω`, for which `∂_u F_i = ψ₀² (1 + E_i)`, `|E_i| ≤ 1/10` near `Re u = -∞`, have the same derivative
`∂_u F`. Subtracting the equations gives the transport equation (6.5)
`(1 + ½(E₁ + E₂)) ∂_u G + ω · ∂_α G = 0` for `G = F₂ - F₁`, so `G` is constant along the
trajectories `U' = 1 + ½(E₁ + E₂)`, which tend to `-∞` as `t → -∞`, and there `∂_u G → 0`.

* `HJfar`: the properties used (near `Re u = -∞`); `HJfar.exists_traj`: the trajectories.
* `HJfar.unique_far`: **uniqueness of `∂_u F`** for `Re u < -2`.
* `unique_on`: uniqueness on a connected domain (the identity theorem).
* `dirU_zero_eq_TSol`: **for `τ = 0` the solution with two angles has the same `E^u` as the solution
  `TSol` of (E1)**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

namespace Two

/-- A solution of (6.4) for `Re u < -1` with `|∂_u F - ψ₀²| ≤ |ψ₀|²/10`. -/
structure HJfar (K : ℂ × ℂ → ℂ) (ω : ℝ × ℝ) (σ : ℝ) (F : ℂ × ℂ × ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F (Dloc 1 ×ˢ polyStrip σ)
  hj : ∀ p ∈ Dloc 1 ×ˢ polyStrip σ, dirD (0, ω.1, ω.2) F p + dirD (1, 0, 0) F p ^ 2
    / (2 * psi0 p.1 ^ 2) - K p.2 * psi0 p.1 ^ 2 / 2 = 0
  bound : ∀ p ∈ Dloc 1 ×ˢ polyStrip σ, ‖dirD (1, 0, 0) F p - psi0 p.1 ^ 2‖ ≤ ‖psi0 p.1‖ ^ 2 / 10

theorem psi0_ne_zero_Dloc {u : ℂ} (hu : u ∈ Dloc 1) : psi0 u ≠ 0 := by
  have h1 : u.re < -1 := hu
  exact div_ne_zero two_ne_zero (cosh_ne_zero_of_re_ne (by linarith))

/-- A function holomorphic for `Re x < -1` and bounded by `1/10` there is `1/5`-Lipschitz for
`Re x ≤ -2`. -/
theorem lipschitz_half_plane {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Dloc 1))
    (hb : ∀ x ∈ Dloc 1, ‖g x‖ ≤ 1 / 10) :
    LipschitzOnWith (1 / 5) g {x : ℂ | x.re ≤ -2} := by
  have hsub : ∀ x : ℂ, x.re ≤ -2 → closedBall x (1 / 2) ⊆ Dloc 1 := by
    intro x hx y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := (Complex.abs_re_le_norm (y - x)).trans hy
    rw [Complex.sub_re] at h1
    change y.re < -1
    linarith [(abs_le.mp h1).2]
  have hD : ∀ x : ℂ, x.re ≤ -2 → DifferentiableAt ℂ g x := fun x hx =>
    hg.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (hsub x hx (mem_closedBall_self (by norm_num))))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := {x : ℂ | x.re ≤ -2})
    (C := 1 / 5) (x := y) (y := x) (fun w hw => hD w hw) (fun w hw => by
      have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1 / 2)
        (C := 1 / 10) (by norm_num) (hg.diffContOnCl_ball (hsub w hw))
        (fun v hv => hb v (hsub w hw (sphere_subset_closedBall hv)))
      refine h2.trans (by norm_num)) (convex_halfSpace_re_le _) hy hx
  have e : (((1 / 5 : ℝ≥0)) : ℝ) = 1 / 5 := by push_cast; norm_num
  rw [e]
  exact h1

/-- **The trajectories of the averaged field** `U' = 1 + ½(E₁ + E₂)` for `Re u₀ ≤ -2`: they exist
for all `t ≤ 0`, tend to `-∞`, and `F₂ - F₁` is constant along them. -/
theorem HJfar.exists_traj {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {σ : ℝ} {F₁ F₂ : ℂ × ℂ × ℂ → ℂ}
    (h₁ : HJfar K ω σ F₁) (h₂ : HJfar K ω σ F₂) {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) {u₀ : ℂ}
    (hu₀ : u₀.re ≤ -2) : ∃ U : ℝ → ℂ,
      (∀ t ≤ 0, (U t).re ≤ u₀.re + 9 / 10 * t) ∧ (∀ t ≤ 0, ‖U t‖ ≤ ‖u₀‖ + 11 / 10 * |t|) ∧
      ∀ t ≤ 0, F₂ (U t, shiftA α ω t) - F₁ (U t, shiftA α ω t) = F₂ (u₀, α) - F₁ (u₀, α) := by
  have hloc : ∀ x : ℂ, x.re ≤ -2 → x ∈ Dloc 1 := fun x hx => by
    change x.re < -1
    linarith
  -- the averaged field
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℂ → ℂ, Φ = fun t x =>
      (dirD (1, 0, 0) F₁ (x, shiftA α ω t) + dirD (1, 0, 0) F₂ (x, shiftA α ω t))
        / (2 * psi0 x ^ 2) - 1 := ⟨_, rfl⟩
  have hw : ∀ F : ℂ × ℂ × ℂ → ℂ, HJfar K ω σ F → ∀ t : ℝ,
      DifferentiableOn ℂ (fun x => dirD (1, 0, 0) F (x, shiftA α ω t)) (Dloc 1) := by
    intro F hF t x hx
    have h1 := (analyticAt_dirD (hF.analytic (x, shiftA α ω t) ⟨hx, shiftA_mem hα ω t⟩)
      (1, 0, 0)).differentiableAt
    exact (DifferentiableAt.comp (g := dirD (1, 0, 0) F)
      (f := fun x : ℂ => ((x, shiftA α ω t) : ℂ × ℂ × ℂ)) x h1
      (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  have hψd : DifferentiableOn ℂ psi0 (Dloc 1) :=
    (psi0_differentiableOn (ϱ₂ := 2) (κ := 0) (h := 0) one_pos (by simp)).mono subset_union_left
  have hΦd : ∀ t, DifferentiableOn ℂ (Φ t) (Dloc 1) := by
    intro t
    rw [hΦ]
    refine DifferentiableOn.sub_const (DifferentiableOn.div ((hw F₁ h₁ t).add (hw F₂ h₂ t))
      ((hψd.pow 2).const_mul 2) fun x hx => ?_) _
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (psi0_ne_zero_Dloc hx))
  have hΦb : ∀ t, ∀ x ∈ Dloc 1, ‖Φ t x‖ ≤ 1 / 10 := by
    intro t x hx
    have hψ := psi0_ne_zero_Dloc hx
    have hψ2 : 0 < ‖psi0 x‖ ^ 2 := by
      have := norm_pos_iff.mpr hψ
      positivity
    have h3 := h₁.bound (x, shiftA α ω t) ⟨hx, shiftA_mem hα ω t⟩
    have h4 := h₂.bound (x, shiftA α ω t) ⟨hx, shiftA_mem hα ω t⟩
    simp only at h3 h4
    have e : Φ t x = ((dirD (1, 0, 0) F₁ (x, shiftA α ω t) - psi0 x ^ 2)
        + (dirD (1, 0, 0) F₂ (x, shiftA α ω t) - psi0 x ^ 2)) / (2 * psi0 x ^ 2) := by
      rw [hΦ]
      field_simp
      ring
    rw [e, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hΦc : ∀ x : ℂ, x.re ≤ -2 → Continuous fun t => Φ t x := by
    intro x hx
    rw [hΦ]
    have h3 : ∀ F : ℂ × ℂ × ℂ → ℂ, HJfar K ω σ F →
        Continuous fun t : ℝ => dirD (1, 0, 0) F (x, shiftA α ω t) := by
      intro F hF
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have h4 := (analyticAt_dirD (hF.analytic (x, shiftA α ω t) ⟨hloc x hx, shiftA_mem hα ω t⟩)
        (1, 0, 0)).continuousAt
      exact ContinuousAt.comp (g := dirD (1, 0, 0) F)
        (f := fun t : ℝ => ((x, shiftA α ω t) : ℂ × ℂ × ℂ)) h4
        ((continuous_const.prodMk (continuous_shiftA α ω)).continuousAt)
    exact (((h3 F₁ h₁).add (h3 F₂ h₂)).div_const _).sub continuous_const
  -- `G = F₂ - F₁` is constant along the trajectories
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ × ℂ → ℂ, G = fun p => F₂ p - F₁ p := ⟨_, rfl⟩
  have hGan : AnalyticOnNhd ℂ G (Dloc 1 ×ˢ polyStrip σ) := by
    rw [hG]
    exact h₂.analytic.sub h₁.analytic
  have hGv : ∀ v : ℂ × ℂ × ℂ, ∀ p ∈ Dloc 1 ×ˢ polyStrip σ,
      dirD v G p = dirD v F₂ p - dirD v F₁ p := by
    intro v p hp
    rw [hG]
    unfold dirD
    rw [fderiv_fun_sub (h₂.analytic p hp).differentiableAt (h₁.analytic p hp).differentiableAt]
    rfl
  obtain ⟨U, hU0, hUc, hUd, hUre⟩ := exists_backward_label (F := Φ) (c := -2) (K := 1 / 5) hΦc
    (fun t => lipschitz_half_plane (hΦd t) (hΦb t)) (fun t x hx => hΦb t x (hloc x hx)) hu₀
  have hUm : ∀ t ≤ 0, U t ∈ Dloc 1 := fun t ht => by
    have := hUre t ht
    change (U t).re < -1
    linarith
  refine ⟨U, hUre, fun t ht => ?_, fun t ht => ?_⟩
  · have h3 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := U) (a := t) (b := 0)
      (f' := fun s => 1 + Φ s (U s)) (C := 11 / 10)
      (hUc.mono fun s hs => hs.2) (fun s hs => (hUd s hs.2).hasDerivWithinAt)
      (fun s hs => (norm_add_le _ _).trans (by
        rw [norm_one]
        linarith [hΦb s (U s) (hUm s hs.2.le)])) 0 ⟨ht, le_rfl⟩
    rw [hU0] at h3
    have h4 : ‖U t‖ ≤ ‖u₀‖ + ‖u₀ - U t‖ := by
      have := norm_sub_norm_le (U t) u₀
      rw [norm_sub_rev] at this
      linarith
    rw [abs_of_nonpos ht]
    linarith
  · have hcG : ContinuousOn (fun s => G (U s, shiftA α ω s)) (Icc t 0) := by
      intro s hs
      have h5 := (hGan (U s, shiftA α ω s) ⟨hUm s hs.2, shiftA_mem hα ω s⟩).continuousAt
      exact ContinuousAt.comp_continuousWithinAt (g := G)
        (f := fun s : ℝ => ((U s, shiftA α ω s) : ℂ × ℂ × ℂ)) h5
        (((hUc s hs.2).mono (Icc_subset_Iic_self)).prodMk
          (continuous_shiftA α ω).continuousAt.continuousWithinAt)
    have h3 := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun s => G (U s, shiftA α ω s)) (a := t) (b := 0) (f' := fun _ => 0) (C := 0) hcG
      (fun s hs => by
        have hp : ((U s, shiftA α ω s) : ℂ × ℂ × ℂ) ∈ Dloc 1 ×ˢ polyStrip σ :=
          ⟨hUm s hs.2.le, shiftA_mem hα ω s⟩
        have hc : HasDerivAt (fun s : ℝ => ((U s, shiftA α ω s) : ℂ × ℂ × ℂ))
            (1 + Φ s (U s), (ω.1 : ℂ), (ω.2 : ℂ)) s := by
          refine (hUd s hs.2).prodMk (HasDerivAt.prodMk ?_ ?_)
          · have := ((hasDerivAt_id s).ofReal_comp.mul_const (ω.1 : ℂ)).const_add α.1
            simpa using this
          · have := ((hasDerivAt_id s).ofReal_comp.mul_const (ω.2 : ℂ)).const_add α.2
            simpa using this
        have h5 := ((hGan _ hp).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
          hc
        refine (h5.congr_deriv ?_).hasDerivWithinAt
        rw [ContinuousLinearMap.coe_restrictScalars']
        have e1 : ((1 + Φ s (U s), (ω.1 : ℂ), (ω.2 : ℂ)) : ℂ × ℂ × ℂ)
            = (1 + Φ s (U s)) • ((1, 0, 0) : ℂ × ℂ × ℂ) + (0, (ω.1 : ℂ), (ω.2 : ℂ)) := by
          ext <;> simp
        rw [e1, map_add, map_smul, smul_eq_mul]
        have h6 := hGv (1, 0, 0) _ hp
        have h7 := hGv (0, (ω.1 : ℂ), (ω.2 : ℂ)) _ hp
        unfold dirD at h6 h7
        rw [h6, h7]
        have h8 := h₁.hj _ hp
        have h9 := h₂.hj _ hp
        have hψ := psi0_ne_zero_Dloc (hUm s hs.2.le)
        simp only at h8 h9
        have e2 : 1 + Φ s (U s) = (dirD (1, 0, 0) F₁ (U s, shiftA α ω s)
            + dirD (1, 0, 0) F₂ (U s, shiftA α ω s)) / (2 * psi0 (U s) ^ 2) := by
          rw [hΦ]
          ring
        rw [e2]
        unfold dirD at h8 h9 ⊢
        linear_combination h9 - h8) (fun s _ => by rw [norm_zero]) 0 ⟨ht, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hU0, shiftA_zero] at h3
    rw [hG] at h3
    exact h3.symm

/-- **Uniqueness near `Re u = -∞`**: two solutions with the same `K` and `ω` have the same
`∂_u F` for `Re u < -2`. -/
theorem HJfar.unique_far {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {σ : ℝ} {F₁ F₂ : ℂ × ℂ × ℂ → ℂ}
    (h₁ : HJfar K ω σ F₁) (h₂ : HJfar K ω σ F₂) {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) {u : ℂ}
    (hu : u.re < -2) : dirD (1, 0, 0) F₁ (u, α) = dirD (1, 0, 0) F₂ (u, α) := by
  have hloc : ∀ x : ℂ, x.re ≤ -2 → x ∈ Dloc 1 := fun x hx => by
    change x.re < -1
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ × ℂ → ℂ, G = fun p => F₂ p - F₁ p := ⟨_, rfl⟩
  have hGan : AnalyticOnNhd ℂ G (Dloc 1 ×ˢ polyStrip σ) := by
    rw [hG]
    exact h₂.analytic.sub h₁.analytic
  have hGv : ∀ v : ℂ × ℂ × ℂ, ∀ p ∈ Dloc 1 ×ˢ polyStrip σ,
      dirD v G p = dirD v F₂ p - dirD v F₁ p := by
    intro v p hp
    rw [hG]
    unfold dirD
    rw [fderiv_fun_sub (h₂.analytic p hp).differentiableAt (h₁.analytic p hp).differentiableAt]
    rfl
  have htraj : ∀ u₀ : ℂ, u₀.re ≤ -2 → ∃ U : ℝ → ℂ,
      (∀ t ≤ 0, (U t).re ≤ u₀.re + 9 / 10 * t) ∧ (∀ t ≤ 0, ‖U t‖ ≤ ‖u₀‖ + 11 / 10 * |t|) ∧
      ∀ t ≤ 0, G (U t, shiftA α ω t) = G (u₀, α) := by
    intro u₀ hu₀
    rw [hG]
    exact h₁.exists_traj h₂ hα hu₀
  -- `G(u₀, α) = G(u₁, α)` for all labels with `Re ≤ -2`
  have hconst : ∀ u₀ u₁ : ℂ, u₀.re ≤ -2 → u₁.re ≤ -2 → G (u₀, α) = G (u₁, α) := by
    intro u₀ u₁ hu₀ hu₁
    obtain ⟨U, hUre, hUn, hUG⟩ := htraj u₀ hu₀
    obtain ⟨V, hVre, hVn, hVG⟩ := htraj u₁ hu₁
    have hbd : ∀ L : ℝ, 0 ≤ L → ‖G (u₀, α) - G (u₁, α)‖
        ≤ 5 * Real.exp (-(9 / 5 * L)) * (‖u₀‖ + ‖u₁‖ + 11 / 5 * L) := by
      intro L hL
      have hL0 : -L ≤ 0 := by linarith
      have h3 := hUre (-L) hL0
      have h4 := hVre (-L) hL0
      rw [← hUG (-L) hL0, ← hVG (-L) hL0]
      have hdG : ∀ x : ℂ, x.re ≤ -2 - 9 / 10 * L → HasDerivAt (fun x => G (x, shiftA α ω (-L)))
          (dirD (1, 0, 0) G (x, shiftA α ω (-L))) x := by
        intro x hx
        have hp : ((x, shiftA α ω (-L)) : ℂ × ℂ × ℂ) ∈ Dloc 1 ×ˢ polyStrip σ :=
          ⟨hloc x (by linarith), shiftA_mem hα ω _⟩
        exact hasDerivAt_dirU (F := G) (u := x) (θ := (shiftA α ω (-L)).1)
          (z := (shiftA α ω (-L)).2) (hGan _ hp).differentiableAt
      have h5 := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun x => G (x, shiftA α ω (-L))) (s := {x : ℂ | x.re ≤ -2 - 9 / 10 * L})
        (C := 5 * Real.exp (-(9 / 5 * L))) (x := V (-L)) (y := U (-L))
        (fun x hx => (hdG x hx).differentiableAt) (fun x hx => by
          have hx' : x.re ≤ -2 - 9 / 10 * L := hx
          have hxl : x ∈ Dloc 1 := hloc x (by linarith)
          have hp : ((x, shiftA α ω (-L)) : ℂ × ℂ × ℂ) ∈ Dloc 1 ×ˢ polyStrip σ :=
            ⟨hxl, shiftA_mem hα ω _⟩
          rw [(hdG x hx).deriv, hGv _ _ hp]
          have h6 := h₁.bound _ hp
          have h7 := h₂.bound _ hp
          simp only at h6 h7
          have h8 := norm_psi0_le_of_re_le (u := x) (by linarith)
          have h9 : ‖psi0 x‖ ^ 2 ≤ 25 * Real.exp (-(9 / 5 * L)) := by
            calc ‖psi0 x‖ ^ 2 ≤ (5 * Real.exp x.re) ^ 2 := by gcongr
              _ = 25 * Real.exp (2 * x.re) := by
                  rw [mul_pow, ← Real.exp_natCast_mul]
                  norm_num
              _ ≤ 25 * Real.exp (-(9 / 5 * L)) := by
                  gcongr
                  linarith
          have e : dirD (1, 0, 0) F₂ (x, shiftA α ω (-L)) - dirD (1, 0, 0) F₁ (x, shiftA α ω (-L))
              = (dirD (1, 0, 0) F₂ (x, shiftA α ω (-L)) - psi0 x ^ 2)
                - (dirD (1, 0, 0) F₁ (x, shiftA α ω (-L)) - psi0 x ^ 2) := by ring
          rw [e]
          refine (norm_sub_le _ _).trans ?_
          linarith) (convex_halfSpace_re_le _)
        (by
          change (V (-L)).re ≤ -2 - 9 / 10 * L
          linarith)
        (by
          change (U (-L)).re ≤ -2 - 9 / 10 * L
          linarith)
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h6 := hUn (-L) hL0
      have h7 := hVn (-L) hL0
      rw [abs_neg, abs_of_nonneg hL] at h6 h7
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hlim : Tendsto (fun L : ℝ => 5 * Real.exp (-(9 / 5 * L)) * (‖u₀‖ + ‖u₁‖ + 11 / 5 * L))
        atTop (𝓝 0) := by
      have h3 : Tendsto (fun L : ℝ => 5 * (‖u₀‖ + ‖u₁‖ + 11 / 5) * Real.exp (-(4 / 5 * L))) atTop
          (𝓝 0) := by
        have h4 : Tendsto (fun L : ℝ => 4 / 5 * L) atTop atTop :=
          tendsto_id.const_mul_atTop (by norm_num)
        have h5 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4).const_mul
          (5 * (‖u₀‖ + ‖u₁‖ + 11 / 5))
        rwa [mul_zero] at h5
      refine squeeze_zero' ?_ ?_ h3
      · filter_upwards [eventually_ge_atTop 0] with L hL
        positivity
      · filter_upwards [eventually_ge_atTop 0] with L hL
        have h4 : ‖u₀‖ + ‖u₁‖ + 11 / 5 * L ≤ (‖u₀‖ + ‖u₁‖ + 11 / 5) * Real.exp L := by
          have h5 := Real.add_one_le_exp L
          have h6 : 1 ≤ Real.exp L := by linarith
          have h7 : 0 ≤ ‖u₀‖ + ‖u₁‖ := by positivity
          nlinarith
        calc 5 * Real.exp (-(9 / 5 * L)) * (‖u₀‖ + ‖u₁‖ + 11 / 5 * L)
            ≤ 5 * Real.exp (-(9 / 5 * L)) * ((‖u₀‖ + ‖u₁‖ + 11 / 5) * Real.exp L) := by gcongr
          _ = 5 * (‖u₀‖ + ‖u₁‖ + 11 / 5) * (Real.exp (-(9 / 5 * L)) * Real.exp L) := by ring
          _ = 5 * (‖u₀‖ + ‖u₁‖ + 11 / 5) * Real.exp (-(4 / 5 * L)) := by
              rw [← Real.exp_add]
              congr 2
              ring
    have h3 := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hbd)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  -- hence `∂_u G = 0`
  have hp : ((u, α) : ℂ × ℂ × ℂ) ∈ Dloc 1 ×ˢ polyStrip σ := ⟨hloc u hu.le, hα⟩
  have h3 : HasDerivAt (fun x => G (x, α)) (dirD (1, 0, 0) G (u, α)) u :=
    hasDerivAt_dirU (F := G) (u := u) (θ := α.1) (z := α.2) (hGan _ hp).differentiableAt
  have h4 : (fun x => G (x, α)) =ᶠ[𝓝 u] fun _ => G (u, α) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hu] with x hx
    exact hconst x u (le_of_lt hx) hu.le
  have h5 := h3.unique ((hasDerivAt_const u (G (u, α))).congr_of_eventuallyEq h4)
  rw [hGv _ _ hp, sub_eq_zero] at h5
  exact h5.symm

/-- **Uniqueness on a connected domain** `D ⊇ D^loc` (the identity theorem). -/
theorem unique_on {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {σ : ℝ} {F₁ F₂ : ℂ × ℂ × ℂ → ℂ}
    (h₁ : HJfar K ω σ F₁) (h₂ : HJfar K ω σ F₂) {D : Set ℂ} (hDc : IsPreconnected D)
    (hD : Dloc 1 ⊆ D) (ha₁ : AnalyticOnNhd ℂ F₁ (D ×ˢ polyStrip σ))
    (ha₂ : AnalyticOnNhd ℂ F₂ (D ×ˢ polyStrip σ)) {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) {u : ℂ}
    (hu : u ∈ D) : dirD (1, 0, 0) F₁ (u, α) = dirD (1, 0, 0) F₂ (u, α) := by
  have hsl : ∀ F : ℂ × ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F (D ×ˢ polyStrip σ) →
      AnalyticOnNhd ℂ (fun x => dirD (1, 0, 0) F (x, α)) D := by
    intro F hF x hx
    exact AnalyticAt.comp (g := dirD (1, 0, 0) F) (f := fun x : ℂ => ((x, α) : ℂ × ℂ × ℂ)) (x := x)
      (analyticAt_dirD (hF (x, α) ⟨hx, hα⟩) (1, 0, 0)) (analyticAt_id.prod analyticAt_const)
  have h3 : (-3 : ℂ) ∈ D := hD (by
    change (-3 : ℂ).re < -1
    norm_num)
  have h4 : (fun x => dirD (1, 0, 0) F₁ (x, α)) =ᶠ[𝓝 (-3)] fun x => dirD (1, 0, 0) F₂ (x, α) := by
    have ho : IsOpen {x : ℂ | x.re < -2} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [ho.mem_nhds (by change (-3 : ℂ).re < -2; norm_num)] with x hx
    exact h₁.unique_far h₂ hα hx
  exact (hsl F₁ ha₁).eqOn_of_preconnected_of_eventuallyEq (hsl F₂ ha₂) hDc h3 h4 hu

/-- A solution in the sense of `IsSol` with a small constant satisfies `HJfar`. -/
theorem IsSol.far {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSol K ω D σ B B' F) (hD : Dloc 1 ⊆ D) (hB : 0 ≤ B)
    (hB1 : (2 + 1 / Real.sinh 1) * B ≤ 1 / 10) : HJfar K ω σ F := by
  have hsub : Dloc 1 ×ˢ polyStrip σ ⊆ D ×ˢ polyStrip σ := prod_mono hD subset_rfl
  refine ⟨hF.analytic.mono hsub, fun p hp => hF.hj p (hsub hp), fun p hp => ?_⟩
  refine (hF.bound_w p (hsub hp)).trans ?_
  have h1 : p.1.re < -1 := hp.1
  have h2 := tanh_le_of_re_le one_pos h1.le
  unfold mWeight
  calc ‖psi0 p.1‖ ^ 2 * (1 + ‖Complex.tanh p.1‖) * B
      ≤ ‖psi0 p.1‖ ^ 2 * (2 + 1 / Real.sinh 1) * B := by gcongr
    _ = ‖psi0 p.1‖ ^ 2 * ((2 + 1 / Real.sinh 1) * B) := by ring
    _ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) := by gcongr
    _ = _ := by ring

theorem isPreconnected_Dreal : IsPreconnected Dreal := by
  rw [← Dreal_eq one_ne_zero]
  refine isPreconnected_D one_lt_two ?_
  norm_num
  linarith [three_half_lt_aSing]

theorem Dloc_subset_Dreal : Dloc 1 ⊆ Dreal := subset_union_left

/-- **For `τ = 0` the solution with two angles is the solution of (E1)**: for `|z| ≤ R₀` and small
`h`, `∂_u T = ψ₀² (1 + E^u)` with the function `E^u` of `TSol M h`, on `Dreal × 𝕋²₁`. -/
theorem dirU_zero_eq_TSol {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, ∀ u ∈ Dreal,
      ∀ α ∈ polyStrip 1, dirD (1, 0, 0) (TF (cMf M f z 0) (ν, 1 / h)) (u, α)
        = psi0 u ^ 2 * (1 + Eu (TSol M h) u α.2 z) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol hM f (R₀ := R₀) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 2)
    hR₀.le zero_le_one one_pos one_lt_two
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hE1⟩ :=
    E1_exists hR₀ hM one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  obtain ⟨h₂, hh₂, hsm⟩ := exists_threshold (((eventually_mul_le 1 one_pos).and
    (eventually_mul_le (4 * K₀) one_pos)).and
    ((eventually_mul_le (10 * (2 + 1 / Real.sinh 1) * C) one_pos).and
      ((eventually_mul_le (4 * κ₁) one_pos).and (eventually_mul_le (10 * C_E * R₀) one_pos))))
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun h hh hlt z hz ν u hu α hα => ?_⟩
  obtain ⟨⟨hs1', hs2⟩, hs3, hs4, hs5⟩ := hsm h hh (hlt.trans_le (min_le_right _ _))
  have hT := hE1 h hh (hlt.trans_le (min_le_left _ _))
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', hnS, -, hone, -, -⟩ := hsol (1 / (4 * h)) h 0 hh (by linarith)
    (by rw [e]; norm_num) (by rw [e]; norm_num) le_rfl (by rw [e]; linarith) ν
  obtain ⟨H, hIs, -⟩ := hone z 0 hz (by rw [norm_zero])
  rw [Dreal_eq hh.ne'] at hIs
  have hSn0 : 0 ≤ nrmS 1 S := nrmS_nonneg H.S0
  have hfar₂ : HJfar (KMf M f z 0) (ν, 1 / h) 1 (TF (cMf M f z 0) (ν, 1 / h)) := by
    refine hIs.far Dloc_subset_Dreal hSn0 ?_
    have h3 : 0 ≤ 2 + 1 / Real.sinh 1 := by positivity
    calc (2 + 1 / Real.sinh 1) * nrmS 1 S ≤ (2 + 1 / Real.sinh 1) * (C * (h + 0)) := by gcongr
      _ = 10 * (2 + 1 / Real.sinh 1) * C * h / 10 := by ring
      _ ≤ 1 / 10 := by linarith
  -- the solution of (E1) as a function of `(u, x, θ)`
  have hsub : Dreal ⊆ Dloc 1 ∪ Dout 2 κ₁ h := by
    intro v hv
    rcases hv with hv | hv
    · exact Or.inl hv
    · right
      exact ⟨by linarith [hv.1], hv.2⟩
  have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℂ × ℂ × ℂ → ℂ, F₁ = fun p => TSol M h p.1 p.2.2 z := ⟨_, rfl⟩
  have han₁ : AnalyticOnNhd ℂ F₁ (Dreal ×ˢ polyStrip 1) := by
    intro p hp
    rw [hF₁]
    exact AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => TSol M h q.1 q.2.1 q.2.2)
      (f := fun p : ℂ × ℂ × ℂ => ((p.1, p.2.2, z) : ℂ × ℂ × ℂ)) (x := p)
      (hT.analytic (p.1, p.2.2, z) ⟨hsub hp.1, hp.2.2, hzb⟩)
      (analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_const))
  have hdu : ∀ p ∈ Dreal ×ˢ polyStrip 1,
      dirD (1, 0, 0) F₁ p = psi0 p.1 ^ 2 * (1 + Eu (TSol M h) p.1 p.2.2 z) := by
    intro p hp
    have hψ : psi0 p.1 ≠ 0 := div_ne_zero two_ne_zero (cosh_ne_zero_Dreal hp.1)
    have h3 := (hasDerivAt_dirU (F := F₁) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (han₁ p hp).differentiableAt).deriv
    have h4 : (fun u' => F₁ (u', p.2.1, p.2.2)) = fun u' => TSol M h u' p.2.2 z := by rw [hF₁]
    rw [h4] at h3
    unfold Eu
    rw [h3]
    field_simp
    ring
  have hfar₁ : HJfar (KMf M f z 0) (ν, 1 / h) 1 F₁ := by
    have hs : Dloc 1 ×ˢ polyStrip 1 ⊆ Dreal ×ˢ polyStrip 1 := prod_mono Dloc_subset_Dreal subset_rfl
    refine ⟨han₁.mono hs, fun p hp => ?_, fun p hp => ?_⟩
    · have hd := (han₁ p (hs hp)).differentiableAt
      have h3 := (hasDerivAt_dirU (F := F₁) (u := p.1) (θ := p.2.1) (z := p.2.2) hd).deriv
      have h4 := (hasDerivAt_dirTh (F := F₁) (u := p.1) (θ := p.2.1) (z := p.2.2) hd).deriv
      have h5 := (hasDerivAt_dirZ (F := F₁) (u := p.1) (θ := p.2.1) (z := p.2.2) hd).deriv
      have e3 : (fun u' => F₁ (u', p.2.1, p.2.2)) = fun u' => TSol M h u' p.2.2 z := by rw [hF₁]
      have e4 : (fun x' => F₁ (p.1, x', p.2.2)) = fun _ => TSol M h p.1 p.2.2 z := by rw [hF₁]
      have e5 : (fun θ' => F₁ (p.1, p.2.1, θ')) = fun θ' => TSol M h p.1 θ' z := by rw [hF₁]
      rw [e3] at h3
      rw [e4, deriv_const] at h4
      rw [e5] at h5
      have h6 := hT.hj p.1 (hsub (Dloc_subset_Dreal hp.1)) p.2.2 hp.2.2 z hzb
      unfold HJ at h6
      rw [h3, h5] at h6
      rw [dirD_angles]
      change _ * dirTh F₁ p + _ + _ - _ = 0
      rw [← h4]
      unfold KMf
      push_cast
      linear_combination h6
    · have h3 := hdu p (hs hp)
      rw [h3]
      have h4 := hT.bound_loc p.1 hp.1 p.2.2 hp.2.2 z hz
      have e3 : psi0 p.1 ^ 2 * (1 + Eu (TSol M h) p.1 p.2.2 z) - psi0 p.1 ^ 2
          = psi0 p.1 ^ 2 * Eu (TSol M h) p.1 p.2.2 z := by ring
      rw [e3, norm_mul, norm_pow]
      have h5 : ‖Eu (TSol M h) p.1 p.2.2 z‖ ≤ 1 / 10 := by
        refine h4.trans ?_
        calc C_E * ‖z‖ * h ≤ C_E * R₀ * h := by gcongr
          _ = 10 * C_E * R₀ * h / 10 := by ring
          _ ≤ 1 / 10 := by linarith
      calc ‖psi0 p.1‖ ^ 2 * ‖Eu (TSol M h) p.1 p.2.2 z‖ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) := by gcongr
        _ = _ := by ring
  rw [← hdu (u, α) ⟨hu, hα⟩]
  exact unique_on hfar₂ hfar₁ isPreconnected_Dreal Dloc_subset_Dreal hIs.analytic han₁ hα hu

end Two

end Separatrix.Dynamics
