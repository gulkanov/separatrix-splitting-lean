module

public import Separatrix.Dynamics.TwoTraj
public import Separatrix.Dynamics.TwoReal
public import Separatrix.Dynamics.Dimensionless

/-!
# The actions on the section and the splitting determinant

The problem with the weak term, Section 6.1. Let `T(α) = F(0, α)` for the solution `F` of
the Hamilton–Jacobi equation. The action integral (2.4) along the trajectory of the unstable
manifold with the angles `α` on the section `q = π` is `A^u(α) = ∂_α T(α)`, by reversibility
`A^s(α) = A^u(-α)`, and the splitting determinant (2.5) is the Hessian determinant of
`𝒟(0, α) = T(α) + T(-α)` at `α = 0` (Lemma 6.4).

* `SmallSol.deriv_angle`: `∂_v T(α) = ∫_{-∞}^0 ∂_v K(α + ωt) ψ₀(U)²/2 dt`, by the first variation
  for the family `F(u, α + sv)`.
* `IsStableTraj`, `IsStableTraj.reflect`, `actS_eq_actU`: the stable side by reversibility.
* `SmallSol.actU_eq`: **`A^u(α) = ∂_α T(α)`**.
* `SmallSol.splitDet_eq`: **the splitting determinant is `det ∂²_α 𝒟(0, 0)`** for all families of
  trajectories of the unstable and stable manifolds with the first arrival at `q = π`.
* `SplitAtDim V ω D E`: the statement "for all angles the trajectories of the dimensionless problem
  exist and are unique, the action integrals converge, `A^u - A^s` is differentiable, and the
  splitting determinant (2.5) differs from `D` by at most `E`"; `SmallSol.splitAtDim`: it follows
  from `|det ∂²_α 𝒟(0, 0) - D| ≤ E`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-! ## The stable side by reversibility -/

theorem integrableOn_comp_neg {F : ℝ → ℝ} (h : IntegrableOn F (Iic 0)) :
    IntegrableOn (fun t => F (-t)) (Ioi 0) := by
  have h1 := ((integrable_indicator_iff measurableSet_Iic).mpr h).comp_neg
  have h2 : IntegrableOn (fun t => (Iic (0 : ℝ)).indicator F (-t)) (Ioi 0) := h1.integrableOn
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have h3 : -t ∈ Iic (0 : ℝ) := by
    change -t ≤ 0
    linarith [mem_Ioi.mp ht]
  exact indicator_of_mem h3 F

theorem integrableOn_comp_mul {F : ℝ → ℝ} (h : IntegrableOn F (Iic 0)) {g : ℝ} (hg : 0 < g) :
    IntegrableOn (fun t => F (g * t)) (Iic 0) := by
  have h1 := ((integrable_indicator_iff measurableSet_Iic).mpr h).comp_mul_left' hg.ne'
  have h2 : IntegrableOn (fun t => (Iic (0 : ℝ)).indicator F (g * t)) (Iic 0) := h1.integrableOn
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Iic
  exact indicator_of_mem (s := Iic (0 : ℝ)) (mul_nonpos_of_nonneg_of_nonpos hg.le ht) F

/-- **A trajectory of the stable manifold of the torus** with `q = π` at `t = 0`: a solution of
`q' = p`, `p' = k(t) sin q` for `t ≥ 0` with `(q, p) → (2π, 0)` as `t → +∞`, `q(0) = π` and
`π < q(t) < 2π` for `t > 0`. -/
structure IsStableTraj (k : ℝ → ℝ) (q p : ℝ → ℝ) : Prop where
  cont_q : ContinuousOn q (Ici 0)
  cont_p : ContinuousOn p (Ici 0)
  deriv_q : ∀ t : ℝ, 0 < t → HasDerivAt q (p t) t
  deriv_p : ∀ t : ℝ, 0 < t → HasDerivAt p (k t * Real.sin (q t)) t
  at_zero : q 0 = π
  last : ∀ t : ℝ, 0 < t → π < q t ∧ q t < 2 * π
  lim_q : Tendsto q atTop (𝓝 (2 * π))
  lim_p : Tendsto p atTop (𝓝 0)

theorem continuousOn_comp_neg_Iic {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t => f (-t)) (Iic 0) :=
  hf.comp continuous_neg.continuousOn fun t ht => by
    have : t ≤ 0 := ht
    change 0 ≤ -t
    linarith

theorem continuousOn_comp_neg_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Iic 0)) :
    ContinuousOn (fun t => f (-t)) (Ici 0) :=
  hf.comp continuous_neg.continuousOn fun t ht => by
    have : 0 ≤ t := ht
    change -t ≤ 0
    linarith

/-- **Reversibility**: `2π - q(-t)`, `p(-t)` is a trajectory of the unstable manifold for
`k(-t)`. -/
theorem IsStableTraj.reflect {k q p : ℝ → ℝ} (h : IsStableTraj k q p) :
    IsUnstableTraj (fun t => k (-t)) (fun t => 2 * π - q (-t)) fun t => p (-t) := by
  refine ⟨continuousOn_const.sub (continuousOn_comp_neg_Iic h.cont_q),
    continuousOn_comp_neg_Iic h.cont_p, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (h.deriv_q (-t) (by linarith)).comp t (hasDerivAt_neg t)
    exact (h1.const_sub (2 * π)).congr_deriv (by ring)
  · have h1 := (h.deriv_p (-t) (by linarith)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    rw [Real.sin_two_pi_sub]
    ring
  · simp only [neg_zero, h.at_zero]
    ring
  · obtain ⟨h1, h2⟩ := h.last (-t) (by linarith)
    constructor <;> linarith
  · have h1 := (h.lim_q.comp tendsto_neg_atBot_atTop).const_sub (2 * π)
    rw [sub_self] at h1
    exact h1
  · exact h.lim_p.comp tendsto_neg_atBot_atTop

/-- The converse reflection. -/
theorem IsUnstableTraj.reflect {k q p : ℝ → ℝ} (h : IsUnstableTraj k q p) :
    IsStableTraj (fun t => k (-t)) (fun t => 2 * π - q (-t)) fun t => p (-t) := by
  refine ⟨continuousOn_const.sub (continuousOn_comp_neg_Ici h.cont_q),
    continuousOn_comp_neg_Ici h.cont_p, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (h.deriv_q (-t) (by linarith)).comp t (hasDerivAt_neg t)
    exact (h1.const_sub (2 * π)).congr_deriv (by ring)
  · have h1 := (h.deriv_p (-t) (by linarith)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    rw [Real.sin_two_pi_sub]
    ring
  · simp only [neg_zero, h.at_zero]
    ring
  · obtain ⟨h1, h2⟩ := h.first (-t) (by linarith)
    constructor <;> linarith
  · have h1 := (h.lim_q.comp tendsto_neg_atTop_atBot).const_sub (2 * π)
    rw [sub_zero] at h1
    exact h1
  · exact h.lim_p.comp tendsto_neg_atTop_atBot

/-- The derivative of `x ↦ f(-x)`. -/
theorem fderiv_neg_arg {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (f : E → G) (x : E) :
    fderiv 𝕜 (fun x => f (-x)) x = -fderiv 𝕜 f (-x) := by
  have h1 := (ContinuousLinearEquiv.neg 𝕜 (M := E)).comp_right_fderiv (f := f) (x := x)
  have h2 : (f ∘ (ContinuousLinearEquiv.neg 𝕜 (M := E))) = fun x => f (-x) := rfl
  rw [h2] at h1
  rw [h1]
  ext v
  simp

/-- The derivative of an even function is odd. -/
theorem fderiv_even {V : ℝ × ℝ → ℝ} (hV : ∀ β, V (-β) = V β) (β : ℝ × ℝ) :
    fderiv ℝ V (-β) = -fderiv ℝ V β := by
  have h1 : fderiv ℝ (fun x => V (-x)) (-β) = -fderiv ℝ V (- -β) := fderiv_neg_arg V (-β)
  rw [neg_neg, funext hV] at h1
  exact h1

/-- **`A^s(α) = A^u(-α)`** for an even perturbation: the stable action along `q` is the unstable
action with the angles `-α` along `2π - q(-t)`. -/
theorem actS_eq_actU {V : ℝ × ℝ → ℝ} (hV : ∀ β, V (-β) = V β) (ω a : ℝ × ℝ) (q : ℝ → ℝ) :
    actS V ω a q = actU V ω (-a) fun t => 2 * π - q (-t) := by
  have hfd : ∀ β, fderiv ℝ V (-β) = -fderiv ℝ V β := by
    intro β
    have h1 : fderiv ℝ (fun x => V (-x)) (-β) = -fderiv ℝ V (- -β) := fderiv_neg_arg V (-β)
    rw [neg_neg, funext hV] at h1
    exact h1
  have key : ∀ w : ℝ × ℝ, -∫ t in Ioi (0 : ℝ), fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))
      = ∫ t in Iic (0 : ℝ), fderiv ℝ V (-a + t • ω) w * (1 - Real.cos (2 * π - q (-t))) := by
    intro w
    have h1 := integral_comp_neg_Iic (0 : ℝ)
      fun t => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))
    rw [neg_zero] at h1
    rw [← h1, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    have e : a + -t • ω = -(-a + t • ω) := by
      rw [neg_smul, neg_add, neg_neg]
    rw [e, hfd, Real.cos_two_pi_sub]
    simp
  unfold actS actU
  rw [key, key]

namespace Two

section

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ}

/-! ## The derivative in the angles -/

theorem add_smul_mem_polyStrip {β v : ℂ × ℂ} {r ρ : ℝ} {s : ℂ} (hβ : β ∈ polyStrip r)
    (hv : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1) (hs : ‖s‖ ≤ ρ) : β + s • v ∈ polyStrip (r + ρ) := by
  have h1 : ∀ x w : ℂ, |x.im| < r → ‖w‖ ≤ 1 → |(x + s * w).im| < r + ρ := by
    intro x w hx hw
    rw [Complex.add_im]
    have h2 : |(s * w).im| ≤ ρ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul]
      calc ‖s‖ * ‖w‖ ≤ ‖s‖ * 1 := by gcongr
        _ ≤ ρ := by linarith
    linarith [abs_add_le x.im (s * w).im]
  exact ⟨h1 _ _ hβ.1 hv.1, h1 _ _ hβ.2 hv.2⟩

/-- **The derivative of `T(α) = F(U(0), α)` in the angles** along a trajectory `U`. -/
theorem SmallSol.deriv_angle (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK) {v : ℂ × ℂ} (hv : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1)
    {U : ℝ → ℂ} {α : ℂ × ℂ} {CU CT : ℝ} (hα : α ∈ polyStrip (1 / 2)) (hUD : ∀ t ≤ 0, U t ∈ Dreal)
    (hU : ∀ t ≤ 0, HasDerivAt U (dirD (1, 0, 0) F (U t, shiftA α ω t) / psi0 (U t) ^ 2) t)
    (hdec : ∀ t ≤ 0, mWeight (U t) ≤ CU * Real.exp t)
    (htanh : ∀ t ≤ 0, 1 + ‖Complex.tanh (U t)‖ ≤ CT) :
    IntegrableOn (fun t : ℝ => dir2 v K (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) (Iic 0) ∧
      dir2 v (fun β => F (U 0, β)) α
        = ∫ t in Iic (0 : ℝ), dir2 v K (shiftA α ω t) * (psi0 (U t) ^ 2 / 2) := by
  obtain ⟨B₀, B', hIs⟩ := H.sol
  have hm0 : 0 < mWeight 0 := by
    unfold mWeight psi0
    norm_num
  have hB₀ : 0 ≤ B₀ := by
    have h1 := (norm_nonneg _).trans (hIs.bound_w (0, 0) ⟨zero_mem_Dreal, by simp [polyStrip]⟩)
    exact nonneg_of_mul_nonneg_right h1 hm0
  have hCK : 0 ≤ CK := (norm_nonneg _).trans (hKb 0 (zero_mem_polyStrip one_pos))
  have hmem : ∀ {s : ℂ}, ‖s‖ < 1 / 2 → ∀ β ∈ polyStrip (1 / 2), β + s • v ∈ polyStrip 1 := by
    intro s hs β hβ
    have := add_smul_mem_polyStrip hβ hv hs.le
    norm_num at this
    exact this
  -- the shifted solution
  obtain ⟨Fs, hFs⟩ : ∃ Fs : ℂ → ℂ × ℂ × ℂ → ℂ, Fs = fun s p => F (p + ((0 : ℂ), s • v)) := ⟨_, rfl⟩
  have hshift : ∀ (s : ℂ) (p : ℂ × ℂ × ℂ), p + ((0 : ℂ), s • v) = (p.1, p.2 + s • v) := by
    intro s p
    ext <;> simp
  have hdir : ∀ (s : ℂ) (w p : ℂ × ℂ × ℂ), dirD w (Fs s) p = dirD w F (p.1, p.2 + s • v) := by
    intro s w p
    unfold dirD
    rw [hFs]
    simp only
    rw [fderiv_comp_add_right, hshift]
  have hsol : ∀ s ∈ ball (0 : ℂ) (1 / 8), IsSol (fun β => K (β + s • v)) ω Dreal (1 / 2) B₀ B'
      (Fs s) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    have hm : ∀ p ∈ Dreal ×ˢ polyStrip (1 / 2), ((p.1, p.2 + s • v) : ℂ × ℂ × ℂ)
        ∈ Dreal ×ˢ polyStrip 1 := fun p hp => ⟨hp.1, hmem (by linarith) p.2 hp.2⟩
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hFs]
      refine AnalyticAt.comp (g := F) (f := fun p : ℂ × ℂ × ℂ => p + ((0 : ℂ), s • v)) (x := p) ?_
        (analyticAt_id.add analyticAt_const)
      rw [hshift]
      exact hIs.analytic _ (hm p hp)
    · rw [hdir, hdir]
      exact hIs.hj _ (hm p hp)
    · rw [hdir]
      exact hIs.bound_w _ (hm p hp)
    · have h1 := hIs.bound_T _ (hm p hp)
      rw [hFs]
      simp only
      rw [hshift]
      exact h1
  have h0b : ball (0 : ℂ) (1 / 2) ⊆ {s | ‖s‖ < 1 / 2} := fun s hs => mem_ball_zero_iff.mp hs
  -- the family of lines in the direction `v`
  have hline : ∀ β ∈ polyStrip (1 / 2), ∀ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (polyStrip 1) →
      ∀ s : ℂ, ‖s‖ < 1 / 2 → HasDerivAt (fun s : ℂ => G (β + s • v)) (dir2 v G (β + s • v)) s := by
    intro β hβ G hG s hs
    have h1 : HasDerivAt (fun s : ℂ => β + s • v) v s := by
      have := ((hasDerivAt_id s).smul_const v).const_add β
      simpa using this
    exact (hG _ (hmem hs β hβ)).differentiableAt.hasFDerivAt.comp_hasDerivAt s h1
  -- the Lipschitz bound
  have hLip : ∀ s ∈ ball (0 : ℂ) (1 / 8), ∀ p ∈ Dreal ×ˢ polyStrip (1 / 2),
      ‖dirD (1, 0, 0) (Fs s) p - dirD (1, 0, 0) (Fs 0) p‖ ≤ 4 * B₀ * ‖s‖ * mWeight p.1 := by
    intro s hs p hp
    rw [mem_ball_zero_iff] at hs
    rw [hdir, hdir, zero_smul, add_zero]
    have hg : DifferentiableOn ℂ
        (fun s : ℂ => dirD (1, 0, 0) F (p.1, p.2 + s • v) - psi0 p.1 ^ 2) (ball 0 (1 / 2)) := by
      intro s' hs'
      have h2 := hline p.2 hp.2 (fun β => dirD (1, 0, 0) F (p.1, β)) (fun β hβ =>
        AnalyticAt.comp (g := dirD (1, 0, 0) F) (f := fun β : ℂ × ℂ => ((p.1, β) : ℂ × ℂ × ℂ))
          (x := β) (analyticAt_dirD (H.analytic (p.1, β) ⟨hp.1, hβ⟩) _)
          (analyticAt_const.prod analyticAt_id)) s' (h0b hs')
      exact (h2.differentiableAt.sub_const _).differentiableWithinAt
    have h3 := norm_sub_zero_le (M := mWeight p.1 * B₀) (by norm_num) hg
      (fun s' hs' => hIs.bound_w (p.1, p.2 + s' • v) ⟨hp.1, hmem (h0b hs') p.2 hp.2⟩) (τ := s)
      (by linarith)
    simp only [zero_smul, add_zero, sub_sub_sub_cancel_right] at h3
    refine h3.trans (le_of_eq ?_)
    ring
  -- the expansion of `K`
  have hKe : ∀ s ∈ ball (0 : ℂ) (1 / 8), ∀ β ∈ polyStrip (1 / 2),
      ‖K (β + s • v) - K (β + (0 : ℂ) • v) - s * dir2 v K β‖
        ≤ 16 * CK / (1 / 2) ^ 2 * ‖s‖ ^ 2 := by
    intro s hs β hβ
    rw [mem_ball_zero_iff] at hs
    have hg : DifferentiableOn ℂ (fun s : ℂ => K (β + s • v)) (ball 0 (1 / 2)) := fun s' hs' =>
      (hline β hβ K hKan s' (h0b hs')).differentiableAt.differentiableWithinAt
    have h3 := second_order_bound (c := 0) (R := 1 / 2) (M := CK) (by norm_num) hg
      (fun s' hs' => hKb _ (hmem (h0b hs') β hβ)) (v := s) (by rw [sub_zero]; linarith)
    rw [(hline β hβ K hKan 0 (by simp)).deriv] at h3
    simp only [zero_smul, add_zero, sub_zero] at h3 ⊢
    rwa [mul_comm (dir2 v K β) s] at h3
  -- the bound of `∂_v K`
  have hKd : ∀ β ∈ polyStrip (1 / 2), ‖dir2 v K β‖ ≤ CK / (1 / 4) := by
    intro β hβ
    have hg : DifferentiableOn ℂ (fun s : ℂ => K (β + s • v)) (ball 0 (1 / 2)) := fun s' hs' =>
      (hline β hβ K hKan s' (h0b hs')).differentiableAt.differentiableWithinAt
    have h4 : closedBall (0 : ℂ) (1 / 4) ⊆ ball 0 (1 / 2) := closedBall_subset_ball (by norm_num)
    have h3 := norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 4) (C := CK)
      (by norm_num) (hg.diffContOnCl_ball h4)
      (fun s' hs' => hKb _ (hmem (h0b (h4 (sphere_subset_closedBall hs'))) β hβ))
    rw [(hline β hβ K hKan 0 (by simp)).deriv, zero_smul, add_zero] at h3
    exact h3
  obtain ⟨hint, hvar⟩ := first_variation (F := Fs) (K := fun s β => K (β + s • v)) (k := dir2 v K)
    (by norm_num) hsol (by positivity) hLip hKe
    (fun β hβ => (analyticAt_dir2 (hKan β (polyStrip_mono (by norm_num) hβ))
      v).continuousAt.continuousWithinAt) hKd hα hUD
    (fun t ht => psi0_ne_zero_Dreal (hUD t ht)) (fun t ht => by
      rw [hdir, zero_smul, add_zero]
      exact hU t ht) hdec htanh
  have h1 : HasDerivAt (fun s => Fs s (U 0, α)) (dir2 v (fun β => F (U 0, β)) α) 0 := by
    have h2 := hline α hα (fun β => F (U 0, β)) (fun β hβ => AnalyticAt.comp (g := F)
      (f := fun β : ℂ × ℂ => ((U 0, β) : ℂ × ℂ × ℂ)) (x := β)
      (H.analytic _ ⟨hUD 0 le_rfl, hβ⟩) (analyticAt_const.prod analyticAt_id)) 0 (by simp)
    rw [zero_smul, add_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    rw [hFs]
    simp only
    rw [hshift]
  exact ⟨hint, h1.unique hvar⟩

/-! ## The real trajectories -/

/-- A function continuous on `(-∞, 0]` with a derivative for `t < 0`, continuous up to `0`,
extends to a function differentiable at all points `t ≤ 0`. -/
theorem exists_extension {u g : ℝ → ℝ} (hc : ContinuousOn u (Iic 0))
    (hd : ∀ t < 0, HasDerivAt u (g t) t) (hg : ContinuousWithinAt g (Iic 0) 0) :
    ∃ U : ℝ → ℂ, (∀ t ≤ 0, U t = u t) ∧ ∀ t ≤ 0, HasDerivAt U (g t : ℂ) t := by
  refine ⟨fun t => if t ≤ 0 then (u t : ℂ) else (g 0 : ℂ) * t + u 0, fun t ht => ite_eq_left ht,
    fun t ht => ?_⟩
  rcases lt_or_eq_of_le ht with h | h
  · refine (hd t h).ofReal_comp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact ite_eq_left (le_of_lt hs)
  · rw [h]
    refine hasDerivAt_glue (U₁ := fun t : ℝ => (g 0 : ℂ) * t + u 0) (U₂ := fun t => (u t : ℂ))
      (g := fun t => (g t : ℂ)) ?_ (fun t ht => (hd t ht).ofReal_comp)
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hc 0 self_mem_Iic))
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (hg.mono Iio_subset_Iic_self)) (by simp)
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (g 0 : ℂ)).add_const (u 0 : ℂ)
    simpa using this

/-- The bounds of the weights along a real trajectory with `u(t) ≤ 0.9 t`. -/
theorem weight_real {u t : ℝ} (ht : t ≤ 0) (hu : u ≤ 9 / 10 * t) :
    mWeight (u : ℂ) ≤ 32 * Real.exp t ∧ 1 + ‖Complex.tanh (u : ℂ)‖ ≤ 2 := by
  have h1 : ‖Complex.tanh (u : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_tanh, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one u).le
  have h2 : ‖psi0 (u : ℂ)‖ ≤ 4 * Real.exp u := by
    rw [psi0_ofReal, Complex.norm_real, Real.norm_of_nonneg (by
      have := Real.cosh_pos u; positivity)]
    exact two_div_cosh_le u
  have h3 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  refine ⟨?_, by linarith⟩
  unfold mWeight
  calc ‖psi0 (u : ℂ)‖ ^ 2 * (1 + ‖Complex.tanh (u : ℂ)‖) ≤ (4 * Real.exp u) ^ 2 * 2 := by
        gcongr
        linarith
    _ = 32 * Real.exp u ^ 2 := by ring
    _ ≤ 32 * Real.exp t := by gcongr

/-- **The action integral along the label trajectory**: `∂_v T(α) = ∫_{-∞}^0 ∂_v K(α + ωt)
(1 - cos q⁰(u(t))) dt`. -/
theorem SmallSol.action_label (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK) {v : ℂ × ℂ} (hv : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {a : ℝ × ℝ} {u : ℝ → ℝ}
    (hu0 : u 0 = 0) (huc : ContinuousOn u (Iic 0))
    (hud : ∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA (toC a) ω t)).re) t)
    (hub : ∀ t ≤ 0, u t ≤ 9 / 10 * t) :
    IntegrableOn (fun t : ℝ => dir2 v K (shiftA (toC a) ω t)
        * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ)) (Iic 0) ∧
      dir2 v (fun β => F (0, β)) (toC a)
        = ∫ t in Iic (0 : ℝ), dir2 v K (shiftA (toC a) ω t)
          * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ) := by
  have hα := toC_mem a one_pos
  have hun : ∀ t ≤ 0, u t ≤ 0 := fun t ht => (hub t ht).trans (by linarith)
  obtain ⟨U, hU1, hU2⟩ := exists_extension huc hud (continuousWithinAt_const.add
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (H.continuousWithinAt_field hα huc hun le_rfl)))
  have hU0 : U 0 = 0 := by
    rw [hU1 0 le_rfl, hu0, Complex.ofReal_zero]
  have hUd : ∀ t ≤ 0, HasDerivAt U
      (dirD (1, 0, 0) F (U t, shiftA (toC a) ω t) / psi0 (U t) ^ 2) t := by
    intro t ht
    refine (hU2 t ht).congr_deriv ?_
    have hD := real_mem_Dreal (hun t ht)
    have h4 : (((Efun F ((u t : ℂ), shiftA (toC a) ω t)).re : ℝ) : ℂ)
        = Efun F ((u t : ℂ), shiftA (toC a) ω t) := by
      rw [shiftA_toC]
      exact Complex.conj_eq_iff_re.mp (H.Efun_real hK hD)
    push_cast
    rw [h4, hU1 t ht]
    unfold Efun
    ring
  obtain ⟨h0, h1⟩ := H.deriv_angle hKan hKb hv (U := U) (α := toC a) (CU := 32) (CT := 2)
    (toC_mem a (by norm_num)) (fun t ht => by rw [hU1 t ht]; exact real_mem_Dreal (hun t ht))
    hUd (fun t ht => by rw [hU1 t ht]; exact (weight_real ht (hub t ht)).1)
    (fun t ht => by rw [hU1 t ht]; exact (weight_real ht (hub t ht)).2)
  have hcongr : ∀ t ∈ Iic (0 : ℝ), dir2 v K (shiftA (toC a) ω t) * (psi0 (U t) ^ 2 / 2)
      = dir2 v K (shiftA (toC a) ω t) * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ) := by
    intro t ht
    rw [hU1 t ht, one_sub_cos_q0, psi0_ofReal]
    push_cast
    ring
  rw [hU0] at h1
  exact ⟨h0.congr_fun hcongr measurableSet_Iic,
    h1.trans (setIntegral_congr_fun measurableSet_Iic hcongr)⟩

/-! ## Restriction to real angles -/

/-- `toC` as a real linear map. -/
def toCL : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem toCL_apply (a : ℝ × ℝ) : toCL a = toC a := rfl

/-- The derivative of the restriction to real angles. -/
theorem fderiv_real_restrict {g : ℂ × ℂ → ℂ} {V : ℝ × ℝ → ℝ} (h : ∀ β, g (toC β) = (V β : ℂ))
    {b : ℝ × ℝ} (hg : DifferentiableAt ℂ g (toC b)) :
    DifferentiableAt ℝ V b ∧
      ∀ w : ℝ × ℝ, ((fderiv ℝ V b w : ℝ) : ℂ) = dir2 (toC w) g (toC b) := by
  have h1 : HasFDerivAt (fun β => g (toCL β)) (((fderiv ℂ g (toC b)).restrictScalars ℝ).comp toCL)
      b := HasFDerivAt.comp (g := g) (f := toCL) b (hg.hasFDerivAt.restrictScalars ℝ)
    toCL.hasFDerivAt
  have h2 : V = fun β => (g (toCL β)).re := by
    funext β
    rw [toCL_apply, h, Complex.ofReal_re]
  have h3 : HasFDerivAt V (Complex.reCLM.comp
      (((fderiv ℂ g (toC b)).restrictScalars ℝ).comp toCL)) b := by
    rw [h2]
    exact Complex.reCLM.hasFDerivAt.comp b h1
  refine ⟨h3.differentiableAt, fun w => ?_⟩
  have h4 : HasFDerivAt (fun β => (V β : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ V b)) b :=
    Complex.ofRealCLM.hasFDerivAt.comp b h3.differentiableAt.hasFDerivAt
  have h5 : (fun β => (V β : ℂ)) = fun β => g (toCL β) := by
    funext β
    rw [toCL_apply, h]
  rw [h5] at h4
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L w) (h4.unique h1)

theorem toC_one_zero : toC (1, 0) = (1, 0) := by simp [toC]

theorem toC_zero_one : toC (0, 1) = (0, 1) := by simp [toC]

theorem toC_neg (a : ℝ × ℝ) : toC (-a) = -toC a := by
  ext <;> simp [toC]

/-! ## The action -/

/-- **`A^u(α) = ∂_α T(α)`** for every trajectory of the unstable manifold with the first arrival at
`q = π`; the action integrals converge absolutely. -/
theorem SmallSol.actU_eq (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {V : ℝ × ℝ → ℝ}
    (hKV : ∀ β, K (toC β) = ((1 + V β : ℝ) : ℂ)) {a : ℝ × ℝ} {q p : ℝ → ℝ}
    (hT : IsUnstableTraj (fun t => 1 + V (a + t • ω)) q p) :
    (∀ w : ℝ × ℝ, IntegrableOn (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t)))
        (Iic 0)) ∧
      (((actU V ω a q).1 : ℝ) : ℂ) = dir2 (1, 0) (fun β => F (0, β)) (toC a) ∧
      (((actU V ω a q).2 : ℝ) : ℂ) = dir2 (0, 1) (fun β => F (0, β)) (toC a) := by
  obtain ⟨u, hu0, huc, hud, hub, -, huniq⟩ := H.exists_unique_unstable hK (α := toC a) (a := a) rfl
    (k := fun t => 1 + V (a + t • ω)) (fun t => by rw [shiftA_toC, hKV])
  have hfd : ∀ β w : ℝ × ℝ, ((fderiv ℝ V β w : ℝ) : ℂ) = dir2 (toC w) K (toC β) := by
    intro β w
    have h1 := (fderiv_real_restrict (g := K) (V := fun β => 1 + V β) hKV
      (hKan (toC β) (toC_mem β one_pos)).differentiableAt).2 w
    rw [← h1, fderiv_const_add]
  have key : ∀ w : ℝ × ℝ, ‖(toC w).1‖ ≤ 1 ∧ ‖(toC w).2‖ ≤ 1 →
      IntegrableOn (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Iic 0) ∧
      ((∫ t in Iic (0 : ℝ), fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t)) : ℝ) : ℂ)
        = dir2 (toC w) (fun β => F (0, β)) (toC a) := by
    intro w hw
    obtain ⟨h1, h2⟩ := H.action_label hKan hKb hw hK hu0 huc hud hub
    have hcongr : ∀ t ∈ Iic (0 : ℝ), dir2 (toC w) K (shiftA (toC a) ω t)
        * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ)
          = ((fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t)) : ℝ) : ℂ) := by
      intro t ht
      rw [shiftA_toC, ← hfd, (huniq q p hT t ht).1, Complex.ofReal_mul]
    have h3 := h1.congr_fun hcongr measurableSet_Iic
    refine ⟨?_, ?_⟩
    · refine Integrable.congr h3.re (Eventually.of_forall fun t => ?_)
      exact Complex.ofReal_re _
    · rw [h2, ← integral_complex_ofReal]
      exact (setIntegral_congr_fun measurableSet_Iic hcongr).symm
  obtain ⟨i1, e1⟩ := key (1, 0) (by simp [toC])
  obtain ⟨i2, e2'⟩ := key (0, 1) (by simp [toC])
  rw [toC_one_zero] at e1
  rw [toC_zero_one] at e2'
  refine ⟨fun w => ?_, e1, e2'⟩
  refine Integrable.congr ((i1.const_mul w.1).add (i2.const_mul w.2))
    (Eventually.of_forall fun t => ?_)
  have h2 : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  simp only [Pi.add_apply]
  conv_rhs => rw [h2, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- The determinant of a linear map of `ℝ²`. -/
theorem det_linearMap_prod (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **The splitting determinant is the Hessian determinant** `det ∂²_α 𝒟(0, 0)` (Lemma 6.4), for
all families of trajectories of the unstable and stable manifolds with the first arrival at
`q = π`; the difference `A^u - A^s` is a differentiable function of the angles. -/
theorem SmallSol.splitDet_eq (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {V : ℝ × ℝ → ℝ}
    (hKV : ∀ β, K (toC β) = ((1 + V β : ℝ) : ℂ)) (hV : ∀ β, V (-β) = V β)
    {φu pu φs ps : ℝ × ℝ → ℝ → ℝ}
    (hu : ∀ a, IsUnstableTraj (fun t => 1 + V (a + t • ω)) (φu a) (pu a))
    (hs : ∀ a, IsStableTraj (fun t => 1 + V (a + t • ω)) (φs a) (ps a)) :
    Differentiable ℝ (fun a => actU V ω a (φu a) - actS V ω a (φs a)) ∧
      ((splitDet V ω φu φs : ℝ) : ℂ) = (hessM (Dsym F 0) 0).det := by
  obtain ⟨T, hT⟩ : ∃ T : ℂ × ℂ → ℂ, T = fun β => F (0, β) := ⟨_, rfl⟩
  have hTan : AnalyticOnNhd ℂ T (polyStrip 1) := by
    intro β hβ
    rw [hT]
    exact AnalyticAt.comp (g := F) (f := fun β : ℂ × ℂ => ((0, β) : ℂ × ℂ × ℂ)) (x := β)
      (H.analytic _ ⟨zero_mem_Dreal, hβ⟩) (analyticAt_const.prod analyticAt_id)
  have hD : Dsym F 0 = fun β => T β + T (-β) := by
    funext β
    rw [hT]
    unfold Dsym
    rw [neg_zero]
  have hDan : AnalyticOnNhd ℂ (Dsym F 0) (polyStrip 1) := by
    intro β hβ
    rw [hD]
    exact (hTan β hβ).add (AnalyticAt.comp (g := T) (f := fun β : ℂ × ℂ => -β) (x := β)
      (hTan (-β) (neg_mem_polyStrip hβ)) analyticAt_id.neg)
  have hdD : ∀ v β : ℂ × ℂ, β ∈ polyStrip 1 →
      dir2 v (Dsym F 0) β = dir2 v T β - dir2 v T (-β) := by
    intro v β hβ
    have h1 := (hTan β hβ).differentiableAt
    have h2 : DifferentiableAt ℂ (fun β => T (-β)) β :=
      DifferentiableAt.comp (g := T) (f := fun β : ℂ × ℂ => -β) β
        (hTan (-β) (neg_mem_polyStrip hβ)).differentiableAt differentiableAt_id.neg
    unfold dir2
    rw [hD, fderiv_fun_add h1 h2, fderiv_neg_arg]
    simp [sub_eq_add_neg]
  -- the difference of the actions
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → ℝ × ℝ, A = fun a => actU V ω a (φu a) - actS V ω a (φs a) :=
    ⟨_, rfl⟩
  have hAeq : ∀ a, dir2 (1, 0) (Dsym F 0) (toC a) = (((A a).1 : ℝ) : ℂ) ∧
      dir2 (0, 1) (Dsym F 0) (toC a) = (((A a).2 : ℝ) : ℂ) := by
    intro a
    obtain ⟨-, b1, b2⟩ := H.actU_eq hKan hKb hK hKV (hu a)
    have hs' : IsUnstableTraj (fun t => 1 + V (-a + t • ω)) (fun t => 2 * π - φs a (-t))
        fun t => ps a (-t) := by
      have h1 := (hs a).reflect
      have e : (fun t : ℝ => 1 + V (a + -t • ω)) = fun t => 1 + V (-a + t • ω) := by
        funext t
        have e1 : a + -t • ω = -(-a + t • ω) := by rw [neg_smul, neg_add, neg_neg]
        rw [e1, hV]
      rw [e] at h1
      exact h1
    obtain ⟨-, c1, c2⟩ := H.actU_eq hKan hKb hK hKV hs'
    rw [← actS_eq_actU hV, toC_neg] at c1 c2
    rw [hdD _ _ (toC_mem a one_pos), hdD _ _ (toC_mem a one_pos), hA, hT, ← b1, ← b2, ← c1, ← c2]
    simp
  have hA1' := fun b : ℝ × ℝ => fderiv_real_restrict (g := dir2 (1, 0) (Dsym F 0))
    (V := fun a => (A a).1) (fun a => (hAeq a).1) (b := b)
    (analyticAt_dir2 (hDan _ (toC_mem b one_pos)) (1, 0)).differentiableAt
  have hA2' := fun b : ℝ × ℝ => fderiv_real_restrict (g := dir2 (0, 1) (Dsym F 0))
    (V := fun a => (A a).2) (fun a => (hAeq a).2) (b := b)
    (analyticAt_dir2 (hDan _ (toC_mem b one_pos)) (0, 1)).differentiableAt
  have hA1 := hA1' 0
  have hA2 := hA2' 0
  rw [← hA]
  refine ⟨fun b => (hA1' b).1.prodMk (hA2' b).1, ?_⟩
  have hAfd : ∀ w, fderiv ℝ A 0 w
      = (fderiv ℝ (fun a => (A a).1) 0 w, fderiv ℝ (fun a => (A a).2) 0 w) := by
    intro w
    have h1 := (hA1.1.hasFDerivAt.prodMk hA2.1.hasFDerivAt).fderiv
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w) h1
  have h0 : toC 0 = 0 := by simp [toC]
  have e0 : e2 0 = (1, 0) := rfl
  have e1 : e2 1 = (0, 1) := rfl
  have hD0 : AnalyticAt ℂ (Dsym F 0) 0 := hDan 0 (zero_mem_polyStrip one_pos)
  unfold splitDet
  rw [← hA, det_linearMap_prod]
  simp only [ContinuousLinearMap.coe_coe, hAfd]
  push_cast
  rw [hA1.2, hA1.2, hA2.2, hA2.2, h0, toC_one_zero, toC_zero_one, Matrix.det_fin_two,
    hessM_eq_dir2 hD0, hessM_eq_dir2 hD0, hessM_eq_dir2 hD0, hessM_eq_dir2 hD0, e0, e1]
  ring

end

end Two

/-! ## The statement about the splitting for the dimensionless problem -/

/-- **The splitting of the dimensionless problem** `q'' = [1 + V(α + ωt)] sin q`: for all angles
there is exactly one trajectory of the unstable and exactly one trajectory of the stable manifold
with these angles on the section `q = π`, the action integrals (2.4) along them converge, the
difference `A^u - A^s` is a differentiable function of the angles, and the splitting determinant
(2.5) differs from `D` by at most `E`. -/
def SplitAtDim (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (D E : ℝ) : Prop :=
  (∀ a : ℝ × ℝ,
    (∃ q p : ℝ → ℝ, IsUnstableTraj (fun t => 1 + V (a + t • ω)) q p ∧
      (∀ q' p' : ℝ → ℝ, IsUnstableTraj (fun t => 1 + V (a + t • ω)) q' p' →
        ∀ t ≤ 0, q' t = q t ∧ p' t = p t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Iic 0)) ∧
    ∃ q p : ℝ → ℝ, IsStableTraj (fun t => 1 + V (a + t • ω)) q p ∧
      (∀ q' p' : ℝ → ℝ, IsStableTraj (fun t => 1 + V (a + t • ω)) q' p' →
        ∀ t : ℝ, 0 ≤ t → q' t = q t ∧ p' t = p t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Ioi 0)) ∧
  ∀ qu pu qs ps : ℝ × ℝ → ℝ → ℝ,
    (∀ a, IsUnstableTraj (fun t => 1 + V (a + t • ω)) (qu a) (pu a)) →
    (∀ a, IsStableTraj (fun t => 1 + V (a + t • ω)) (qs a) (ps a)) →
      Differentiable ℝ (fun a => actU V ω a (qu a) - actS V ω a (qs a)) ∧
        |splitDet V ω qu qs - D| ≤ E

/-- Reversibility for an even `V`: the stable trajectory from the unstable one. -/
theorem IsUnstableTraj.stable_even {V : ℝ × ℝ → ℝ} (hV : ∀ β, V (-β) = V β) {ω a : ℝ × ℝ}
    {q p : ℝ → ℝ} (h : IsUnstableTraj (fun t => 1 + V (-a + t • ω)) q p) :
    IsStableTraj (fun t => 1 + V (a + t • ω)) (fun t => 2 * π - q (-t)) fun t => p (-t) := by
  have h1 := h.reflect
  have e : (fun t : ℝ => 1 + V (-a + -t • ω)) = fun t => 1 + V (a + t • ω) := by
    funext t
    have e1 : -a + -t • ω = -(a + t • ω) := by rw [neg_smul, neg_add]
    rw [e1, hV]
  rwa [e] at h1

/-- Reversibility for an even `V`: the unstable trajectory from the stable one. -/
theorem IsStableTraj.unstable_even {V : ℝ × ℝ → ℝ} (hV : ∀ β, V (-β) = V β) {ω a : ℝ × ℝ}
    {q p : ℝ → ℝ} (h : IsStableTraj (fun t => 1 + V (a + t • ω)) q p) :
    IsUnstableTraj (fun t => 1 + V (-a + t • ω)) (fun t => 2 * π - q (-t)) fun t => p (-t) := by
  have h1 := h.reflect
  have e : (fun t : ℝ => 1 + V (a + -t • ω)) = fun t => 1 + V (-a + t • ω) := by
    funext t
    have e1 : a + -t • ω = -(-a + t • ω) := by rw [neg_smul, neg_add, neg_neg]
    rw [e1, hV]
  rwa [e] at h1

/-- **The statement about the splitting from the bound of the Hessian determinant** of the solution
of the Hamilton–Jacobi equation (6.4). -/
theorem Two.SmallSol.splitAtDim {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ}
    (H : Two.SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1)) {CK : ℝ}
    (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {V : ℝ × ℝ → ℝ}
    (hKV : ∀ β, K (Two.toC β) = ((1 + V β : ℝ) : ℂ)) (hV : ∀ β, V (-β) = V β) {D E : ℝ}
    (hD : ‖(hessM (Two.Dsym F 0) 0).det - (D : ℂ)‖ ≤ E) : SplitAtDim V ω D E := by
  have hu : ∀ a : ℝ × ℝ, ∃ q p : ℝ → ℝ, IsUnstableTraj (fun t => 1 + V (a + t • ω)) q p ∧
      (∀ q' p' : ℝ → ℝ, IsUnstableTraj (fun t => 1 + V (a + t • ω)) q' p' →
        ∀ t ≤ 0, q' t = q t ∧ p' t = p t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Iic 0) := by
    intro a
    obtain ⟨u, -, -, -, -, h1, h2⟩ := H.exists_unique_unstable hK (α := Two.toC a) (a := a) rfl
      (k := fun t => 1 + V (a + t • ω)) (fun t => by rw [Two.shiftA_toC, hKV])
    exact ⟨_, _, h1, h2, (H.actU_eq hKan hKb hK hKV h1).1⟩
  refine ⟨fun a => ⟨hu a, ?_⟩, fun qu pu qs ps h1 h2 => ?_⟩
  · obtain ⟨q, p, h1, h2, h3⟩ := hu (-a)
    refine ⟨_, _, h1.stable_even hV, fun q' p' h' t ht => ?_, fun w => ?_⟩
    · have h4 := h2 _ _ (h'.unstable_even hV) (-t) (by linarith)
      simp only [neg_neg] at h4
      exact ⟨by linarith [h4.1], h4.2⟩
    · refine Integrable.congr (integrableOn_comp_neg (h3 w)).neg (Eventually.of_forall fun t => ?_)
      have e : a + t • ω = -(-a + -t • ω) := by rw [neg_smul, neg_add, neg_neg, neg_neg]
      simp only [Pi.neg_apply]
      rw [e, fderiv_even hV, Real.cos_two_pi_sub]
      simp
  · obtain ⟨h3, h4⟩ := H.splitDet_eq hKan hKb hK hKV hV h1 h2
    refine ⟨h3, ?_⟩
    rw [← h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hD
    exact hD

end Separatrix.Dynamics
