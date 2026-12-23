module

public import Separatrix.Dynamics.HamSetting
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The manifolds near the section `φ = π` are graphs

Theorem 1 of the paper says that for small `η` "the manifolds near the section `φ = π` are graphs
and the determinant (1.4) is defined". This file proves the first part of this sentence.

* `IsUnstableTrajTo k q₀ q p`: a trajectory of the unstable manifold of `q = p = 0` that arrives at
  `q = q₀` for the first time at `t = 0`. For `q₀ = π` this is `IsUnstableTraj`.
* `rSec = q⁰(1/4) - π = 0.49…`: the half-width of the neighbourhood of `q = π`.
* `SmallSol.exists_unique_to`: for `0 < q₀ < π + rSec` and every pair of angles there is exactly one
  such trajectory, `q = q⁰(u)`, `p = ψ₀(u)(1 + E(u, α + ωt))` with the label trajectory `u`,
  `q⁰(u(0)) = q₀`.
* `SmallSol.actU_to`: the actions at its end point are `∂_α T(u(0), α)`.
* `IsWuTrajTo`, `IsWsTrajFrom`, `GraphU`, `GraphS`: **near the section the manifolds `W^u`, `W^s` of
  the Hamiltonian system (1.1) are the graphs `I = I^{u,s}(φ, α)`, `A = A^{u,s}(φ, α)` of
  real-analytic functions** of `|φ - π| < r`, `α ∈ ℝ²`.
* `SmallSol.graphU`: this holds for `W^u` if equation (6.4) has a solution with a small `E`;
  `GraphU.graphS`: the stable manifold by reversibility; `GraphU.of_reflect`: the reduction to
  `ω̄₂ > 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate NNReal

/-! ## Trajectories with the first arrival at `q = q₀` -/

/-- **A trajectory of the unstable manifold of `q = p = 0` with the first arrival at `q = q₀`** at
the moment `t = 0`: a solution of `q' = p`, `p' = k(t) sin q` for `t ≤ 0` (continuous up to `t = 0`)
with `(q, p) → (0, 0)` as `t → -∞`, `q(0) = q₀` and `0 < q(t) < q₀` for `t < 0`. -/
structure IsUnstableTrajTo (k : ℝ → ℝ) (q₀ : ℝ) (q p : ℝ → ℝ) : Prop where
  cont_q : ContinuousOn q (Iic 0)
  cont_p : ContinuousOn p (Iic 0)
  deriv_q : ∀ t < 0, HasDerivAt q (p t) t
  deriv_p : ∀ t < 0, HasDerivAt p (k t * Real.sin (q t)) t
  at_zero : q 0 = q₀
  first : ∀ t < 0, 0 < q t ∧ q t < q₀
  lim_q : Tendsto q atBot (𝓝 0)
  lim_p : Tendsto p atBot (𝓝 0)

/-- For `q₀ = π` this is `IsUnstableTraj`. -/
theorem isUnstableTrajTo_pi {k q p : ℝ → ℝ} :
    IsUnstableTrajTo k π q p ↔ IsUnstableTraj k q p :=
  ⟨fun h => ⟨h.cont_q, h.cont_p, h.deriv_q, h.deriv_p, h.at_zero, h.first, h.lim_q, h.lim_p⟩,
    fun h => ⟨h.cont_q, h.cont_p, h.deriv_q, h.deriv_p, h.at_zero, h.first, h.lim_q, h.lim_p⟩⟩

/-- The half-width of the neighbourhood of the section `q = π`: `q⁰(1/4) - π`. -/
def rSec : ℝ := q0 (1 / 4) - π

theorem rSec_pos : 0 < rSec := by
  have h := q0_strictMono (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [q0_zero] at h
  unfold rSec
  linarith

theorem rSec_lt_pi : rSec < π := by
  have h := (q0_mem (1 / 4)).2
  unfold rSec
  linarith

theorem labelR_le {q b : ℝ} (h0 : 0 < q) (h1 : q ≤ q0 b) : labelR q ≤ b := by
  by_contra h
  rw [not_le] at h
  have h2 := q0_strictMono h
  rw [q0_labelR h0 (h1.trans_lt (q0_mem b).2)] at h2
  linarith

theorem analyticAt_labelR {q : ℝ} (h0 : 0 < q) (h1 : q < 2 * π) : AnalyticAt ℝ labelR q := by
  have hpi := Real.pi_pos
  have hc : Real.cos (q / 4) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hq : AnalyticAt ℝ (fun q : ℝ => q / 4) q := analyticAt_id.div_const
  have h2 : AnalyticAt ℝ (fun q : ℝ => Real.tan (q / 4)) q := by
    have e : (fun q : ℝ => Real.tan (q / 4)) = fun q => Real.sin (q / 4) / Real.cos (q / 4) :=
      funext fun q => Real.tan_eq_sin_div_cos _
    rw [e]
    exact (AnalyticAt.comp (g := Real.sin) (f := fun q : ℝ => q / 4) Real.analyticAt_sin hq).div
      (AnalyticAt.comp (g := Real.cos) (f := fun q : ℝ => q / 4) Real.analyticAt_cos hq) hc
  unfold labelR
  exact h2.log (tan_quarter_pos h0 h1)

namespace Two

/-! ## The graph for the labels `u ≤ 1/4` -/

/-- For real `u ≤ 1/4` the closed disc of radius `1/2` lies in `Dreal`. -/
theorem closedBall_real_subset' {u : ℝ} (hu : u ≤ 1 / 4) :
    closedBall (u : ℂ) (1 / 2) ⊆ Dreal := by
  intro v hv
  rw [mem_closedBall_iff_norm] at hv
  have h1 := (Complex.abs_re_le_norm _).trans hv
  have h2 := (Complex.abs_im_le_norm _).trans hv
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  rcases lt_or_ge v.re (-1) with h5 | h5
  · exact Or.inl h5
  · right
    exact ⟨by linarith [three_half_lt_aSing], by linarith⟩

theorem real_mem_Dreal' {u : ℝ} (hu : u ≤ 1 / 4) : (u : ℂ) ∈ Dreal :=
  closedBall_real_subset' hu (mem_closedBall_self (by norm_num))

section

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ} {k : ℝ → ℝ}

/-- The coefficient of the linear equation for the distance to the graph, for real `u ≤ 1/4`. -/
theorem SmallSol.Acoef_bounds' (H : SmallSol K ω F) {u : ℝ} (hu : u ≤ 1 / 4) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) :
    ‖Acoef F ((u : ℂ), α)‖ ≤ 2 ∧ (u ≤ -2 → 1 / 2 ≤ (Acoef F ((u : ℂ), α)).re) := by
  refine ⟨?_, fun hu2 => (H.Acoef_bounds (by linarith) hα).2 hu2⟩
  have hp : (((u : ℂ), α) : ℂ × ℂ × ℂ) ∈ Dreal ×ˢ polyStrip 1 := ⟨real_mem_Dreal' hu, hα⟩
  have h1 := H.norm_Efun_le hp
  have h2 := H.norm_dirU_Efun_le hα (closedBall_real_subset' hu)
  have h5 : ‖Complex.tanh (u : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_tanh u, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one u).le
  have h6 : ‖1 + Efun F ((u : ℂ), α)‖ ≤ 11 / 10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  have h7 : ‖Complex.tanh (u : ℂ)‖ * ‖1 + Efun F ((u : ℂ), α)‖ ≤ 1 * (11 / 10) :=
    mul_le_mul h5 h6 (norm_nonneg _) zero_le_one
  rw [H.Acoef_eq hp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul]
  linarith

/-- **Every trajectory with the first arrival at `q = q₀`, `q₀ ≤ π + rSec`, lies on the graph**
`p = ψ₀(u)(1 + E)`. -/
theorem SmallSol.traj_on_graph_to (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (hk : ∀ t, K (shiftA α ω t) = (k t : ℂ)) {q₀ : ℝ} (hq₀ : q₀ ≤ q0 (1 / 4))
    {q p : ℝ → ℝ} (hT : IsUnstableTrajTo k q₀ q p) :
    ∀ t < 0, (p t : ℂ) = Pgr F ((labelR (q t) : ℂ), shiftA α ω t) := by
  have hpi := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun t => labelR (q t) := ⟨_, rfl⟩
  have hq2 : ∀ t < 0, 0 < q t ∧ q t < 2 * π := fun t ht =>
    ⟨(hT.first t ht).1, ((hT.first t ht).2.trans_le hq₀).trans (q0_mem _).2⟩
  have hu0 : ∀ t < 0, u t ≤ 1 / 4 := fun t ht => by
    rw [hu]
    exact labelR_le (hT.first t ht).1 ((hT.first t ht).2.le.trans hq₀)
  have hqu : ∀ t < 0, q0 (u t) = q t := fun t ht => by
    rw [hu]
    exact q0_labelR (hq2 t ht).1 (hq2 t ht).2
  have hud : ∀ t < 0, HasDerivAt u (p t / (2 / Real.cosh (u t))) t := by
    intro t ht
    have h1 := (hasDerivAt_labelR (hq2 t ht).1 (hq2 t ht).2).comp t (hT.deriv_q t ht)
    rw [hu]
    exact h1.congr_deriv (by rw [div_eq_inv_mul (p t)])
  -- the distance to the graph
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, w = fun t => (p t : ℂ) - Pgr F ((u t : ℂ), shiftA α ω t) :=
    ⟨_, rfl⟩
  have hwd : ∀ t < 0, HasDerivAt w (-(Acoef F ((u t : ℂ), shiftA α ω t) * w t)) t := by
    intro t ht
    have h1 := (hT.deriv_p t ht).ofReal_comp
    have h2 := H.hasDerivAt_Pgr (U := fun s => (u s : ℂ)) hα (real_mem_Dreal' (hu0 t ht))
      (hud t ht).ofReal_comp
    have hψ := psi0_ne_zero_Dreal (real_mem_Dreal' (hu0 t ht))
    rw [hw]
    refine (h1.sub h2).congr_deriv ?_
    have h3 : ((k t * Real.sin (q t) : ℝ) : ℂ) = (k t : ℂ) * sinq0 (u t) := by
      rw [sinq0_ofReal, hqu t ht]
      push_cast
      ring
    have h4 : ((p t / (2 / Real.cosh (u t)) : ℝ) : ℂ) = (p t : ℂ) / psi0 (u t) := by
      rw [psi0_ofReal]
      push_cast
      ring
    rw [h3, h4, hk]
    unfold Acoef
    field_simp
    ring
  have hA := fun t (ht : t < 0) => H.Acoef_bounds' (hu0 t ht) (shiftA_mem hα ω t)
  -- the behaviour at `-∞`
  have hlim : Tendsto u atBot atBot := by
    rw [hu]
    refine tendsto_labelR.comp (tendsto_nhdsWithin_iff.mpr ⟨hT.lim_q, ?_⟩)
    filter_upwards [eventually_lt_atBot 0] with t ht
    exact (hT.first t ht).1
  have hp1 : ∀ᶠ t in atBot, ‖p t‖ < 1 := by
    have := hT.lim_p.norm
    rw [norm_zero] at this
    exact this.eventually (eventually_lt_nhds one_pos)
  obtain ⟨T, hT0⟩ := eventually_atBot.mp ((eventually_lt_atBot (0 : ℝ)).and
    ((hlim.eventually (eventually_le_atBot (-2))).and hp1))
  have hTneg : T < 0 := (hT0 T le_rfl).1
  have hwb : ∀ t ≤ T, ‖w t‖ ≤ 4 := by
    intro t ht
    obtain ⟨h1, -, h3⟩ := hT0 t ht
    have h4 : (((u t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ) ∈ Dreal ×ˢ polyStrip 1 :=
      ⟨real_mem_Dreal' (hu0 t h1), shiftA_mem hα ω t⟩
    rw [hw]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Pgr_eq h4.1, norm_mul]
    have h5 := H.norm_Efun_le h4
    have h6 : ‖1 + Efun F ((u t : ℂ), shiftA α ω t)‖ ≤ 11 / 10 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith
    have h7 : ‖psi0 (u t : ℂ)‖ ≤ 2 := by
      rw [psi0_ofReal, Complex.norm_real, Real.norm_of_nonneg (by
        have := Real.cosh_pos (u t); positivity)]
      rw [div_le_iff₀ (Real.cosh_pos _)]
      linarith [Real.one_le_cosh (u t)]
    have h8 := mul_le_mul h7 h6 (norm_nonneg _) zero_le_two
    linarith
  -- `‖w‖² e^t` is nonincreasing for `t ≤ T`
  have hgd : ∀ t ≤ T, HasDerivAt (fun s => ‖w s‖ ^ 2 * Real.exp s)
      (2 * inner ℝ (w t) (-(Acoef F ((u t : ℂ), shiftA α ω t) * w t)) * Real.exp t
        + ‖w t‖ ^ 2 * Real.exp t) t := fun t ht =>
    (hwd t (by linarith)).norm_sq.mul (Real.hasDerivAt_exp t)
  have hanti : AntitoneOn (fun s => ‖w s‖ ^ 2 * Real.exp s) (Iic T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic T)
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht' : t ≤ T := interior_subset ht
    rw [(hgd t ht').deriv]
    have h1 := (hA t (by linarith)).2 (hT0 t ht').2.1
    have h2 : inner ℝ (w t) (-(Acoef F ((u t : ℂ), shiftA α ω t) * w t))
        = -((Acoef F ((u t : ℂ), shiftA α ω t)).re * ‖w t‖ ^ 2) := by
      rw [Complex.inner]
      have h3 : -(Acoef F ((u t : ℂ), shiftA α ω t) * w t) * conj (w t)
          = -(Acoef F ((u t : ℂ), shiftA α ω t) * ((‖w t‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        ring
      rw [h3, Complex.neg_re, Complex.re_mul_ofReal]
    rw [h2]
    have h4 : 0 ≤ ‖w t‖ ^ 2 * Real.exp t := by positivity
    nlinarith
  have hzero1 : ∀ t ≤ T, w t = 0 := by
    intro t ht
    have h1 : ∀ s ≤ t, ‖w t‖ ^ 2 * Real.exp t ≤ 16 * Real.exp s := by
      intro s hs
      refine (hanti (show s ∈ Iic T from hs.trans ht) ht hs).trans ?_
      have h2 := hwb s (hs.trans ht)
      have h3 := norm_nonneg (w s)
      simp only
      gcongr
      nlinarith
    have h2 : Tendsto (fun s : ℝ => 16 * Real.exp s) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul 16
    have h3 : ‖w t‖ ^ 2 * Real.exp t ≤ 0 :=
      ge_of_tendsto h2 ((eventually_le_atBot t).mono h1)
    have h4 : ‖w t‖ ^ 2 ≤ 0 := by
      by_contra h
      rw [not_le] at h
      have := mul_pos h (Real.exp_pos t)
      linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _)))
  intro t ht
  have hw0 : w t = 0 := by
    rcases le_or_gt t T with h1 | h1
    · exact hzero1 t h1
    · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 2) (a := T) (b := t)
        (fun s hs => (hwd s (by linarith [hs.2])).continuousAt.continuousWithinAt)
        (fun s hs => (hwd s (by linarith [hs.2])).hasDerivWithinAt) (hzero1 T le_rfl)
        (fun s hs => ?_) t ⟨h1.le, le_rfl⟩
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_right (hA s (by linarith [hs.2])).1 (norm_nonneg _)
  rw [hw] at hw0
  have h5 := sub_eq_zero.mp hw0
  rw [hu] at h5
  exact h5

/-- `E(·, α)` is `1/5`-Lipschitz on the half-line `u ≤ 1/4`. -/
theorem SmallSol.lipschitz_Efun' (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    LipschitzOnWith (1 / 5) (fun x : ℝ => Efun F ((x : ℂ), α)) (Iic (1 / 4)) := by
  refine (convex_Iic (1 / 4 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x : ℝ => dirD (1, 0, 0) (Efun F) ((x : ℂ), α)) (fun x hx => ?_) (fun x hx => ?_)
  · have h1 := hasDerivAt_dirU (F := Efun F) (u := (x : ℂ)) (θ := α.1) (z := α.2)
      (H.analyticAt_Efun ⟨real_mem_Dreal' hx, hα⟩).differentiableAt
    exact h1.comp_ofReal.hasDerivWithinAt
  · have h1 := H.norm_dirU_Efun_le hα (closedBall_real_subset' hx)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine h1.trans (le_of_eq ?_)
    push_cast
    ring

/-- The field `E(u, α + ωt)` is jointly continuous for real `u ≤ 1/4`. -/
theorem SmallSol.continuousWithinAt_field' (H : SmallSol K ω F) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {u : ℝ → ℝ} (hu : ContinuousOn u (Iic 0)) (hu0 : ∀ t ≤ 0, u t ≤ 1 / 4)
    {t : ℝ} (ht : t ≤ 0) :
    ContinuousWithinAt (fun t => Efun F ((u t : ℂ), shiftA α ω t)) (Iic 0) t := by
  have h1 : ContinuousAt (Efun F) ((u t : ℂ), shiftA α ω t) :=
    (H.analyticAt_Efun ⟨real_mem_Dreal' (hu0 t ht), shiftA_mem hα ω t⟩).continuousAt
  have h2 : ContinuousWithinAt (fun t => (((u t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) (Iic 0) t :=
    (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hu t ht)).prodMk
      (continuous_shiftA α ω).continuousWithinAt
  exact ContinuousAt.comp_continuousWithinAt (g := Efun F)
    (f := fun t => (((u t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) h1 h2

/-- **The label trajectory with `u(0) = u₀ ≤ 1/4`**: `u' = 1 + E(u, α + ωt)` for `t < 0`,
`u(t) ≤ u₀ + 0.9 t`. -/
theorem SmallSol.exists_label_to (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    {u₀ : ℝ} (hu₀ : u₀ ≤ 1 / 4) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧ ContinuousOn u (Iic 0) ∧
      (∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) t) ∧
      ∀ t ≤ 0, u t ≤ u₀ + 9 / 10 * t := by
  have hFc : ∀ x : ℂ, x.re ≤ 1 / 4 →
      Continuous fun t : ℝ => Efun F (((x.re : ℝ) : ℂ), shiftA α ω t) := by
    intro x hx
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (g := Efun F) (f := fun t => (((x.re : ℝ) : ℂ), shiftA α ω t))
      (H.analyticAt_Efun ⟨real_mem_Dreal' hx, shiftA_mem hα ω t⟩).continuousAt
      (continuous_const.prodMk (continuous_shiftA α ω)).continuousAt
  have hFl : ∀ t : ℝ, LipschitzOnWith (1 / 5)
      (fun x : ℂ => Efun F (((x.re : ℝ) : ℂ), shiftA α ω t)) {x : ℂ | x.re ≤ 1 / 4} := by
    intro t
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := (H.lipschitz_Efun' (shiftA_mem hα ω t)).dist_le_mul x.re hx y.re hy
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  obtain ⟨U, hU0, hUc, hUd, hUb⟩ := exists_backward_label (c := 1 / 4) hFc hFl
    (fun t x hx => H.norm_Efun_le ⟨real_mem_Dreal' hx, shiftA_mem hα ω t⟩) (u := (u₀ : ℂ)) (by
      simpa using hu₀)
  refine ⟨fun t => (U t).re, by simp [hU0], Complex.continuous_re.comp_continuousOn hUc,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t (hUd t ht)
    refine h1.congr_deriv ?_
    simp
  · have := hUb t ht
    simpa using this

/-- **Uniqueness of the label trajectory.** -/
theorem SmallSol.label_unique_to (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    {u₁ u₂ : ℝ → ℝ} (h0 : u₁ 0 = u₂ 0) (h₁c : ContinuousOn u₁ (Iic 0))
    (h₂c : ContinuousOn u₂ (Iic 0)) (h₁n : ∀ t ≤ 0, u₁ t ≤ 1 / 4)
    (h₂n : ∀ t ≤ 0, u₂ t ≤ 1 / 4)
    (h₁d : ∀ t < 0, HasDerivAt u₁ (1 + (Efun F ((u₁ t : ℂ), shiftA α ω t)).re) t)
    (h₂d : ∀ t < 0, HasDerivAt u₂ (1 + (Efun F ((u₂ t : ℂ), shiftA α ω t)).re) t) :
    ∀ t ≤ 0, u₁ t = u₂ t := by
  have hder : ∀ u : ℝ → ℝ, ContinuousOn u (Iic 0) → (∀ t ≤ 0, u t ≤ 1 / 4) →
      (∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) t) →
      ∀ t ≤ 0, HasDerivWithinAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) (Iic t) t := by
    intro u hc hn hd t ht
    rcases lt_or_eq_of_le ht with h | h
    · exact (hd t h).hasDerivWithinAt
    · rw [h]
      refine hasDerivWithinAt_zero (g := fun t => 1 + (Efun F ((u t : ℂ), shiftA α ω t)).re)
        hc hd ?_
      exact continuousWithinAt_const.add (Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (H.continuousWithinAt_field' hα hc hn le_rfl))
  intro t ht
  have hs : Icc t 0 ⊆ Iic 0 := fun s hs => hs.2
  refine ODE_solution_unique_of_mem_Icc_left (f := u₁) (g := u₂) (K := 1 / 5) (a := t) (b := 0)
    (v := fun (s x : ℝ) => 1 + (Efun F ((x : ℂ), shiftA α ω s)).re) (s := fun _ => Iic (1 / 4))
    (fun s _ => ?_) (h₁c.mono hs) (fun s hs => hder u₁ h₁c h₁n h₁d s hs.2)
    (fun s hs => h₁n s hs.2) (h₂c.mono hs) (fun s hs => hder u₂ h₂c h₂n h₂d s hs.2)
    (fun s hs => h₂n s hs.2) h0 ⟨le_rfl, ht⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 := (H.lipschitz_Efun' (shiftA_mem hα ω s)).dist_le_mul x hx y hy
  refine le_trans ?_ h1
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- `P = (2/cosh u)(1 + Re E)` at the real points `u ≤ 1/4`. -/
theorem Pgr_re' {u : ℝ} (hu : u ≤ 1 / 4) {α : ℂ × ℂ} :
    (Pgr F ((u : ℂ), α)).re = 2 / Real.cosh u * (1 + (Efun F ((u : ℂ), α)).re) := by
  rw [Pgr_eq (real_mem_Dreal' hu), psi0_ofReal, Complex.re_ofReal_mul, Complex.add_re,
    Complex.one_re]

/-- **Existence and uniqueness of the trajectory of the unstable manifold with the first arrival
at `q = q₀`**, `0 < q₀ ≤ π + rSec`, for a real `K`: it is `q = q⁰(u)`,
`p = ψ₀(u)(1 + E(u, α + ωt))`, where `u` is the label trajectory with `q⁰(u(0)) = q₀`. -/
theorem SmallSol.exists_unique_to (H : SmallSol K ω F)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {α : ℂ × ℂ} {a : ℝ × ℝ}
    (ha : α = toC a) (hk : ∀ t, K (shiftA α ω t) = (k t : ℂ)) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq₀ : q₀ ≤ q0 (1 / 4)) :
    ∃ u : ℝ → ℝ, u 0 = labelR q₀ ∧ ContinuousOn u (Iic 0) ∧
      (∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) t) ∧
      (∀ t ≤ 0, u t ≤ 1 / 4 + 9 / 10 * t) ∧
      IsUnstableTrajTo k q₀ (fun t => q0 (u t)) (fun t => (Pgr F ((u t : ℂ), shiftA α ω t)).re) ∧
      ∀ q p : ℝ → ℝ, IsUnstableTrajTo k q₀ q p → ∀ t ≤ 0,
        q t = q0 (u t) ∧ p t = (Pgr F ((u t : ℂ), shiftA α ω t)).re := by
  have hpi := Real.pi_pos
  have hα : α ∈ polyStrip 1 := ha ▸ toC_mem a one_pos
  have hq2π : q₀ < 2 * π := hq₀.trans_lt (q0_mem _).2
  have hlab : labelR q₀ ≤ 1 / 4 := labelR_le hq0 hq₀
  obtain ⟨u, hu0, huc, hud, hub⟩ := H.exists_label_to hα hlab
  have hub4 : ∀ t ≤ 0, u t ≤ 1 / 4 + 9 / 10 * t := fun t ht => (hub t ht).trans (by linarith)
  have hun : ∀ t ≤ 0, u t ≤ 1 / 4 := fun t ht => (hub4 t ht).trans (by linarith)
  have hq0c : Continuous q0 := by
    unfold q0
    fun_prop
  have hPc : ∀ v : ℝ → ℝ, ContinuousOn v (Iic 0) → (∀ t ≤ 0, v t ≤ 1 / 4) →
      ContinuousOn (fun t => (Pgr F ((v t : ℂ), shiftA α ω t)).re) (Iic 0) := by
    intro v hv hvn t ht
    have h1 : ContinuousAt (Pgr F) ((v t : ℂ), shiftA α ω t) :=
      (H.analyticAt_Pgr ⟨real_mem_Dreal' (hvn t ht), shiftA_mem hα ω t⟩).continuousAt
    have h2 : ContinuousWithinAt (fun t => (((v t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) (Iic 0) t :=
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hv t ht)).prodMk
        (continuous_shiftA α ω).continuousWithinAt
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (g := Pgr F)
        (f := fun t => (((v t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) h1 h2)
  have hulim : Tendsto u atBot atBot :=
    tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun t ht => hub4 t ht)
      (tendsto_atBot_add_const_left _ _
        (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 9 / 10)))
  refine ⟨u, hu0, huc, hud, hub4, ⟨hq0c.comp_continuousOn huc, hPc u huc hun, fun t ht => ?_,
    fun t ht => ?_, by simp only [hu0, q0_labelR hq0 hq2π],
    fun t ht => ⟨(q0_mem _).1, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine ((hasDerivAt_q0 (u t)).comp t (hud t ht)).congr_deriv ?_
    rw [Pgr_re' (hun t ht.le)]
  · have h1 := H.hasDerivAt_Pgr (U := fun s => (u s : ℂ)) hα (real_mem_Dreal' (hun t ht.le))
      (hud t ht).ofReal_comp
    have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h1
    have h3 : Pgr F ((u t : ℂ), shiftA α ω t) / psi0 (u t)
        = 1 + Efun F ((u t : ℂ), shiftA α ω t) := by
      have hψ := psi0_ne_zero_Dreal (real_mem_Dreal' (hun t ht.le))
      rw [Pgr_eq (real_mem_Dreal' (hun t ht.le))]
      field_simp
    have h4 : (((Efun F ((u t : ℂ), shiftA α ω t)).re : ℝ) : ℂ)
        = Efun F ((u t : ℂ), shiftA α ω t) := by
      rw [ha, shiftA_toC]
      exact Complex.conj_eq_iff_re.mp (H.Efun_real hK (real_mem_Dreal' (hun t ht.le)))
    refine h2.congr_deriv ?_
    rw [h3, hk, sinq0_ofReal]
    push_cast
    rw [h4, sub_self, mul_zero, add_zero, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  · have h1 : u t < labelR q₀ := lt_of_le_of_lt (hub t ht.le) (by linarith)
    have h2 := q0_strictMono h1
    rwa [q0_labelR hq0 hq2π] at h2
  · have h1 : Tendsto (fun t => Real.exp (u t)) atBot (𝓝 0) := Real.tendsto_exp_atBot.comp hulim
    have h2 := (Real.continuous_arctan.tendsto 0).comp h1
    rw [Real.arctan_zero] at h2
    have h3 := h2.const_mul 4
    rw [mul_zero] at h3
    exact h3
  · have h1 : Tendsto (fun t => 4 * Real.exp (u t) * (11 / 10)) atBot (𝓝 0) := by
      have := ((Real.tendsto_exp_atBot.comp hulim).const_mul 4).mul_const (11 / 10)
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_le_atBot 0] with t ht
    have h2 := H.norm_Efun_le (p := ((u t : ℂ), shiftA α ω t))
      ⟨real_mem_Dreal' (hun t ht), shiftA_mem hα ω t⟩
    have h3 := (Complex.abs_re_le_norm _).trans h2
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    have h6 := Real.cosh_pos (u t)
    rw [Pgr_re' (hun t ht), Real.norm_eq_abs, abs_of_nonneg (by
      have : 0 ≤ 1 + (Efun F ((u t : ℂ), shiftA α ω t)).re := by linarith
      positivity)]
    exact mul_le_mul (two_div_cosh_le _) (by linarith) (by linarith) (by positivity)
  · intro q p hT
    have hg := H.traj_on_graph_to hα hk hq₀ hT
    obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun t => labelR (q t) := ⟨_, rfl⟩
    have hq2 : ∀ t ≤ 0, 0 < q t ∧ q t ≤ q₀ := by
      intro t ht
      rcases lt_or_eq_of_le ht with h | h
      · exact ⟨(hT.first t h).1, (hT.first t h).2.le⟩
      · rw [h, hT.at_zero]
        exact ⟨hq0, le_rfl⟩
    have hv0 : v 0 = u 0 := by
      rw [hv, hu0]
      simp only [hT.at_zero]
    have hvc : ContinuousOn v (Iic 0) := by
      intro t ht
      rw [hv]
      exact (continuousAt_labelR (hq2 t ht).1 ((hq2 t ht).2.trans_lt hq2π)).comp_continuousWithinAt
        (hT.cont_q t ht)
    have hvn : ∀ t ≤ 0, v t ≤ 1 / 4 := fun t ht => by
      rw [hv]
      exact labelR_le (hq2 t ht).1 ((hq2 t ht).2.trans hq₀)
    have hqv : ∀ t ≤ 0, q0 (v t) = q t := fun t ht => by
      rw [hv]
      exact q0_labelR (hq2 t ht).1 ((hq2 t ht).2.trans_lt hq2π)
    have hpv : ∀ t < 0, p t = (Pgr F ((v t : ℂ), shiftA α ω t)).re := by
      intro t ht
      have h1 := congrArg Complex.re (hg t ht)
      rw [Complex.ofReal_re] at h1
      rw [h1, hv]
    have hvd : ∀ t < 0, HasDerivAt v (1 + (Efun F ((v t : ℂ), shiftA α ω t)).re) t := by
      intro t ht
      have h1 := (hasDerivAt_labelR (hq2 t ht.le).1 ((hq2 t ht.le).2.trans_lt hq2π)).comp t
        (hT.deriv_q t ht)
      have h2 : HasDerivAt v ((2 / Real.cosh (v t))⁻¹ * p t) t := by
        rw [hv]
        exact h1
      refine h2.congr_deriv ?_
      rw [hpv t ht, Pgr_re' (hvn t ht.le)]
      have := Real.cosh_pos (v t)
      field_simp
    have huv := H.label_unique_to hα hv0 hvc huc hvn hun hvd hud
    have hq : ∀ t ≤ 0, q t = q0 (u t) := fun t ht => by rw [← hqv t ht, huv t ht]
    have hp : ∀ t < 0, p t = (Pgr F ((u t : ℂ), shiftA α ω t)).re := fun t ht => by
      rw [hpv t ht, huv t ht.le]
    intro t ht
    refine ⟨hq t ht, ?_⟩
    rcases lt_or_eq_of_le ht with h | h
    · exact hp t h
    · rw [h]
      have h1 : Tendsto p (𝓝[<] 0) (𝓝 (p 0)) :=
        (hT.cont_p 0 self_mem_Iic).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
      have h2 : Tendsto (fun t => (Pgr F ((u t : ℂ), shiftA α ω t)).re) (𝓝[<] 0)
          (𝓝 (Pgr F ((u 0 : ℂ), shiftA α ω 0)).re) :=
        (hPc u huc hun 0 self_mem_Iic).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hp s hs).symm

/-! ## The actions at the end point -/

/-- The bounds of the weights along a real trajectory with `u(t) ≤ 1/4 + 0.9 t`. -/
theorem weight_real' {u t : ℝ} (ht : t ≤ 0) (hu : u ≤ 1 / 4 + 9 / 10 * t) :
    mWeight (u : ℂ) ≤ 96 * Real.exp t ∧ 1 + ‖Complex.tanh (u : ℂ)‖ ≤ 2 := by
  have h1 : ‖Complex.tanh (u : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_tanh, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one u).le
  have h2 : ‖psi0 (u : ℂ)‖ ≤ 4 * Real.exp u := by
    rw [psi0_ofReal, Complex.norm_real, Real.norm_of_nonneg (by
      have := Real.cosh_pos u; positivity)]
    exact two_div_cosh_le u
  have h3 : Real.exp u ^ 2 ≤ 3 * Real.exp t := by
    rw [← Real.exp_natCast_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * u) ≤ Real.exp (1 + t) := by
          apply Real.exp_le_exp.mpr
          push_cast
          linarith
      _ = Real.exp 1 * Real.exp t := Real.exp_add 1 t
      _ ≤ 3 * Real.exp t := by
          have := Real.exp_one_lt_d9
          gcongr
          linarith
  refine ⟨?_, by linarith⟩
  unfold mWeight
  calc ‖psi0 (u : ℂ)‖ ^ 2 * (1 + ‖Complex.tanh (u : ℂ)‖) ≤ (4 * Real.exp u) ^ 2 * 2 := by
        gcongr
        linarith
    _ = 32 * Real.exp u ^ 2 := by ring
    _ ≤ 32 * (3 * Real.exp t) := by gcongr
    _ = 96 * Real.exp t := by ring

/-- The derivative of a slice `β ↦ F(u, β)`. -/
theorem dir2_slice {F : ℂ × ℂ × ℂ → ℂ} {u : ℂ} {α : ℂ × ℂ} (hF : DifferentiableAt ℂ F (u, α))
    (v : ℂ × ℂ) : dir2 v (fun β => F (u, β)) α = dirD (0, v) F (u, α) := by
  have h1 : HasFDerivAt (fun β : ℂ × ℂ => ((u, β) : ℂ × ℂ × ℂ))
      (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ)) α := hasFDerivAt_prodMk_right u α
  have h2 : HasFDerivAt (fun β => F (u, β))
      ((fderiv ℂ F (u, α)).comp (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ))) α :=
    HasFDerivAt.comp (g := F) (f := fun β : ℂ × ℂ => ((u, β) : ℂ × ℂ × ℂ)) α hF.hasFDerivAt h1
  unfold dir2 dirD
  rw [h2.fderiv]
  simp

/-- **The action integral along the label trajectory** with `u(0) = u₀`:
`∂_v T(u₀, α) = ∫_{-∞}^0 ∂_v K(α + ωt)(1 - cos q⁰(u(t))) dt`. -/
theorem SmallSol.action_label_to (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK) {v : ℂ × ℂ} (hv : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {a : ℝ × ℝ} {u : ℝ → ℝ}
    {u₀ : ℝ} (hu0 : u 0 = u₀) (huc : ContinuousOn u (Iic 0))
    (hud : ∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA (toC a) ω t)).re) t)
    (hub : ∀ t ≤ 0, u t ≤ 1 / 4 + 9 / 10 * t) :
    IntegrableOn (fun t : ℝ => dir2 v K (shiftA (toC a) ω t)
        * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ)) (Iic 0) ∧
      dir2 v (fun β => F ((u₀ : ℂ), β)) (toC a)
        = ∫ t in Iic (0 : ℝ), dir2 v K (shiftA (toC a) ω t)
          * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ) := by
  have hα := toC_mem a one_pos
  have hun : ∀ t ≤ 0, u t ≤ 1 / 4 := fun t ht => (hub t ht).trans (by linarith)
  obtain ⟨U, hU1, hU2⟩ := exists_extension huc hud (continuousWithinAt_const.add
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (H.continuousWithinAt_field' hα huc hun le_rfl)))
  have hU0 : U 0 = u₀ := by
    rw [hU1 0 le_rfl, hu0]
  have hUd : ∀ t ≤ 0, HasDerivAt U
      (dirD (1, 0, 0) F (U t, shiftA (toC a) ω t) / psi0 (U t) ^ 2) t := by
    intro t ht
    refine (hU2 t ht).congr_deriv ?_
    have hD := real_mem_Dreal' (hun t ht)
    have h4 : (((Efun F ((u t : ℂ), shiftA (toC a) ω t)).re : ℝ) : ℂ)
        = Efun F ((u t : ℂ), shiftA (toC a) ω t) := by
      rw [shiftA_toC]
      exact Complex.conj_eq_iff_re.mp (H.Efun_real hK hD)
    push_cast
    rw [h4, hU1 t ht]
    unfold Efun
    ring
  obtain ⟨h0, h1⟩ := H.deriv_angle hKan hKb hv (U := U) (α := toC a) (CU := 96) (CT := 2)
    (toC_mem a (by norm_num)) (fun t ht => by rw [hU1 t ht]; exact real_mem_Dreal' (hun t ht))
    hUd (fun t ht => by rw [hU1 t ht]; exact (weight_real' ht (hub t ht)).1)
    (fun t ht => by rw [hU1 t ht]; exact (weight_real' ht (hub t ht)).2)
  have hcongr : ∀ t ∈ Iic (0 : ℝ), dir2 v K (shiftA (toC a) ω t) * (psi0 (U t) ^ 2 / 2)
      = dir2 v K (shiftA (toC a) ω t) * ((1 - Real.cos (q0 (u t)) : ℝ) : ℂ) := by
    intro t ht
    rw [hU1 t ht, one_sub_cos_q0, psi0_ofReal]
    push_cast
    ring
  rw [hU0] at h1
  exact ⟨h0.congr_fun hcongr measurableSet_Iic,
    h1.trans (setIntegral_congr_fun measurableSet_Iic hcongr)⟩

/-- **`A^u = ∂_α T(u₀, α)`** for every trajectory of the unstable manifold with the first arrival
at `q = q₀ = q⁰(u₀)`; the action integrals converge absolutely. -/
theorem SmallSol.actU_to (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {V : ℝ × ℝ → ℝ}
    (hKV : ∀ β, K (toC β) = ((1 + V β : ℝ) : ℂ)) {a : ℝ × ℝ} {q₀ : ℝ}
    (hq0 : 0 < q₀) (hq₀ : q₀ ≤ q0 (1 / 4)) {q p : ℝ → ℝ}
    (hT : IsUnstableTrajTo (fun t => 1 + V (a + t • ω)) q₀ q p) :
    (∀ w : ℝ × ℝ, IntegrableOn (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t)))
        (Iic 0)) ∧
      (((actU V ω a q).1 : ℝ) : ℂ) = dir2 (1, 0) (fun β => F ((labelR q₀ : ℂ), β)) (toC a) ∧
      (((actU V ω a q).2 : ℝ) : ℂ) = dir2 (0, 1) (fun β => F ((labelR q₀ : ℂ), β)) (toC a) := by
  obtain ⟨u, hu0, huc, hud, hub, -, huniq⟩ := H.exists_unique_to hK (α := toC a) (a := a) rfl
    (k := fun t => 1 + V (a + t • ω)) (fun t => by rw [shiftA_toC, hKV]) hq0 hq₀
  have hfd : ∀ β w : ℝ × ℝ, ((fderiv ℝ V β w : ℝ) : ℂ) = dir2 (toC w) K (toC β) := by
    intro β w
    have h1 := (fderiv_real_restrict (g := K) (V := fun β => 1 + V β) hKV
      (hKan (toC β) (toC_mem β one_pos)).differentiableAt).2 w
    rw [← h1, fderiv_const_add]
  have key : ∀ w : ℝ × ℝ, ‖(toC w).1‖ ≤ 1 ∧ ‖(toC w).2‖ ≤ 1 →
      IntegrableOn (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Iic 0) ∧
      ((∫ t in Iic (0 : ℝ), fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t)) : ℝ) : ℂ)
        = dir2 (toC w) (fun β => F ((labelR q₀ : ℂ), β)) (toC a) := by
    intro w hw
    obtain ⟨h1, h2⟩ := H.action_label_to hKan hKb hw hK hu0 huc hud hub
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

/-! ## The functions of the graph are real-analytic -/

/-- A function analytic in `(u, α)` is real-analytic in `(q₀, a)`, `u = labelR q₀`, `α = a`. -/
theorem analyticAt_real_slice {G : ℂ × ℂ × ℂ → ℂ} {x : ℝ × ℝ × ℝ} (h0 : 0 < x.1)
    (h1 : x.1 < 2 * π) (hG : AnalyticAt ℂ G (((labelR x.1 : ℝ) : ℂ), toC x.2)) :
    AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => (G (((labelR x.1 : ℝ) : ℂ), toC x.2)).re) x := by
  have h2 : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => labelR x.1) x :=
    AnalyticAt.comp (g := labelR) (f := fun x : ℝ × ℝ × ℝ => x.1) (x := x)
      (analyticAt_labelR h0 h1) analyticAt_fst
  have h3 : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => ((labelR x.1 : ℝ) : ℂ)) x :=
    AnalyticAt.comp (g := fun y : ℝ => (y : ℂ)) (f := fun x : ℝ × ℝ × ℝ => labelR x.1) (x := x)
      (Complex.ofRealCLM.analyticAt _) h2
  have h4 : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => toC x.2) x :=
    AnalyticAt.comp (g := toC) (f := fun x : ℝ × ℝ × ℝ => x.2) (x := x) (toCL.analyticAt _)
      analyticAt_snd
  have h5 : AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ => ((((labelR x.1 : ℝ) : ℂ), toC x.2) : ℂ × ℂ × ℂ)) x := h3.prod h4
  have h6 : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => G (((labelR x.1 : ℝ) : ℂ), toC x.2)) x :=
    AnalyticAt.comp (g := G)
      (f := fun x : ℝ × ℝ × ℝ => ((((labelR x.1 : ℝ) : ℂ), toC x.2) : ℂ × ℂ × ℂ)) (x := x)
      (hG.restrictScalars (𝕜 := ℝ)) h5
  exact AnalyticAt.comp (g := Complex.re)
    (f := fun x : ℝ × ℝ × ℝ => G (((labelR x.1 : ℝ) : ℂ), toC x.2)) (x := x)
    (Complex.reCLM.analyticAt _) h6

end

end Two

/-! ## The Hamiltonian system (1.1) -/

/-- **A trajectory of the unstable manifold `W^u`** of the torus `{I = 0, φ = 0, A = 0}` of the
Hamiltonian system (1.1) that arrives at `φ = φ₀` for the first time at `t = 0`, with the angles `α`
at this moment. For `φ₀ = π` this is `IsWuTraj`. -/
structure IsWuTrajTo (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ₀ : ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Iic 0)
  cont_I : ContinuousOn I (Iic 0)
  deriv_φ : ∀ t < 0, HasDerivAt φ (I t / J) t
  deriv_I : ∀ t < 0, HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = φ₀
  first : ∀ t < 0, 0 < φ t ∧ φ t < φ₀
  lim_φ : Tendsto φ atBot (𝓝 0)
  lim_I : Tendsto I atBot (𝓝 0)

/-- **A trajectory of the stable manifold `W^s`** that passes through `φ = φ₀` for the last time at
`t = 0`, with the angles `α` at this moment. For `φ₀ = π` this is `IsWsTraj`. -/
structure IsWsTrajFrom (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ₀ : ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Ici 0)
  cont_I : ContinuousOn I (Ici 0)
  deriv_φ : ∀ t : ℝ, 0 < t → HasDerivAt φ (I t / J) t
  deriv_I : ∀ t : ℝ, 0 < t → HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = φ₀
  last : ∀ t : ℝ, 0 < t → φ₀ < φ t ∧ φ t < 2 * π
  lim_φ : Tendsto φ atTop (𝓝 (2 * π))
  lim_I : Tendsto I atTop (𝓝 0)

theorem isWuTrajTo_pi {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ I : ℝ → ℝ} :
    IsWuTrajTo J g V ω α π φ I ↔ IsWuTraj J g V ω α φ I :=
  ⟨fun h => ⟨h.cont_φ, h.cont_I, h.deriv_φ, h.deriv_I, h.arrival, h.first, h.lim_φ, h.lim_I⟩,
    fun h => ⟨h.cont_φ, h.cont_I, h.deriv_φ, h.deriv_I, h.arrival, h.first, h.lim_φ, h.lim_I⟩⟩

theorem isWsTrajFrom_pi {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ I : ℝ → ℝ} :
    IsWsTrajFrom J g V ω α π φ I ↔ IsWsTraj J g V ω α φ I :=
  ⟨fun h => ⟨h.cont_φ, h.cont_I, h.deriv_φ, h.deriv_I, h.arrival, h.last, h.lim_φ, h.lim_I⟩,
    fun h => ⟨h.cont_φ, h.cont_I, h.deriv_φ, h.deriv_I, h.arrival, h.last, h.lim_φ, h.lim_I⟩⟩

/-- **Near the section `φ = π` the manifold `W^u` is a graph**: there are real-analytic functions
`I^u(φ₀, α)`, `A^u(φ₀, α)` of `|φ₀ - π| < r`, `α ∈ ℝ²` such that for all these `φ₀`, `α` there is
exactly one trajectory of `W^u` that arrives at `φ = φ₀` for the first time at `t = 0` with the
angles `α`, the action integrals (1.3) along it converge, and its point at `t = 0` has
`I = I^u(φ₀, α)`, `A = A^u(φ₀, α)`. -/
def GraphU (J g r : ℝ) (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) : Prop :=
  ∃ (Iu : ℝ × ℝ × ℝ → ℝ) (Au : ℝ × ℝ × ℝ → ℝ × ℝ),
    AnalyticOnNhd ℝ Iu (Ioo (π - r) (π + r) ×ˢ univ) ∧
    AnalyticOnNhd ℝ Au (Ioo (π - r) (π + r) ×ˢ univ) ∧
    ∀ φ₀ ∈ Ioo (π - r) (π + r), ∀ α : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWuTrajTo J g V ω α φ₀ φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWuTrajTo J g V ω α φ₀ φ' I' → ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      (∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Iic 0)) ∧
      I 0 = Iu (φ₀, α) ∧ actU V ω α φ = Au (φ₀, α)

/-- **Near the section `φ = π` the manifold `W^s` is a graph**: the same with the trajectories of
`W^s` that pass through `φ = φ₀` for the last time at `t = 0`. -/
def GraphS (J g r : ℝ) (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) : Prop :=
  ∃ (Is : ℝ × ℝ × ℝ → ℝ) (As : ℝ × ℝ × ℝ → ℝ × ℝ),
    AnalyticOnNhd ℝ Is (Ioo (π - r) (π + r) ×ˢ univ) ∧
    AnalyticOnNhd ℝ As (Ioo (π - r) (π + r) ×ˢ univ) ∧
    ∀ φ₀ ∈ Ioo (π - r) (π + r), ∀ α : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWsTrajFrom J g V ω α φ₀ φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWsTrajFrom J g V ω α φ₀ φ' I' →
        ∀ t : ℝ, 0 ≤ t → φ' t = φ t ∧ I' t = I t) ∧
      (∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Ioi 0)) ∧
      I 0 = Is (φ₀, α) ∧ actS V ω α φ = As (φ₀, α)

/-! ### The dimensionless variables -/

/-- The change of time `s = gt`. -/
theorem IsUnstableTrajTo.rescale {k q p : ℝ → ℝ} {q₀ g : ℝ} (hg : 0 < g)
    (h : IsUnstableTrajTo k q₀ q p) :
    IsUnstableTrajTo (fun s => k (s / g) / g ^ 2) q₀ (fun s => q (s / g))
      fun s => p (s / g) / g := by
  have hm : ∀ s : ℝ, s ≤ 0 → s / g ≤ 0 := fun s hs => div_nonpos_of_nonpos_of_nonneg hs hg.le
  have hm' : ∀ s : ℝ, s < 0 → s / g < 0 := fun s hs => div_neg_of_neg_of_pos hs hg
  have hcd : Continuous fun s : ℝ => s / g := continuous_id.div_const g
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s / g) (1 / g) s := fun s =>
    (hasDerivAt_id s).div_const g
  have hlim : Tendsto (fun s : ℝ => s / g) atBot atBot := tendsto_id.atBot_div_const hg
  refine ⟨h.cont_q.comp hcd.continuousOn fun s hs => hm s hs,
    (h.cont_p.comp hcd.continuousOn fun s hs => hm s hs).div_const g, fun s hs => ?_,
    fun s hs => ?_, by simp only [zero_div, h.at_zero], fun s hs => h.first _ (hm' s hs),
    h.lim_q.comp hlim, ?_⟩
  · exact ((h.deriv_q _ (hm' s hs)).comp s (hd s)).congr_deriv (by ring)
  · exact (((h.deriv_p _ (hm' s hs)).comp s (hd s)).div_const g).congr_deriv (by ring)
  · have := (h.lim_p.comp hlim).div_const g
    rwa [zero_div] at this

section

variable {J g : ℝ} {V Vt : ℝ × ℝ → ℝ} {ω ωt α : ℝ × ℝ} {φ₀ : ℝ} {φ I : ℝ → ℝ}

/-- The dimensionless variables `q(s) = φ(s/g)`, `p(s) = I(s/g)/(Jg)` for `IsWuTrajTo`. -/
theorem IsWuTrajTo.dimless (hJ : 0 < J) (hg : 0 < g) (hV : V = (J * g ^ 2) • Vt) (hω : ω = g • ωt)
    (h : IsWuTrajTo J g V ω α φ₀ φ I) :
    IsUnstableTrajTo (fun s => 1 + Vt (α + s • ωt)) φ₀ (fun s => φ (s / g))
      fun s => I (s / g) / (J * g) := by
  have h1 : IsUnstableTrajTo (fun t => (J * g ^ 2 + V (α + t • ω)) / J) φ₀ φ fun t => I t / J := by
    refine ⟨h.cont_φ, h.cont_I.div_const J, h.deriv_φ, fun t ht => ?_, h.arrival, h.first,
      h.lim_φ, ?_⟩
    · exact ((h.deriv_I t ht).div_const J).congr_deriv (by ring)
    · have := h.lim_I.div_const J
      rwa [zero_div] at this
  have h2 := h1.rescale hg
  have e1 : (fun s : ℝ => (J * g ^ 2 + V (α + (s / g) • ω)) / J / g ^ 2)
      = fun s => 1 + Vt (α + s • ωt) := by
    funext s
    have e : (s / g) • ω = s • ωt := by
      rw [hω, smul_smul, div_mul_cancel₀ _ hg.ne']
    rw [e, hV, Pi.smul_apply, smul_eq_mul]
    field_simp
  have e2 : (fun s : ℝ => I (s / g) / J / g) = fun s => I (s / g) / (J * g) := by
    funext s
    rw [div_div]
  rw [e1, e2] at h2
  exact h2

/-- The converse: a dimensionless trajectory gives a trajectory of `W^u`. -/
theorem IsUnstableTrajTo.toWu (hJ : 0 < J) (hg : 0 < g) (hV : V = (J * g ^ 2) • Vt)
    (hω : ω = g • ωt) {q p : ℝ → ℝ}
    (h : IsUnstableTrajTo (fun s => 1 + Vt (α + s • ωt)) φ₀ q p) :
    IsWuTrajTo J g V ω α φ₀ (fun t => q (g * t)) fun t => J * g * p (g * t) := by
  have h1 := h.rescale (inv_pos.mpr hg)
  have hq : (fun s : ℝ => q (s / g⁻¹)) = fun t => q (g * t) := by
    funext s
    rw [div_inv_eq_mul, mul_comm]
  have hp : (fun s : ℝ => p (s / g⁻¹) / g⁻¹) = fun t => g * p (g * t) := by
    funext s
    rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm s g, mul_comm]
  rw [hq, hp] at h1
  refine ⟨h1.cont_q, ?_, fun t ht => ?_, fun t ht => ?_, h1.at_zero, h1.first, h1.lim_q, ?_⟩
  · have := h1.cont_p.const_smul J
    refine this.congr fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine (h1.deriv_q t ht).congr_deriv ?_
    field_simp
  · have h2 := (h1.deriv_p t ht).const_mul J
    have e : (fun t => J * (g * p (g * t))) = fun t => J * g * p (g * t) := by
      funext s
      ring
    rw [e] at h2
    refine h2.congr_deriv ?_
    have e3 : t / g⁻¹ = g * t := by rw [div_inv_eq_mul, mul_comm]
    have e4 : (g * t) • ωt = t • ω := by rw [hω, smul_smul, mul_comm]
    simp only [e3, e4]
    rw [hV, Pi.smul_apply, smul_eq_mul]
    field_simp
  · have h2 := h1.lim_p.const_mul J
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    ring

/-- **The manifold `W^u` near the section is a graph** if the Hamilton–Jacobi equation (6.4) of the
dimensionless problem has a solution with a small `E`. -/
theorem Two.SmallSol.graphU {K : ℂ × ℂ → ℂ} {F : ℂ × ℂ × ℂ → ℂ} (H : Two.SmallSol K ωt F)
    (hKan : AnalyticOnNhd ℂ K (polyStrip 1)) {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α)
    (hKV : ∀ β, K (Two.toC β) = ((1 + Vt β : ℝ) : ℂ)) (hJ : 0 < J) (hg : 0 < g)
    (hV : V = (J * g ^ 2) • Vt) (hω : ω = g • ωt) : GraphU J g rSec V ω := by
  have hpi := Real.pi_pos
  have hr := rSec_lt_pi
  have hmem : ∀ q₀ ∈ Ioo (π - rSec) (π + rSec), 0 < q₀ ∧ q₀ ≤ q0 (1 / 4) := by
    intro q₀ hq
    refine ⟨by linarith [hq.1], ?_⟩
    have h2 := hq.2
    unfold rSec at h2
    linarith
  have hD : ∀ x ∈ Ioo (π - rSec) (π + rSec) ×ˢ (univ : Set (ℝ × ℝ)), 0 < x.1 ∧ x.1 < 2 * π ∧
      ((((labelR x.1 : ℝ) : ℂ), Two.toC x.2) : ℂ × ℂ × ℂ) ∈ Two.Dreal ×ˢ polyStrip 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hmem x.1 hx.1
    exact ⟨h1, h2.trans_lt (q0_mem _).2, Two.real_mem_Dreal' (labelR_le h1 h2),
      Two.toC_mem _ one_pos⟩
  refine ⟨fun x => J * g * (Two.Pgr F (((labelR x.1 : ℝ) : ℂ), Two.toC x.2)).re,
    fun x => (J * g ^ 2 / g) • ((dirD (0, 1, 0) F (((labelR x.1 : ℝ) : ℂ), Two.toC x.2)).re,
      (dirD (0, 0, 1) F (((labelR x.1 : ℝ) : ℂ), Two.toC x.2)).re), fun x hx => ?_, fun x hx => ?_,
    fun q₀ hq₀ a => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hD x hx
    exact analyticAt_const.mul (Two.analyticAt_real_slice h1 h2 (H.analyticAt_Pgr h3))
  · obtain ⟨h1, h2, h3⟩ := hD x hx
    have h4 : AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ => J * g ^ 2 / g) x := analyticAt_const
    exact h4.smul
      ((Two.analyticAt_real_slice h1 h2 (analyticAt_dirD (H.analytic _ h3) (0, 1, 0))).prod
        (Two.analyticAt_real_slice h1 h2 (analyticAt_dirD (H.analytic _ h3) (0, 0, 1))))
  · obtain ⟨h1, h2⟩ := hmem q₀ hq₀
    obtain ⟨u, hu0, -, -, -, hT, huniq⟩ := H.exists_unique_to hK (α := Two.toC a) (a := a) rfl
      (k := fun t => 1 + Vt (a + t • ωt)) (fun t => by rw [Two.shiftA_toC, hKV]) h1 h2
    obtain ⟨hint, e1, e2⟩ := H.actU_to hKan hKb hK hKV h1 h2 hT
    have hdF : DifferentiableAt ℂ F ((labelR q₀ : ℂ), Two.toC a) :=
      (H.analytic _ (hD (q₀, a) ⟨hq₀, mem_univ _⟩).2.2).differentiableAt
    rw [Two.dir2_slice hdF] at e1 e2
    refine ⟨_, _, hT.toWu hJ hg hV hω, fun φ' I' h' t ht => ?_, fun w => ?_, ?_, ?_⟩
    · have h3 := huniq _ _ (h'.dimless hJ hg hV hω) (g * t)
        (mul_nonpos_of_nonneg_of_nonpos hg.le ht)
      have e : g * t / g = t := by field_simp
      rw [e] at h3
      refine ⟨h3.1, ?_⟩
      rw [← h3.2]
      field_simp
    · have h4 := integrableOn_comp_mul (hint w) hg
      refine Integrable.congr (h4.const_mul (J * g ^ 2)) (Eventually.of_forall fun t => ?_)
      simp only
      rw [hV, hω, fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, smul_smul, mul_comm t g]
      ring
    · simp only [mul_zero, hu0, Two.shiftA_zero]
    · rw [actU_rescale (q := fun s => q0 (u s)) hg hV hω fun t => rfl]
      congr 1
      ext
      · change _ = (dirD (0, 1, 0) F ((labelR q₀ : ℂ), Two.toC a)).re
        rw [← e1, Complex.ofReal_re]
      · change _ = (dirD (0, 0, 1) F ((labelR q₀ : ℂ), Two.toC a)).re
        rw [← e2, Complex.ofReal_re]

/-! ### The stable manifold and the case `ω̄₂ < 0` -/

/-- Reversibility for `IsWuTrajTo`. -/
theorem IsWuTrajTo.reflect (hV : ∀ β, V (-β) = V β) (h : IsWuTrajTo J g V ω α φ₀ φ I) :
    IsWsTrajFrom J g V ω (-α) (2 * π - φ₀) (fun t => 2 * π - φ (-t)) fun t => I (-t) := by
  refine ⟨continuousOn_const.sub (continuousOn_comp_neg_Ici h.cont_φ),
    continuousOn_comp_neg_Ici h.cont_I, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (h.deriv_φ (-t) (by linarith)).comp t (hasDerivAt_neg t)
    exact (h1.const_sub (2 * π)).congr_deriv (by ring)
  · have h1 := (h.deriv_I (-t) (by linarith)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    have e : α + -t • ω = -(-α + t • ω) := by rw [neg_smul, neg_add, neg_neg]
    rw [Real.sin_two_pi_sub, e, hV]
    ring
  · simp only [neg_zero, h.arrival]
  · obtain ⟨h1, h2⟩ := h.first (-t) (by linarith)
    constructor <;> linarith
  · have h1 := (h.lim_φ.comp tendsto_neg_atTop_atBot).const_sub (2 * π)
    rw [sub_zero] at h1
    exact h1
  · exact h.lim_I.comp tendsto_neg_atTop_atBot

/-- Reversibility for `IsWsTrajFrom`. -/
theorem IsWsTrajFrom.reflect (hV : ∀ β, V (-β) = V β) (h : IsWsTrajFrom J g V ω α φ₀ φ I) :
    IsWuTrajTo J g V ω (-α) (2 * π - φ₀) (fun t => 2 * π - φ (-t)) fun t => I (-t) := by
  refine ⟨continuousOn_const.sub (continuousOn_comp_neg_Iic h.cont_φ),
    continuousOn_comp_neg_Iic h.cont_I, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (h.deriv_φ (-t) (by linarith)).comp t (hasDerivAt_neg t)
    exact (h1.const_sub (2 * π)).congr_deriv (by ring)
  · have h1 := (h.deriv_I (-t) (by linarith)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    have e : α + -t • ω = -(-α + t • ω) := by rw [neg_smul, neg_add, neg_neg]
    rw [Real.sin_two_pi_sub, e, hV]
    ring
  · simp only [neg_zero, h.arrival]
  · obtain ⟨h1, h2⟩ := h.last (-t) (by linarith)
    constructor <;> linarith
  · have h1 := (h.lim_φ.comp tendsto_neg_atBot_atTop).const_sub (2 * π)
    rw [sub_self] at h1
    exact h1
  · exact h.lim_I.comp tendsto_neg_atBot_atTop

/-- **The stable manifold by reversibility**: `I^s(φ₀, α) = I^u(2π - φ₀, -α)`,
`A^s(φ₀, α) = A^u(2π - φ₀, -α)`. -/
theorem GraphU.graphS {r : ℝ} (hV : ∀ β, V (-β) = V β) (h : GraphU J g r V ω) :
    GraphS J g r V ω := by
  obtain ⟨Iu, Au, hI, hA, hG⟩ := h
  have hmem : ∀ φ₀ ∈ Ioo (π - r) (π + r), 2 * π - φ₀ ∈ Ioo (π - r) (π + r) := fun φ₀ h =>
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have hin : ∀ x : ℝ × ℝ × ℝ,
      AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => ((2 * π - x.1, -x.2) : ℝ × ℝ × ℝ)) x := fun x =>
    (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd.neg
  refine ⟨fun x => Iu (2 * π - x.1, -x.2), fun x => Au (2 * π - x.1, -x.2), fun x hx => ?_,
    fun x hx => ?_, fun φ₀ hφ₀ α => ?_⟩
  · exact AnalyticAt.comp (g := Iu)
      (f := fun x : ℝ × ℝ × ℝ => ((2 * π - x.1, -x.2) : ℝ × ℝ × ℝ)) (x := x)
      (hI _ ⟨hmem _ hx.1, mem_univ _⟩) (hin x)
  · exact AnalyticAt.comp (g := Au)
      (f := fun x : ℝ × ℝ × ℝ => ((2 * π - x.1, -x.2) : ℝ × ℝ × ℝ)) (x := x)
      (hA _ ⟨hmem _ hx.1, mem_univ _⟩) (hin x)
  · obtain ⟨φ, I, h1, h2, h3, h4, h5⟩ := hG _ (hmem φ₀ hφ₀) (-α)
    refine ⟨fun t => 2 * π - φ (-t), fun t => I (-t), ?_, fun φ' I' h' t ht => ?_, fun w => ?_, ?_,
      ?_⟩
    · have h6 := h1.reflect hV
      rwa [neg_neg, sub_sub_cancel] at h6
    · have h6 := h2 _ _ (h'.reflect hV) (-t) (by linarith)
      simp only [neg_neg] at h6
      exact ⟨by linarith [h6.1], h6.2⟩
    · have h6 := (integrableOn_comp_neg (h3 w)).neg
      refine Integrable.congr h6 (Eventually.of_forall fun t => ?_)
      have e : α + t • ω = -(-α + -t • ω) := by rw [neg_smul, neg_add, neg_neg, neg_neg]
      simp only [Pi.neg_apply]
      rw [e, fderiv_even hV, Real.cos_two_pi_sub]
      simp
    · simp only [neg_zero, h4]
    · rw [actS_eq_actU hV]
      simp only [neg_neg, sub_sub_cancel]
      exact h5

/-- The change `(α₂, A₂) ↦ (-α₂, -A₂)` for `IsWuTrajTo`. -/
theorem IsWuTrajTo.refl (h : IsWuTrajTo J g V ω α φ₀ φ I) :
    IsWuTrajTo J g (V ∘ reflE) (reflE ω) (reflE α) φ₀ φ I := by
  refine ⟨h.cont_φ, h.cont_I, h.deriv_φ, fun t ht => ?_, h.arrival, h.first, h.lim_φ, h.lim_I⟩
  have e : (V ∘ reflE) (reflE α + t • reflE ω) = V (α + t • ω) := by
    rw [Function.comp_apply, reflE_add_smul]
    congr 2
    simp
  rw [e]
  exact h.deriv_I t ht

/-- **The reduction to `ω̄₂ > 0`.** -/
theorem GraphU.of_reflect {r : ℝ} (h : GraphU J g r (V ∘ reflE) (reflE ω)) : GraphU J g r V ω := by
  obtain ⟨Iu, Au, hI, hA, hG⟩ := h
  have hrr : ∀ β : ℝ × ℝ, reflE (reflE β) = β := fun β => by simp
  have eV : (V ∘ reflE) ∘ reflE = V := by
    funext β
    simp only [Function.comp_apply, hrr]
  have hin : ∀ x : ℝ × ℝ × ℝ,
      AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => ((x.1, reflE x.2) : ℝ × ℝ × ℝ)) x := fun x =>
    analyticAt_fst.prod (AnalyticAt.comp (g := fun β : ℝ × ℝ => reflE β)
      (f := fun x : ℝ × ℝ × ℝ => x.2) (x := x)
      ((reflE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).analyticAt _) analyticAt_snd)
  refine ⟨fun x => Iu (x.1, reflE x.2), fun x => reflE (Au (x.1, reflE x.2)), fun x hx => ?_,
    fun x hx => ?_, fun φ₀ hφ₀ α => ?_⟩
  · exact AnalyticAt.comp (g := Iu)
      (f := fun x : ℝ × ℝ × ℝ => ((x.1, reflE x.2) : ℝ × ℝ × ℝ)) (x := x)
      (hI _ ⟨hx.1, mem_univ _⟩) (hin x)
  · have h1 : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => Au (x.1, reflE x.2)) x :=
      AnalyticAt.comp (g := Au) (f := fun x : ℝ × ℝ × ℝ => ((x.1, reflE x.2) : ℝ × ℝ × ℝ))
        (x := x) (hA _ ⟨hx.1, mem_univ _⟩) (hin x)
    exact AnalyticAt.comp (g := fun β : ℝ × ℝ => reflE β)
      (f := fun x : ℝ × ℝ × ℝ => Au (x.1, reflE x.2)) (x := x)
      ((reflE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).analyticAt _) h1
  · obtain ⟨φ, I, h1, h2, h3, h4, h5⟩ := hG φ₀ hφ₀ (reflE α)
    refine ⟨φ, I, ?_, fun φ' I' h' => h2 φ' I' h'.refl, fun w => ?_, h4, ?_⟩
    · have h6 := h1.refl
      rwa [eV, hrr, hrr] at h6
    · have h6 := h3 (reflE w)
      have hfd : ∀ t : ℝ, fderiv ℝ (V ∘ reflE) (reflE α + t • reflE ω) (reflE w)
          = fderiv ℝ V (α + t • ω) w := by
        intro t
        rw [reflE.comp_right_fderiv, ContinuousLinearMap.comp_apply, reflE_add_smul, hrr]
        congr 1
        exact hrr w
      simp only [hfd] at h6
      exact h6
    · rw [actU_reflect, hrr] at h5
      change actU V ω α φ = reflE (Au (φ₀, reflE α))
      rw [← h5, hrr]

end

end Separatrix.Dynamics
