module

public import Separatrix.Dynamics.TwoGraph
public import Separatrix.Dynamics.LabelTraj
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The trajectories of the unstable manifold with the first arrival at `q = π`

The problem with the weak term, Lemmas 5.2 and 5.3. The paper parametrizes the
trajectories of the unstable manifold of the torus `q = p = 0` near the separatrix by their angles
at the moment of the first arrival at the section `q = π`: for every `α` there is exactly one such
trajectory. Here this is proved for the solution `F` of the Hamilton–Jacobi equation.

* `IsUnstableTraj`: a solution of `q' = p`, `p' = k(t) sin q` for `t ≤ 0` that tends to `(0, 0)` as
  `t → -∞`, with `q(0) = π` and `0 < q(t) < π` for `t < 0`.
* `labelR`: the inverse function of `q⁰` on `(0, 2π)`.
* `SmallSol.traj_on_graph`: **every such trajectory lies on the graph** `p = ψ₀(1 + E)`: the
  distance `w` to the graph satisfies the linear equation `w' = -A w` with `Re A ≥ 1/2` for
  `u ≤ -2`, so a bounded `w` vanishes.
* `SmallSol.exists_label`, `SmallSol.label_unique`: the label trajectory `u' = 1 + E(u, α + ωt)`,
  `u(0) = 0`.
* `SmallSol.exists_unique_unstable`: **existence and uniqueness of the trajectory**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate NNReal

/-- **A trajectory of the unstable manifold of `q = p = 0`, parametrized by the first arrival at
`q = π`**: a solution of `q' = p`, `p' = k(t) sin q` for `t ≤ 0` (continuous up to `t = 0`) with
`(q, p) → (0, 0)` as `t → -∞`, `q(0) = π` and `0 < q(t) < π` for `t < 0`. -/
structure IsUnstableTraj (k : ℝ → ℝ) (q p : ℝ → ℝ) : Prop where
  cont_q : ContinuousOn q (Iic 0)
  cont_p : ContinuousOn p (Iic 0)
  deriv_q : ∀ t < 0, HasDerivAt q (p t) t
  deriv_p : ∀ t < 0, HasDerivAt p (k t * Real.sin (q t)) t
  at_zero : q 0 = π
  first : ∀ t < 0, 0 < q t ∧ q t < π
  lim_q : Tendsto q atBot (𝓝 0)
  lim_p : Tendsto p atBot (𝓝 0)

/-! ## The inverse function of `q⁰` -/

/-- The inverse function of `q⁰` on `(0, 2π)`: `u = log tan(q/4)`. -/
def labelR (q : ℝ) : ℝ := Real.log (Real.tan (q / 4))

theorem tan_quarter_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 2 * π) : 0 < Real.tan (q / 4) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

theorem q0_labelR {q : ℝ} (h0 : 0 < q) (h1 : q < 2 * π) : q0 (labelR q) = q := by
  unfold q0 labelR
  rw [Real.exp_log (tan_quarter_pos h0 h1), Real.arctan_tan (by linarith [Real.pi_pos])
    (by linarith)]
  ring

theorem q0_mem (u : ℝ) : 0 < q0 u ∧ q0 u < 2 * π := by
  unfold q0
  have h1 := Real.arctan_pos.mpr (Real.exp_pos u)
  have h2 := Real.arctan_lt_pi_div_two (Real.exp u)
  constructor <;> linarith

theorem q0_strictMono : StrictMono q0 := fun a b hab => by
  unfold q0
  have := Real.arctan_strictMono (Real.exp_lt_exp.mpr hab)
  linarith

theorem labelR_pi : labelR π = 0 := by
  unfold labelR
  rw [Real.tan_pi_div_four, Real.log_one]

theorem labelR_nonpos {q : ℝ} (h0 : 0 < q) (h1 : q ≤ π) : labelR q ≤ 0 := by
  have hpi := Real.pi_pos
  by_contra h
  rw [not_le] at h
  have h2 := q0_strictMono h
  rw [q0_zero, q0_labelR h0 (by linarith)] at h2
  linarith

theorem continuousAt_labelR {q : ℝ} (h0 : 0 < q) (h1 : q < 2 * π) : ContinuousAt labelR q := by
  have hpi := Real.pi_pos
  unfold labelR
  have hc : Real.cos (q / 4) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h2 : ContinuousAt (fun q : ℝ => Real.tan (q / 4)) q :=
    ContinuousAt.comp (g := Real.tan) (f := fun q : ℝ => q / 4) (Real.continuousAt_tan.mpr hc)
      (by fun_prop)
  exact h2.log (tan_quarter_pos h0 h1).ne'

theorem hasDerivAt_labelR {q : ℝ} (h0 : 0 < q) (h1 : q < 2 * π) :
    HasDerivAt labelR (2 / Real.cosh (labelR q))⁻¹ q := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_labelR h0 h1) (hasDerivAt_q0 _)
    (by have := Real.cosh_pos (labelR q); positivity) ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  exact q0_labelR hy.1 hy.2

theorem tendsto_labelR : Tendsto labelR (𝓝[>] 0) atBot := by
  unfold labelR
  refine Real.tendsto_log_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h1 : ContinuousAt (fun q : ℝ => Real.tan (q / 4)) 0 :=
      ContinuousAt.comp (g := Real.tan) (f := fun q : ℝ => q / 4)
        (Real.continuousAt_tan.mpr (by simp)) (by fun_prop)
    have h2 := h1.tendsto
    simp only [zero_div, Real.tan_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have hpi := Real.pi_pos
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 2 * π)] with q hq
    exact tan_quarter_pos hq.1 hq.2

/-- The derivative from the left at `0` from the derivative for `t < 0`. -/
theorem hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hc : ContinuousOn f (Iic 0)) (hd : ∀ t < 0, HasDerivAt f (g t) t)
    (hg : ContinuousWithinAt g (Iic 0) 0) : HasDerivWithinAt f (g 0) (Iic 0) 0 := by
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Iio 0)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    ((hc 0 self_mem_Iic).mono Iio_subset_Iic_self) self_mem_nhdsWithin ?_
  have h1 : Tendsto g (𝓝[<] 0) (𝓝 (g 0)) := hg.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hd t ht).deriv.symm

namespace Two

/-- The complex point of a real pair of angles. -/
def toC (α : ℝ × ℝ) : ℂ × ℂ := ((α.1 : ℂ), (α.2 : ℂ))

theorem toC_mem (α : ℝ × ℝ) {σ : ℝ} (hσ : 0 < σ) : toC α ∈ polyStrip σ := by
  simp [toC, polyStrip, hσ]

theorem shiftA_toC (α ω : ℝ × ℝ) (t : ℝ) : shiftA (toC α) ω t = toC (α + t • ω) := by
  unfold shiftA toC
  ext <;> simp

section

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ} {k : ℝ → ℝ}

/-- **Every trajectory with the first arrival at `q = π` lies on the graph** `p = ψ₀(u)(1 + E)`. -/
theorem SmallSol.traj_on_graph (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (hk : ∀ t, K (shiftA α ω t) = (k t : ℂ)) {q p : ℝ → ℝ} (hT : IsUnstableTraj k q p) :
    ∀ t < 0, (p t : ℂ) = Pgr F ((labelR (q t) : ℂ), shiftA α ω t) := by
  have hpi := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun t => labelR (q t) := ⟨_, rfl⟩
  have hq2 : ∀ t < 0, 0 < q t ∧ q t < 2 * π := fun t ht =>
    ⟨(hT.first t ht).1, by linarith [(hT.first t ht).2]⟩
  have hu0 : ∀ t < 0, u t ≤ 0 := fun t ht => by
    rw [hu]
    exact labelR_nonpos (hT.first t ht).1 (hT.first t ht).2.le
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
    have h2 := H.hasDerivAt_Pgr (U := fun s => (u s : ℂ)) hα (real_mem_Dreal (hu0 t ht))
      (hud t ht).ofReal_comp
    have hψ := psi0_ne_zero_Dreal (real_mem_Dreal (hu0 t ht))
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
  have hA := fun t (ht : t < 0) => H.Acoef_bounds (hu0 t ht) (shiftA_mem hα ω t)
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
      ⟨real_mem_Dreal (hu0 t h1), shiftA_mem hα ω t⟩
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

/-! ## The label trajectory with `u(0) = 0` -/

/-- `E(·, α)` is `1/5`-Lipschitz on the half-line `u ≤ 0`. -/
theorem SmallSol.lipschitz_Efun (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    LipschitzOnWith (1 / 5) (fun x : ℝ => Efun F ((x : ℂ), α)) (Iic 0) := by
  refine (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x : ℝ => dirD (1, 0, 0) (Efun F) ((x : ℂ), α)) (fun x hx => ?_) (fun x hx => ?_)
  · have h1 := hasDerivAt_dirU (F := Efun F) (u := (x : ℂ)) (θ := α.1) (z := α.2)
      (H.analyticAt_Efun ⟨real_mem_Dreal hx, hα⟩).differentiableAt
    exact h1.comp_ofReal.hasDerivWithinAt
  · have h1 := H.norm_dirU_Efun_le hα (closedBall_real_subset hx)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine h1.trans (le_of_eq ?_)
    push_cast
    ring

/-- The field `E(u, α + ωt)` is jointly continuous for real `u ≤ 0`. -/
theorem SmallSol.continuousWithinAt_field (H : SmallSol K ω F) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {u : ℝ → ℝ} (hu : ContinuousOn u (Iic 0)) (hu0 : ∀ t ≤ 0, u t ≤ 0)
    {t : ℝ} (ht : t ≤ 0) :
    ContinuousWithinAt (fun t => Efun F ((u t : ℂ), shiftA α ω t)) (Iic 0) t := by
  have h1 : ContinuousAt (Efun F) ((u t : ℂ), shiftA α ω t) :=
    (H.analyticAt_Efun ⟨real_mem_Dreal (hu0 t ht), shiftA_mem hα ω t⟩).continuousAt
  have h2 : ContinuousWithinAt (fun t => (((u t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) (Iic 0) t :=
    (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hu t ht)).prodMk
      (continuous_shiftA α ω).continuousWithinAt
  exact ContinuousAt.comp_continuousWithinAt (g := Efun F)
    (f := fun t => (((u t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) h1 h2

/-- **The label trajectory with `u(0) = 0`**: `u' = 1 + E(u, α + ωt)` for `t < 0`,
`u(t) ≤ 0.9 t`. -/
theorem SmallSol.exists_label (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ ContinuousOn u (Iic 0) ∧
      (∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) t) ∧
      ∀ t ≤ 0, u t ≤ 9 / 10 * t := by
  have hFc : ∀ x : ℂ, x.re ≤ 0 →
      Continuous fun t : ℝ => Efun F (((x.re : ℝ) : ℂ), shiftA α ω t) := by
    intro x hx
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (g := Efun F) (f := fun t => (((x.re : ℝ) : ℂ), shiftA α ω t))
      (H.analyticAt_Efun ⟨real_mem_Dreal hx, shiftA_mem hα ω t⟩).continuousAt
      (continuous_const.prodMk (continuous_shiftA α ω)).continuousAt
  have hFl : ∀ t : ℝ, LipschitzOnWith (1 / 5)
      (fun x : ℂ => Efun F (((x.re : ℝ) : ℂ), shiftA α ω t)) {x : ℂ | x.re ≤ 0} := by
    intro t
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := (H.lipschitz_Efun (shiftA_mem hα ω t)).dist_le_mul x.re hx y.re hy
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  obtain ⟨U, hU0, hUc, hUd, hUb⟩ := exists_backward_label (c := 0) hFc hFl
    (fun t x hx => H.norm_Efun_le ⟨real_mem_Dreal hx, shiftA_mem hα ω t⟩) (u := 0) (by simp)
  refine ⟨fun t => (U t).re, by simp [hU0], Complex.continuous_re.comp_continuousOn hUc,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t (hUd t ht)
    refine h1.congr_deriv ?_
    simp
  · have := hUb t ht
    simpa using this

/-- **Uniqueness of the label trajectory.** -/
theorem SmallSol.label_unique (H : SmallSol K ω F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    {u₁ u₂ : ℝ → ℝ} (h₁0 : u₁ 0 = 0) (h₂0 : u₂ 0 = 0) (h₁c : ContinuousOn u₁ (Iic 0))
    (h₂c : ContinuousOn u₂ (Iic 0)) (h₁n : ∀ t ≤ 0, u₁ t ≤ 0) (h₂n : ∀ t ≤ 0, u₂ t ≤ 0)
    (h₁d : ∀ t < 0, HasDerivAt u₁ (1 + (Efun F ((u₁ t : ℂ), shiftA α ω t)).re) t)
    (h₂d : ∀ t < 0, HasDerivAt u₂ (1 + (Efun F ((u₂ t : ℂ), shiftA α ω t)).re) t) :
    ∀ t ≤ 0, u₁ t = u₂ t := by
  have hder : ∀ u : ℝ → ℝ, ContinuousOn u (Iic 0) → (∀ t ≤ 0, u t ≤ 0) →
      (∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) t) →
      ∀ t ≤ 0, HasDerivWithinAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) (Iic t) t := by
    intro u hc hn hd t ht
    rcases lt_or_eq_of_le ht with h | h
    · exact (hd t h).hasDerivWithinAt
    · rw [h]
      refine hasDerivWithinAt_zero (g := fun t => 1 + (Efun F ((u t : ℂ), shiftA α ω t)).re)
        hc hd ?_
      exact continuousWithinAt_const.add (Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (H.continuousWithinAt_field hα hc hn le_rfl))
  intro t ht
  have hs : Icc t 0 ⊆ Iic 0 := fun s hs => hs.2
  refine ODE_solution_unique_of_mem_Icc_left (f := u₁) (g := u₂) (K := 1 / 5) (a := t) (b := 0)
    (v := fun (s x : ℝ) => 1 + (Efun F ((x : ℂ), shiftA α ω s)).re) (s := fun _ => Iic 0)
    (fun s _ => ?_) (h₁c.mono hs) (fun s hs => hder u₁ h₁c h₁n h₁d s hs.2)
    (fun s hs => h₁n s hs.2) (h₂c.mono hs) (fun s hs => hder u₂ h₂c h₂n h₂d s hs.2)
    (fun s hs => h₂n s hs.2) (by rw [h₁0, h₂0]) ⟨le_rfl, ht⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 := (H.lipschitz_Efun (shiftA_mem hα ω s)).dist_le_mul x hx y hy
  refine le_trans ?_ h1
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem two_div_cosh_le (u : ℝ) : 2 / Real.cosh u ≤ 4 * Real.exp u := by
  rw [div_le_iff₀ (Real.cosh_pos u), Real.cosh_eq]
  have h1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos u]

/-- `P = (2/cosh u)(1 + Re E)` at real points. -/
theorem Pgr_re {u : ℝ} (hu : u ≤ 0) {α : ℂ × ℂ} :
    (Pgr F ((u : ℂ), α)).re = 2 / Real.cosh u * (1 + (Efun F ((u : ℂ), α)).re) := by
  rw [Pgr_eq (real_mem_Dreal hu), psi0_ofReal, Complex.re_ofReal_mul, Complex.add_re,
    Complex.one_re]

/-- **Existence and uniqueness of the trajectory of the unstable manifold with the first arrival
at `q = π`** for a real `K` (Lemmas 5.2, 5.3): it is `q = q⁰(u)`, `p = ψ₀(u)(1 + E(u, α + ωt))`,
where `u` is the label trajectory with `u(0) = 0`. -/
theorem SmallSol.exists_unique_unstable (H : SmallSol K ω F)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {α : ℂ × ℂ} {a : ℝ × ℝ}
    (ha : α = toC a) (hk : ∀ t, K (shiftA α ω t) = (k t : ℂ)) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ ContinuousOn u (Iic 0) ∧
      (∀ t < 0, HasDerivAt u (1 + (Efun F ((u t : ℂ), shiftA α ω t)).re) t) ∧
      (∀ t ≤ 0, u t ≤ 9 / 10 * t) ∧
      IsUnstableTraj k (fun t => q0 (u t)) (fun t => (Pgr F ((u t : ℂ), shiftA α ω t)).re) ∧
      ∀ q p : ℝ → ℝ, IsUnstableTraj k q p → ∀ t ≤ 0,
        q t = q0 (u t) ∧ p t = (Pgr F ((u t : ℂ), shiftA α ω t)).re := by
  have hpi := Real.pi_pos
  have hα : α ∈ polyStrip 1 := ha ▸ toC_mem a one_pos
  obtain ⟨u, hu0, huc, hud, hub⟩ := H.exists_label hα
  have hun : ∀ t ≤ 0, u t ≤ 0 := fun t ht => (hub t ht).trans (by linarith)
  have hq0c : Continuous q0 := by
    unfold q0
    fun_prop
  have hPc : ∀ v : ℝ → ℝ, ContinuousOn v (Iic 0) → (∀ t ≤ 0, v t ≤ 0) →
      ContinuousOn (fun t => (Pgr F ((v t : ℂ), shiftA α ω t)).re) (Iic 0) := by
    intro v hv hvn t ht
    have h1 : ContinuousAt (Pgr F) ((v t : ℂ), shiftA α ω t) :=
      (H.analyticAt_Pgr ⟨real_mem_Dreal (hvn t ht), shiftA_mem hα ω t⟩).continuousAt
    have h2 : ContinuousWithinAt (fun t => (((v t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) (Iic 0) t :=
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hv t ht)).prodMk
        (continuous_shiftA α ω).continuousWithinAt
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (g := Pgr F)
        (f := fun t => (((v t : ℂ), shiftA α ω t) : ℂ × ℂ × ℂ)) h1 h2)
  have hulim : Tendsto u atBot atBot :=
    tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun t ht => hub t ht)
      (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 9 / 10))
  refine ⟨u, hu0, huc, hud, hub, ⟨hq0c.comp_continuousOn huc, hPc u huc hun, fun t ht => ?_,
    fun t ht => ?_, by simp only [hu0, q0_zero], fun t ht => ⟨(q0_mem _).1, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine ((hasDerivAt_q0 (u t)).comp t (hud t ht)).congr_deriv ?_
    rw [Pgr_re (hun t ht.le)]
  · have h1 := H.hasDerivAt_Pgr (U := fun s => (u s : ℂ)) hα (real_mem_Dreal (hun t ht.le))
      (hud t ht).ofReal_comp
    have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h1
    have h3 : Pgr F ((u t : ℂ), shiftA α ω t) / psi0 (u t)
        = 1 + Efun F ((u t : ℂ), shiftA α ω t) := by
      have hψ := psi0_ne_zero_Dreal (real_mem_Dreal (hun t ht.le))
      rw [Pgr_eq (real_mem_Dreal (hun t ht.le))]
      field_simp
    have h4 : (((Efun F ((u t : ℂ), shiftA α ω t)).re : ℝ) : ℂ)
        = Efun F ((u t : ℂ), shiftA α ω t) := by
      rw [ha, shiftA_toC]
      exact Complex.conj_eq_iff_re.mp (H.Efun_real hK (real_mem_Dreal (hun t ht.le)))
    refine h2.congr_deriv ?_
    rw [h3, hk, sinq0_ofReal]
    push_cast
    rw [h4, sub_self, mul_zero, add_zero, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  · have h1 : u t < 0 := lt_of_le_of_lt (hub t ht.le) (by linarith)
    have h2 := q0_strictMono h1
    rwa [q0_zero] at h2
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
      ⟨real_mem_Dreal (hun t ht), shiftA_mem hα ω t⟩
    have h3 := (Complex.abs_re_le_norm _).trans h2
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    have h6 := Real.cosh_pos (u t)
    rw [Pgr_re (hun t ht), Real.norm_eq_abs, abs_of_nonneg (by
      have : 0 ≤ 1 + (Efun F ((u t : ℂ), shiftA α ω t)).re := by linarith
      positivity)]
    exact mul_le_mul (two_div_cosh_le _) (by linarith) (by linarith) (by positivity)
  · intro q p hT
    have hg := H.traj_on_graph hα hk hT
    obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun t => labelR (q t) := ⟨_, rfl⟩
    have hq2 : ∀ t ≤ 0, 0 < q t ∧ q t ≤ π := by
      intro t ht
      rcases lt_or_eq_of_le ht with h | h
      · exact ⟨(hT.first t h).1, (hT.first t h).2.le⟩
      · rw [h, hT.at_zero]
        exact ⟨hpi, le_rfl⟩
    have hv0 : v 0 = 0 := by
      rw [hv]
      simp only [hT.at_zero, labelR_pi]
    have hvc : ContinuousOn v (Iic 0) := by
      intro t ht
      rw [hv]
      exact (continuousAt_labelR (hq2 t ht).1 (by linarith [(hq2 t ht).2])).comp_continuousWithinAt
        (hT.cont_q t ht)
    have hvn : ∀ t ≤ 0, v t ≤ 0 := fun t ht => by
      rw [hv]
      exact labelR_nonpos (hq2 t ht).1 (hq2 t ht).2
    have hqv : ∀ t ≤ 0, q0 (v t) = q t := fun t ht => by
      rw [hv]
      exact q0_labelR (hq2 t ht).1 (by linarith [(hq2 t ht).2])
    have hpv : ∀ t < 0, p t = (Pgr F ((v t : ℂ), shiftA α ω t)).re := by
      intro t ht
      have h1 := congrArg Complex.re (hg t ht)
      rw [Complex.ofReal_re] at h1
      rw [h1, hv]
    have hvd : ∀ t < 0, HasDerivAt v (1 + (Efun F ((v t : ℂ), shiftA α ω t)).re) t := by
      intro t ht
      have h1 := (hasDerivAt_labelR (hq2 t ht.le).1 (by linarith [(hq2 t ht.le).2])).comp t
        (hT.deriv_q t ht)
      have h2 : HasDerivAt v ((2 / Real.cosh (v t))⁻¹ * p t) t := by
        rw [hv]
        exact h1
      refine h2.congr_deriv ?_
      rw [hpv t ht, Pgr_re (hvn t ht.le)]
      have := Real.cosh_pos (v t)
      field_simp
    have huv := H.label_unique hα hv0 hu0 hvc huc hvn hun hvd hud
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

end

end Two

end Separatrix.Dynamics
