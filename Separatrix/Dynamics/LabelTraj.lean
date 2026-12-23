module

public import Separatrix.Dynamics.E1Apply
public import Separatrix.Dynamics.LabelODE
public import Separatrix.Dynamics.Lemma51Sym
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Lemma 5.1, item 1, for the solution of (E1): the label trajectory exists

`lemma_5_1_existence` (`LabelODE.lean`) proves the existence of the label trajectory for an
abstract field `Φ` that is continuous on the tube, Lipschitz in `u` on its slices and bounded by
`K/(δ + |t|)`. Here these conditions are checked for the field `Φ(t, u) = E^u(u, θ + t/h)` of a
solution of (E1), and then for the solution `TSol` (`Dynamics/AppendixAUnif.lean`).

* `lipschitz_disc_of_bound`: Cauchy's estimate: a function holomorphic and bounded by `M` on
  `B̄(c, 2ρ)` is `(M/ρ)`-Lipschitz on `B̄(c, ρ)`.
* `lemma_5_1_label`: **Lemma 5.1, item 1** for a solution of (E1) (`E1Sol` with `ϱ₂ = 2t_* + 1`):
  if `C₁|z|h log(1 + |t|/δ) < min(d(t)/16, 1/20)` on `[-t_*, 0]`, then the problem
  `U' = 1 + E^u(U, θ + t/h)`, `U(0) = u₀`, has a solution on `[-t_*, 0]` with
  `|U(t) - u₀ - t| ≤ C₁|z|h log(1 + |t|/δ)`, `C₁ = 24 C_E C_Π²/(5a)`. The paper works in the tube
  of radius `min(d/8, 1/10)`; the smaller tube `min(d/16, 1/20)` leaves room for Cauchy's
  estimate inside the tube `|u - u₀ - t| ≤ d/8` of Steps 1–3.
* `lemma_5_1_label_TSol`: the same for `TSol` with constants as in the paper: for
  `κ ≥ κ_* = max(2κ₁, 32C₁R₀, 40C₁R₀t_*, 1)` and `0 < h < h₂` the smallness holds, and items 1
  and 3 of Lemma 5.1 hold along the trajectory.
* `backward_label_E1`: the continuation of a label trajectory of a solution of (E1) into `D^loc`
  for `t ≤ t₀`, from any point with `Re x₁ ≤ -ϱ₁ - 1` (as in the proof of Lemma 5.2(4)).
* `hasDerivAt_glue`: gluing two solutions at a point; the derivative at the junction.
* `label_traj_TSol`: the label trajectory with `U(0) = 0` exists on `(-∞, 0]` (Lemma 5.1 on
  `[-t_*, 0]`, then `D^loc`), with `|U(t) - t| ≤ Ch (1 + |t|)`, `|U(t) - t| ≤ 1/10` on `[-t_*, 0]`
  and `Re U(t) ≤ -ϱ₁ - 1` for `t ≤ -t_*`.
* `lemma_10_1_unstable_TSol`, `lemma_10_1_both_TSol`: **formula (10.1) for `TSol` without
  hypotheses on the trajectories**: the unstable half `≤ 500 C_Ψ C h`, and both halves together
  `≤ 1000 C_Ψ C h`, the stable field given by reversibility (5.10), `E^s(u, φ) = E^u(-u, -φ)`.
* `lemma_10_1_all_TSol`: (10.1) for **every** pair of label trajectories with the properties
  stated in the paper (the tube on `[-t_*, 0]`, `D^loc` beyond), not only for the constructed
  ones.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped NNReal

/-- **Cauchy's estimate**: a function holomorphic on `B̄(c, 2ρ)` and bounded by `M` there is
`(M/ρ)`-Lipschitz on `B̄(c, ρ)`. -/
theorem lipschitz_disc_of_bound {F : ℂ → ℂ} {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hFd : DifferentiableOn ℂ F (closedBall c (2 * ρ)))
    (hFb : ∀ x ∈ closedBall c (2 * ρ), ‖F x‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal (M / ρ)) F (closedBall c ρ) := by
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx => ?_) (fun x hx => ?_)
    (convex_closedBall c ρ)
  · have hxb : x ∈ ball c (2 * ρ) := by
      rw [mem_ball]
      rw [mem_closedBall] at hx
      linarith
    exact hFd.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hxb) ball_subset_closedBall)
  · have hsub : closedBall x ρ ⊆ closedBall c (2 * ρ) := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hx
      linarith
    have hdc : DiffContOnCl ℂ F (ball x ρ) :=
      (hFd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc
      fun w hw => hFb w (hsub (sphere_subset_closedBall hw))
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hcauchy.trans (Real.le_coe_toNNReal _)

/-- **The field of Lemma 5.1** for a solution of (E1) with `ϱ₂ = 2t_* + 1`: for `u₀ ∈ 𝒰^{1/8}_κ`
(either sign of `Im u₀`), `κ₁h ≤ δ(u₀)/2`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀`, the field
`Φ(t, u) = E^u(u, θ + t/h)` is continuous on the tube `|u - u₀ - t| ≤ ρ(t) = min(d(t)/16, 1/20)`,
Lipschitz in `u` on its slices with one constant, and `|Φ| ≤ C₁|z|h/d(t)` on the wider tube
`|u - u₀ - t| ≤ d(t)/8`, `C₁ = 24 C_E C_Π²/(5a)`. -/
theorem label_field {g : TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS C₁ : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁0 : 0 ≤ κ₁)
    {u₀ θ z : ℂ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh : 0 < κ * h)
    (hκ₁ : κ₁ * h ≤ dltU u₀ / 2) (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀) (hCE : 0 ≤ C_E)
    (hh : 0 < h) (hC₁ : C₁ = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing)) :
    ContinuousOn (Function.uncurry fun (t : ℝ) (x : ℂ) => Eu T x (θ + (t : ℂ) / h) z)
      {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧
        ‖p.2 - (u₀ + p.1)‖ ≤ min ((dltU u₀ + |p.1|) / 16) (1 / 20)} ∧
    (∀ t ∈ Icc (-tS) 0, LipschitzOnWith
      (Real.toNNReal (C₁ * ‖z‖ * h / dltU u₀ / min (dltU u₀ / 16) (1 / 20)))
      (fun x => Eu T x (θ + t / h) z)
      (closedBall (u₀ + t) (min ((dltU u₀ + |t|) / 16) (1 / 20)))) ∧
    ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u₀ + t)‖ ≤ (dltU u₀ + |t|) / 8 →
      ‖Eu T x (θ + t / h) z‖ ≤ C₁ * ‖z‖ * h / (dltU u₀ + |t|) := by
  have ha : 0 < aSing := lt_of_lt_of_le one_pos one_le_aSing
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hδ0 : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg hκ₁0 hh.le
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  obtain ⟨hGan, -, hEuG⟩ := e1Sol_sliceD hT hz1
  set G : ℂ × ℂ → ℂ := fun x => T x.1 x.2 z with hG
  have hstrip : ∀ t : ℝ, θ + (t : ℂ) / h ∈ strip σ := by
    intro t
    have him' : (θ + (t : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (t : ℂ) / h).im| < σ
    rw [him']
    exact hθ
  -- the tube `|u - u₀ - t| ≤ d(t)/8` of Steps 1–3
  have hout : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u₀ + t)‖ ≤ (dltU u₀ + |t|) / 8 →
      x ∈ Dout (2 * tS + 1) κ₁ h := by
    intro t ht x hx
    have := lemma_5_1_step1 (ξ := x - (u₀ + t)) hu₀ hκh hκ₁ ht.2 ht.1 hx
    rwa [show u₀ + (t : ℂ) + (x - (u₀ + t)) = x by ring] at this
  have hbd : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u₀ + t)‖ ≤ (dltU u₀ + |t|) / 8 →
      ‖Eu T x (θ + t / h) z‖ ≤ C₁ * ‖z‖ * h / (dltU u₀ + |t|) := by
    intro t ht x hx
    have := lemma_5_1_item3_point' (ξ := x - (u₀ + t)) hT hu₀ hκh hκ₁ ht.2 ht.1 hx
      (hstrip t) hz hCE hh.le
    rwa [show u₀ + (t : ℂ) + (x - (u₀ + t)) = x by ring, ← hC₁] at this
  have hcD : ∀ x ∈ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h, Complex.cosh x ≠ 0 :=
    fun x hx => cosh_ne_zero_of_D hϱ₁.le hκ₁h hx
  -- the field, its continuity and holomorphy
  have hDG : ContinuousOn (fun y => partU G y) ((Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ) :=
    fun y hy => ((hGan.fderiv y hy).continuousAt.continuousWithinAt).clm_apply
      continuousWithinAt_const
  have hFd : ∀ ϑ ∈ strip σ, DifferentiableOn ℂ (fun x => partU G (x, ϑ) / psi0 x ^ 2 - 1)
      (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) := by
    intro ϑ hϑ x hx
    have h1 : DifferentiableAt ℂ (fun x' => partU G (x', ϑ)) x := by
      have hslice : HasDerivAt (fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
      exact (hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) hGan
        (show ((x, ϑ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ from ⟨hx, hϑ⟩)
        hslice _).differentiableAt
    have h2 : DifferentiableAt ℂ psi0 x := (hasDerivAt_psi0 (hcD x hx)).differentiableAt
    have hP0 : psi0 x ≠ 0 := div_ne_zero two_ne_zero (hcD x hx)
    exact ((h1.div (h2.pow 2) (pow_ne_zero 2 hP0)).sub (differentiableAt_const _)
      ).differentiableWithinAt
  set ρ : ℝ → ℝ := fun t => min ((dltU u₀ + |t|) / 16) (1 / 20) with hρ
  have hρc : Continuous ρ :=
    ((continuous_const.add continuous_abs).div_const _).min continuous_const
  have hρ0 : ∀ t, 0 < ρ t := fun t => lt_min (by positivity) (by norm_num)
  have hρ8 : ∀ t, 2 * ρ t ≤ (dltU u₀ + |t|) / 8 := fun t => by
    have := min_le_left ((dltU u₀ + |t|) / 16) (1 / 20)
    simp only [hρ]
    linarith
  have hρmin : ∀ t, min (dltU u₀ / 16) (1 / 20) ≤ ρ t := fun t =>
    min_le_min (by linarith [abs_nonneg t]) le_rfl
  have hρmin0 : 0 < min (dltU u₀ / 16) (1 / 20) := lt_min (by positivity) (by norm_num)
  have hS_D : ∀ p ∈ {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ ρ p.1},
      ((p.2, θ + (p.1 : ℂ) / h) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ := by
    intro p hp
    refine ⟨Or.inr (hout p.1 hp.1 p.2 ?_), hstrip p.1⟩
    linarith [hp.2, hρ8 p.1, hρ0 p.1]
  have hΦc : ContinuousOn (Function.uncurry fun (t : ℝ) (x : ℂ) => Eu T x (θ + (t : ℂ) / h) z)
      {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ ρ p.1} := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℂ =>
      partU G (p.2, θ + (p.1 : ℂ) / h) / psi0 p.2 ^ 2 - 1) ?_ fun p hp => hEuG _ (hS_D p hp)
    have hcurve : Continuous fun p : ℝ × ℂ => ((p.2, θ + (p.1 : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst).div_const _))
    have h1 : ContinuousOn (fun p : ℝ × ℂ => partU G (p.2, θ + (p.1 : ℂ) / h))
        {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ ρ p.1} :=
      hDG.comp hcurve.continuousOn hS_D
    have h2 : ContinuousOn (fun p : ℝ × ℂ => psi0 p.2 ^ 2)
        {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ ρ p.1} := by
      intro p hp
      have hc := hcD p.2 (hS_D p hp).1
      exact (((hasDerivAt_psi0 hc).continuousAt.comp continuous_snd.continuousAt).pow 2
        ).continuousWithinAt
    have h3 : ∀ p ∈ {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ ρ p.1},
        psi0 p.2 ^ 2 ≠ 0 := fun p hp =>
      pow_ne_zero 2 (div_ne_zero two_ne_zero (hcD p.2 (hS_D p hp).1))
    exact (h1.div h2 h3).sub continuousOn_const
  -- the Lipschitz bound on the slices (Cauchy's estimate in the tube of Steps 1–3)
  have hΦlip : ∀ t ∈ Icc (-tS) 0, LipschitzOnWith
      (Real.toNNReal (C₁ * ‖z‖ * h / dltU u₀ / min (dltU u₀ / 16) (1 / 20)))
      (fun x => Eu T x (θ + t / h) z) (closedBall (u₀ + t) (ρ t)) := by
    intro t ht
    have hin : ∀ x ∈ closedBall (u₀ + (t : ℂ)) (2 * ρ t),
        ‖x - (u₀ + t)‖ ≤ (dltU u₀ + |t|) / 8 := fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      linarith [hρ8 t]
    have hd : DifferentiableOn ℂ (fun x => Eu T x (θ + t / h) z)
        (closedBall (u₀ + (t : ℂ)) (2 * ρ t)) := by
      refine ((hFd _ (hstrip t)).mono fun x hx => Or.inr (hout t ht x (hin x hx))).congr
        fun x hx => ?_
      exact hEuG (x, θ + (t : ℂ) / h) ⟨Or.inr (hout t ht x (hin x hx)), hstrip t⟩
    have hM : ∀ x ∈ closedBall (u₀ + (t : ℂ)) (2 * ρ t),
        ‖Eu T x (θ + t / h) z‖ ≤ C₁ * ‖z‖ * h / dltU u₀ := by
      intro x hx
      refine (hbd t ht x (hin x hx)).trans ?_
      apply div_le_div_of_nonneg_left (by positivity) hδ0
      linarith [abs_nonneg t]
    refine (lipschitz_disc_of_bound (hρ0 t) hd hM).weaken ?_
    apply Real.toNNReal_le_toNNReal
    exact div_le_div_of_nonneg_left (by positivity) hρmin0 (hρmin t)
  exact ⟨hΦc, hΦlip, hbd⟩

/-- **Lemma 5.1, item 1 (the existence of the label trajectory)** for a solution of (E1) with
`ϱ₂ = 2t_* + 1`: let `u₀ ∈ 𝒰^{1/8}_κ` (either sign of `Im u₀`), `κ₁h ≤ δ(u₀)/2`, `θ ∈ 𝕋_σ`,
`|z| ≤ R₀`, and `C₁|z|h log(1 + |t|/δ) < min(d(t)/16, 1/20)` on `[-t_*, 0]`, where
`C₁ = 24 C_E C_Π²/(5a)`, `C_Π = cosh(2t_* + 1)/a`, `δ = δ(u₀)`, `d(t) = δ + |t|`. Then the problem
`U' = 1 + E^u(U, θ + t/h)`, `U(0) = u₀`, has a solution on `[-t_*, 0]` with
`|U(t) - u₀ - t| ≤ C₁|z|h log(1 + |t|/δ)`. -/
theorem lemma_5_1_label {g : TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁0 : 0 ≤ κ₁)
    {u₀ θ z : ℂ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh : 0 < κ * h)
    (hκ₁ : κ₁ * h ≤ dltU u₀ / 2) (htS : 0 ≤ tS) (hθ : θ ∈ strip σ)
    (hz : ‖z‖ ≤ R₀) (hCE : 0 ≤ C_E) (hh : 0 < h)
    (hsmall : ∀ t ∈ Icc (-tS) 0, 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing)
      * ‖z‖ * h * Real.log (1 + |t| / dltU u₀) < min ((dltU u₀ + |t|) / 16) (1 / 20)) :
    ∃ U : ℝ → ℂ, U 0 = u₀ ∧ ∀ t ∈ Icc (-tS) 0,
      HasDerivAt U (1 + Eu T (U t) (θ + t / h) z) t ∧
      ‖U t - u₀ - t‖ ≤ 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing)
        * ‖z‖ * h * Real.log (1 + |t| / dltU u₀) := by
  obtain ⟨hΦc, hΦlip, hbd⟩ := label_field hT hϱ₁ hκ₁0 hu₀ hκh hκ₁ hθ hz hCE hh rfl
  have ha : 0 < aSing := lt_of_lt_of_le one_pos one_le_aSing
  have hδ0 : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  have hρ0 : ∀ t : ℝ, 0 < min ((dltU u₀ + |t|) / 16) (1 / 20) := fun t =>
    lt_min (by positivity) (by norm_num)
  have hΦb : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u₀ + t)‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20) →
      ‖Eu T x (θ + t / h) z‖ ≤ 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing)
        * ‖z‖ * h / (dltU u₀ + |t|) := fun t ht x hx =>
    hbd t ht x (by
      have := min_le_left ((dltU u₀ + |t|) / 16) (1 / 20)
      linarith [abs_nonneg t])
  exact lemma_5_1_existence (Φ := fun (t : ℝ) (x : ℂ) => Eu T x (θ + (t : ℂ) / h) z)
    (ρ := fun t => min ((dltU u₀ + |t|) / 16) (1 / 20)) hδ0 (by positivity) htS
    (((continuous_const.add continuous_abs).div_const _).min continuous_const) hρ0 hΦc hΦlip
    hΦb hsmall

/-- **The uniqueness of the label trajectory in the tube** (Lemma 5.1): under the assumptions of
`lemma_5_1_label`, two solutions of `U' = 1 + E^u(U, θ + t/h)`, `U(0) = u₀`, on `[-t_*, 0]` that
stay in the tube `|U(t) - u₀ - t| ≤ d(t)/8` coincide there. (By the a priori bound of Step 4 they
stay in the narrower tube `min(d/16, 1/20)`, where the field is Lipschitz in `u`.) -/
theorem lemma_5_1_label_unique {g : TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ} (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁)
    (hκ₁0 : 0 ≤ κ₁) {u₀ θ z : ℂ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh : 0 < κ * h)
    (hκ₁ : κ₁ * h ≤ dltU u₀ / 2) (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀) (hCE : 0 ≤ C_E)
    (hh : 0 < h)
    (hsmall : ∀ t ∈ Icc (-tS) 0, 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing)
      * ‖z‖ * h * Real.log (1 + |t| / dltU u₀) < min ((dltU u₀ + |t|) / 16) (1 / 20))
    {V W : ℝ → ℂ} (hV0 : V 0 = u₀) (hW0 : W 0 = u₀)
    (hVd : ∀ t ∈ Icc (-tS) 0, HasDerivAt V (1 + Eu T (V t) (θ + t / h) z) t)
    (hWd : ∀ t ∈ Icc (-tS) 0, HasDerivAt W (1 + Eu T (W t) (θ + t / h) z) t)
    (hVt : ∀ t ∈ Icc (-tS) 0, ‖V t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8)
    (hWt : ∀ t ∈ Icc (-tS) 0, ‖W t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) :
    ∀ t ∈ Icc (-tS) 0, V t = W t := by
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  rw [← hC₁] at hsmall
  obtain ⟨-, hΦlip, hbd⟩ := label_field hT hϱ₁ hκ₁0 hu₀ hκh hκ₁ hθ hz hCE hh hC₁
  have hδ0 : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  -- the a priori bound: both solutions stay in the narrower tube
  have hnarrow : ∀ X : ℝ → ℂ, X 0 = u₀ →
      (∀ t ∈ Icc (-tS) 0, HasDerivAt X (1 + Eu T (X t) (θ + t / h) z) t) →
      (∀ t ∈ Icc (-tS) 0, ‖X t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) →
      ∀ t ∈ Icc (-tS) 0, X t ∈ closedBall (u₀ + t) (min ((dltU u₀ + |t|) / 16) (1 / 20)) := by
    intro X hX0 hXd hXt t ht
    have h1 := lemma_5_1_step4 (U := X) (e := fun s => Eu T (X s) (θ + s / h) z) hδ0 hX0 hXd
      (fun s hs => by
        exact hbd s hs (X s) (by rw [show X s - (u₀ + s) = X s - u₀ - s by ring]; exact hXt s hs))
      ht
    rw [mem_closedBall, dist_eq_norm, show X t - (u₀ + t) = X t - u₀ - t by ring]
    exact h1.trans (hsmall t ht).le
  have hv : ∀ t ∈ Ioc (-tS) 0, LipschitzOnWith
      (Real.toNNReal (C₁ * ‖z‖ * h / dltU u₀ / min (dltU u₀ / 16) (1 / 20)))
      ((fun (t : ℝ) (x : ℂ) => 1 + Eu T x (θ + (t : ℂ) / h) z) t)
      ((fun t : ℝ => closedBall (u₀ + t) (min ((dltU u₀ + |t|) / 16) (1 / 20))) t) := by
    intro t ht
    have hl := hΦlip t ⟨ht.1.le, ht.2⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [dist_add_left]
    exact hl.dist_le_mul x hx y hy
  have heq := ODE_solution_unique_of_mem_Icc_left (a := -tS) (b := 0) hv
    (fun t ht => (hVd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hVd t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun t ht => hnarrow V hV0 hVd hVt t ⟨ht.1.le, ht.2⟩)
    (fun t ht => (hWd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hWd t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun t ht => hnarrow W hW0 hWd hWt t ⟨ht.1.le, ht.2⟩) (by rw [hV0, hW0])
  exact fun t ht => heq ht

/-- **Lemma 5.1 for the solution of (E1)** (`TSol`, `ϱ₂ = 2t_* + 1`): for `R₀ > 0`, a profile
`g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ 0` with `2t_* + 1 > ϱ₁` there are `κ₁` (the constant
of `D^out`), `κ_*`, `h₂ > 0` and `C₁ ≥ 0` such that for `κ ≥ κ_*`, `0 < h < h₂`,
`u₀ ∈ 𝒰^{1/8}_κ`, `θ ∈ 𝕋_σ` and `|z| ≤ R₀` the problem `U' = 1 + E^u(U, θ + t/h)`, `U(0) = u₀`,
has a solution on `[-t_*, 0]`, unique among the solutions in the tube `|U - u₀ - t| ≤ d(t)/8`,
which lies in `D^out` and has the properties of items 1–4:
`|U - u₀ - t| ≤ C₁|z|h log(1 + |t|/δ) ≤ min(d/16, 1/20)` (the paper: `min(d/8, 1/10)`); the
distances to the nearer and the farther singularity are at least `0.49 d` and `(5/24) d`;
`|E^u(U, θ + t/h)| ≤ C₁|z|h/d`; for `d ≤ 1` `|ψ₀(U)| ≤ 6/d` and
`|sin q⁰(U)| + |cos q⁰(U)| ≤ 46/d²`, for `d > 1` the same with constants depending on `t_*`. Here
`κ_* = max(2κ₁, 32C₁R₀, 40C₁R₀t_*, 1)` (the paper: `max(2κ₁, 16C₁R₀)` together with a smallness
condition on `h`). -/
theorem lemma_5_1_label_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ < 2 * tS + 1) (htS0 : 0 ≤ tS) :
    ∃ κ₁ κS h₂ C₁ : ℝ, 0 < h₂ ∧ 0 ≤ C₁ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₂ →
      ∀ u₀ : ℂ, u₀ ∈ Uset (1 / 8) κ h → ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ U : ℝ → ℂ, U 0 = u₀ ∧
          (∀ V : ℝ → ℂ, V 0 = u₀ →
            (∀ t ∈ Icc (-tS) 0, HasDerivAt V (1 + Eu (TSol g h) (V t) (θ + t / h) z) t) →
            (∀ t ∈ Icc (-tS) 0, ‖V t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) →
            ∀ t ∈ Icc (-tS) 0, V t = U t) ∧
          ∀ t ∈ Icc (-tS) 0,
            HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t ∧
            U t ∈ Dout (2 * tS + 1) κ₁ h ∧
            ‖U t - u₀ - t‖ ≤ C₁ * ‖z‖ * h * Real.log (1 + |t| / dltU u₀) ∧
            C₁ * ‖z‖ * h * Real.log (1 + |t| / dltU u₀) ≤ min ((dltU u₀ + |t|) / 16) (1 / 20) ∧
            ((0 ≤ u₀.im → 49 / 100 * (dltU u₀ + |t|) ≤ ‖U t - aSing * I‖ ∧
                5 / 24 * (dltU u₀ + |t|) ≤ ‖U t + aSing * I‖) ∧
              (u₀.im ≤ 0 → 49 / 100 * (dltU u₀ + |t|) ≤ ‖U t + aSing * I‖ ∧
                5 / 24 * (dltU u₀ + |t|) ≤ ‖U t - aSing * I‖)) ∧
            ‖Eu (TSol g h) (U t) (θ + t / h) z‖ ≤ C₁ * ‖z‖ * h / (dltU u₀ + |t|) ∧
            ((dltU u₀ + |t| ≤ 1 → ‖psi0 (U t)‖ ≤ 6 / (dltU u₀ + |t|) ∧
                ‖sinq0 (U t)‖ + ‖cosq0 (U t)‖ ≤ 46 / (dltU u₀ + |t|) ^ 2) ∧
              (1 < dltU u₀ + |t| → ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|) ∧
                ‖sinq0 (U t)‖ + ‖cosq0 (U t)‖
                  ≤ (33 + 32 * Real.cosh (2 * tS + 1)) * (aSing + tS) ^ 2
                    / (dltU u₀ + |t|) ^ 2)) := by
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS
  have ha : 0 < aSing := lt_of_lt_of_le one_pos one_le_aSing
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨κ₁, max (2 * κ₁) (max (32 * C₁ * R₀) (max (40 * C₁ * R₀ * tS) 1)), h₁, C₁, hh₁, hC₁0,
    ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ θ hθ z hz
  have hκ2 : 2 * κ₁ ≤ κ := (le_max_left _ _).trans hκ
  have hκ32 : 32 * C₁ * R₀ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ40 : 40 * C₁ * R₀ * tS ≤ κ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hκ
  have hκ1 : 1 ≤ κ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hκh : 0 < κ * h := mul_pos hκ0 hh
  have hδ : κ * h ≤ dltU u₀ := hu₀.1
  have hδ0 : 0 < dltU u₀ := lt_of_lt_of_le hκh hδ
  have hκ₁h : κ₁ * h ≤ dltU u₀ / 2 := by nlinarith
  have hT := hsol h hh hlt
  have hz0 := norm_nonneg z
  -- the smallness of Step 4
  have hsmall : ∀ t ∈ Icc (-tS) 0, C₁ * ‖z‖ * h * Real.log (1 + |t| / dltU u₀)
      < min ((dltU u₀ + |t|) / 16) (1 / 20) := by
    intro t ht
    have hat : |t| ≤ tS := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
    have hlog : Real.log (1 + |t| / dltU u₀) ≤ |t| / dltU u₀ := by
      have := Real.log_le_sub_one_of_pos (x := 1 + |t| / dltU u₀) (by positivity)
      linarith
    have h1 : C₁ * ‖z‖ * h * Real.log (1 + |t| / dltU u₀) ≤ C₁ * R₀ * h * (|t| / dltU u₀) := by
      have h0 : 0 ≤ Real.log (1 + |t| / dltU u₀) := Real.log_nonneg (by
        have : 0 ≤ |t| / dltU u₀ := by positivity
        linarith)
      calc C₁ * ‖z‖ * h * Real.log (1 + |t| / dltU u₀)
          ≤ C₁ * R₀ * h * Real.log (1 + |t| / dltU u₀) := by gcongr
        _ ≤ C₁ * R₀ * h * (|t| / dltU u₀) := by gcongr
    have h2 : C₁ * R₀ * h * (|t| / dltU u₀) ≤ C₁ * R₀ * |t| / κ := by
      rw [mul_div_assoc', div_le_div_iff₀ hδ0 hκ0]
      have h3 : 0 ≤ C₁ * R₀ * |t| := by positivity
      nlinarith
    have h4 : C₁ * R₀ * |t| / κ ≤ |t| / 32 := by
      rw [div_le_div_iff₀ hκ0 (by norm_num)]
      nlinarith [abs_nonneg t]
    have h5 : C₁ * R₀ * |t| / κ ≤ 1 / 40 := by
      rw [div_le_div_iff₀ hκ0 (by norm_num)]
      have : C₁ * R₀ * |t| ≤ C₁ * R₀ * tS := by gcongr
      nlinarith
    refine lt_min ?_ ?_
    · have : |t| / 32 < (dltU u₀ + |t|) / 16 := by linarith [abs_nonneg t]
      linarith
    · linarith
  have hκ₁0 : 0 ≤ κ₁ := by linarith
  have hsmall' : ∀ t ∈ Icc (-tS) 0,
      24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) * ‖z‖ * h
        * Real.log (1 + |t| / dltU u₀) < min ((dltU u₀ + |t|) / 16) (1 / 20) := by
    rw [← hC₁]
    exact hsmall
  obtain ⟨U, hU0, hU⟩ := lemma_5_1_label hT hϱ₁ hκ₁0 hu₀ hκh hκ₁h htS0 hθ hz hCE.le hh hsmall'
  rw [← hC₁] at hU
  have hstrip : ∀ t : ℝ, θ + (t : ℂ) / h ∈ strip σ := by
    intro t
    have him' : (θ + (t : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (t : ℂ) / h).im| < σ
    rw [him']
    exact hθ
  have hξ : ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8 := by
    intro t ht
    have h1 := (hU t ht).2
    have h2 := hsmall t ht
    have h3 := min_le_left ((dltU u₀ + |t|) / 16) (1 / 20)
    linarith [abs_nonneg t, hδ0]
  have hUe : ∀ t : ℝ, u₀ + (t : ℂ) + (U t - u₀ - t) = U t := fun t => by ring
  refine ⟨U, hU0, fun V hV0 hVd hVt t ht =>
    lemma_5_1_label_unique hT hϱ₁ hκ₁0 hu₀ hκh hκ₁h hθ hz hCE.le hh hsmall' hV0 hU0 hVd
      (fun s hs => (hU s hs).1) hVt hξ t ht,
    fun t ht => ⟨(hU t ht).1, ?_, (hU t ht).2, ?_, ?_, ?_, ?_⟩⟩
  · have h1 := lemma_5_1_step1 (ξ := U t - u₀ - t) hu₀ hκh hκ₁h ht.2 ht.1 (hξ t ht)
    rwa [hUe] at h1
  · exact (hsmall t ht).le
  · refine ⟨fun him => ?_, fun him => ?_⟩
    · have h1 := lemma_5_1_step2 (ξ := U t - u₀ - t) hu₀ hκh.le him ht.2 (hξ t ht)
      rwa [hUe] at h1
    · have h1 := lemma_5_1_step2_neg (ξ := U t - u₀ - t) hu₀ hκh.le him ht.2 (hξ t ht)
      rwa [hUe] at h1
  · have h1 := lemma_5_1_item3_point' (ξ := U t - u₀ - t) hT hu₀ hκh hκ₁h ht.2 ht.1 (hξ t ht)
      (hstrip t) hz hCE.le hh.le
    rwa [hUe, ← hC₁] at h1
  · have hd : 0 < dltU u₀ + |t| := by positivity
    refine ⟨fun hd1 => ?_, fun hd1 => ?_⟩
    · have h1 := lemma_5_1_item4_point' (ξ := U t - u₀ - t) hu₀ hκh.le ht.2 (hξ t ht) hd hd1
      rwa [hUe] at h1
    · have h1 := lemma_5_1_item4_far' (ξ := U t - u₀ - t) hu₀ hκh ht.2 ht.1 (hξ t ht) hd1
      rwa [hUe] at h1

/-- **The label trajectory in `D^loc`** for a solution of (E1): if `C_E R₀ h ≤ 1/10`, `|z| ≤ R₀`,
`θ ∈ 𝕋_σ` and `Re x₁ ≤ -ϱ₁ - 1`, the problem `V' = 1 + E^u(V, θ + t/h)`, `V(t₀) = x₁`, has a
solution for `t ≤ t₀` (derivative for `t < t₀`, continuous from the left at `t₀`) with
`Re V(t) ≤ Re x₁ + 0.9 (t - t₀)`, and the field along it is continuous from the left at `t₀`. -/
theorem backward_label_E1 {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hCE : 0 ≤ C_E) (hh : 0 < h)
    (hhE : C_E * R₀ * h ≤ 1 / 10) {z θ x₁ : ℂ} (hz : ‖z‖ ≤ R₀) (hθ : θ ∈ strip σ) (t₀ : ℝ)
    (hx₁ : x₁.re ≤ -ϱ₁ - 1) :
    ∃ V : ℝ → ℂ, V t₀ = x₁ ∧ ContinuousWithinAt V (Iic t₀) t₀ ∧
      (∀ t < t₀, HasDerivAt V (1 + Eu T (V t) (θ + t / h) z) t) ∧
      (∀ t ≤ t₀, (V t).re ≤ x₁.re + 9 / 10 * (t - t₀)) ∧
      ContinuousWithinAt (fun t : ℝ => Eu T (V t) (θ + t / h) z) (Iic t₀) t₀ := by
  obtain ⟨-, hGan, -, hEu⟩ := e1Sol_slice hT hz
  set G : ℂ × ℂ → ℂ := fun x => T x.1 x.2 z with hGdef
  have hstripR : ∀ r : ℝ, θ + (r : ℂ) / h ∈ strip σ := by
    intro r
    have him' : (θ + (r : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (r : ℂ) / h).im| < σ
    rw [him']
    exact hθ
  have hcosh : ∀ x : ℂ, x.re < -ϱ₁ → Complex.cosh x ≠ 0 :=
    fun x hx => cosh_ne_zero_of_re_ne (by linarith)
  have hΩo : IsOpen (Dloc ϱ₁ ×ˢ strip σ) :=
    (isOpen_lt Complex.continuous_re continuous_const).prod (isOpen_strip σ)
  have hDG : ContinuousOn (fun y => partU G y) (Dloc ϱ₁ ×ˢ strip σ) :=
    fun y hy => ((hGan.fderiv y hy).continuousAt.continuousWithinAt).clm_apply
      continuousWithinAt_const
  -- `E^u` is continuous on `D^loc × 𝕋_σ`
  have hEc : ∀ (x ϑ : ℂ), x.re < -ϱ₁ → ϑ ∈ strip σ →
      ContinuousAt (fun p : ℂ × ℂ => Eu T p.1 p.2 z) (x, ϑ) := by
    intro x ϑ hx hϑ
    have hmem : ((x, ϑ) : ℂ × ℂ) ∈ Dloc ϱ₁ ×ˢ strip σ := ⟨hx, hϑ⟩
    have h1 : ContinuousAt (fun p => partU G p) (x, ϑ) :=
      (hDG _ hmem).continuousAt (hΩo.mem_nhds hmem)
    have h2' : ContinuousAt (fun p : ℂ × ℂ => psi0 p.1) (x, ϑ) :=
      ContinuousAt.comp (g := psi0) (f := fun p : ℂ × ℂ => p.1) (x := ((x, ϑ) : ℂ × ℂ))
        (hasDerivAt_psi0 (hcosh x hx)).continuousAt continuous_fst.continuousAt
    have h2 : ContinuousAt (fun p : ℂ × ℂ => psi0 p.1 ^ 2) (x, ϑ) := h2'.pow 2
    have hform : ContinuousAt (fun p : ℂ × ℂ => partU G p / psi0 p.1 ^ 2 - 1) (x, ϑ) :=
      (h1.div h2 (pow_ne_zero 2 (div_ne_zero two_ne_zero (hcosh x hx)))).sub
        continuousAt_const
    refine hform.congr ?_
    filter_upwards [hΩo.mem_nhds hmem] with p hp
    exact (hEu p hp).symm
  -- the shifted field
  set F : ℝ → ℂ → ℂ := fun s x => Eu T x (θ + ((s + t₀ : ℝ) : ℂ) / h) z with hFdef
  have hFb' : ∀ s (x : ℂ), x.re < -ϱ₁ → ‖F s x‖ ≤ 1 / 10 := by
    intro s x hx
    have hb := hT.bound_loc x hx _ (hstripR (s + t₀)) z hz
    calc ‖F s x‖ ≤ C_E * ‖z‖ * h := hb
      _ ≤ C_E * R₀ * h := by gcongr
      _ ≤ 1 / 10 := hhE
  have hFd : ∀ s, DifferentiableOn ℂ (F s) (Dloc ϱ₁) := by
    intro s x hx
    have hx' : x.re < -ϱ₁ := hx
    set ϑ := θ + ((s + t₀ : ℝ) : ℂ) / h with hϑ
    have h1 : DifferentiableAt ℂ (fun x' => partU G (x', ϑ)) x := by
      have hslice : HasDerivAt (fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
      exact (hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) hGan
        (show ((x, ϑ) : ℂ × ℂ) ∈ Dloc ϱ₁ ×ˢ strip σ from ⟨hx', hstripR _⟩) hslice
        _).differentiableAt
    have h2 : DifferentiableAt ℂ psi0 x := (hasDerivAt_psi0 (hcosh x hx')).differentiableAt
    have hP0 : psi0 x ≠ 0 := div_ne_zero two_ne_zero (hcosh x hx')
    have hform : DifferentiableAt ℂ (fun x' => partU G (x', ϑ) / psi0 x' ^ 2 - 1) x :=
      (h1.div (h2.pow 2) (pow_ne_zero 2 hP0)).sub (differentiableAt_const _)
    have heq : (fun x' => partU G (x', ϑ) / psi0 x' ^ 2 - 1) =ᶠ[𝓝 x] F s := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hx'] with y hy
      exact (hEu (y, ϑ) ⟨hy, hstripR _⟩).symm
    exact (hform.congr_of_eventuallyEq heq.symm).differentiableWithinAt
  have hFlip : ∀ s, LipschitzOnWith (1 / 5 : ℝ≥0) (F s) {x | x.re ≤ -ϱ₁ - 1} :=
    fun s => lipschitz_halfplane_of_bound (hFd s) (hFb' s)
  have hFc : ∀ x : ℂ, x.re ≤ -ϱ₁ - 1 → Continuous fun s => F s x := by
    intro x hx
    have hx' : x.re < -ϱ₁ := by linarith
    have hcurve : Continuous fun s : ℝ => ((x, θ + ((s + t₀ : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_const.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).div_const _))
    have hform : Continuous fun s : ℝ =>
        partU G (x, θ + ((s + t₀ : ℝ) : ℂ) / h) / psi0 x ^ 2 - 1 :=
      ((hDG.comp_continuous hcurve fun s => ⟨hx', hstripR _⟩).div_const _).sub continuous_const
    exact hform.congr fun s => (hEu (x, θ + ((s + t₀ : ℝ) : ℂ) / h) ⟨hx', hstripR _⟩).symm
  have hFb : ∀ s (x : ℂ), x.re ≤ -ϱ₁ - 1 → ‖F s x‖ ≤ 1 / 10 := fun s x hx =>
    hFb' s x (by linarith)
  obtain ⟨W, hW0, hWc, hWd, hWre⟩ := exists_backward_label hFc hFlip hFb hx₁
  refine ⟨fun t => W (t - t₀), by simp [hW0], ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact (hWc 0 (le_refl 0)).comp_of_eq (continuous_sub_right t₀).continuousWithinAt
      (fun t ht => by simp only [mem_Iic]; have : t ≤ t₀ := ht; linarith) (by simp)
  · have h1 := (hWd (t - t₀) (by linarith)).comp_sub_const t t₀
    have e : F (t - t₀) (W (t - t₀)) = Eu T (W (t - t₀)) (θ + t / h) z := by
      simp only [hFdef, sub_add_cancel]
    rw [e] at h1
    exact h1
  · have := hWre (t - t₀) (by linarith)
    exact this
  · have hV0 : W (t₀ - t₀) = x₁ := by simp [hW0]
    have hx₁' : (W (t₀ - t₀)).re < -ϱ₁ := by rw [hV0]; linarith
    have hcont := hEc (W (t₀ - t₀)) (θ + (t₀ : ℂ) / h) hx₁' (hstripR t₀)
    have hcurve : ContinuousWithinAt (fun t : ℝ => ((W (t - t₀), θ + (t : ℂ) / h) : ℂ × ℂ))
        (Iic t₀) t₀ := by
      refine ContinuousWithinAt.prodMk ?_ ?_
      · exact (hWc 0 (le_refl 0)).comp_of_eq (continuous_sub_right t₀).continuousWithinAt
          (fun t ht => by simp only [mem_Iic]; have : t ≤ t₀ := ht; linarith) (by simp)
      · exact (continuous_const.add (Complex.continuous_ofReal.div_const _)).continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun t : ℝ => ((W (t - t₀), θ + (t : ℂ) / h) : ℂ × ℂ)) hcont hcurve

/-- **Gluing two solutions at a point**: let `U₂` have the derivative `g(t)` for `t < a` and be
continuous from the left at `a`, let `U₁` have the derivative `g(a)` at `a`, `U₂(a) = U₁(a)`, and
let `g` be continuous from the left at `a`. Then the glued function has the derivative `g(a)` at
`a`. -/
theorem hasDerivAt_glue {U₁ U₂ g : ℝ → ℂ} {a : ℝ} (h₁ : HasDerivAt U₁ (g a) a)
    (h₂d : ∀ t < a, HasDerivAt U₂ (g t) t) (h₂c : ContinuousWithinAt U₂ (Iic a) a)
    (hgc : ContinuousWithinAt g (Iio a) a) (heq : U₂ a = U₁ a) :
    HasDerivAt (fun t => if t ≤ a then U₂ t else U₁ t) (g a) a := by
  have hleft : HasDerivWithinAt U₂ (g a) (Iic a) a := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Iio a)
      (fun t ht => (h₂d t ht).differentiableAt.differentiableWithinAt)
      (h₂c.mono Iio_subset_Iic_self) self_mem_nhdsWithin ?_
    refine hgc.tendsto.congr' ?_
    exact eventually_nhdsWithin_of_forall fun t ht => ((h₂d t ht).deriv).symm
  have hL : HasDerivWithinAt (fun t => if t ≤ a then U₂ t else U₁ t) (g a) (Iic a) a := by
    refine hleft.congr (fun t ht => ?_) (by simp)
    have ht' : t ≤ a := ht
    simp [ht']
  have hR : HasDerivWithinAt (fun t => if t ≤ a then U₂ t else U₁ t) (g a) (Ici a) a := by
    refine h₁.hasDerivWithinAt.congr (fun t ht => ?_) (by simp [heq])
    by_cases hta : t ≤ a
    · have hta' : t = a := le_antisymm hta ht
      subst hta'
      simp [heq]
    · simp [hta]
  have := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **The label trajectory of the solution of (E1) on `(-∞, 0]`**: for `R₀ > 0`, a profile `g`
with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `h₃ > 0` and `C ≥ 0` such that for
`0 < h < h₃`, `θ ∈ 𝕋_σ` and `|z| ≤ R₀` the problem `U' = 1 + E^u(U, θ + t/h)`, `U(0) = 0`, for
`T^u = TSol g h` has a solution on `(-∞, 0]` (Lemma 5.1 on `[-t_*, 0]`, then in `D^loc`) with
`Ch ≤ 1/10` and `|U(t) - t| ≤ Ch (1 + |t|)`. -/
theorem label_traj_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∃ U : ℝ → ℂ, U 0 = 0 ∧
        (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
        C * h ≤ 1 / 10 ∧ (∀ t ≤ 0, ‖U t - t‖ ≤ C * h * (1 + |t|)) ∧
        (∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ 1 / 10) ∧ ∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  have ha : 0 < aSing := lt_of_lt_of_le one_pos one_le_aSing
  obtain ⟨κ₁', κS, h₂, C₁, hh₂, hC₁, hlab⟩ := lemma_5_1_label_TSol hR₀ hg hσ hϱ₁ htS1 htS0
  obtain ⟨h₄, C, hh₄, hC, h10⟩ := label_bound_TSol hR₀ hg hσ hϱ₁ htS1 htS0
  obtain ⟨κ₁, h₁, C_E, -, hh₁, hCE, hCEh, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ (lt_add_one ϱ₁)
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max κS 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min h₂ (min h₄ (min h₁ (aSing / κ))), C,
    lt_min hh₂ (lt_min hh₄ (lt_min hh₁ (by positivity))), hC, ?_⟩
  intro h hh hlt θ hθ z hz
  have hlt₂ : h < h₂ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₄ : h < h₄ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₁ : h < h₁ :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlta : h < aSing / κ :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd0 : dltU (0 : ℂ) = aSing := by simp [dltU]
  -- the trajectory on `[-t_*, 0]` (Lemma 5.1)
  have hu₀ : (0 : ℂ) ∈ Uset (1 / 8) κ h := by
    refine ⟨?_, ?_⟩
    · rw [hd0]
      rw [lt_div_iff₀ hκ0] at hlta
      linarith
    · rw [hd0, Complex.zero_re, abs_zero]
      positivity
  obtain ⟨U₁, hU₁0, -, hU₁⟩ := hlab κ (hκ ▸ le_max_left _ _) h hh hlt₂ 0 hu₀ θ hθ z hz
  have hmemS : -tS ∈ Icc (-tS) 0 := ⟨le_rfl, by linarith⟩
  have hx₁ : (U₁ (-tS)).re ≤ -ϱ₁ - 1 := by
    obtain ⟨-, -, h1, h2, -, -, -⟩ := hU₁ (-tS) hmemS
    have h3 : ‖U₁ (-tS) - 0 - ((-tS : ℝ) : ℂ)‖ ≤ 1 / 10 :=
      (h1.trans (h2.trans (min_le_right _ _))).trans (by norm_num)
    have h4 := Complex.abs_re_le_norm (U₁ (-tS) - 0 - ((-tS : ℝ) : ℂ))
    have h5 : (U₁ (-tS) - 0 - ((-tS : ℝ) : ℂ)).re = (U₁ (-tS)).re + tS := by simp
    rw [h5] at h4
    have := (abs_le.mp (h4.trans h3)).2
    linarith
  -- the continuation into `D^loc` for `t ≤ -t_*`
  have hT := hsol h hh hlt₁
  have hhE : C_E * R₀ * h ≤ 1 / 10 :=
    le_trans (mul_le_mul_of_nonneg_left hlt₁.le (by positivity)) hCEh
  obtain ⟨V, hV0, hVc, hVd, hVre, hEc⟩ :=
    backward_label_E1 hT hϱ₁ hCE.le hh hhE hz hθ (-tS) hx₁
  -- the glued trajectory
  set U : ℝ → ℂ := fun t => if t ≤ -tS then V t else U₁ t with hUdef
  have hUle : ∀ t ≤ -tS, U t = V t := fun t ht => by simp [hUdef, ht]
  have hUgt : ∀ t, -tS < t → U t = U₁ t := fun t ht => by simp [hUdef, not_le.mpr ht]
  have hUa : U (-tS) = U₁ (-tS) := by rw [hUle _ le_rfl, hV0]
  have hUIcc : ∀ t ∈ Icc (-tS) 0, U t = U₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · rw [← h', hUa]
    · exact hUgt t h'
  have hU0 : U 0 = 0 := by rw [hUgt 0 (by linarith), hU₁0]
  have hd : ∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t := by
    intro t ht
    rcases lt_trichotomy t (-tS) with h' | h' | h'
    · have heq : U =ᶠ[𝓝 t] V := by
        filter_upwards [Iio_mem_nhds h'] with y hy
        exact hUle y (le_of_lt hy)
      rw [hUle t h'.le]
      exact (hVd t h').congr_of_eventuallyEq heq
    · subst h'
      have hglue := hasDerivAt_glue (U₁ := U₁) (U₂ := V)
        (g := fun t => 1 + Eu (TSol g h) (U t) (θ + t / h) z) (a := -tS) ?_ ?_ hVc ?_
        (by rw [hV0])
      · exact hglue
      · have := (hU₁ (-tS) hmemS).1
        rw [hUa]
        exact this
      · intro t ht'
        have := hVd t ht'
        rw [hUle t ht'.le]
        exact this
      · have hc : ContinuousWithinAt (fun t : ℝ => 1 + Eu (TSol g h) (V t) (θ + t / h) z)
            (Iic (-tS)) (-tS) := continuousWithinAt_const.add hEc
        refine (hc.congr (fun t ht => ?_) ?_).mono Iio_subset_Iic_self
        · rw [hUle t ht]
        · rw [hUle _ le_rfl]
    · have heq : U =ᶠ[𝓝 t] U₁ := by
        filter_upwards [Ioi_mem_nhds h'] with y hy
        exact hUgt y hy
      rw [hUgt t h']
      exact ((hU₁ t ⟨h'.le, ht⟩).1).congr_of_eventuallyEq heq
  have htube : ∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ (aSing + |t|) / 8 := by
    intro t ht
    obtain ⟨-, -, h1, h2, -, -, -⟩ := hU₁ t ht
    rw [hUIcc t ht]
    have h3 := min_le_left ((dltU (0 : ℂ) + |t|) / 16) (1 / 20)
    rw [hd0] at h1 h2 h3
    rw [sub_zero] at h1
    linarith [abs_nonneg t, one_le_aSing]
  have hloc : ∀ t ≤ -tS, U t ∈ Dloc ϱ₁ := by
    intro t ht
    rw [hUle t ht]
    have h1 := hVre t ht
    change (V t).re < -ϱ₁
    have : 9 / 10 * (t - -tS) ≤ 0 := by nlinarith
    linarith
  have htube' : ∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ 1 / 10 := by
    intro t ht
    obtain ⟨-, -, h1, h2, -, -, -⟩ := hU₁ t ht
    rw [hUIcc t ht]
    have h3 := min_le_right ((dltU (0 : ℂ) + |t|) / 16) (1 / 20)
    rw [sub_zero] at h1
    linarith
  have hre : ∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 := by
    intro t ht
    rw [hUle t ht]
    have h1 := hVre t ht
    have : 9 / 10 * (t - -tS) ≤ 0 := by nlinarith
    linarith
  obtain ⟨hε, hUb⟩ := h10 h hh hlt₄ θ z U hθ hz hU0 hd htube hloc
  exact ⟨U, hU0, hd, hε, hUb, htube', hre⟩

/-- **The unstable half of (10.1) for the solution of (E1), without hypotheses on the
trajectory**: for `R₀ > 0`, a profile `g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there
are `h₃ > 0` and `C ≥ 0` such that for `0 < h < h₃`, `θ ∈ 𝕋_σ` and `|z| ≤ R₀` the label
trajectory `U' = 1 + E^u(U, θ + t/h)`, `U(0) = 0`, of `T^u = TSol g h` exists on `(-∞, 0]`
(Lemma 5.1 on `[-t_*, 0]`, then in `D^loc`), and
`|∫_{-∞}^0 Ψ (2 cosh^{-2} U - 2 cosh^{-2} t) dt| ≤ 500 C_Ψ C h` for every `Ψ` with `|Ψ| ≤ C_Ψ`. -/
theorem lemma_10_1_unstable_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∃ U : ℝ → ℂ, U 0 = 0 ∧
        (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
        ∀ (Ψ : ℝ → ℂ) (CΨ : ℝ), (∀ t, ‖Ψ t‖ ≤ CΨ) →
          ‖∫ t in Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (U t))⁻¹ ^ 2
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 500 * CΨ * (C * h) := by
  obtain ⟨h₃, C, hh₃, hC, htr⟩ := label_traj_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨h₃, C, hh₃, hC, fun h hh hlt θ hθ z hz => ?_⟩
  obtain ⟨U, hU0, hd, hε, hUb, -⟩ := htr h hh hlt θ hθ z hz
  exact ⟨U, hU0, hd, fun Ψ CΨ hΨ => lemma_10_1_branch hε hΨ hUb⟩

/-- **Formula (10.1) for the solution of (E1), both branches** (Lemma 10.1): for `R₀ > 0`, a
profile `g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `h₃ > 0` and `C ≥ 0` such
that for `0 < h < h₃`, `θ ∈ 𝕋_σ` and `|z| ≤ R₀` the unstable label trajectory `U^u`
(`U^u(0) = 0`, `U^u' = 1 + E^u(U^u, θ + t/h)` for `t ≤ 0`) and the stable one `U^s` (`U^s(0) = 0`,
`U^s' = 1 + E^s(U^s, θ + t/h)` for `t ≥ 0`, with the stable field given by reversibility (5.10),
`E^s(u, φ) = E^u(-u, -φ)`) exist, and for every `Ψ` with `|Ψ| ≤ C_Ψ`
`|∫_{-∞}^0 Ψ (2 cosh^{-2} U^u - 2 cosh^{-2} t) dt + ∫_0^∞ Ψ (2 cosh^{-2} U^s - 2 cosh^{-2} t) dt|
≤ 1000 C_Ψ C h`. As in the paper, the stable branch is reduced to the unstable one:
`U^s(t) = -U^u_{-θ}(-t)` with the unstable trajectory for the phase `-θ`. -/
theorem lemma_10_1_both_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∃ Uu Us : ℝ → ℂ, Uu 0 = 0 ∧ Us 0 = 0 ∧
        (∀ t ≤ 0, HasDerivAt Uu (1 + Eu (TSol g h) (Uu t) (θ + t / h) z) t) ∧
        (∀ t, 0 ≤ t → HasDerivAt Us (1 + Eu (TSol g h) (-Us t) (-(θ + t / h)) z) t) ∧
        ∀ (Ψ : ℝ → ℂ) (CΨ : ℝ), (∀ t, ‖Ψ t‖ ≤ CΨ) →
          ‖(∫ t in Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (Uu t))⁻¹ ^ 2
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
            + ∫ t in Ioi (0 : ℝ), Ψ t * (2 * (Complex.cosh (Us t))⁻¹ ^ 2
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * (C * h) := by
  obtain ⟨h₃, C, hh₃, hC, htr⟩ := label_traj_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨h₃, C, hh₃, hC, fun h hh hlt θ hθ z hz => ?_⟩
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨Uu, hUu0, hdu, hε, hUub, -⟩ := htr h hh hlt θ hθ z hz
  obtain ⟨Um, hUm0, hdm, -, hUmb, -⟩ := htr h hh hlt (-θ) hθ' z hz
  -- the stable trajectory by reversibility
  have hdm' : ∀ s ≤ 0, HasDerivAt Um
      (1 + Eu (TSol g h) (Um s) (-θ + ((s / h : ℝ) : ℂ)) z) s := by
    intro s hs
    have e : ((s / h : ℝ) : ℂ) = (s : ℂ) / h := by push_cast; ring
    rw [e]
    exact hdm s hs
  obtain ⟨hds, hUsb⟩ := stable_label_of_reversibility (Uu := Um)
    (Eu := fun u φ => Eu (TSol g h) u φ z) (Es := fun u φ => Eu (TSol g h) (-u) (-φ) z)
    (θ := -θ) (h := h) (ε := C * h) (fun u φ => rfl) hdm' hUmb
  refine ⟨Uu, fun t => -Um (-t), hUu0, by simp [hUm0], hdu, fun t ht => ?_,
    fun Ψ CΨ hΨ => lemma_10_1_both hε hΨ hUub hUsb⟩
  have h1 := hds t ht
  have e : (1 + (fun u φ => Eu (TSol g h) (-u) (-φ) z) (-Um (-t)) (-(-θ) + ((t / h : ℝ) : ℂ)))
      = 1 + Eu (TSol g h) (-(-Um (-t))) (-(θ + (t : ℂ) / h)) z := by
    simp only [neg_neg]
    push_cast
    rfl
  rw [e] at h1
  exact h1

/-- **Formula (10.1) for every pair of label trajectories with the properties of the paper**: for
`R₀ > 0`, a profile `g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ 0` with `2t_* + 1 > ϱ₁` there are
`h₁ > 0` and `C ≥ 0` such that for `0 < h < h₁`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀` the bound
`|∫_{-∞}^0 Ψ (2 cosh^{-2} U^u - 2 cosh^{-2} t) dt + ∫_0^∞ Ψ (2 cosh^{-2} U^s - 2 cosh^{-2} t) dt|
≤ 1000 C_Ψ C h` holds for **every** unstable trajectory `U^u` (`U^u(0) = 0`,
`U^u' = 1 + E^u(U^u, θ + t/h)` for `t ≤ 0`, in the tube `|U^u - t| ≤ (a + |t|)/8` on `[-t_*, 0]`
and in `D^loc` for `t ≤ -t_*`) and **every** stable trajectory `U^s` (`U^s(0) = 0`,
`U^s' = 1 + E^s(U^s, θ + t/h)` with `E^s(u, φ) = E^u(-u, -φ)` for `t ≥ 0`, in the tube on
`[0, t_*]` and with `-U^s ∈ D^loc` for `t ≥ t_*`), and every `Ψ` with `|Ψ| ≤ C_Ψ`. Such
trajectories exist (`lemma_10_1_both_TSol`), and on `[-t_*, 0]` the trajectory in the tube is
unique (`lemma_5_1_label_TSol`). -/
theorem lemma_10_1_all_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ < 2 * tS + 1) (htS0 : 0 ≤ tS) :
    ∃ h₁ C : ℝ, 0 < h₁ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∀ Uu Us : ℝ → ℂ, Uu 0 = 0 → Us 0 = 0 →
        (∀ t ≤ 0, HasDerivAt Uu (1 + Eu (TSol g h) (Uu t) (θ + t / h) z) t) →
        (∀ t, 0 ≤ t → HasDerivAt Us (1 + Eu (TSol g h) (-Us t) (-(θ + t / h)) z) t) →
        (∀ t ∈ Icc (-tS) 0, ‖Uu t - t‖ ≤ (aSing + |t|) / 8) → (∀ t ≤ -tS, Uu t ∈ Dloc ϱ₁) →
        (∀ t ∈ Icc 0 tS, ‖Us t - t‖ ≤ (aSing + |t|) / 8) → (∀ t, tS ≤ t → -Us t ∈ Dloc ϱ₁) →
        ∀ (Ψ : ℝ → ℂ) (CΨ : ℝ), (∀ t, ‖Ψ t‖ ≤ CΨ) →
          ‖(∫ t in Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (Uu t))⁻¹ ^ 2
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
            + ∫ t in Ioi (0 : ℝ), Ψ t * (2 * (Complex.cosh (Us t))⁻¹ ^ 2
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * (C * h) := by
  obtain ⟨h₁, C, hh₁, hC, hlb⟩ := label_bound_TSol hR₀ hg hσ hϱ₁ htS htS0
  refine ⟨h₁, C, hh₁, hC, fun h hh hlt θ hθ z hz Uu Us hUu0 hUs0 hdu hds htu hlu hts hls Ψ CΨ hΨ
    => ?_⟩
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨hε, hUub⟩ := hlb h hh hlt θ z Uu hθ hz hUu0 hdu htu hlu
  -- the reflected stable trajectory is an unstable trajectory for the phase `-θ`
  have hdm : ∀ t ≤ 0, HasDerivAt (fun t : ℝ => -Us (-t))
      (1 + Eu (TSol g h) (-Us (-t)) (-θ + t / h) z) t := by
    intro t ht
    have h1 := ((hds (-t) (by linarith)).scomp t (hasDerivAt_neg' (x := t))).neg
    have e : -((-1 : ℝ) • (1 + Eu (TSol g h) (-Us (-t)) (-(θ + ((-t : ℝ) : ℂ) / h)) z))
        = 1 + Eu (TSol g h) (-Us (-t)) (-θ + (t : ℂ) / h) z := by
      have e2 : -(θ + ((-t : ℝ) : ℂ) / h) = -θ + (t : ℂ) / h := by push_cast; ring
      rw [e2]
      simp only [neg_smul, one_smul, neg_neg]
    rw [e] at h1
    exact h1
  have htm : ∀ t ∈ Icc (-tS) 0, ‖-Us (-t) - t‖ ≤ (aSing + |t|) / 8 := by
    intro t ht
    have h1 := hts (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_neg] at h1
    calc ‖-Us (-t) - t‖ = ‖Us (-t) - ((-t : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          push_cast
          ring
      _ ≤ (aSing + |t|) / 8 := h1
  have hlm : ∀ t ≤ -tS, -Us (-t) ∈ Dloc ϱ₁ := fun t ht => hls (-t) (by linarith)
  obtain ⟨-, hUmb⟩ := hlb h hh hlt (-θ) z (fun t => -Us (-t)) hθ' hz (by simp [hUs0]) hdm htm hlm
  have hUsb : ∀ t, 0 ≤ t → ‖Us t - t‖ ≤ C * h * (1 + |t|) := by
    intro t ht
    have h1 := hUmb (-t) (by linarith)
    rw [abs_neg] at h1
    calc ‖Us t - t‖ = ‖-Us (-(-t)) - ((-t : ℝ) : ℂ)‖ := by
          rw [neg_neg, ← norm_neg]
          congr 1
          push_cast
          ring
      _ ≤ C * h * (1 + |t|) := h1
  exact lemma_10_1_both hε hΨ hUub hUsb

end Separatrix.Dynamics
