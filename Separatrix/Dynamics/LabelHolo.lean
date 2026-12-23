module

public import Separatrix.Dynamics.ParamODE
public import Separatrix.Dynamics.LabelFlow

/-!
# The label trajectories depend holomorphically on the label

In Lemma 5.3 the starting point of the perturbed solution with the
label `u₀` is taken on the local manifold at the point `q⁰(U_B(-t_*; u₀))` of the background
trajectory, and the paper uses that the endpoint is analytic in `u₀`. Here the first link of this
chain: the backward label trajectory is holomorphic in its label.

* `ode_holomorphic_initial`: the case of `ode_holomorphic_param` where only the initial value
  depends on the parameter.
* `backward_label_holomorphic`: if `F(t, ·)` is holomorphic in the half-plane `Re u < c`,
  Lipschitz and bounded by `1/10` on `Re u ≤ c` and continuous in `t`, then the backward label
  trajectories `U(t; u)` (`U' = 1 + F(t, U)`, `U(0) = u`, as given by `exists_backward_label`)
  are holomorphic in `u` on `Re u < c - ρ` for every `t ∈ [-t_*, 0]`.
* `exists_backward_label_holomorphic`: the family of `exists_backward_label`, chosen for every
  label, with this holomorphy.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Holomorphic dependence on the initial value**: the case of `ode_holomorphic_param` where the
field does not depend on the parameter. -/
theorem ode_holomorphic_initial {F : ℝ → E → E} {x : ℂ → ℝ → E} {x₀ : ℂ → E}
    {D : Set E} {U : Set ℂ} {a b L M ρ : ℝ}
    (hab : a ≤ b) (hU : IsOpen U) (hD : IsOpen D) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hx₀ : DifferentiableOn ℂ x₀ U) (hxa : ∀ ζ ∈ U, x ζ a = x₀ ζ)
    (hxc : ∀ ζ ∈ U, ContinuousOn (x ζ) (Icc a b))
    (hxd : ∀ ζ ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (x ζ) (F t (x ζ t)) t)
    (htube : ∀ ζ ∈ U, ∀ t ∈ Icc a b, closedBall (x ζ t) ρ ⊆ D)
    (hFc : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc a b ×ˢ D))
    (hFl : ∀ t ∈ Icc a b, ∀ y ∈ D, ∀ z ∈ D, ‖F t y - F t z‖ ≤ L * ‖y - z‖)
    (hFM : ∀ t ∈ Icc a b, ∀ y ∈ D, ‖F t y‖ ≤ M)
    (hFh : ∀ t ∈ Icc a b, DifferentiableOn ℂ (F t) D) :
    ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun ζ => x ζ t) U :=
  ode_holomorphic_param (F := fun _ t y => F t y) hab hU hD hρ hL hx₀ hxa hxc hxd htube
    (fun _ _ => hFc) (fun _ _ => hFl) (fun _ _ => hFM)
    (fun t ht => (hFh t ht).comp differentiableOn_snd fun p hp => hp.2)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ _ _ => by simp [hε.le])

/-- **The backward label trajectories are holomorphic in the label**: let `F(t, ·)` be
holomorphic in `Re u < c`, `K`-Lipschitz and bounded by `1/10` on `Re u ≤ c`, and continuous in
`t`. Let `U(u, ·)` be, for every `u` with `Re u < c - ρ`, a solution of `U' = 1 + F(t, U)` for
`t < 0`, continuous on `(-∞, 0]`, with `U(u, 0) = u` and `Re U(u, t) ≤ Re u`. Then
`u ↦ U(u, t)` is holomorphic on `Re u < c - ρ` for every `t ∈ [-t_*, 0]`. -/
theorem backward_label_holomorphic {F : ℝ → ℂ → ℂ} {c ρ tS : ℝ} {K : ℝ≥0} (hρ : 0 < ρ)
    (htS : 0 ≤ tS)
    (hFc : ∀ x : ℂ, x.re ≤ c → Continuous fun t => F t x)
    (hFl : ∀ t, LipschitzOnWith K (F t) {x | x.re ≤ c})
    (hFb : ∀ t (x : ℂ), x.re ≤ c → ‖F t x‖ ≤ 1 / 10)
    (hFh : ∀ t, DifferentiableOn ℂ (F t) {x | x.re < c})
    {Ufam : ℂ → ℝ → ℂ}
    (hU0 : ∀ u : ℂ, u.re < c - ρ → Ufam u 0 = u)
    (hUc : ∀ u : ℂ, u.re < c - ρ → ContinuousOn (Ufam u) (Iic 0))
    (hUd : ∀ u : ℂ, u.re < c - ρ → ∀ t < 0, HasDerivAt (Ufam u) (1 + F t (Ufam u t)) t)
    (hUre : ∀ u : ℂ, u.re < c - ρ → ∀ t ≤ 0, (Ufam u t).re ≤ u.re) :
    ∀ t ∈ Icc (-tS) 0, DifferentiableOn ℂ (fun u => Ufam u t) {u : ℂ | u.re < c - ρ} := by
  have hUo : IsOpen {u : ℂ | u.re < c - ρ} := isOpen_lt Complex.continuous_re continuous_const
  have hDo : IsOpen {u : ℂ | u.re < c} := isOpen_lt Complex.continuous_re continuous_const
  -- the joint continuity of `F`
  have hjoint : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (univ ×ˢ {x : ℂ | x.re ≤ c}) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : ℝ × ℂ => F p.1 p.2) K
      (fun t _ => hFl t) fun x hx => (hFc x hx).continuousOn
  have hFc' : ContinuousOn (fun p : ℝ × ℂ => -(1 + F (-p.1) p.2))
      (Icc 0 tS ×ˢ {y : ℂ | y.re < c}) := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => F (-p.1) p.2) (Icc 0 tS ×ˢ {y : ℂ | y.re < c}) :=
      hjoint.comp (continuous_neg.prodMap continuous_id).continuousOn fun p hp =>
        ⟨mem_univ _, show (p.2).re ≤ c from le_of_lt hp.2⟩
    exact (continuousOn_const.add h1).neg
  -- the time reversal `τ = -t`
  have key := ode_holomorphic_initial (F := fun τ y => -(1 + F (-τ) y))
    (x := fun u τ => Ufam u (-τ)) (x₀ := id) (D := {y : ℂ | y.re < c})
    (U := {u : ℂ | u.re < c - ρ}) (L := K) (M := 11 / 10) htS hUo hDo hρ K.coe_nonneg
    differentiableOn_id (fun u hu => by simp [hU0 u hu])
    (fun u hu => (hUc u hu).comp continuous_neg.continuousOn fun τ hτ => by
      simp only [mem_Iic, Left.neg_nonpos_iff]
      exact hτ.1)
    (fun u hu τ hτ => by
      have h := (hUd u hu (-τ) (by linarith [hτ.1])).scomp τ (hasDerivAt_neg τ)
      rw [neg_one_smul] at h
      exact h)
    (fun u hu τ hτ y hy => by
      have h1 := hUre u hu (-τ) (by linarith [hτ.1])
      have h2 := Complex.re_le_norm (y - Ufam u (-τ))
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [Complex.sub_re] at h2
      change y.re < c
      have hu' : u.re < c - ρ := hu
      linarith)
    hFc'
    (fun τ _ y hy z hz => by
      have h := (hFl (-τ)).dist_le_mul y (show y.re ≤ c from le_of_lt hy) z
        (show z.re ≤ c from le_of_lt hz)
      rw [dist_eq_norm, dist_eq_norm] at h
      have e : -(1 + F (-τ) y) - -(1 + F (-τ) z) = -(F (-τ) y - F (-τ) z) := by ring
      rw [e, norm_neg]
      exact h)
    (fun τ _ y hy => by
      have h := hFb (-τ) y (show y.re ≤ c from le_of_lt hy)
      rw [norm_neg]
      calc ‖1 + F (-τ) y‖ ≤ ‖(1 : ℂ)‖ + ‖F (-τ) y‖ := norm_add_le _ _
        _ ≤ 11 / 10 := by rw [norm_one]; linarith)
    (fun τ _ => ((hFh (-τ)).const_add 1).neg)
  intro t ht
  have h := key (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using h

/-- **The backward label trajectories, chosen for every label, are holomorphic in the label**
(`exists_backward_label` with the holomorphy of `backward_label_holomorphic`). -/
theorem exists_backward_label_holomorphic {F : ℝ → ℂ → ℂ} {c ρ tS : ℝ} {K : ℝ≥0} (hρ : 0 < ρ)
    (htS : 0 ≤ tS)
    (hFc : ∀ x : ℂ, x.re ≤ c → Continuous fun t => F t x)
    (hFl : ∀ t, LipschitzOnWith K (F t) {x | x.re ≤ c})
    (hFb : ∀ t (x : ℂ), x.re ≤ c → ‖F t x‖ ≤ 1 / 10)
    (hFh : ∀ t, DifferentiableOn ℂ (F t) {x | x.re < c}) :
    ∃ Ufam : ℂ → ℝ → ℂ, (∀ u : ℂ, u.re ≤ c → Ufam u 0 = u ∧ ContinuousOn (Ufam u) (Iic 0) ∧
        (∀ t < 0, HasDerivAt (Ufam u) (1 + F t (Ufam u t)) t) ∧
        ∀ t ≤ 0, (Ufam u t).re ≤ u.re + 9 / 10 * t) ∧
      ∀ t ∈ Icc (-tS) 0, DifferentiableOn ℂ (fun u => Ufam u t) {u : ℂ | u.re < c - ρ} := by
  have hex : ∀ u : ℂ, ∃ U : ℝ → ℂ, u.re ≤ c → (U 0 = u ∧ ContinuousOn U (Iic 0) ∧
      (∀ t < 0, HasDerivAt U (1 + F t (U t)) t) ∧ ∀ t ≤ 0, (U t).re ≤ u.re + 9 / 10 * t) := by
    intro u
    by_cases hu : u.re ≤ c
    · obtain ⟨U, h⟩ := exists_backward_label hFc hFl hFb hu
      exact ⟨U, fun _ => h⟩
    · exact ⟨fun _ => u, fun h => absurd h hu⟩
  choose Ufam hUfam using hex
  have hle : ∀ u : ℂ, u.re < c - ρ → u.re ≤ c := fun u hu => by linarith
  refine ⟨Ufam, hUfam, ?_⟩
  exact backward_label_holomorphic hρ htS hFc hFl hFb hFh
    (fun u hu => (hUfam u (hle u hu)).1) (fun u hu => (hUfam u (hle u hu)).2.1)
    (fun u hu => (hUfam u (hle u hu)).2.2.1)
    (fun u hu t ht => ((hUfam u (hle u hu)).2.2.2 t ht).trans (by linarith))

end Separatrix.Dynamics
