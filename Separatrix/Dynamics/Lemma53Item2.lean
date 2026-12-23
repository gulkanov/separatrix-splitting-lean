module

public import Separatrix.Dynamics.EndLabel
public import Separatrix.Dynamics.Endpoint
public import Separatrix.Dynamics.LocalAnalytic

/-!
# Lemma 5.3, item 2, at the level of the ODE

`lemma_5_3_item2_local` assumes that the endpoint
`(q_end, p_end)(u₀)` of the perturbed solution is holomorphic in the starting label `u₀`. Here
this hypothesis is replaced by hypotheses on the perturbed solutions themselves: a family
`y(u₀, ·) = (q, v)` of solutions of system (5.6) on `[-t_*, 0]` whose starting values depend
holomorphically on `u₀` and which stay in a ball. Then `q_end = q(0)` and
`p_end = v(0) + ϖ(0) sin q(0)` are holomorphic by `solution56_holomorphic`, and the conclusion of
`lemma_5_3_item2_local` follows: the starting label `u₀(u')` of the solution ending over
`q⁰(u')`, and the graph `p^u(u') = p_end(u₀(u'))`, are holomorphic, with the bound (5.16).

* `lemma_5_3_item2_ode`: **Lemma 5.3, item 2, near a label, for a family of solutions of (5.6)**.
* `start_holomorphic`: the starting value `(q_*, Γ(q_*))`, `q_* = q⁰(U(u₀))`, of the perturbed
  solution on the local manifold is holomorphic in `u₀` if the label `U(u₀)` of the background
  trajectory at `-t_*` is (`backward_label_holomorphic`) and lies in the strip (formula (5.14)
  with Lemma 5.2(2)).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric

/-- **Lemma 5.3, item 2, near a label `u`, for a family of solutions of (5.6)**: let `y(x, ·)`,
`x ∈ B(u, r/4)`, solve system (5.6) on `(-t_*, 0)`, be continuous on `[-t_*, 0]`, stay in the ball
of radius `R - ρ`, and start at `y₀(x)` holomorphic in `x`; let the endpoint `q(x, 0)` be within
`η` of `q⁰(x)` and `p_end(x) = v(x, 0) + ϖ(0) sin q(x, 0)` within `A` of `p_B(x)`, under the
assumptions of `lemma_5_3_item2_local`. Then the starting label `U₀(u')` with
`q(U₀(u'), 0) = q⁰(u')` and the graph `p^u(u') = p_end(U₀(u'))` are holomorphic on the disc
`|u' - u| < 3r/64`, `|U₀(u') - u'| ≤ 2η/|ψ₀(u)|` and `|p^u - p_B| ≤ A + 32Pη/(|ψ₀(u)| r)`. -/
theorem lemma_5_3_item2_ode {ϖ V : ℝ → ℂ} {ϖ₀ v₀ R ρ tS : ℝ} {y : ℂ → ℝ → ℂ × ℂ}
    {y₀ : ℂ → ℂ × ℂ} {pB : ℂ → ℂ} {u : ℂ} {r m η A P : ℝ}
    (htS : 0 ≤ tS) (hρ : 0 < ρ) (hR : 0 ≤ R) (hϖc : Continuous ϖ) (hVc : Continuous V)
    (hϖ : ∀ t, ‖ϖ t‖ ≤ ϖ₀) (hV : ∀ t, ‖V t‖ ≤ v₀)
    (hy₀ : DifferentiableOn ℂ y₀ (ball u (r / 4)))
    (hya : ∀ x ∈ ball u (r / 4), y x (-tS) = y₀ x)
    (hyc : ∀ x ∈ ball u (r / 4), ContinuousOn (y x) (Icc (-tS) 0))
    (hyd : ∀ x ∈ ball u (r / 4), ∀ t ∈ Ioo (-tS) 0, HasDerivAt (y x) (F56 ϖ V t (y x t)) t)
    (hyR : ∀ x ∈ ball u (r / 4), ∀ t ∈ Icc (-tS) 0, ‖y x t‖ ≤ R - ρ)
    (hr : 0 < r) (hm : 0 < m) (hmu : ‖psi0 u‖ = m)
    (hstrip : closedBall u r ⊆ {x : ℂ | |x.im| < Real.pi / 2})
    (hψ : ∀ x ∈ closedBall u r, ‖psi0 x - psi0 u‖ ≤ m / 2)
    (hpB : DifferentiableOn ℂ pB (ball u (r / 4)))
    (hη : ∀ x ∈ ball u (r / 4), ‖(y x 0).1 - q0C x‖ ≤ η) (hηs : η ≤ m * r / 256)
    (hA : ∀ x ∈ ball u (r / 4),
      ‖((y x 0).2 + ϖ 0 * Complex.sin (y x 0).1) - pB x‖ ≤ A)
    (hP : ∀ x ∈ ball u (r / 4), ‖pB x‖ ≤ P) :
    ∃ U₀ : ℂ → ℂ, DifferentiableOn ℂ U₀ (ball u (3 * r / 64)) ∧
      DifferentiableOn ℂ (fun u' => (y (U₀ u') 0).2 + ϖ 0 * Complex.sin (y (U₀ u') 0).1)
        (ball u (3 * r / 64)) ∧
      ∀ u' ∈ ball u (3 * r / 64), (y (U₀ u') 0).1 = q0C u' ∧ ‖U₀ u' - u'‖ ≤ 2 * η / m ∧
        ‖((y (U₀ u') 0).2 + ϖ 0 * Complex.sin (y (U₀ u') 0).1) - pB u'‖
          ≤ A + 32 * P * η / (m * r) := by
  obtain ⟨hy, hp⟩ := solution56_holomorphic (a := -tS) (b := 0) (by linarith) isOpen_ball hρ hR
    hϖc hVc hϖ hV hy₀ hya hyc hyd hyR 0 ⟨by linarith, le_rfl⟩
  have hqe : DifferentiableOn ℂ (fun x => (y x 0).1) (ball u (r / 4)) :=
    differentiable_fst.comp_differentiableOn hy
  exact lemma_5_3_item2_local (qe := fun x => (y x 0).1)
    (pe := fun x => (y x 0).2 + ϖ 0 * Complex.sin (y x 0).1) hr hm hmu hstrip hψ hqe hp hpB hη
    hηs hA hP

/-- **The starting value of the perturbed solution is holomorphic in the label** (formula
(5.14)): if the background label `U(u₀)` at `-t_*` is holomorphic in `u₀` on an open set and lies
in the strip `|Im| < π/2`, and `|q⁰(U(u₀))| ≤ r/2` under the assumptions of Lemma 5.2(1), then
`u₀ ↦ (q_*, Γ(q_*))` with `q_* = q⁰(U(u₀))` is holomorphic. -/
theorem start_holomorphic {U : Set ℂ} (hU : IsOpen U) {Ul : ℂ → ℂ}
    (hUl : DifferentiableOn ℂ Ul U) (hstrip : ∀ ζ ∈ U, |(Ul ζ).im| < Real.pi / 2)
    {ϖ Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (hϖc : Continuous ϖ)
    (hVc : Continuous Vf) (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) (hq : ∀ ζ ∈ U, ‖q0C (Ul ζ)‖ ≤ r / 2) :
    DifferentiableOn ℂ (fun ζ => (q0C (Ul ζ), GammaLoc (Nconc ϖ Vf) (q0C (Ul ζ)))) U := by
  have hq0 : DifferentiableOn ℂ (fun ζ => q0C (Ul ζ)) U := fun ζ hζ =>
    (hasDerivAt_q0C_strip (hstrip ζ hζ)).differentiableAt.comp_differentiableWithinAt ζ
      (hUl ζ hζ)
  have hΓ := lemma_5_2_item2_holomorphic (ϖ := fun _ => ϖ) (Vf := fun _ => Vf)
    (qst := fun ζ => q0C (Ul ζ)) hU hr0 hr (fun _ _ => hϖc) (fun _ _ => hVc) (fun _ _ => hϖ)
    (fun _ _ => hV) hϖ₀ hsmall hq (fun _ _ => differentiableOn_const _)
    (fun _ _ => differentiableOn_const _) hq0
  exact hq0.prodMk hΓ

end Separatrix.Dynamics
