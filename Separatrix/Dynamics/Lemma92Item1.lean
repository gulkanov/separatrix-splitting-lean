module

public import Separatrix.Dynamics.Formula1034

/-!
# Lemma 9.2, item 1: analyticity and boundedness of `G_h`

The paper: `G_h(z) = -∂²_θ R_p(0, θ; z)|_{θ=0}/(2 L_h)` is analytic and `|G_h(z)| ≤ C₁₀` for
`|z| < R₀`, `h < h₉`; this follows from Lemma 9.1 with `j = 0` and Cauchy's inequality in `θ`.
Earlier only the bound for a fixed `z` was formalized (`lemma_9_2_item1_bound`). Here the
analyticity in `z` is added, from the joint analyticity of `R_p(0, θ; z)` in `(z, θ)`.

* `lemma_9_2_item1`: if `R(z, θ)` is analytic on `|z| < R₀`, `|θ| ≤ r` and `|R| ≤ C L` there,
  then `G(z) = -∂²_θ R(z, 0)/(2L)` is analytic on `|z| < R₀` and `|G(z)| ≤ C/r²`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- **Lemma 9.2, item 1**: if `R(z, θ) = R_p(0, θ; z)` is analytic on `|z| < R₀`, `|θ| ≤ r` and
`|R| ≤ C L` there (Lemma 9.1 with `j = 0`, `L = L_h`), then `G(z) = -∂²_θ R(z, 0)/(2L)` is
analytic on `|z| < R₀` and `|G(z)| ≤ C/r²`. -/
theorem lemma_9_2_item1 {R : ℂ × ℂ → ℂ} {R₀ r C L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hR : AnalyticOnNhd ℂ R (Metric.ball 0 R₀ ×ˢ Metric.closedBall 0 r))
    (hb : ∀ z θ : ℂ, ‖z‖ < R₀ → ‖θ‖ ≤ r → ‖R (z, θ)‖ ≤ C * L) :
    DifferentiableOn ℂ (fun z => -deriv (deriv fun θ => R (z, θ)) 0 / (2 * L))
        (Metric.ball 0 R₀) ∧
      ∀ z : ℂ, ‖z‖ < R₀ → ‖-deriv (deriv fun θ => R (z, θ)) 0 / (2 * L)‖ ≤ C / r ^ 2 := by
  have hR2 : AnalyticOnNhd ℂ (fun q : ℂ × ℂ =>
      deriv (fun θ => deriv (fun θ' => R (q.1, θ')) θ) q.2)
      (Metric.ball 0 R₀ ×ˢ Metric.closedBall 0 r) := fun q hq =>
    analyticAt_partial_snd (analyticAt_partial_snd (hR q hq))
  constructor
  · intro z hz
    have hmem : ((z, 0) : ℂ × ℂ) ∈ Metric.ball 0 R₀ ×ˢ Metric.closedBall 0 r :=
      ⟨hz, Metric.mem_closedBall_self hr.le⟩
    have hc : AnalyticAt ℂ (fun z' : ℂ => ((z', 0) : ℂ × ℂ)) z :=
      analyticAt_id.prod analyticAt_const
    have ha := (hR2 _ hmem).comp_of_eq hc rfl
    exact (ha.differentiableAt.neg.div_const _).differentiableWithinAt
  · intro z hz
    have hsl : DifferentiableOn ℂ (fun θ => R (z, θ)) (Metric.closedBall 0 r) := by
      intro θ hθ
      have hmem : ((z, θ) : ℂ × ℂ) ∈ Metric.ball 0 R₀ ×ˢ Metric.closedBall 0 r :=
        ⟨mem_ball_zero_iff.mpr hz, hθ⟩
      have hc : AnalyticAt ℂ (fun θ' : ℂ => ((z, θ') : ℂ × ℂ)) θ :=
        analyticAt_const.prod analyticAt_id
      exact ((hR _ hmem).comp_of_eq hc rfl).differentiableAt.differentiableWithinAt
    have h2 := norm_deriv_deriv_le hr (hsl.diffContOnCl_ball subset_rfl)
      (fun w hw => hb z w hz (mem_sphere_zero_iff_norm.mp hw).le)
    rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hL.le, div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * (C * L) / r ^ 2 := h2
      _ = C / r ^ 2 * (2 * L) := by ring

end Separatrix.Dynamics
