module

public import Separatrix.Dynamics.SeparatrixStrip
public import Separatrix.Dynamics.HoloInverse
public import Mathlib.Analysis.Complex.Liouville

/-!
# Lemma 5.3, item 2: the label of the endpoint and the inversion

The paper, proof of Lemma 5.3, item 2: "the equation
`q⁰(u₀ + ξ) = q_end` has a unique solution `ξ(u₀, α)` in this disc ... Uniqueness in the whole disc
follows from the injectivity of `q⁰` in the strip `|Im u| < a`", and then "the map
`u₀ ↦ u - ξ(u₀, α)` is a contraction ... The fixed point `u₀(u, α)` is analytic".

* `label_of_endpoint`: **the label of the endpoint**: if `|ψ₀(u₀)| ≥ m`, `|ψ₀ - ψ₀(u₀)| ≤ m/2` on
  a disc of radius `r` around `u₀` in the strip and `|Q - q⁰(u₀)| ≤ mr/2`, then `q⁰(u₁) = Q` has a
  solution with `|u₁ - u₀| ≤ 2|Q - q⁰(u₀)|/m`, and it is the only solution in the strip.
* `label_holomorphic`: the label of the endpoint depends holomorphically on the endpoint `Q`
  (`q⁰` has a holomorphic inverse near `q⁰(u₀)`).
* `inversion`: **the inversion**: if `Λ` (the label of the endpoint as a function of the starting
  label) is holomorphic on a disc of radius `r` around `u` with `|Λ' - 1| ≤ 1/8`, then
  `Λ(u₀) = w` has a unique solution in the disc for `|w - Λ(u)| ≤ 7r/16`, and the solution
  depends holomorphically on `w` (the paper requires `|∂ξ| ≤ 1/2`; the smaller bound `1/8` lets us
  use the inverse function theorem of `HoloInverse.lean`, at the price of the constant `c₃`).
* `lemma_5_3_item2_local`: **item 2 assembled** near a label `u`: if the endpoint
  `(q_end, p_end)(u₀)` of the perturbed solution is holomorphic in the starting label `u₀` and
  `|q_end - q⁰| ≤ η`, `|p_end - p_B| ≤ A`, then the starting label `u₀(u')` with
  `q_end(u₀(u')) = q⁰(u')` is holomorphic, `|u₀(u') - u'| ≤ 2η/|ψ₀(u)|`, and the graph
  `p^u(u') = p_end(u₀(u'))` is holomorphic with `|p^u - p_B| ≤ A + 32Pη/(|ψ₀(u)| r)`, where
  `|p_B| ≤ P` (the last step of the proof of item 2; the derivative of `p_B` is bounded by
  Cauchy's inequality, as in the paper). With `A ≤ C|ε|δ^{-Λ-1}`, `η ≤ C₃|ε|δ^{-Λ}` from (5.19),
  `P ≤ C/δ` and `r` of order `δ` this is estimate (5.16). The analytic dependence on
  `(α, z, ε)` is proved in `Dynamics/EndpointParam.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric
open scoped Real

/-- **The label of the endpoint** (proof of Lemma 5.3, item 2). -/
theorem label_of_endpoint {u₀ Q : ℂ} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hstrip : closedBall u₀ r ⊆ {u : ℂ | |u.im| < π / 2})
    (hψ0 : m ≤ ‖psi0 u₀‖) (hψ : ∀ u ∈ closedBall u₀ r, ‖psi0 u - psi0 u₀‖ ≤ m / 2)
    (hQ : ‖Q - q0C u₀‖ ≤ m * r / 2) :
    ∃ u₁, ‖u₁ - u₀‖ ≤ 2 * ‖Q - q0C u₀‖ / m ∧ q0C u₁ = Q ∧
      ∀ v : ℂ, |v.im| < π / 2 → q0C v = Q → v = u₁ := by
  have hd : ∀ u ∈ closedBall u₀ r, HasDerivAt q0C (psi0 u) u := fun u hu =>
    hasDerivAt_q0C_strip (hstrip hu)
  have hderiv : ∀ u ∈ closedBall u₀ r, deriv q0C u = psi0 u := fun u hu => (hd u hu).deriv
  have hu₀ : u₀ ∈ closedBall u₀ r := mem_closedBall_self hr.le
  obtain ⟨u₁, hu₁, hfu, -⟩ := exists_unique_preimage hr hm
    (fun u hu => (hd u hu).differentiableAt) (by rw [hderiv u₀ hu₀]; exact hψ0)
    (fun u hu => by rw [hderiv u hu, hderiv u₀ hu₀]; exact hψ u hu) hQ
  have hρr : 2 * ‖Q - q0C u₀‖ / m ≤ r := by
    rw [div_le_iff₀ hm]
    linarith
  refine ⟨u₁, ?_, hfu, fun v hv hfv => ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hu₁
    exact hu₁
  · have hu₁s : |u₁.im| < π / 2 := hstrip (closedBall_subset_closedBall hρr hu₁)
    exact q0C_injOn_strip hv hu₁s (hfv.trans hfu.symm)

/-- **The label depends holomorphically on the endpoint**: under the assumptions of
`label_of_endpoint` there is a map `L` from the disc `|Q - q⁰(u₀)| ≤ mr/2` into the strip with
`q⁰(L(Q)) = Q`, `|L(Q) - u₀| ≤ 2|Q - q⁰(u₀)|/m`, holomorphic in the open disc. -/
theorem label_holomorphic {u₀ : ℂ} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hstrip : closedBall u₀ r ⊆ {u : ℂ | |u.im| < π / 2})
    (hψ0 : m ≤ ‖psi0 u₀‖) (hψ : ∀ u ∈ closedBall u₀ r, ‖psi0 u - psi0 u₀‖ ≤ m / 2) :
    ∃ L : ℂ → ℂ, (∀ Q ∈ closedBall (q0C u₀) (m * r / 2),
        ‖L Q - u₀‖ ≤ 2 * ‖Q - q0C u₀‖ / m ∧ q0C (L Q) = Q ∧ |(L Q).im| < π / 2) ∧
      DifferentiableOn ℂ L (ball (q0C u₀) (m * r / 2)) := by
  have hd : ∀ u ∈ closedBall u₀ r, HasDerivAt q0C (psi0 u) u := fun u hu =>
    hasDerivAt_q0C_strip (hstrip hu)
  have hderiv : ∀ u ∈ closedBall u₀ r, deriv q0C u = psi0 u := fun u hu => (hd u hu).deriv
  have hu₀ : u₀ ∈ closedBall u₀ r := mem_closedBall_self hr.le
  obtain ⟨L, hL, -, hLd⟩ := exists_holomorphic_inverse hr hm
    (fun u hu => (hd u hu).differentiableAt) (by rw [hderiv u₀ hu₀]; exact hψ0)
    (fun u hu => by rw [hderiv u hu, hderiv u₀ hu₀]; exact hψ u hu)
  refine ⟨L, fun Q hQ => ?_, hLd⟩
  obtain ⟨h1, h2, -⟩ := hL Q hQ
  have hQ' : ‖Q - q0C u₀‖ ≤ m * r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hQ
  have hρr : 2 * ‖Q - q0C u₀‖ / m ≤ r := by
    rw [div_le_iff₀ hm]
    linarith
  refine ⟨?_, h2, hstrip (closedBall_subset_closedBall hρr h1)⟩
  rw [mem_closedBall, dist_eq_norm] at h1
  exact h1

/-- **The inversion** (proof of Lemma 5.3, item 2): if `Λ` is holomorphic on the disc of radius
`r` around `u` with `|Λ' - 1| ≤ 1/8` there, then for every `w` with `|w - Λ(u)| ≤ 7r/16` the
equation `Λ(u₀) = w` has a unique solution `u₀(w)` in the disc, `|u₀(w) - u| ≤ (16/7)|w - Λ(u)|`,
and `u₀` depends holomorphically on `w` in the open disc. For `w = u` (when
`|Λ(u) - u| ≤ 7r/16`) this is the starting label of the trajectory ending at the label `u`. -/
theorem inversion {Λ : ℂ → ℂ} {u : ℂ} {r : ℝ} (hr : 0 < r)
    (hΛ : ∀ x ∈ closedBall u r, DifferentiableAt ℂ Λ x)
    (hΛ' : ∀ x ∈ closedBall u r, ‖deriv Λ x - 1‖ ≤ 1 / 8) :
    ∃ g : ℂ → ℂ, (∀ w ∈ closedBall (Λ u) (7 / 8 * r / 2),
        g w ∈ closedBall u (2 * ‖w - Λ u‖ / (7 / 8)) ∧ Λ (g w) = w ∧
          ∀ v ∈ closedBall u r, Λ v = w → v = g w) ∧
      DifferentiableOn ℂ g (ball (Λ u) (7 / 8 * r / 2)) := by
  have hu : u ∈ closedBall u r := mem_closedBall_self hr.le
  have hm0 : (7 / 8 : ℝ) ≤ ‖deriv Λ u‖ := by
    have h := hΛ' u hu
    have := norm_sub_norm_le (1 : ℂ) (1 - deriv Λ u)
    rw [show (1 : ℂ) - (1 - deriv Λ u) = deriv Λ u by ring, norm_one,
      norm_sub_rev] at this
    linarith
  have hm1 : ∀ x ∈ closedBall u r, ‖deriv Λ x - deriv Λ u‖ ≤ 7 / 8 / 2 := by
    intro x hx
    have h1 := hΛ' x hx
    have h2 := hΛ' u hu
    calc ‖deriv Λ x - deriv Λ u‖ = ‖(deriv Λ x - 1) - (deriv Λ u - 1)‖ := by ring_nf
      _ ≤ ‖deriv Λ x - 1‖ + ‖deriv Λ u - 1‖ := norm_sub_le _ _
      _ ≤ 7 / 8 / 2 := by linarith
  obtain ⟨g, hg, -, hgd⟩ := exists_holomorphic_inverse hr (by norm_num) hΛ hm0 hm1
  exact ⟨g, hg, hgd⟩

/-- The Cauchy estimate for the derivative on a closed disc inside the domain. -/
theorem norm_deriv_le_of_closedBall {f : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f U) (hx : closedBall x ρ ⊆ U)
    (hC : ∀ z ∈ closedBall x ρ, ‖f z‖ ≤ C) : ‖deriv f x‖ ≤ C / ρ :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hf.diffContOnCl_ball hx)
    fun z hz => hC z (sphere_subset_closedBall hz)

/-- The two-sided Lipschitz bounds for `q⁰` on a disc in the strip where
`|ψ₀ - ψ₀(u)| ≤ |ψ₀(u)|/2`. -/
theorem q0C_two_sided {u : ℂ} {r m : ℝ} (hmu : ‖psi0 u‖ = m)
    (hstrip : closedBall u r ⊆ {x : ℂ | |x.im| < π / 2})
    (hψ : ∀ x ∈ closedBall u r, ‖psi0 x - psi0 u‖ ≤ m / 2) {x y : ℂ}
    (hx : x ∈ closedBall u r) (hy : y ∈ closedBall u r) :
    m / 2 * ‖y - x‖ ≤ ‖q0C y - q0C x‖ ∧ ‖q0C y - q0C x‖ ≤ 3 * m / 2 * ‖y - x‖ := by
  have hd : ∀ z ∈ closedBall u r, HasDerivAt q0C (psi0 z) z := fun z hz =>
    hasDerivAt_q0C_strip (hstrip hz)
  have hψ' : ∀ z ∈ closedBall u r, ‖deriv q0C z - psi0 u‖ ≤ m / 2 := fun z hz => by
    rw [(hd z hz).deriv]
    exact hψ z hz
  have h1 := norm_sub_linear_le (fun z hz => (hd z hz).differentiableAt) hψ' hx hy
  constructor
  · have h2 := norm_sub_norm_le (psi0 u * (y - x)) (q0C y - q0C x)
    rw [norm_sub_rev (psi0 u * (y - x)) (q0C y - q0C x), norm_mul, hmu] at h2
    linarith
  · have h2 := norm_sub_norm_le (q0C y - q0C x) (psi0 u * (y - x))
    rw [norm_mul, hmu] at h2
    linarith

/-- **Lemma 5.3, item 2, assembled near a label `u`** (abstract form): let the endpoint
`(q_end, p_end)` of the perturbed solution be holomorphic in the starting label `u₀` on the disc
`|u₀ - u| < r/4`, with `|q_end - q⁰| ≤ η` and `|p_end - p_B| ≤ A` there, `p_B` holomorphic with
`|p_B| ≤ P`, `|ψ₀ - ψ₀(u)| ≤ |ψ₀(u)|/2` on the disc of radius `r` in the strip, and
`η ≤ |ψ₀(u)| r/256`. Then on the disc `|u' - u| < 3r/64` the starting label `u₀(u')` is
holomorphic, `q_end(u₀(u')) = q⁰(u')`, `|u₀(u') - u'| ≤ 2η/|ψ₀(u)|`, and the graph
`p^u(u') = p_end(u₀(u'))` is holomorphic with `|p^u(u') - p_B(u')| ≤ A + 32Pη/(|ψ₀(u)| r)`. -/
theorem lemma_5_3_item2_local {qe pe pB : ℂ → ℂ} {u : ℂ} {r m η A P : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hmu : ‖psi0 u‖ = m)
    (hstrip : closedBall u r ⊆ {x : ℂ | |x.im| < π / 2})
    (hψ : ∀ x ∈ closedBall u r, ‖psi0 x - psi0 u‖ ≤ m / 2)
    (hqe : DifferentiableOn ℂ qe (ball u (r / 4))) (hpe : DifferentiableOn ℂ pe (ball u (r / 4)))
    (hpB : DifferentiableOn ℂ pB (ball u (r / 4)))
    (hη : ∀ x ∈ ball u (r / 4), ‖qe x - q0C x‖ ≤ η) (hηs : η ≤ m * r / 256)
    (hA : ∀ x ∈ ball u (r / 4), ‖pe x - pB x‖ ≤ A) (hP : ∀ x ∈ ball u (r / 4), ‖pB x‖ ≤ P) :
    ∃ U₀ : ℂ → ℂ, DifferentiableOn ℂ U₀ (ball u (3 * r / 64)) ∧
      DifferentiableOn ℂ (fun u' => pe (U₀ u')) (ball u (3 * r / 64)) ∧
      ∀ u' ∈ ball u (3 * r / 64), qe (U₀ u') = q0C u' ∧ ‖U₀ u' - u'‖ ≤ 2 * η / m ∧
        ‖pe (U₀ u') - pB u'‖ ≤ A + 32 * P * η / (m * r) := by
  have hr4 : 0 < r / 4 := by positivity
  have hmr : 0 < m * r := mul_pos hm hr
  have hu : u ∈ closedBall u r := mem_closedBall_self hr.le
  have hsmall : ∀ x ∈ ball u (r / 4), x ∈ closedBall u r := fun x hx =>
    ball_subset_closedBall (ball_subset_ball (by linarith) hx)
  have hd : ∀ x ∈ closedBall u r, HasDerivAt q0C (psi0 x) x := fun x hx =>
    hasDerivAt_q0C_strip (hstrip hx)
  -- the holomorphic inverse `L` of `q⁰` near `q⁰(u)`
  obtain ⟨L, hL, -, hLd⟩ := exists_holomorphic_inverse hr hm
    (fun x hx => (hd x hx).differentiableAt) (le_of_eq (by rw [(hd u hu).deriv, hmu]))
    (fun x hx => by rw [(hd x hx).deriv, (hd u hu).deriv]; exact hψ x hx)
  -- `q_end` maps the disc of radius `r/4` into the domain of `L`
  have hmaps : ∀ x ∈ ball u (r / 4), qe x ∈ ball (q0C u) (m * r / 2) := by
    intro x hx
    have h1 := (q0C_two_sided hmu hstrip hψ hu (hsmall x hx)).2
    have h2 := hη x hx
    have h3 : ‖x - u‖ < r / 4 := by rwa [mem_ball, dist_eq_norm] at hx
    have h4 := mul_lt_mul_of_pos_left h3 hm
    rw [mem_ball, dist_eq_norm]
    calc ‖qe x - q0C u‖ ≤ ‖qe x - q0C x‖ + ‖q0C x - q0C u‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < m * r / 2 := by linarith
  -- the label of the endpoint `Λ(u₀) = L(q_end(u₀))`
  have hΛd : DifferentiableOn ℂ (fun x => L (qe x)) (ball u (r / 4)) :=
    hLd.comp hqe fun x hx => hmaps x hx
  have hΛ : ∀ x ∈ ball u (r / 4), q0C (L (qe x)) = qe x ∧ L (qe x) ∈ closedBall u r := by
    intro x hx
    have hq := ball_subset_closedBall (hmaps x hx)
    obtain ⟨h1, h2, -⟩ := hL (qe x) hq
    refine ⟨h2, closedBall_subset_closedBall ?_ h1⟩
    have h3 := mem_closedBall.mp hq
    rw [dist_eq_norm] at h3
    rw [div_le_iff₀ hm]
    linarith
  have hΛclose : ∀ x ∈ ball u (r / 4), ‖L (qe x) - x‖ ≤ 2 * η / m := by
    intro x hx
    obtain ⟨h1, h2⟩ := hΛ x hx
    have h3 := (q0C_two_sided hmu hstrip hψ (hsmall x hx) h2).1
    rw [h1] at h3
    have h4 := hη x hx
    rw [le_div_iff₀ hm]
    linarith
  -- the closed disc of radius `r/16` around a point of the disc of radius `r/8`
  have hsub : ∀ x ∈ closedBall u (r / 8), closedBall x (r / 16) ⊆ ball u (r / 4) := by
    intro x hx y hy
    rw [mem_closedBall] at hx hy
    rw [mem_ball]
    calc dist y u ≤ dist y x + dist x u := dist_triangle _ _ _
      _ < r / 4 := by linarith
  -- `|Λ' - 1| ≤ 1/8` by Cauchy's inequality
  have hΛ' : ∀ x ∈ closedBall u (r / 8), ‖deriv (fun y => L (qe y)) x - 1‖ ≤ 1 / 8 := by
    intro x hx
    have hxb : x ∈ ball u (r / 4) := hsub x hx (mem_closedBall_self (by positivity))
    have hdx : DifferentiableAt ℂ (fun y => L (qe y)) x :=
      hΛd.differentiableAt (isOpen_ball.mem_nhds hxb)
    have hg : DifferentiableOn ℂ (fun y => L (qe y) - y) (ball u (r / 4)) :=
      hΛd.sub differentiableOn_id
    have hC := norm_deriv_le_of_closedBall (by positivity : (0 : ℝ) < r / 16) hg (hsub x hx)
      fun z hz => hΛclose z (hsub x hx hz)
    have hde : deriv (fun y => L (qe y) - y) x = deriv (fun y => L (qe y)) x - 1 :=
      (hdx.hasDerivAt.sub (hasDerivAt_id x)).deriv
    rw [hde] at hC
    refine hC.trans ?_
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  -- the inversion
  obtain ⟨g, hg, hgd⟩ := inversion (Λ := fun y => L (qe y)) (u := u) (r := r / 8)
    (by positivity)
    (fun x hx => hΛd.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball
      (by linarith) hx))) hΛ'
  have hΛu : ‖L (qe u) - u‖ ≤ r / 128 := by
    have h := hΛclose u (mem_ball_self hr4)
    refine h.trans ?_
    rw [div_le_iff₀ hm]
    linarith
  have hin : ∀ u' ∈ ball u (3 * r / 64), u' ∈ ball (L (qe u)) (7 / 8 * (r / 8) / 2) := by
    intro u' hu'
    rw [mem_ball, dist_eq_norm] at hu' ⊢
    calc ‖u' - L (qe u)‖ ≤ ‖u' - u‖ + ‖u - L (qe u)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 7 / 8 * (r / 8) / 2 := by
          rw [norm_sub_rev u]
          linarith
  have hgin : ∀ u' ∈ ball u (3 * r / 64), g u' ∈ closedBall u (r / 8) ∧ L (qe (g u')) = u' := by
    intro u' hu'
    have hw := ball_subset_closedBall (hin u' hu')
    obtain ⟨h1, h2, -⟩ := hg u' hw
    refine ⟨closedBall_subset_closedBall ?_ h1, h2⟩
    have h3 := mem_closedBall.mp hw
    rw [dist_eq_norm] at h3
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 8)]
    linarith
  have hgb : ∀ u' ∈ ball u (3 * r / 64), g u' ∈ ball u (r / 4) := fun u' hu' =>
    closedBall_subset_ball (by linarith) (hgin u' hu').1
  refine ⟨g, hgd.mono fun u' hu' => hin u' hu', hpe.comp (hgd.mono fun u' hu' => hin u' hu')
    fun u' hu' => hgb u' hu', fun u' hu' => ⟨?_, ?_, ?_⟩⟩
  · have h := (hΛ (g u') (hgb u' hu')).1
    rw [(hgin u' hu').2] at h
    exact h.symm
  · have h := hΛclose (g u') (hgb u' hu')
    rw [(hgin u' hu').2, norm_sub_rev] at h
    exact h
  · -- the bound for `p^u`
    have h1 := hA (g u') (hgb u' hu')
    have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP u (mem_ball_self hr4))
    have hcl : ∀ x ∈ closedBall u (r / 8), DifferentiableAt ℂ pB x := fun x hx =>
      hpB.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hx))
    have hbd : ∀ x ∈ closedBall u (r / 8), ‖deriv pB x‖ ≤ P / (r / 16) := fun x hx =>
      norm_deriv_le_of_closedBall (by positivity) hpB (hsub x hx) fun z hz => hP z (hsub x hx hz)
    have hu'c : u' ∈ closedBall u (r / 8) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hu')
    have h2 := (convex_closedBall u (r / 8)).norm_image_sub_le_of_norm_deriv_le hcl hbd hu'c
      (hgin u' hu').1
    have h3 := hΛclose (g u') (hgb u' hu')
    rw [(hgin u' hu').2, norm_sub_rev] at h3
    have h4 : P / (r / 16) * ‖g u' - u'‖ ≤ P / (r / 16) * (2 * η / m) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc ‖pe (g u') - pB u'‖ ≤ ‖pe (g u') - pB (g u')‖ + ‖pB (g u') - pB u'‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A + P / (r / 16) * (2 * η / m) := by linarith
      _ = A + 32 * P * η / (m * r) := by ring

end Separatrix.Dynamics
