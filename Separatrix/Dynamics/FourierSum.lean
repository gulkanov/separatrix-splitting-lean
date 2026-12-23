module

public import Separatrix.Dynamics.NormsProps
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Series of holomorphic functions over `ℤ`: termwise derivatives and the Cauchy product

Two general facts for the assembly of the Fourier modes of Section A.7 into functions
of `(u, θ)`.

* `hasDerivAt_tsum_of_bound`: **termwise differentiation**: if `F_k` are holomorphic on an open
  set `U` with `F_k' = G_k` and `|F_k| ≤ b_k` there, `Σ b_k < ∞`, then
  `(Σ_k F_k)' = Σ_k G_k` on `U` (Weierstrass); `summable_deriv_of_bound`: the series `Σ_k G_k`
  converges.
* `tsum_mul_tsum_int`: **the Cauchy product over `ℤ`**: for absolutely summable `a, b`,
  `(Σ_k a_k)(Σ_k b_k) = Σ_k Σ_l a_l b_{k-l}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex Filter Topology

/-- **Termwise differentiation of a series of holomorphic functions** bounded on an open set by a
summable sequence. -/
theorem hasDerivAt_tsum_of_bound {U : Set ℂ} (hU : IsOpen U) {F G : ℤ → ℂ → ℂ} {b : ℤ → ℝ}
    (hb : Summable b) (hF : ∀ k, ∀ x ∈ U, HasDerivAt (F k) (G k x) x)
    (hFb : ∀ k, ∀ x ∈ U, ‖F k x‖ ≤ b k) {x : ℂ} (hx : x ∈ U) :
    HasDerivAt (fun y => ∑' k, F k y) (∑' k, G k x) x := by
  have hd : ∀ k, DifferentiableOn ℂ (F k) U := fun k y hy =>
    (hF k y hy).differentiableAt.differentiableWithinAt
  have hsum : DifferentiableOn ℂ (fun y => ∑' k, F k y) U :=
    differentiableOn_tsum_of_summable_norm hb hd hU hFb
  have h1 := hasSum_deriv_of_summable_norm hb hd hU hFb hx
  have h2 : (fun k => deriv (F k) x) = fun k => G k x := funext fun k => (hF k x hx).deriv
  rw [h2] at h1
  rw [h1.tsum_eq]
  exact (hsum.differentiableAt (hU.mem_nhds hx)).hasDerivAt

/-- The series of the derivatives converges under the conditions of `hasDerivAt_tsum_of_bound`. -/
theorem summable_deriv_of_bound {U : Set ℂ} (hU : IsOpen U) {F G : ℤ → ℂ → ℂ} {b : ℤ → ℝ}
    (hb : Summable b) (hF : ∀ k, ∀ x ∈ U, HasDerivAt (F k) (G k x) x)
    (hFb : ∀ k, ∀ x ∈ U, ‖F k x‖ ≤ b k) {x : ℂ} (hx : x ∈ U) :
    Summable fun k => G k x := by
  have hd : ∀ k, DifferentiableOn ℂ (F k) U := fun k y hy =>
    (hF k y hy).differentiableAt.differentiableWithinAt
  have h1 := hasSum_deriv_of_summable_norm hb hd hU hFb hx
  have h2 : (fun k => deriv (F k) x) = fun k => G k x := funext fun k => (hF k x hx).deriv
  rw [h2] at h1
  exact h1.summable

/-- **The Cauchy product over `ℤ`**: for absolutely summable `a, b`,
`(Σ_k a_k)(Σ_k b_k) = Σ_k Σ_l a_l b_{k-l}`. -/
theorem tsum_mul_tsum_int {a b : ℤ → ℂ} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) :
    (∑' k, a k) * (∑' k, b k) = ∑' k, ∑' l, a l * b (k - l) := by
  rw [tsum_mul_tsum_of_summable_norm ha hb]
  have hP : Summable fun p : ℤ × ℤ => a p.1 * b p.2 :=
    (summable_mul_of_summable_norm ha hb)
  have hG : Summable ((fun p : ℤ × ℤ => a p.1 * b p.2) ∘ convEquiv1) :=
    (convEquiv1.summable_iff).mpr hP
  have e : ∑' p : ℤ × ℤ, a p.1 * b p.2
      = ∑' p : ℤ × ℤ, ((fun p : ℤ × ℤ => a p.1 * b p.2) ∘ convEquiv1) p :=
    (convEquiv1.tsum_eq (fun p : ℤ × ℤ => a p.1 * b p.2)).symm
  rw [e, hG.tsum_prod]
  rfl

end Separatrix.Dynamics
