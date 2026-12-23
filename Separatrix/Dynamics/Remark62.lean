module

public import Separatrix.Dynamics.GraphFlow

/-!
# Remark 6.2: the two functions `T^u` differ by a constant

The paper, Remark 6.2: "If there is no weak perturbation
(`V = 0`) ... the derivative `∂_u T^u` of the function (6.1) coincides with the derivative of the
function `T^u` from (E1), and by equations (3.5) and (6.4) the derivatives in `θ` coincide as
well. Hence these two functions differ by a constant."

* `fderiv_eq_of_partials`: a `ℂ`-linear map on `ℂ × ℂ` is determined by its values at `(1, 0)`
  and `(0, 1)`, so functions with equal partial derivatives have equal derivatives.
* `remark_6_2`: **two functions of `(u, θ)` on a connected open set with the same derivative in
  `u`, both satisfying the Hamilton–Jacobi equation
  `(1/h) ∂_θ T + (∂_u T)²/(2ψ₀²) - K(θ) ψ₀²/2 = 0`, differ by a constant.**
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set

/-- A `ℂ`-linear map on `ℂ × ℂ` is determined by its values at `(1, 0)` and `(0, 1)`. -/
theorem clm_prod_apply (L : ℂ × ℂ →L[ℂ] ℂ) (v : ℂ × ℂ) :
    L v = v.1 * L ((1 : ℂ), (0 : ℂ)) + v.2 * L ((0 : ℂ), (1 : ℂ)) := by
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Functions with equal partial derivatives have equal derivatives. -/
theorem fderiv_eq_of_partials {T₁ T₂ : ℂ × ℂ → ℂ} {x : ℂ × ℂ}
    (hu : partU T₁ x = partU T₂ x) (hθ : partTh T₁ x = partTh T₂ x) :
    fderiv ℂ T₁ x = fderiv ℂ T₂ x := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [clm_prod_apply (fderiv ℂ T₁ x) v, clm_prod_apply (fderiv ℂ T₂ x) v]
  have h1 : fderiv ℂ T₁ x ((1 : ℂ), (0 : ℂ)) = fderiv ℂ T₂ x ((1 : ℂ), (0 : ℂ)) := hu
  have h2 : fderiv ℂ T₁ x ((0 : ℂ), (1 : ℂ)) = fderiv ℂ T₂ x ((0 : ℂ), (1 : ℂ)) := hθ
  rw [h1, h2]

/-- **Remark 6.2**: two functions of `(u, θ)`, holomorphic on a connected open set `Ω`, with the
same derivative in `u` (both equal `ψ₀ p^u_B` when `V = 0`), each satisfying the Hamilton–Jacobi
equation `(1/h) ∂_θ T + (∂_u T)²/(2ψ₀²) - K(θ) ψ₀²/2 = 0` (equation (3.5) for the function of (E1)
and equation (6.4) for the function (6.1), where `ω·∂_α = (1/h) ∂_θ` on functions of `θ`), differ
by a constant on `Ω`. -/
theorem remark_6_2 {T₁ T₂ : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {K : ℂ → ℂ} {h : ℂ} (hh : h ≠ 0)
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hT₁ : DifferentiableOn ℂ T₁ Ω) (hT₂ : DifferentiableOn ℂ T₂ Ω)
    (hu : ∀ x ∈ Ω, partU T₁ x = partU T₂ x)
    (hj₁ : ∀ x ∈ Ω, partTh T₁ x / h + partU T₁ x ^ 2 / (2 * psi0 x.1 ^ 2)
      - K x.2 * psi0 x.1 ^ 2 / 2 = 0)
    (hj₂ : ∀ x ∈ Ω, partTh T₂ x / h + partU T₂ x ^ 2 / (2 * psi0 x.1 ^ 2)
      - K x.2 * psi0 x.1 ^ 2 / 2 = 0) :
    ∃ c, ∀ x ∈ Ω, T₁ x = T₂ x + c := by
  have hθ : ∀ x ∈ Ω, partTh T₁ x = partTh T₂ x := by
    intro x hx
    have h1 := hj₁ x hx
    have h2 := hj₂ x hx
    rw [hu x hx] at h1
    have h3 : (partTh T₁ x - partTh T₂ x) / h = 0 := by linear_combination h1 - h2
    rcases div_eq_zero_iff.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exact absurd h4 hh
  obtain ⟨c, hc⟩ := hΩ.exists_eq_add_of_fderiv_eq hΩc hT₁ hT₂ fun x hx =>
    fderiv_eq_of_partials (hu x hx) (hθ x hx)
  exact ⟨c, fun x hx => hc hx⟩

end Separatrix.Dynamics
