module

public import Separatrix.Dynamics.GenFun
public import Separatrix.Dynamics.Reversibility

/-!
# Lemma 6.1, items 2 and 3: the derivatives in the label

* `lemma_6_1_item2_u`: **`∂_u T^u = ψ₀ p^u`** (item 2): the first variation formula (6.6) for the
  derivative in the label, where `K` does not depend on `u` (no integral term) and the boundary
  term is `p(0) ∂_u q(0) = p^u ψ₀(u)`, since `q(0) = q⁰(u)`.
* `hasDerivAt_Ts`: **`∂_u T^s = ψ₀ p^s`** (item 3): for `T^s(u) = -T^u(-u)` (with the phases
  `α`, `-α`) and `p^s(u) = p^u(-u)` (formula (5.10)), since `ψ₀` is even.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology MeasureTheory

/-- **Lemma 6.1, item 2, the derivative in the label**: under the assumptions of
`first_variation` with no integral term (`K` does not depend on `u`) and the boundary term
`J(0) = p(0) ∂_u q(0) = ψ₀(u₀) p^u`, the derivative of `T^u` in `u` is `ψ₀ p^u`. -/
theorem lemma_6_1_item2_u {F F' : ℂ → ℝ → ℂ} {J J' : ℝ → ℂ} {bound : ℝ → ℝ} {u₀ pu : ℂ}
    {ε : ℝ} (hε : 0 < ε)
    (hFm : ∀ᶠ ζ in 𝓝 u₀, AEStronglyMeasurable (F ζ) (volume.restrict (Iic 0)))
    (hFi : IntegrableOn (F u₀) (Iic 0))
    (hF'm : AEStronglyMeasurable (F' u₀) (volume.restrict (Iic 0)))
    (hbound : ∀ t ≤ 0, ∀ ζ ∈ Metric.ball u₀ ε, ‖F' ζ t‖ ≤ bound t)
    (hbi : IntegrableOn bound (Iic 0))
    (hderiv : ∀ t ≤ 0, ∀ ζ ∈ Metric.ball u₀ ε, HasDerivAt (fun ζ => F ζ t) (F' ζ t) ζ)
    (hsplit : ∀ t ≤ 0, F' u₀ t = J' t)
    (hJ : ∀ t ≤ 0, HasDerivAt J (J' t) t) (hJ'i : IntegrableOn J' (Iic 0))
    (hJlim : Tendsto J atBot (𝓝 0)) (hJ0 : J 0 = psi0 u₀ * pu) :
    HasDerivAt (fun u => ∫ t in Iic (0 : ℝ), F u t) (psi0 u₀ * pu) u₀ := by
  have h := first_variation (G := fun _ => 0) hε hFm hFi hF'm hbound hbi hderiv
    (fun t ht => by rw [hsplit t ht, add_zero]) hJ hJ'i hJlim integrableOn_zero
  rw [integral_zero, add_zero, hJ0] at h
  exact h

/-- **Lemma 6.1, item 3, `∂_u T^s = ψ₀ p^s`**: if `T^u` has the derivative `ψ₀ p^u` at `-u`, then
`T^s(v) = -T^u(-v)` has the derivative `ψ₀(u) p^u(-u) = ψ₀(u) p^s(u)` at `u`. -/
theorem hasDerivAt_Ts {Tu pu : ℂ → ℂ} {u : ℂ}
    (h : HasDerivAt Tu (psi0 (-u) * pu (-u)) (-u)) :
    HasDerivAt (fun v => -Tu (-v)) (psi0 u * pu (-u)) u := by
  have h2 := (h.comp u (hasDerivAt_neg u)).neg
  rw [psi0_neg] at h2
  exact h2.congr_deriv (by ring)

end Separatrix.Dynamics
