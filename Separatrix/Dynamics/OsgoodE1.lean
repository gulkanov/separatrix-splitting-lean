module

public import Separatrix.Dynamics.Osgood
public import Separatrix.Dynamics.AppendixAG

/-!
# Osgood's lemma on the domain of Proposition (E1)

The field `E1Sol.analytic` asks for joint analyticity of `T(u, θ, z)` on
`(D_loc ∪ D_out) × 𝕋_σ × B(0, R₀ + 1)`. By Osgood's lemma (`osgood3`) it suffices that `T` is
continuous there and holomorphic in each of `u`, `θ`, `z` separately
(`E1_analytic_of_separately`), or bounded and holomorphic in each variable separately
(`E1_analytic_of_bounded`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex Metric Separatrix.Laplace

theorem isOpen_E1_domain (R₀ σ ϱ₁ ϱ₂ κ₁ h : ℝ) :
    IsOpen ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) :=
  isOpen_D.prod ((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod
    isOpen_ball)

/-- **Joint analyticity required by `E1Sol` from separate holomorphy.** A function `T(u, θ, z)`
continuous on `(D_loc ∪ D_out) × 𝕋_σ × B(0, R₀ + 1)` and holomorphic in each of `u`, `θ`, `z`
separately satisfies the field `E1Sol.analytic`. -/
theorem E1_analytic_of_separately {T : ℂ → ℂ → ℂ → ℂ} {R₀ σ ϱ₁ ϱ₂ κ₁ h : ℝ}
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)))
    (hu : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      DifferentiableAt ℂ (fun u' => T u' θ z) u)
    (hθ : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      DifferentiableAt ℂ (fun θ' => T u θ' z) θ)
    (hz : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      DifferentiableAt ℂ (fun z' => T u θ z') z) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) :=
  osgood3 (isOpen_E1_domain R₀ σ ϱ₁ ϱ₂ κ₁ h) hc
    (fun p hp => hu p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    (fun p hp => hθ p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    (fun p hp => hz p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)

/-- **Joint analyticity required by `E1Sol` for a bounded `T`**: a bounded function `T(u, θ, z)`
on `(D_loc ∪ D_out) × 𝕋_σ × B(0, R₀ + 1)`, holomorphic in each of `u`, `θ`, `z` separately,
satisfies the field `E1Sol.analytic`. -/
theorem E1_analytic_of_bounded {T : ℂ → ℂ → ℂ → ℂ} {R₀ σ ϱ₁ ϱ₂ κ₁ h M : ℝ}
    (hM : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      ‖T u θ z‖ ≤ M)
    (hu : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      DifferentiableAt ℂ (fun u' => T u' θ z) u)
    (hθ : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      DifferentiableAt ℂ (fun θ' => T u θ' z) θ)
    (hz : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      DifferentiableAt ℂ (fun z' => T u θ z') z) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) :=
  osgood3_of_bounded (isOpen_E1_domain R₀ σ ϱ₁ ϱ₂ κ₁ h)
    (fun p hp => hM p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    (fun p hp => hu p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    (fun p hp => hθ p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    (fun p hp => hz p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)

end Separatrix.Dynamics
