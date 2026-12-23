module

public import Separatrix.Dynamics.Uniqueness
public import Separatrix.Dynamics.SeparatrixC

/-!
# Lemma 6.4, steps 2 and 3: the graphs and the generating functions of two decompositions

The paper, proof of Lemma 6.4.

Step 2: the perturbed solution `γ` of the first construction with endpoint
`(q⁰(u), p^u_{(1)}(u, α))` passes at `t = -t_*` through a point of the local graph of the second
decomposition (Step 1, formula (6.9)), namely the starting point of the solution of the second
construction with some label `u₀'` (the inversion of the label map `Υ`). "By the uniqueness of
the solution of the Cauchy problem for equation (A), it coincides with `γ` on `[-t_*, 0]`", so
`q_end⁽²⁾(u₀') = q⁰(u)`, and by the uniqueness of the label in the second construction
`u₀' = u₀⁽²⁾(u, α)`, whence `p^u_{(2)}(u, α) = p^u_{(1)}(u, α)` (formula (6.8)).

Step 3: `T^u` is the integral of `p²/2 + K(1 - cos q)` along the solution of (A) on `(-∞, 0]` with
the endpoint `(q⁰(u), p^u)`; it is determined by `K` and the graph.

* `lemma_6_4_step2`: **formula (6.8)** in abstract form: the solutions of the second construction
  are a family `Y(x, ·)` of solutions of (A) on `[-t_*, 0]`, the label `u₀⁽²⁾` is the unique label
  in a set `D` whose endpoint lies over `q⁰(u)`, and `Y(u₀', -t_*) = γ(-t_*)` for some `u₀' ∈ D`.
* `lemma_6_4_step3`: **two solutions of (A) on `(-∞, 0]` with the same endpoint coincide**, and
  so do the integrals `T^u` along them.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric MeasureTheory

/-- **Lemma 6.4, step 2 (formula (6.8))**, in abstract form: let `γ` solve equation (A) on
`[-t_*, 0]` with `q(0) = q⁰(u)`, let `Y(x, ·)`, `x ∈ D`, be the solutions of (A) of the second
construction, all bounded by `R`, with `Y(u₀', -t_*) = γ(-t_*)` for some `u₀' ∈ D`, and let `u₀⁽²⁾`
be the only label in `D` whose endpoint lies over `q⁰(u)`. Then the second graph at `u` equals
the first one: `p(Y(u₀⁽²⁾, 0)) = p(γ(0))`. -/
theorem lemma_6_4_step2 {γ : ℝ → ℂ × ℂ} {Y : ℂ → ℝ → ℂ × ℂ} {K : ℝ → ℂ} {tS R κ : ℝ}
    {u u₀' u₀₂ : ℂ} {D : Set ℂ} (htS : 0 ≤ tS) (hκ : ∀ t, ‖K t‖ ≤ κ)
    (hγc : ContinuousOn γ (Icc (-tS) 0))
    (hγd : ∀ t ∈ Ico (-tS) 0,
      HasDerivWithinAt γ ((γ t).2, K t * Complex.sin (γ t).1) (Ici t) t)
    (hγR : ∀ t ∈ Ico (-tS) 0, ‖γ t‖ ≤ R) (hγ0 : (γ 0).1 = q0C u)
    (hYc : ∀ x ∈ D, ContinuousOn (Y x) (Icc (-tS) 0))
    (hYd : ∀ x ∈ D, ∀ t ∈ Ico (-tS) 0,
      HasDerivWithinAt (Y x) ((Y x t).2, K t * Complex.sin (Y x t).1) (Ici t) t)
    (hYR : ∀ x ∈ D, ∀ t ∈ Ico (-tS) 0, ‖Y x t‖ ≤ R)
    (hu₀' : u₀' ∈ D) (hstart : Y u₀' (-tS) = γ (-tS))
    (huniq : ∀ x ∈ D, (Y x 0).1 = q0C u → x = u₀₂) :
    (Y u₀₂ 0).2 = (γ 0).2 := by
  have heq := pendulum_unique hκ (hYc u₀' hu₀') hγc (hYd u₀' hu₀') hγd (hYR u₀' hu₀') hγR hstart
  have h0 : Y u₀' 0 = γ 0 := heq ⟨by linarith, le_rfl⟩
  have hu : u₀' = u₀₂ := huniq u₀' hu₀' (by rw [h0, hγ0])
  rw [← hu, h0]

/-- **Lemma 6.4, step 3**: two solutions of equation (A) on `(-∞, 0]` (continuous on `(-∞, 0]`,
with the derivative of (A) at every `t ≤ 0`) with the same endpoint coincide, and so do the
integrals `T^u = ∫_{-∞}^0 (p²/2 + K(1 - cos q)) dt` along them. -/
theorem lemma_6_4_step3 {γ₁ γ₂ : ℝ → ℂ × ℂ} {K : ℝ → ℂ} {κ : ℝ} (hκ : ∀ t, ‖K t‖ ≤ κ)
    (h₁c : ContinuousOn γ₁ (Iic 0)) (h₂c : ContinuousOn γ₂ (Iic 0))
    (h₁d : ∀ t ≤ 0, HasDerivAt γ₁ ((γ₁ t).2, K t * Complex.sin (γ₁ t).1) t)
    (h₂d : ∀ t ≤ 0, HasDerivAt γ₂ ((γ₂ t).2, K t * Complex.sin (γ₂ t).1) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    (∀ t ≤ 0, γ₁ t = γ₂ t) ∧
      ∫ t in Iic (0 : ℝ), ((γ₁ t).2 ^ 2 / 2 + K t * (1 - Complex.cos (γ₁ t).1))
        = ∫ t in Iic (0 : ℝ), ((γ₂ t).2 ^ 2 / 2 + K t * (1 - Complex.cos (γ₂ t).1)) := by
  have heq : ∀ t ≤ 0, γ₁ t = γ₂ t := by
    intro t ht
    have hsub : Icc t 0 ⊆ Iic 0 := fun s hs => hs.2
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (h₁c.mono hsub)
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (h₂c.mono hsub)
    have h := pendulum_unique_left (a := t) (b := 0) (R := max R₁ R₂) hκ (h₁c.mono hsub)
      (h₂c.mono hsub) (fun s hs => (h₁d s hs.2).hasDerivWithinAt)
      (fun s hs => (h₂d s hs.2).hasDerivWithinAt)
      (fun s hs => (hR₁ s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
      (fun s hs => (hR₂ s (Ioc_subset_Icc_self hs)).trans (le_max_right _ _)) h0
    exact h ⟨le_rfl, ht⟩
  refine ⟨heq, setIntegral_congr_fun measurableSet_Iic fun t ht => ?_⟩
  rw [heq t ht]

end Separatrix.Dynamics
