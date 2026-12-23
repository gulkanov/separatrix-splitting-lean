module

public import Separatrix.Dynamics.OsgoodE1
public import Separatrix.Dynamics.OsgoodN

/-!
# Osgood's lemma for a product of two spaces

* `osgood2_of_bounded`: two complex variables.
* `osgood_prod`: a locally bounded function on an open subset of `E₁ × E₂` that is holomorphic along
  the lines in each of the two factors is analytic. It is used for functions of `(u, α)` and of the
  amplitudes `(z, ε)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric Complex

/-- A bounded function holomorphic in each of two variables is analytic (Osgood's lemma). -/
theorem osgood2_of_bounded {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) {B : ℝ}
    (hB : ∀ p ∈ U, ‖f p‖ ≤ B) (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun ξ => f (ξ, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun η => f (p.1, η)) p.2) : AnalyticOnNhd ℂ f U := by
  have hπc : Continuous fun p : ℂ × ℂ × ℂ => ((p.1, p.2.1) : ℂ × ℂ) := by fun_prop
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => f (p.1, p.2.1))
      ((fun p : ℂ × ℂ × ℂ => ((p.1, p.2.1) : ℂ × ℂ)) ⁻¹' U) :=
    osgood3_of_bounded (hU.preimage hπc) (fun p hp => hB _ hp) (fun p hp => h1 _ hp)
      (fun p hp => h2 _ hp) (fun p _ => differentiableAt_const (f (p.1, p.2.1)))
  intro p hp
  exact AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => f (p.1, p.2.1))
    (f := fun p : ℂ × ℂ => ((p.1, p.2, 0) : ℂ × ℂ × ℂ)) (x := p) (hF (p.1, p.2, 0) hp)
    (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))

/-- **Osgood's lemma for a product**: a locally bounded function on an open subset of `E₁ × E₂`,
holomorphic along the complex lines in `E₁` and along the complex lines in `E₂`, is analytic. -/
theorem osgood_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [FiniteDimensional ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {U : Set (E₁ × E₂)} {f : E₁ × E₂ → ℂ} (hU : IsOpen U)
    (hb : ∀ x ∈ U, ∃ B, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B)
    (h1 : ∀ p ∈ U, ∀ v : E₁, DifferentiableAt ℂ (fun ζ : ℂ => f (p.1 + ζ • v, p.2)) 0)
    (h2 : ∀ p ∈ U, ∀ v : E₂, DifferentiableAt ℂ (fun ζ : ℂ => f (p.1, p.2 + ζ • v)) 0) :
    AnalyticOnNhd ℂ f U := by
  refine osgood_lines_bounded hU hb fun p hp v => ?_
  obtain ⟨L, hL⟩ : ∃ L : ℂ × ℂ → E₁ × E₂, L = fun ζ => (p.1 + ζ.1 • v.1, p.2 + ζ.2 • v.2) :=
    ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hL]
    fun_prop
  have hL0 : L 0 = p := by
    rw [hL]
    simp
  obtain ⟨B, hB⟩ := hb p hp
  obtain ⟨V, hVB, hVo, hpV⟩ := _root_.eventually_nhds_iff.mp (hB.and (hU.mem_nhds hp))
  have hW : IsOpen (L ⁻¹' V) := hVo.preimage hLc
  have h0 : (0 : ℂ × ℂ) ∈ L ⁻¹' V := by
    change L 0 ∈ V
    rw [hL0]
    exact hpV
  have han : AnalyticOnNhd ℂ (fun ζ => f (L ζ)) (L ⁻¹' V) := by
    refine osgood2_of_bounded hW (B := B) (fun ζ hζ => (hVB _ hζ).1) (fun ζ hζ => ?_)
      fun ζ hζ => ?_
    · have h3 := h1 (L ζ) (hVB _ hζ).2 v.1
      have h4 : (fun ξ : ℂ => f (L (ξ, ζ.2)))
          = fun ξ : ℂ => (fun η : ℂ => f ((L ζ).1 + η • v.1, (L ζ).2)) (ξ - ζ.1) := by
        funext ξ
        rw [hL]
        simp only
        congr 2
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [h4]
      refine DifferentiableAt.comp (g := fun η : ℂ => f ((L ζ).1 + η • v.1, (L ζ).2)) ζ.1 ?_
        (by fun_prop)
      rw [sub_self]
      exact h3
    · have h3 := h2 (L ζ) (hVB _ hζ).2 v.2
      have h4 : (fun ξ : ℂ => f (L (ζ.1, ξ)))
          = fun ξ : ℂ => (fun η : ℂ => f ((L ζ).1, (L ζ).2 + η • v.2)) (ξ - ζ.2) := by
        funext ξ
        rw [hL]
        simp only
        congr 2
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [h4]
      refine DifferentiableAt.comp (g := fun η : ℂ => f ((L ζ).1, (L ζ).2 + η • v.2)) ζ.2 ?_
        (by fun_prop)
      rw [sub_self]
      exact h3
  have h5 : DifferentiableAt ℂ (fun ζ : ℂ => (fun ζ : ℂ × ℂ => f (L ζ)) (ζ, ζ)) 0 := by
    refine DifferentiableAt.comp (g := fun ζ : ℂ × ℂ => f (L ζ)) (f := fun ζ : ℂ => (ζ, ζ)) 0 ?_
      (by fun_prop)
    exact (han 0 h0).differentiableAt
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
  rw [hL]
  simp only
  congr 1

end Separatrix.Dynamics
