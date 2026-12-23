module

public import Separatrix.Dynamics.Main
public import Separatrix.Dynamics.PaperLemma73Final

/-!
# The statements with the constants of the paper

The theorems of this project hold with better constants than those of the paper (`c₀ = 4` instead
of `148`, `P = 2` instead of `98` in Propositions 2.1 and 2.2, `|ε| ≤ h³` instead of `h^{98}` in
Lemma 7.3). Here the statements are repeated with the constants of the paper; each of them follows
at once.

* `Main.theorem_1_paper`: **Theorem 1** with `c₀ = 148`.
* `Main.prop_2_1_paper`, `Main.prop_2_2_paper`: **Propositions 2.1 and 2.2** with `P = 98`, for
  complex `τ` and `s`, `r`.
* `Main.lemma_7_3_paper`: the bound `|F| ≤ C₆ h^{-2} e^{-Na/h}` of Lemma 7.3 for `|ε| ≤ h^{98}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- `P = Λ + 5`, `Λ = 2C_S + 1`, `C_S = 46` (Remark 10.2). -/
def PPaper : ℕ := 98

theorem PPaper_eq : PPaper = LamP + 5 := by
  unfold PPaper LamP
  norm_num

/-- **Theorem 1 with the constant of the paper**, `c₀ = (3P + 2)/2 = 148`. -/
theorem theorem_1_paper : Theorem1Statement (((3 * PPaper + 2 : ℕ) : ℝ) / 2) ∧
    ((3 * PPaper + 2 : ℕ) : ℝ) / 2 = 148 := by
  have h : ((3 * PPaper + 2 : ℕ) : ℝ) / 2 = 148 := by
    unfold PPaper
    norm_num
  refine ⟨fun f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK => ?_, h⟩
  rw [h] at hc
  exact theorem_1 f m hm J g ω₁ ω₂ c K hJ hg hω₂ (by linarith) hK

/-- The conclusion of Proposition 2.1 with a larger exponent is weaker. -/
theorem prop21Concl_mono {F : ℝ → ℝ → ℝ → ℂ → ℂ} {A : ℝ} {G : ℝ → ℂ} {P Q : ℕ} (hPQ : P ≤ Q)
    (h : Prop21Concl F A G P) : Prop21Concl F A G Q := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₀, hh₀, H⟩ := h R₀ ν₀ hR₀ hν₀ ε hε
  refine ⟨min h₀ 1, by positivity, fun h hh hlt μ hμ ν hν τ h1 h2 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  exact H h hh l1 μ hμ ν hν τ h1 (h2.trans (pow_le_pow_of_le_one hh.le l2.le (by omega)))

theorem prop22Concl_mono {F : ℝ → ℝ → ℂ → ℂ → ℂ} {G : ℂ} {P Q : ℕ} (hPQ : P ≤ Q)
    (h : Prop22Concl F G P) : Prop22Concl F G Q := by
  intro ν₀ hν₀ ε hε
  obtain ⟨h₀, hh₀, H⟩ := h ν₀ hν₀ ε hε
  refine ⟨min h₀ 1, by positivity, fun h hh hlt ν hν s r hs h1 h2 h3 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have hp : h ^ (3 * Q + 2) ≤ h ^ (3 * P + 2) := pow_le_pow_of_le_one hh.le l2.le (by omega)
  exact H h hh l1 ν hν s r hs (h1.trans hp) (h2.trans hp) h3

/-- **Proposition 2.1 with the constant of the paper**, `P = 98`, for complex `τ`. -/
theorem prop_2_1_paper {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    Prop21Concl
      (fun h μ ν τ => (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ)) PPaper :=
  prop21Concl_mono (by unfold PPaper; norm_num) (Dynamics.prop_2_1 hM0 hM f)

/-- **Proposition 2.2 with the constant of the paper**, `P = 98`, for complex `s`, `r`. -/
theorem prop_2_2_paper (μ : ℝ) :
    Prop22Concl (fun h ν s r => F22 μ h ν s r)
      (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ) PPaper :=
  prop22Concl_mono (by unfold PPaper; norm_num) (Dynamics.prop_2_2 μ)

/-- **The bound of the determinant in Lemma 7.3** in the range `|ε| ≤ h^P`, `P = 98`, of the
paper: if `K(x, θ + 2π/N) = K(x, θ)`, then `|F| ≤ C₆ h^{-2} e^{-Na/h}`. The full statement for the
larger range `|ε| ≤ h³` is `Dynamics.lemma_7_3`. -/
theorem lemma_7_3_paper {ι : Type*} [Fintype ι] {M : TrigPoly} (hM : M.MeanZero)
    (f : ι → TrigPoly2) {R₀ ν₀ : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 ≤ ν₀) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C₆ h₆ : ℝ, 0 < C₆ ∧ 0 < h₆ ∧ ∀ h : ℝ, 0 < h → h < h₆ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ h ^ PPaper →
        (∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α) →
          ‖FdetW M f h ν z ε‖ ≤ C₆ / h ^ 2 * Real.exp (-(N * aSing / h)) := by
  obtain ⟨κs, AE, A0, B, -, -, -, -, H⟩ := lemma_7_3 hM f hR₀ hν₀ hN
  obtain ⟨C₆, h₆, hC₆, hh₆, H2⟩ := H κs le_rfl
  refine ⟨C₆, min h₆ 1, hC₆, by positivity, fun h hh hlt ν hν z hz ε hε hK => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  obtain ⟨EB, E1, HB, H1, W, W₀, 𝔞, -, -, -, -, h3⟩ := H2 h hh l1 ν hν z hz ε
    (hε.trans (pow_le_pow_of_le_one hh.le l2.le (by unfold PPaper; norm_num)))
  exact (h3 hK).2.2

end Separatrix.Main
