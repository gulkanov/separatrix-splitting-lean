module

public import Separatrix.Dynamics.AllCTheorem1
public import Separatrix.Dynamics.SharpTheorem1

/-!
# Theorems 2 and 3 for every `c > 0`

In the version of the paper of 22 December 2026 Theorem 1 is stated for every `c > 0`, with `g_ε` in
the exponent, and Theorems 2 and 3 as well. For `f = cos α₁ + cos α₂` the mean `f̄₀` equals one, so
`g_ε² = g² + ε/J`. Both theorems follow from `Main.theorem_1_all` and from the lower bounds
`G ≥ 2π`, `G_B ≥ κ₀·2π`.

* `ExampleAllClaim`: the asymptotic formula (1.14) with `g_ε` and the positivity of the splitting.
* `Main.theorem_2_all`, `Main.theorem_3_all`: **the asymptotic formulas of Theorems 2 and 3 for
  every `c > 0`**. The other claims of these theorems are in `Main.theorem_2`, `Main.theorem_3`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The splitting for `f = cos α₁ + cos α₂`, `ε = η^c`**: near the section the manifolds are
graphs, the trajectories exist and are unique, and
`Δ(η^c, ε', η) = (8|ω̄₂|/g³) G(μ) η^{2c-1/2} exp[-π|ω̄₂|/(2g_ε√η)] (1 + o(1))`, `g_ε² = g² + η^c/J`,
uniformly in `|ε'| ≤ K`, `μ = ε'/(Jg²)`; moreover `Δ > 0` for small `η`. -/
def ExampleAllClaim (m : TrigPoly) (G : ℝ → ℝ) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  GraphClaim fEx m J g ω₁ ω₂ c K ∧
  (∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
    SplitAt J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η)
      (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * (η ^ (2 * c - 1 / 2)
        * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η)))))
      (δ * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * (η ^ (2 * c - 1 / 2)
        * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η))))))) ∧
  ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
      (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
      (φs α) (Is α)) →
    0 < splitDet (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) φu φs

/-- The formula with a factor bounded away from zero follows from Theorem 1 for every `c > 0`. -/
theorem exampleAllClaim {m : TrigPoly} (hm : m.MeanZero) {G : ℝ → ℝ} {J g ω₁ ω₂ c K G₀ : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hK : 0 < K) (hG₀ : 0 < G₀)
    (hG : ∀ μ, G₀ ≤ G μ) (hAf : ∀ μ, -(fEx.Af * Gfun (dilate2 m) fEx.pf μ) = G μ) :
    ExampleAllClaim m G J g ω₁ ω₂ c K := by
  obtain ⟨-, hgr, hsp⟩ := Main.theorem_1_all fEx m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK
  have hω : 0 < |ω₂| := abs_pos.mpr hω₂
  have hgE : ∀ η : ℝ, gEff J g fEx.f0 (η ^ c) = √(g ^ 2 + η ^ c / J) := by
    intro η
    rw [gEff, f0_fEx, mul_one]
  have key : ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      SplitAt J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η)
        (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * (η ^ (2 * c - 1 / 2)
          * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η)))))
        (δ * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * (η ^ (2 * c - 1 / 2)
          * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η)))))) := by
    intro δ hδ
    filter_upwards [hsp (δ * (8 * |ω₂| / g ^ 3 * G₀)) (by positivity), self_mem_nhdsWithin]
      with η h hη ε' hε'
    have hη0 : 0 < η := hη
    have h1 := h ε' hε'
    rw [hgE] at h1
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = η ^ (2 * c - 1 / 2)
        * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η))) := ⟨_, rfl⟩
    have hX0 : 0 < X := by rw [hX]; positivity
    rw [← hX] at h1 ⊢
    have e : -(8 * |ω₂| / g ^ 3) * fEx.Af * Gfun (dilate2 m) fEx.pf (ε' / (J * g ^ 2)) * X
        = 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * X := by
      rw [← hAf]
      ring
    refine h1.mono ?_
    rw [e, sub_self, abs_zero, zero_add]
    have hGμ := hG (ε' / (J * g ^ 2))
    calc δ * (8 * |ω₂| / g ^ 3 * G₀) * X
        ≤ δ * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))) * X := by gcongr
      _ = _ := by ring
  refine ⟨hgr, key, ?_⟩
  filter_upwards [key (1 / 2) (by norm_num), self_mem_nhdsWithin]
    with η h hη ε' hε' φu Iu φs Is hu hs
  have hη0 : 0 < η := hη
  have h1 := ((h ε' hε').2 φu Iu φs Is hu hs).2
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = η ^ (2 * c - 1 / 2)
      * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η))) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at h1
  have hGp : 0 < G (ε' / (J * g ^ 2)) := lt_of_lt_of_le hG₀ (hG _)
  have h2 : 0 < 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * X := by positivity
  have h3 := (abs_le.mp h1).1
  linarith

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open Separatrix.Dynamics
open scoped Real

/-- **The asymptotic formula of Theorem 2 for every `c > 0`**: the strong term
`ε' cos 4α₂ (cos φ - 1)`, `G = G_{cos 4θ, cos θ}`. -/
theorem theorem_2_all {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0)
    (hc : 0 < c) (hK : 0 < K) :
    ExampleAllClaim (TrigPoly.cos 2) (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) J g ω₁ ω₂ c K := by
  have hm : (TrigPoly.cos 2).MeanZero := by
    change (TrigPoly.cos 2).coeff 0 = 0
    simp [TrigPoly.cos]
  obtain ⟨hsum, -, -⟩ := theorem_1_all fEx (TrigPoly.cos 2) hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK
  rw [pf_fEx, dilate2_cos_two] at hsum
  refine exampleAllClaim hm (G₀ := 2 * π) hJ hg hω₂ hc hK (by positivity)
    (fun μ => (theorem_2_G (hsum μ)).2.2.2.2) (fun μ => ?_)
  rw [Af_fEx, pf_fEx, dilate2_cos_two]
  ring

/-- **The asymptotic formula of Theorem 3 for every `c > 0`**: the strong term
`ε' cos 2α₂ (cos φ - 1)`, with `G_B` in place of `G`. -/
theorem theorem_3_all {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0)
    (hc : 0 < c) (hK : 0 < K) :
    ExampleAllClaim (TrigPoly.cos 1) GB J g ω₁ ω₂ c K := by
  have hm : (TrigPoly.cos 1).MeanZero := by
    change (TrigPoly.cos 1).coeff 0 = 0
    simp [TrigPoly.cos]
  have hk0 : 0 < Certificate.kappa0 := by norm_num [Certificate.kappa0]
  refine exampleAllClaim hm (G₀ := Certificate.kappa0 * (2 * π)) hJ hg hω₂ hc hK
    (by positivity) GB_ge (fun μ => ?_)
  rw [Af_fEx, pf_fEx, dilate2_cos_one, GB]
  ring

end Separatrix.Main
