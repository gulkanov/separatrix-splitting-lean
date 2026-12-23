module

public import Separatrix.Dynamics.SharpProp21

/-!
# Theorems 1, 2 and 3 for every `c > 1/2`

An addition to the paper, where Theorem 1 is proved for `ε = η^c`, `c > 148`, and the question
whether it is true for all `c > 1/2` is left open (Section 13, open question 1). By Proposition 2.1
for `τ = o(h)` (`Dynamics/SharpProp21.lean`) it is true for every `c > 1/2`. The case
`c ≤ 1/2` is treated in `Dynamics/SharpnessHalf.lean` and `Dynamics/AllCTheorem1.lean`.

* `splitClaim_sharp_pos`, `splitClaim_sharp`: formula (1.7) for `c > 1/2` (the proofs are those of
  `splitClaim_pos` and `splitClaim`).
* `Main.theorem_1_sharp : Theorem1Statement (1 / 2)`: **Theorem 1 for every `c > 1/2`**.
* `Main.theorem_2_sharp`, `Main.theorem_3_sharp`: the asymptotic formulas of Theorems 2 and 3 for
  `c > 1/2`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The second claim of Theorem 1 for `ω̄₂ > 0` and `c > 1/2`. -/
theorem splitClaim_sharp_pos {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hc : 1 / 2 < c) (hK : 0 < K) :
    SplitClaim f m J g ω₁ ω₂ c K := by
  obtain ⟨h₁, hh₁, hdim⟩ := dimless_facts hm f (R₀ := K / (J * g ^ 2) + 1) (by positivity)
  have hP := prop_2_1_sharp (dilate2_meanZero hm) (dilate2_periodPi m) f
  intro ε hε
  filter_upwards [eventually_params hJ hg hω₂ hc hh₁,
    theorem_1_of_prop_2_1_O (ω₁ := ω₁) hP hJ hg hω₂ hc hK hε]
    with η hη hmain ε' hε' φu Iu φs Is hu hs
  obtain ⟨hη0, hh0, hlt, hτ⟩ := hη
  obtain ⟨-, -, hdet⟩ := hdim (g * √η / ω₂) hh0 hlt (ε' / (J * g ^ 2)) (mu_mem hJ hg hε')
    (ω₁ * √η / g) (η ^ c / (J * g ^ 2)) hτ
  have hV := Vpert_scale (ε := η ^ c) (ε' := ε') hJ hg (trigR2 f) (trigR m)
  have hω := omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne'
  obtain ⟨hdiff, hF⟩ := hdet (fun α s => φu α (s / g)) (fun α s => Iu α (s / g) / (J * g))
    (fun α s => φs α (s / g)) (fun α s => Is α (s / g) / (J * g))
    (fun α => (hu α).dimless hJ hg hV hω) (fun α => (hs α).dimless hJ hg hV hω)
  have et : ∀ t : ℝ, g * t / g = t := fun t => by field_simp
  have eu : ∀ (α : ℝ × ℝ) (t : ℝ), φu α t = (fun α s => φu α (s / g)) α (g * t) := fun α t => by
    simp only [et]
  have es : ∀ (α : ℝ × ℝ) (t : ℝ), φs α t = (fun α s => φs α (s / g)) α (g * t) := fun α t => by
    simp only [et]
  constructor
  · have h1 : (fun α => actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α))
        = fun α => (J * g ^ 2 / g) •
          (actU (Vpert (η ^ c / (J * g ^ 2)) (ε' / (J * g ^ 2)) (trigR2 f) (trigR m))
            (ω₁ * √η / g, 1 / (g * √η / ω₂)) α (fun s => φu α (s / g))
          - actS (Vpert (η ^ c / (J * g ^ 2)) (ε' / (J * g ^ 2)) (trigR2 f) (trigR m))
            (ω₁ * √η / g, 1 / (g * √η / ω₂)) α (fun s => φs α (s / g))) := by
      funext α
      rw [actU_rescale (q := fun s => φu α (s / g)) hg hV hω (eu α),
        actS_rescale (q := fun s => φs α (s / g)) hg hV hω (es α), smul_sub]
    rw [h1]
    exact hdiff.const_smul (J * g ^ 2 / g)
  · have h2 := hmain ε' hε'
    rw [splitDet_rescale (qu := fun α s => φu α (s / g)) (qs := fun α s => φs α (s / g))
      hg hV hω eu es]
    have hk : (J * g ^ 2 / g) ^ 2 = (J * g) ^ 2 := by field_simp
    rw [hk, abs_of_pos hω₂, ← Real.norm_eq_abs, ← Complex.norm_real]
    refine le_trans (le_of_eq ?_) h2
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hF]
    push_cast
    ring

/-- **The second claim of Theorem 1**, formula (1.7), for `c > 1/2`. -/
theorem splitClaim_sharp {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 1 / 2 < c) (hK : 0 < K) :
    SplitClaim f m J g ω₁ ω₂ c K := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · intro ε hε
    filter_upwards [splitClaim_sharp_pos hm (reflTP f) (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) hc
      hK ε hε] with η hη ε' hε' φu Iu φs Is hu hs
    have h1 := hη ε' hε' (fun α => φu (reflE α)) (fun α => Iu (reflE α)) (fun α => φs (reflE α))
      (fun α => Is (reflE α))
    rw [Vpert_reflTP, omegaH_reflect] at h1
    obtain ⟨h2, h3⟩ := h1 (fun α => by
      have := (hu (reflE α)).refl
      rwa [reflE_reflE] at this) (fun α => by
      have := (hs (reflE α)).refl
      rwa [reflE_reflE] at this)
    constructor
    · have h4 := (reflE.differentiable.comp h2).comp reflE.differentiable
      have e : (fun α => actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
          - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α))
          = (reflE ∘ fun α => actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m) ∘ reflE)
              (reflE (omegaH ω₁ ω₂ η)) α (φu (reflE α))
            - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m) ∘ reflE)
              (reflE (omegaH ω₁ ω₂ η)) α (φs (reflE α))) ∘ reflE := by
        funext α
        simp only [Function.comp_apply]
        rw [actU_reflect, actS_reflect, ← map_sub, reflE_reflE, reflE_reflE]
      rw [e]
      exact h4
    · rw [splitDet_reflect, Af_reflTP, pf_reflTP, abs_neg] at h3
      exact h3
  · exact splitClaim_sharp_pos hm f hJ hg h hc hK

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Theorem 1 for every `c > 1/2`** (the paper: `c > 148`): for even real trigonometric
polynomials `f(α₁, α₂)`, `m(θ)`, `m` with zero mean, `J, g > 0`, `ω̄₂ ≠ 0`, `c > 1/2` and small `η`,
the trajectories of the unstable and stable manifolds with given angles on the section `φ = π` exist
and are unique, the manifolds near the section are graphs, and the splitting (1.4) satisfies formula
(1.7) uniformly in `|ε'| ≤ K`. -/
theorem theorem_1_sharp : Theorem1Statement (1 / 2) := by
  intro f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK
  obtain ⟨G, -, -, hreal, -⟩ := theorem_4_item_1_TSol E2_holds (dilate2_meanZero hm)
    (dilate2_periodPi m) (Two.pf_oddHarmonics f)
  exact ⟨fun μ => (hreal μ).1, trajClaim hm f hJ hg hω₂ hc hK, graphClaim hm f hJ hg hω₂ hc hK,
    splitClaim_sharp hm f hJ hg hω₂ hc hK⟩

/-- **The asymptotic formula of Theorem 2 for `c > 1/2`**: for `f = cos α₁ + cos α₂` and the strong
term `ε' cos 4α₂ (cos φ - 1)` the trajectories exist and are unique, formula (1.14) holds uniformly
in `|ε'| ≤ K`, and `Δ > 0` for small `η`. -/
theorem theorem_2_sharp {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0)
    (hc : 1 / 2 < c) (hK : 0 < K) :
    TrajClaim fEx (TrigPoly.cos 2) J g ω₁ ω₂ c K ∧
      RelClaim fEx (TrigPoly.cos 2) (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) J g ω₁ ω₂ c K := by
  have hm : (TrigPoly.cos 2).MeanZero := by
    change (TrigPoly.cos 2).coeff 0 = 0
    simp [TrigPoly.cos]
  obtain ⟨hsum, htraj, -, hsplit⟩ := theorem_1_sharp fEx (TrigPoly.cos 2) hm J g ω₁ ω₂ c K hJ hg hω₂
    hc hK
  rw [pf_fEx, dilate2_cos_two] at hsum
  refine ⟨htraj, relClaim_of_splitClaim (G₀ := 2 * π) hg hω₂ (by positivity)
    (fun μ => (theorem_2_G (hsum μ)).2.2.2.2) (fun μ => ?_) hsplit⟩
  rw [Af_fEx, pf_fEx, dilate2_cos_two]
  ring

/-- **The asymptotic formula of Theorem 3 for `c > 1/2`**: for `f = cos α₁ + cos α₂` and the strong
term `ε' cos 2α₂ (cos φ - 1)` the trajectories exist and are unique, formula (1.14) holds with `G_B`
in place of `G` uniformly in `|ε'| ≤ K`, and `Δ > 0` for small `η`. -/
theorem theorem_3_sharp {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0)
    (hc : 1 / 2 < c) (hK : 0 < K) :
    TrajClaim fEx (TrigPoly.cos 1) J g ω₁ ω₂ c K ∧
      RelClaim fEx (TrigPoly.cos 1) GB J g ω₁ ω₂ c K := by
  have hm : (TrigPoly.cos 1).MeanZero := by
    change (TrigPoly.cos 1).coeff 0 = 0
    simp [TrigPoly.cos]
  obtain ⟨-, htraj, -, hsplit⟩ := theorem_1_sharp fEx (TrigPoly.cos 1) hm J g ω₁ ω₂ c K hJ hg hω₂
    hc hK
  have hk0 : 0 < Certificate.kappa0 := by norm_num [Certificate.kappa0]
  refine ⟨htraj, relClaim_of_splitClaim (G₀ := Certificate.kappa0 * (2 * π)) hg hω₂
    (by positivity) GB_ge (fun μ => ?_) hsplit⟩
  rw [Af_fEx, pf_fEx, dilate2_cos_one, GB]
  ring

end Separatrix.Main
