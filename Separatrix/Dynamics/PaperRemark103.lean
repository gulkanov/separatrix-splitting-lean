module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Real.Cardinality
public import Separatrix.Dynamics.Prop21Final
public import Separatrix.Dynamics.Prop22Final

/-!
# Remark 10.3: Propositions 2.1 and 2.2 for complex `μ`

Section 10. The paper: "The proofs of formulas (2.9) and (2.11) do not use the reality of
`μ` ... so both formulas hold also for a fixed complex `μ`."

* `exists_surj_disc`: a map of `ℝ` whose restriction to `[-1, 1]` is onto the disc `|z| ≤ R`. The
  abstract form of Proposition 2.1 (`prop_2_1_of_section_10`) is stated for a real `μ ∈ [-R₀, R₀]`
  and uses no continuity in `μ`, so with this map it gives the uniform statement on the disc.
* `remark_10_3_prop_2_1`: **formula (2.9) for complex `μ`**, uniformly on every disc `|μ| ≤ R₀`.
* `remark_10_3_prop_2_2`: **formula (2.11) for complex `μ`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- A map of `ℝ` into the closed disc `|z| ≤ R` that maps `[-1, 1]` onto it. No continuity is
claimed: the two sets have the same cardinality. -/
theorem exists_surj_disc {R : ℝ} (hR : 0 ≤ R) : ∃ φ : ℝ → ℂ, (∀ t, ‖φ t‖ ≤ R) ∧
    ∀ z : ℂ, ‖z‖ ≤ R → ∃ t ∈ Icc (-1 : ℝ) 1, φ t = z := by
  have h1 : Cardinal.mk (Icc (-1 : ℝ) 1) = Cardinal.mk ℂ := by
    rw [Cardinal.mk_Icc_real (by norm_num), Cardinal.mk_complex]
  obtain ⟨e⟩ := Cardinal.eq.mp h1
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun t => if h : t ∈ Icc (-1 : ℝ) 1 then
      (if ‖e ⟨t, h⟩‖ ≤ R then e ⟨t, h⟩ else 0) else 0 := ⟨_, rfl⟩
  refine ⟨φ, fun t => ?_, fun z hz => ⟨(e.symm z).val, (e.symm z).property, ?_⟩⟩
  · rw [hφ]
    simp only
    split_ifs with h h2
    · exact h2
    · rw [norm_zero]
      exact hR
    · rw [norm_zero]
      exact hR
  · have h2 : e ⟨(e.symm z).val, (e.symm z).property⟩ = z := e.apply_symm_apply z
    rw [hφ]
    simp only
    rw [dite_eq_left (e.symm z).property, h2, ite_eq_left hz]

/-- **Remark 10.3 for Proposition 2.1**, `P = 2`: for `M` with zero mean and period `π` and every
even `f` the series (1.12) of `G_{M, p_f}` converges for all complex `z`, its sum `G` is entire and
equals `Gfun` for real `z`, and
`F = det ∂²_α 𝒟(0, 0) = (-8 A_f G(z) + o(1)) τ² L_h` as `h → 0`, uniformly in complex `z`,
`|z| ≤ R₀`, in `|ν| ≤ ν₀ h` and in complex `τ` with `e^{-a/(2h)} ≤ |τ| ≤ h⁸`. -/
theorem remark_10_3_prop_2_1 {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi)
    (f : TrigPoly2) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ z : ℂ, HasSum (fun j : ℕ => z ^ j * (4 * π * (Gterm M f.pf j : ℂ))) (G z)) ∧
      (∀ μ : ℝ, (Gfun M f.pf μ : ℂ) = G μ) ∧
      ∀ R₀ ν₀ ε : ℝ, 0 < R₀ → 0 < ν₀ → 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ,
          Real.exp (-(aSing / (2 * h))) ≤ ‖τ‖ → ‖τ‖ ≤ h ^ 8 →
            ‖(hessM (Two.Dsym (Two.TF (Two.cMf M f z τ) (ν, 1 / h)) 0) 0).det
              - (-8 * f.Af * G z) * τ ^ 2 * Lh h‖ ≤ ε * ‖τ‖ ^ 2 * Lh h := by
  obtain ⟨G, hGd, hGs, hreal, -, hconv⟩ :=
    theorem_4_item_1_TSol E2_holds hM0 hM (Two.pf_oddHarmonics f)
  refine ⟨G, hGd, hGs, fun μ => (hreal μ).2, fun R₀ ν₀ ε hR₀ hν₀ hε => ?_⟩
  obtain ⟨φ, hφ, hφs⟩ := exists_surj_disc hR₀.le
  -- Proposition 2.1 in abstract form for the amplitudes `φ t`
  have key : Prop21Concl
      (fun h t ν τ => Two.D11 M f h (φ t) ν τ * Two.D22 M f h (φ t) ν τ
        - Two.D12 M f h (φ t) ν τ ^ 2) f.Af (fun t => G (φ t)) 2 := by
    refine prop_2_1_of_section_10 (D11 := fun h t ν τ => Two.D11 M f h (φ t) ν τ)
      (D12 := fun h t ν τ => Two.D12 M f h (φ t) ν τ)
      (D22 := fun h t ν τ => Two.D22 M f h (φ t) ν τ)
      (E11 := fun h t ν => deriv (Two.D11 M (Two.evenPart f) h (φ t) ν) 0)
      (E12 := fun h t ν => deriv (Two.D12 M (Two.evenPart f) h (φ t) ν) 0)
      (E22 := fun h t ν => deriv (Two.D22 M (Two.evenPart f) h (φ t) ν) 0)
      (fun _ ν₁ _ hν₁ => ?_) (fun _ ν₁ _ hν₁ ε₁ hε₁ => ?_)
    · obtain ⟨C, h₁, hh₁, H⟩ := Two.section_10_inputs hM0 (periodN_two hM) f hR₀ hν₁
      exact ⟨C, h₁, hh₁, fun h hh hlt t _ ν hν => H h hh hlt (φ t) (hφ t) ν hν⟩
    · obtain ⟨h₁, hh₁, H⟩ := Two.formula_10_4_complex hM0 hM f hconv hR₀ hν₁ hε₁
      exact ⟨h₁, hh₁, fun h hh hlt t _ ν hν => H h hh hlt (φ t) (hφ t) ν hν⟩
  obtain ⟨h₁, hh₁, hmain⟩ := key 1 ν₀ one_pos hν₀ ε hε
  obtain ⟨h₂, hh₂, hsm⟩ := Two.exists_small_sol hM0 f (R₀ := R₀) hR₀.le
  refine ⟨min (min h₁ h₂) 1, by positivity, fun h hh hlt z hz ν hν τ hτ1 hτ2 => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hτh : ‖τ‖ ≤ h := hτ2.trans (by
    calc h ^ 8 = h ^ 7 * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le l3.le
      _ = h := one_mul h)
  obtain ⟨B, B', hIs⟩ := (hsm h hh l2 ν z τ hz hτh).sol
  have h1 : (hessM (Two.Dsym (Two.TF (Two.cMf M f z τ) (ν, 1 / h)) 0) 0).det
      = Two.D11 M f h z ν τ * Two.D22 M f h z ν τ - Two.D12 M f h z ν τ ^ 2 :=
    Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))
  obtain ⟨t, ht, rfl⟩ := hφs z hz
  rw [h1]
  exact hmain h hh l1 t ht ν hν τ hτ1 hτ2

/-- **Remark 10.3 for Proposition 2.2**, `P = 2`: for `M = cos 4θ`, `V = s cos x + r cos θ` and a
complex `z` in place of `μ`: `F = (8 G(z) + o(1)) s r L_h` as `h → 0`, uniformly in `|ν| ≤ ν₀ h` and
in complex `s ≠ 0`, `r` with `|s|, |r| ≤ h⁸`, `|r| ≥ e^{-2a/h}` (`Prop22Concl`), where the entire
function `G` is the sum of the series (1.12) of `G_{cos 4θ, cos θ}`. -/
theorem remark_10_3_prop_2_2 :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ z : ℂ, HasSum
        (fun j : ℕ => z ^ j * (4 * π * (Gterm (TrigPoly.cos 4) (TrigPoly.cos 1) j : ℂ))) (G z)) ∧
      (∀ μ : ℝ, (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ) = G μ) ∧
      ∀ z : ℂ, Prop22Concl (fun h ν s r => F22 z h ν s r) (G z) 2 := by
  obtain ⟨G, hGd, hGs, hreal, -, hconv⟩ :=
    theorem_4_item_1_TSol E2_holds cos4_meanZero cos4_periodPi cos1_oddHarmonics
  exact ⟨G, hGd, hGs, fun μ => (hreal μ).2, fun z => prop_2_2_complex z hconv⟩

end Separatrix.Dynamics
