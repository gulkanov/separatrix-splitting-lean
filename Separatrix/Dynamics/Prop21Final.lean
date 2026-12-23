module

public import Separatrix.Dynamics.TheoremOne
public import Separatrix.Dynamics.E2Proof

/-!
# Proposition 2.1 for the splitting determinant of the dimensionless problem

Sections 2.2 and 10.1. For the equation `q'' = K(α + ωt) sin q`,
`K = 1 + μM(θ) + τf(x, θ)`, `ω = (ν, 1/h)`, with `M` of zero mean and period `π`:

* `prop_2_1`: **Proposition 2.1** with `P = 2` for complex `τ`, where `F` is the determinant of
  the Hessian of the difference of the generating functions (Definition 6.3);
* `prop_2_1_splitDet`: **Proposition 2.1** for real `τ` and the determinant (2.5) of the actions
  (2.4), with the existence and the uniqueness of the trajectories.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-- `V = μM(θ) + τf(x, θ)`, so that `K = 1 + V` in equation (2.2). -/
def V21 (M : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) (β : ℝ × ℝ) : ℝ :=
  μ * trigR M β.2 + τ * trigR2 f β

theorem V21_neg (M : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) (β : ℝ × ℝ) :
    V21 M f μ τ (-β) = V21 M f μ τ β := by
  unfold V21
  rw [trigR2_neg, Prod.snd_neg, trigR_neg]

theorem KMf_toC (M : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) (β : ℝ × ℝ) :
    Two.KMf M f μ τ (Two.toC β) = ((1 + V21 M f μ τ β : ℝ) : ℂ) := by
  unfold Two.KMf V21
  push_cast
  rw [trigR2_cast, trigR_cast]
  have e : (Two.toC β).2 = (β.2 : ℂ) := rfl
  rw [e]
  ring

/-- **Proposition 2.1** with `P = 2`: for `M` with zero mean and period `π` and every even `f`,
`F = det ∂²_α 𝒟(0, 0) = (-8 A_f G_{M, p_f}(μ) + o(1)) τ² L_h` as `h → 0`, uniformly in
`μ ∈ [-R₀, R₀]`, `|ν| ≤ ν₀ h` and complex `τ` with `e^{-a/(2h)} ≤ |τ| ≤ h⁸` (formulas (2.9),
(2.10)). Here `𝒟(0, α) = T(0, α) + T(0, -α)` for the solution `T` of the Hamilton–Jacobi
equation (6.4). -/
theorem prop_2_1 {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    Prop21Concl
      (fun h μ ν τ => (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ)) 2 := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₁, hh₁, hmain⟩ := Two.prop_2_1_TSol E2_holds hM0 hM f R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₂, hh₂, hsm⟩ := Two.exists_small_sol hM0 f (R₀ := R₀) hR₀.le
  refine ⟨min (min h₁ h₂) 1, by positivity, fun h hh hlt μ hμ ν hν τ hτ1 hτ2 => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hτh : ‖τ‖ ≤ h := hτ2.trans (by
    calc h ^ (3 * 2 + 2) = h ^ 7 * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le l3.le
      _ = h := one_mul h)
  have H := hsm h hh l2 ν (μ : ℂ) τ
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) hτh
  obtain ⟨B, B', hIs⟩ := H.sol
  have h1 : (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det
      = Two.D11 M f h μ ν τ * Two.D22 M f h μ ν τ - Two.D12 M f h μ ν τ ^ 2 :=
    Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))
  have h2 := hmain h hh l1 μ hμ ν hν τ hτ1 hτ2
  simp only at h2 ⊢
  rw [h1]
  exact h2

/-- **Proposition 2.1 for the splitting determinant (2.5)**: for the equation
`q'' = [1 + μM(θ + t/h) + τf(α + ωt)] sin q`, `ω = (ν, 1/h)`, small `h`, `μ ∈ [-R₀, R₀]`,
`|ν| ≤ ν₀ h` and real `τ` with `e^{-a/(2h)} ≤ |τ| ≤ h⁸` the trajectories of the unstable and stable
manifolds with given angles on the section `q = π` exist and are unique, the action integrals
converge, and `F = (-8 A_f G_{M, p_f}(μ) + o(1)) τ² L_h` (`SplitAtDim`). -/
theorem prop_2_1_splitDet {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ τ : ℝ, Real.exp (-(aSing / (2 * h))) ≤ |τ| → |τ| ≤ h ^ 8 →
        SplitAtDim (V21 M f μ τ) (ν, 1 / h) (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h)
          (ε * τ ^ 2 * Lh h) := by
  obtain ⟨h₁, hh₁, hmain⟩ := prop_2_1 hM0 hM f R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₂, hh₂, hsm⟩ := Two.exists_small_sol hM0 f (R₀ := R₀) hR₀.le
  refine ⟨min (min h₁ h₂) 1, by positivity, fun h hh hlt μ hμ ν hν τ hτ1 hτ2 => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have nτ : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hτh : ‖(τ : ℂ)‖ ≤ h := by
    rw [nτ]
    refine hτ2.trans ?_
    calc h ^ 8 = h ^ 7 * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le l3.le
      _ = h := one_mul h
  have H := hsm h hh l2 ν (μ : ℂ) (τ : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) hτh
  have hK : ∀ α ∈ polyStrip 1, conj (Two.KMf M f μ τ (conj α.1, conj α.2))
      = Two.KMf M f μ τ α := fun α _ => Two.conj_KMf _ _ _ _ _
  have hKV := KMf_toC M f μ τ
  refine H.splitAtDim (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _) hK hKV
    (V21_neg M f μ τ) ?_
  have h4 := hmain h hh l1 μ hμ ν hν (τ : ℂ) (by rw [nτ]; exact hτ1) (by rw [nτ]; exact hτ2)
  simp only at h4
  rw [nτ, sq_abs] at h4
  refine le_trans (le_of_eq ?_) h4
  congr 1
  push_cast
  ring

end Separatrix.Dynamics
