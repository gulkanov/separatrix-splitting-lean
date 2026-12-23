module

public import Separatrix.Dynamics.SharpTheorem1
public import Separatrix.Dynamics.PaperRemarks12

/-!
# The range of the weak amplitude: `|ε|/(Jg²) = o(h)`

An addition to the paper. Remark 1.3 of the paper gives formula (1.7) uniformly for all `ε` with
`e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ h^{3P+2}`, `h = g√η/|ω̄₂|`, `P = 98`. By `prop_2_1_sharp` it holds
uniformly for `e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ ρh`, where `ρ > 0` depends on the required accuracy.

* `prop_2_1_sharp_det`, `prop_2_1_splitDet_sharp`: Proposition 2.1 in this range for the determinant
  of the Hessian matrix and for the splitting determinant (2.5) (the proofs are those of `prop_2_1`
  and `prop_2_1_splitDet`).
* `Main.remark_1_3_sharp`: **Remark 1.3 in this range**, in the original variables.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-- **Proposition 2.1 for `τ = o(h)`** in the form with the Hessian determinant,
`F = det ∂²_α 𝒟(0, 0)`. -/
theorem prop_2_1_sharp_det {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    Prop21ConclO
      (fun h μ ν τ => (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ)) := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₁, δ, hh₁, hδ, hmain⟩ := prop_2_1_sharp hM0 hM f R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₂, hh₂, hsm⟩ := Two.exists_small_sol hM0 f (R₀ := R₀) hR₀.le
  refine ⟨min h₁ h₂, min δ 1, by positivity, by positivity,
    fun h hh hlt μ hμ ν hν τ hτ1 hτ2 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have hτh : ‖τ‖ ≤ h := hτ2.trans (by
    calc min δ 1 * h ≤ 1 * h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le
      _ = h := one_mul h)
  have H := hsm h hh l2 ν (μ : ℂ) τ
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) hτh
  obtain ⟨B, B', hIs⟩ := H.sol
  have h1 : (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det
      = Two.D11 M f h μ ν τ * Two.D22 M f h μ ν τ - Two.D12 M f h μ ν τ ^ 2 :=
    Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))
  have h2 := hmain h hh l1 μ hμ ν hν τ hτ1
    (hτ2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le))
  simp only at h2 ⊢
  rw [h1]
  exact h2

/-- **Proposition 2.1 for the splitting determinant (2.5) and `τ = o(h)`**: the statement of
`prop_2_1_splitDet` for real `τ` with `e^{-a/(2h)} ≤ |τ| ≤ ρh`, `ρ = ρ(ε)`. -/
theorem prop_2_1_splitDet_sharp {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ ρ : ℝ, 0 < h₀ ∧ 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ,
      |ν| ≤ ν₀ * h → ∀ τ : ℝ, Real.exp (-(aSing / (2 * h))) ≤ |τ| → |τ| ≤ ρ * h →
        SplitAtDim (V21 M f μ τ) (ν, 1 / h) (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h)
          (ε * τ ^ 2 * Lh h) := by
  obtain ⟨h₁, δ, hh₁, hδ, hmain⟩ := prop_2_1_sharp_det hM0 hM f R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨h₂, hh₂, hsm⟩ := Two.exists_small_sol hM0 f (R₀ := R₀) hR₀.le
  refine ⟨min h₁ h₂, min δ 1, by positivity, by positivity,
    fun h hh hlt μ hμ ν hν τ hτ1 hτ2 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have nτ : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hτh : ‖(τ : ℂ)‖ ≤ h := by
    rw [nτ]
    refine hτ2.trans ?_
    calc min δ 1 * h ≤ 1 * h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le
      _ = h := one_mul h
  have H := hsm h hh l2 ν (μ : ℂ) (τ : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) hτh
  have hK : ∀ α ∈ polyStrip 1, conj (Two.KMf M f μ τ (conj α.1, conj α.2))
      = Two.KMf M f μ τ α := fun α _ => Two.conj_KMf _ _ _ _ _
  have hKV := KMf_toC M f μ τ
  refine H.splitAtDim (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _) hK hKV
    (V21_neg M f μ τ) ?_
  have h4 := hmain h hh l1 μ hμ ν hν (τ : ℂ) (by rw [nτ]; exact hτ1)
    (by
      rw [nτ]
      exact hτ2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le))
  simp only at h4
  rw [nτ, sq_abs] at h4
  refine le_trans (le_of_eq ?_) h4
  congr 1
  push_cast
  ring

/-- Remark 1.3 for `|ε|/(Jg²) ≤ ρh` and `ω̄₂ > 0`. -/
theorem remark_1_3_sharp_pos (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / ω₂)))) ≤ |ε| / (J * g ^ 2) →
      |ε| / (J * g ^ 2) ≤ ρ * (g * √η / ω₂) →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * ω₂ / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨h₀, ρ, hh₀, hρ, hmain⟩ := prop_2_1_splitDet_sharp (dilate2_meanZero hm)
    (dilate2_periodPi m) f
    (R₀ := K / (J * g ^ 2) + 1) (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (ε := δ * g ^ 3 / ω₂)
    (by positivity) (by positivity) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ hh₀] with η hη ε' hε' ε h1 h2
  obtain ⟨hη0, hh0, hlt, hν⟩ := hη
  have eτ : |ε / (J * g ^ 2)| = |ε| / (J * g ^ 2) := by rw [abs_div, abs_of_pos hJg]
  have ea : aSing / (2 * (g * √η / ω₂)) = π / (4 * (g * √η / ω₂)) := by
    rw [aSing]
    field_simp
    norm_num
  have h0dim := hmain (g * √η / ω₂) hh0 hlt (ε' / (J * g ^ 2)) (mu_mem hJ hg hε')
    (ω₁ * √η / g) hν (ε / (J * g ^ 2)) (by rw [eτ, ea]; exact h1) (by rw [eτ]; exact h2)
  rw [V21_dilate2] at h0dim
  have h3 := splitAt_of_dimless hJ hg (Vpert_scale (ε := ε) (ε' := ε') hJ hg (trigR2 f) (trigR m))
    (omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne') (Two.Vpert_neg f m ε ε') h0dim
  have hL := Lh_original hJ hg hω₂ hη0 ε ε
  have e1 : (J * g) ^ 2 * (-8 * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
        * (ε / (J * g ^ 2)) ^ 2 * Lh (g * √η / ω₂))
      = -(8 * ω₂ / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
        * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    calc _ = -8 * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) * ((J * g) ^ 2
          * (ε / (J * g ^ 2) * (ε / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [hL]
          ring
  have e2 : (J * g) ^ 2 * (δ * g ^ 3 / ω₂ * (ε / (J * g ^ 2)) ^ 2 * Lh (g * √η / ω₂))
      = δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    calc _ = δ * g ^ 3 / ω₂ * ((J * g) ^ 2
          * (ε / (J * g ^ 2) * (ε / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [hL]
          field_simp
  rw [e1, e2] at h3
  exact h3

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Remark 1.3 for `|ε|/(Jg²) = o(h)`.** In the setting of Theorem 1, for every `δ > 0` there is
`ρ > 0` such that for small `η` the formula
`Δ = -(8|ω̄₂|/g³) A_f G_{M, p_f}(μ) ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)]` holds with an error of at most
`δ ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)]` for all `|ε'| ≤ K` and all real `ε` with
`e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ ρh`, `h = g√η/|ω̄₂|`; the trajectories exist and are unique. -/
theorem remark_1_3_sharp (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) →
      |ε| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · obtain ⟨ρ, hρ, h0⟩ := remark_1_3_sharp_pos (reflTP f) hm (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg
      (by linarith) hK hδ
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [h0] with η hη ε' hε' ε h1 h2
    rw [abs_of_neg h] at h1 h2 ⊢
    have h3 := hη ε' hε' ε h1 h2
    rw [Vpert_reflTP, omegaH_reflect, Af_reflTP, pf_reflTP] at h3
    exact h3.of_reflect
  · rw [abs_of_pos h]
    exact remark_1_3_sharp_pos f hm hJ hg h hK hδ

end Separatrix.Main
