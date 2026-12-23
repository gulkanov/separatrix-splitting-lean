module

public import Separatrix.Dynamics.HalfExponent
public import Separatrix.Dynamics.SharpRange

/-!
# One asymptotic formula for all `|ε| ≤ k J √η` when `f = V(α₁) + W(α₂)`

An addition to the paper. For `f = V(α₁) + W(α₂)` and `ε' = 0` the splitting is given by one
formula in the whole range `|ε| ≤ k J √η`, uniformly in `ε` of any sign:

`Δ = -(32π|ω̄₂|/g³) A_f f̂_{0,1} (exp[π|ω̄₂|f̄₀ε/(4Jg³√η)] + o(1)) ε² η^{-1/2} e^{-π|ω̄₂|/(2g√η)}`.

For `ε = η^c` with `c > 1/2` the factor tends to one, and this is formula (1.7). For `ε = η^{1/2}`
it is the factor of `Main.asymptotics_half_general`. The number `J` is arbitrary here.

* `half_splitDet`: the dimensionless form.
* `Main.asymptotics_uniform`: **the formula in the original variables**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-- **The splitting determinant (2.5) for `|τ| ≤ c₁h`** when `f = V(α₁) + W(α₂)`, `ε' = 0`: the
trajectories exist and are unique, and
`F = -32π A_f f̂_{0,1} (exp[aτf̄₀/(2h)] + o(1)) τ² L_h`. -/
theorem half_splitDet {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) {f : TrigPoly2}
    (hf : f.Separable) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ,
      |ν| ≤ ν₀ * h → ∀ τ : ℝ, |τ| ≤ c₁ * h →
        SplitAtDim (V21 M f 0 τ) (ν, 1 / h) (-32 * π * f.Af * f.coeff (0, 1)
          * Real.exp (aSing * (τ * f.f0) / (2 * h)) * τ ^ 2 * Lh h) (ε * τ ^ 2 * Lh h) := by
  obtain ⟨c₁, hc₁, hexp⟩ := half_expansion hM0 hM hf hν₀
  obtain ⟨h₂, hh₂, hsm⟩ := Two.exists_small_sol hM0 f (R₀ := 1) zero_le_one
  refine ⟨min c₁ 1, by positivity, fun ε hε => ?_⟩
  obtain ⟨h₁, hh₁, hmain⟩ := hexp ε hε
  refine ⟨min h₁ h₂, by positivity, fun h hh hlt ν hν τ hτ => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have nτ : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hτh : ‖(τ : ℂ)‖ ≤ h := by
    rw [nτ]
    refine hτ.trans ?_
    calc min c₁ 1 * h ≤ 1 * h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le
      _ = h := one_mul h
  have H := hsm h hh l2 ν ((0 : ℝ) : ℂ) (τ : ℂ) (by simp) hτh
  have hK : ∀ α ∈ polyStrip 1, conj (Two.KMf M f (0 : ℝ) τ (conj α.1, conj α.2))
      = Two.KMf M f (0 : ℝ) τ α := fun α _ => Two.conj_KMf _ _ _ _ _
  have hKV := KMf_toC M f 0 τ
  refine H.splitAtDim (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _) hK hKV
    (V21_neg M f 0 τ) ?_
  obtain ⟨B, B', hIs⟩ := H.sol
  have h3 : (hessM (Two.Dsym (Two.TF (Two.cMf M f ((0 : ℝ) : ℂ) τ) (ν, 1 / h)) 0) 0).det
      = Two.D11 M f h ((0 : ℝ) : ℂ) ν τ * Two.D22 M f h ((0 : ℝ) : ℂ) ν τ
        - Two.D12 M f h ((0 : ℝ) : ℂ) ν τ ^ 2 :=
    Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))
  have h4 := hmain h hh l1 ν hν (τ : ℂ) (by
    rw [nτ]
    exact hτ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le))
  rw [Complex.ofReal_zero] at h3
  rw [nτ, ← h3, sq_abs] at h4
  refine le_trans (le_of_eq ?_) h4
  rw [Complex.ofReal_zero]
  congr 1
  push_cast
  ring

/-- `Main.asymptotics_uniform` for `ω̄₂ > 0`. -/
theorem asymptotics_uniform_pos {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2}
    (hf : f.Separable) {g ω₁ ω₂ : ℝ} (hg : 0 < g) (hω₂ : 0 < ω₂) :
    ∃ k : ℝ, 0 < k ∧ ∀ J : ℝ, 0 < J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε : ℝ,
      |ε| ≤ k * J * √η →
        SplitAt J g (Vpert ε 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(32 * π * ω₂ / g ^ 3) * f.Af * f.coeff (0, 1)
            * Real.exp (π * ω₂ * f.f0 * ε / (4 * J * g ^ 3 * √η))
            * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  obtain ⟨c₁, hc₁, hmain⟩ := half_splitDet (dilate2_meanZero hm) (dilate2_periodPi m) hf
    (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (by positivity)
  refine ⟨c₁ * g ^ 3 / ω₂, by positivity, fun J hJ δ hδ => ?_⟩
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨h₀, hh₀, hmain⟩ := hmain (δ * g ^ 3 / ω₂) (by positivity)
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ hh₀] with η hη ε hε
  obtain ⟨hη0, hh0, hlt, hν⟩ := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have hτ : |ε / (J * g ^ 2)| ≤ c₁ * (g * √η / ω₂) := by
    rw [abs_div, abs_of_pos hJg, div_le_iff₀ hJg]
    refine hε.trans (le_of_eq ?_)
    field_simp
  have h0dim := hmain (g * √η / ω₂) hh0 hlt (ω₁ * √η / g) hν (ε / (J * g ^ 2)) hτ
  rw [V21_dilate2] at h0dim
  have hsc := Vpert_scale (ε := ε) (ε' := 0) hJ hg (trigR2 f) (trigR m)
  rw [zero_div] at hsc
  have h3 := splitAt_of_dimless hJ hg hsc
    (omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne') (Two.Vpert_neg f m ε 0) h0dim
  have hL := Lh_original hJ hg hω₂ hη0 ε ε
  have hE : aSing * (ε / (J * g ^ 2) * f.f0) / (2 * (g * √η / ω₂))
      = π * ω₂ * f.f0 * ε / (4 * J * g ^ 3 * √η) := by
    rw [aSing]
    field_simp
    ring
  have e1 : (J * g) ^ 2 * (-32 * π * f.Af * f.coeff (0, 1)
        * Real.exp (aSing * (ε / (J * g ^ 2) * f.f0) / (2 * (g * √η / ω₂)))
        * (ε / (J * g ^ 2)) ^ 2 * Lh (g * √η / ω₂))
      = -(32 * π * ω₂ / g ^ 3) * f.Af * f.coeff (0, 1)
        * Real.exp (π * ω₂ * f.f0 * ε / (4 * J * g ^ 3 * √η))
        * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    rw [hE]
    calc _ = -32 * π * f.Af * f.coeff (0, 1)
          * Real.exp (π * ω₂ * f.f0 * ε / (4 * J * g ^ 3 * √η)) * ((J * g) ^ 2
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

/-- **One asymptotic formula for all `|ε| ≤ kJ√η`** when `f = V(α₁) + W(α₂)`, `ε' = 0`, `ω̄₂ ≠ 0`:
as `η → 0`, uniformly in real `ε` with `|ε| ≤ kJ√η`,

`Δ = -(32π|ω̄₂|/g³) A_f f̂_{0,1} (exp[π|ω̄₂|f̄₀ε/(4Jg³√η)] + o(1)) ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)]`,

where `f̄₀ = Σ_j f̂_{j,0}` and `k > 0` depends only on `f`, `m`, `g`, `ω̄₁`, `ω̄₂`. The trajectories
exist and are unique. Since `G_{M,p_f}(0) = 4π f̂_{0,1}`, the first factor is the coefficient of
(1.7). -/
theorem asymptotics_uniform {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2} (hf : f.Separable)
    {g ω₁ ω₂ : ℝ} (hg : 0 < g) (hω₂ : ω₂ ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ J : ℝ, 0 < J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε : ℝ,
      |ε| ≤ k * J * √η →
        SplitAt J g (Vpert ε 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(32 * π * |ω₂| / g ^ 3) * f.Af * f.coeff (0, 1)
            * Real.exp (π * |ω₂| * f.f0 * ε / (4 * J * g ^ 3 * √η))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · obtain ⟨k, hk, h0⟩ := asymptotics_uniform_pos hm hf (ω₁ := ω₁) (ω₂ := -ω₂) hg (by linarith)
    refine ⟨k, hk, fun J hJ δ hδ => ?_⟩
    filter_upwards [h0 J hJ δ hδ] with η hη ε hε
    rw [abs_of_neg h]
    have h3 := hη ε hε
    nth_rewrite 1 [← reflTP_separable hf] at h3
    rw [Vpert_reflTP, omegaH_reflect] at h3
    exact h3.of_reflect
  · rw [abs_of_pos h]
    exact asymptotics_uniform_pos hm hf hg h

end Separatrix.Main
