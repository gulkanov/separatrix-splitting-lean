module

public import Separatrix.Dynamics.FourierDecay
public import Separatrix.Dynamics.NormsProps
public import Separatrix.Dynamics.AngleChange
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier inversion for analytic periodic functions

The norms of Section 7.1 work with the Fourier coefficients of the
functions of the angles. To apply Lemma 7.2 to the function `E = ½ (E^u + E^s)` itself one needs
that an analytic `2π`-periodic function is the sum of its Fourier series in the strip.

* `hasSum_fcoeff_of_summable`: a continuous `2π`-periodic function with summable Fourier
  coefficients is the sum of its Fourier series on `(0, 2π]` (from
  `hasSum_fourier_series_apply_of_summable` of Mathlib on `AddCircle (2π)`).
* `eq_tsum_fcoeff`: **`F(θ) = Σ_k c_k(F) e^{ikθ}`** in the strip `|Im θ| < σ'`, `σ' < σ`, for
  `F` analytic, `2π`-periodic and bounded in `|Im θ| < σ` (the series is holomorphic there by the
  exponential decay of `c_k(F)`, and both sides agree on the real points; the identity theorem).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Real

/-- **Fourier inversion on `(0, 2π]`**: a continuous `2π`-periodic function with summable Fourier
coefficients is the sum of its Fourier series. -/
theorem hasSum_fcoeff_of_summable {F : ℂ → ℂ} (hc : Continuous fun x : ℝ => F x)
    (hper : ∀ z, F (z + 2 * π) = F z) (hs : Summable fun k : ℤ => ‖fcoeff F k‖)
    {x : ℝ} (hx : x ∈ Ioc 0 (2 * π)) :
    HasSum (fun k : ℤ => fcoeff F k * cexp (k * x * I)) (F x) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h0 : (fun x : ℝ => F x) 0 = (fun x : ℝ => F x) (2 * π) := by
    have := hper 0
    rw [zero_add] at this
    simp only [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact this.symm
  let f : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIoc (2 * π) 0 (fun x : ℝ => F x),
      AddCircle.liftIoc_zero_continuous h0 hc.continuousOn⟩
  have hcoef : ∀ n : ℤ, AddCircle.fourierCoeff f n = fcoeff F n := by
    intro n
    have e1 := AddCircle.fourierCoeff_liftIoc_eq (T := 2 * π) (a := 0) (fun x : ℝ => F x) n
    rw [AddCircle.fourierCoeffOn_eq_integral] at e1
    change AddCircle.fourierCoeff (AddCircle.liftIoc (2 * π) 0 (fun x : ℝ => F x)) n = _
    rw [e1, fcoeff]
    simp only [AddCircle.fourier_coe_apply, zero_add, sub_zero, Complex.real_smul, smul_eq_mul]
    congr 1
    · push_cast
      ring
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_comm]
      congr 1
      congr 1
      push_cast
      field_simp
  have hsum : Summable (AddCircle.fourierCoeff f) := hs.of_norm.congr fun n => (hcoef n).symm
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hsum (x : AddCircle (2 * π))
  have hfx : f (x : AddCircle (2 * π)) = F x :=
    AddCircle.liftIoc_zero_coe_apply (f := fun x : ℝ => F x) hx
  rw [hfx] at h
  convert h using 1
  funext k
  rw [hcoef, AddCircle.fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-- **`F(θ) = Σ_k c_k(F) e^{ikθ}` in the strip** for `F` analytic, `2π`-periodic and bounded by
`M` in `|Im θ| < σ`, and `|Im θ| < σ' < σ`. -/
theorem eq_tsum_fcoeff {F : ℂ → ℂ} {σ M : ℝ} (hσ : 0 < σ)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ}) (hper : ∀ z, F (z + 2 * π) = F z)
    (hM : ∀ w : ℂ, |w.im| < σ → ‖F w‖ ≤ M) {σ' : ℝ} (hσ' : σ' < σ) (hσ'0 : 0 < σ')
    {θ : ℂ} (hθ : |θ.im| < σ') :
    F θ = ∑' k : ℤ, fcoeff F k * cexp (k * θ * I) := by
  have hdec := norm_fcoeff_le hσ hF hper hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hσ))
  -- the terms on the strip `|Im w| < σ'`
  have hterm : ∀ (k : ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < σ'} →
      ‖fcoeff F k * cexp (k * w * I)‖ ≤ M * Real.exp (-((σ - σ') * |(k : ℝ)|)) := by
    intro k w hw
    have hw' : |w.im| < σ' := hw
    have he : ‖cexp (k * w * I)‖ ≤ Real.exp (σ' * |(k : ℝ)|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have : (↑k * w * I).re = -((k : ℝ) * w.im) := by simp [Complex.mul_re, Complex.mul_im]
      rw [this]
      calc -((k : ℝ) * w.im) ≤ |(k : ℝ) * w.im| := neg_le_abs _
        _ = |(k : ℝ)| * |w.im| := abs_mul _ _
        _ ≤ |(k : ℝ)| * σ' := by gcongr
        _ = σ' * |(k : ℝ)| := by ring
    calc ‖fcoeff F k * cexp (k * w * I)‖ = ‖fcoeff F k‖ * ‖cexp (k * w * I)‖ := norm_mul _ _
      _ ≤ M * Real.exp (-(σ * |(k : ℝ)|)) * Real.exp (σ' * |(k : ℝ)|) :=
          mul_le_mul (hdec k) he (norm_nonneg _) (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * Real.exp (-((σ - σ') * |(k : ℝ)|)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hsumB : Summable fun k : ℤ => M * Real.exp (-((σ - σ') * |(k : ℝ)|)) :=
    (summable_exp_abs_int (by linarith)).mul_left M
  -- both sides are analytic on the strip
  have hG : DifferentiableOn ℂ (fun w => ∑' k : ℤ, fcoeff F k * cexp (k * w * I))
      {w : ℂ | |w.im| < σ'} :=
    differentiableOn_tsum_of_summable_norm hsumB
      (fun k => Differentiable.differentiableOn (by fun_prop)) (isOpen_strip σ') hterm
  have hsub : {w : ℂ | |w.im| < σ'} ⊆ {w : ℂ | |w.im| < σ} := fun w hw => by
    have : |w.im| < σ' := hw
    change |w.im| < σ
    linarith
  have hFa : AnalyticOnNhd ℂ F {w : ℂ | |w.im| < σ'} :=
    (hF.mono hsub).analyticOnNhd (isOpen_strip σ')
  have hGa := hG.analyticOnNhd (isOpen_strip σ')
  -- they agree on the real points `π + 1/(n + 1)`
  have hπ : (π : ℂ) ∈ {w : ℂ | |w.im| < σ'} := by
    change |((π : ℝ) : ℂ).im| < σ'
    simpa using hσ'0
  have hfreq : ∃ᶠ z in 𝓝[≠] (π : ℂ), F z = ∑' k : ℤ, fcoeff F k * cexp (k * z * I) := by
    set u : ℕ → ℂ := fun n => ((π + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
    have hlim : Tendsto (fun n : ℕ => π + 1 / ((n : ℝ) + 1)) atTop (𝓝 π) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_add π
      simpa using this
    have htend : Tendsto u atTop (𝓝[≠] (π : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact (Complex.continuous_ofReal.tendsto π).comp hlim
      · change ((π + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ ({(π : ℂ)}ᶜ : Set ℂ)
        intro h
        have h' : (π + 1 / ((n : ℝ) + 1) : ℝ) = π := by
          exact_mod_cast Set.mem_singleton_iff.mp h
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine htend.frequently (Frequently.of_forall fun n => ?_)
    have hx : π + 1 / ((n : ℝ) + 1) ∈ Ioc 0 (2 * π) := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      constructor <;> linarith [Real.two_le_pi]
    have hc : Continuous fun x : ℝ => F x :=
      hF.continuousOn.comp_continuous Complex.continuous_ofReal fun x => by
        change |((x : ℝ) : ℂ).im| < σ
        simpa using hσ
    have hs : Summable fun k : ℤ => ‖fcoeff F k‖ :=
      ((summable_exp_abs_int hσ).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hdec
    exact ((hasSum_fcoeff_of_summable hc hper hs hx).tsum_eq).symm
  exact hFa.eqOn_of_preconnected_of_frequently_eq hGa (convex_strip σ').isPreconnected hπ hfreq hθ

end Separatrix.Dynamics
