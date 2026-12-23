module

public import Separatrix.Dynamics.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deduction of Theorem 1 from Proposition 2.1 (Section 2.2)

* `Lh`: `L_h = h^{-1} e^{-a/h}` (formula (2.8)).
* `Prop21Concl F A G P`: the conclusion (2.9)–(2.10) of Proposition 2.1 for a function
  `F(h, μ, ν, τ)`, the splitting determinant of the dimensionless problem (2.7):
  `F = (-8 A G(μ) + o(1)) τ² L_h` uniformly in `μ ∈ [-R₀, R₀]`, `|ν| ≤ ν₀ h` and
  `e^{-a/(2h)} ≤ |τ| ≤ h^{3P+2}`. The determinant `F` itself is constructed in Sections 5–6.
* `theorem_1_of_prop_2_1`: **the deduction of Theorem 1** in Section 2.2. With the dimensionless
  parameters (2.1), `ε = η^c` with `c > (3P + 2)/2` and `Δ = (Jg)² F` (formula (2.6)),
  `Δ(η^c, ε', η) = [-(8ω₂/g³) A G(μ) + o(1)] η^{2c - 1/2} exp[-πω₂/(2g√η)]` as `η → 0`,
  uniformly in `|ε'| ≤ K` (formula (1.7), for `ω₂ > 0`; the paper reduces `ω₂ < 0` to this case
  by the change `(α₂, A₂) ↦ (-α₂, -A₂)`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology
open scoped Real

/-- `L_h = h^{-1} e^{-a/h}` (formula (2.8)). -/
def Lh (h : ℝ) : ℝ := h⁻¹ * Real.exp (-(aSing / h))

/-- **The conclusion of Proposition 2.1** (formulas (2.9), (2.10)) for a function `F(h, μ, ν, τ)`:
for all `R₀, ν₀ > 0` and `ε > 0` there is `h₀ > 0` such that for `0 < h < h₀`, `μ ∈ [-R₀, R₀]`,
`|ν| ≤ ν₀ h` and complex `τ` with `e^{-a/(2h)} ≤ |τ| ≤ h^{3P+2}`,
`|F - (-8 A G(μ)) τ² L_h| ≤ ε |τ|² L_h`. -/
def Prop21Concl (F : ℝ → ℝ → ℝ → ℂ → ℂ) (A : ℝ) (G : ℝ → ℂ) (P : ℕ) : Prop :=
  ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ,
      Real.exp (-(aSing / (2 * h))) ≤ ‖τ‖ → ‖τ‖ ≤ h ^ (3 * P + 2) →
        ‖F h μ ν τ - (-8 * A * G μ) * τ ^ 2 * Lh h‖ ≤ ε * ‖τ‖ ^ 2 * Lh h

/-- Positive powers of `η` are eventually small as `η → 0+`. -/
theorem eventually_rpow_le {d K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ^ d ≤ K := by
  have h : Tendsto (fun η : ℝ => η ^ d) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
    rwa [Real.zero_rpow hd.ne'] at this
  exact (h.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hK)

/-- `e^{-x} ≤ N!/x^N` for `x > 0`. -/
theorem exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (N : ℕ) :
    Real.exp (-x) ≤ N.factorial / x ^ N := by
  have h := Real.pow_div_factorial_le_exp x hx.le N
  have hpos : 0 < x ^ N / N.factorial := by positivity
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (x ^ N / N.factorial)⁻¹ := inv_anti₀ hpos h
    _ = N.factorial / x ^ N := by rw [inv_div]

/-- `√η^n = η^{n/2}`. -/
theorem sqrt_pow_eq_rpow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) : √η ^ n = η ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη]
  congr 1
  ring

/-- The weak amplitude `τ = η^c/(Jg²)` lies in the range (2.10) for small `η`: the upper bound. -/
theorem eventually_tau_le {J g ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) {n : ℕ}
    (hc : (n : ℝ) / 2 < c) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ^ c / (J * g ^ 2) ≤ (g * √η / ω₂) ^ n := by
  have hK : 0 < J * g ^ 2 * (g / ω₂) ^ n := by positivity
  filter_upwards [self_mem_nhdsWithin, eventually_rpow_le (sub_pos.mpr hc) hK] with η hη h
  have hη0 : 0 < η := hη
  have hm : 0 < η ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hη0 _
  have hsplit : η ^ c = η ^ ((n : ℝ) / 2) * η ^ (c - n / 2) := by
    rw [← Real.rpow_add hη0]
    congr 1
    ring
  rw [div_pow, mul_pow, sqrt_pow_eq_rpow hη0.le, hsplit,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_pow] at h
  have hω : 0 < ω₂ ^ n := by positivity
  have h' : η ^ (c - n / 2) * ω₂ ^ n ≤ J * g ^ 2 * g ^ n := by
    rw [← mul_div_assoc, le_div_iff₀ hω] at h
    exact h
  calc η ^ ((n : ℝ) / 2) * η ^ (c - n / 2) * ω₂ ^ n
      = η ^ ((n : ℝ) / 2) * (η ^ (c - n / 2) * ω₂ ^ n) := by ring
    _ ≤ η ^ ((n : ℝ) / 2) * (J * g ^ 2 * g ^ n) := mul_le_mul_of_nonneg_left h' hm.le
    _ = g ^ n * η ^ ((n : ℝ) / 2) * (J * g ^ 2) := by ring

/-- The lower bound of (2.10): `e^{-a/(2h)} ≤ τ` for small `η`. -/
theorem eventually_exp_le_tau {J g ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Real.exp (-(aSing / (2 * (g * √η / ω₂)))) ≤ η ^ c / (J * g ^ 2) := by
  set b := π * ω₂ / (4 * g) with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * c)
  have hd : 0 < (N : ℝ) / 2 - c := by linarith
  have hK : 0 < b ^ N / (N.factorial * (J * g ^ 2)) := by positivity
  filter_upwards [self_mem_nhdsWithin, eventually_rpow_le hd hK] with η hη h
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have harg : aSing / (2 * (g * √η / ω₂)) = b / √η := by
    rw [aSing, hb]
    field_simp
    ring
  rw [harg]
  refine (exp_neg_le_factorial_div (div_pos hb0 hs) N).trans ?_
  have hsplit : η ^ c * η ^ ((N : ℝ) / 2 - c) = η ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_add hη0]
    congr 1
    ring
  have hpow : (b / √η) ^ N = b ^ N / η ^ ((N : ℝ) / 2) := by
    rw [div_pow, sqrt_pow_eq_rpow hη0.le]
  rw [hpow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hηc : 0 < η ^ c := Real.rpow_pos_of_pos hη0 c
  calc (N.factorial : ℝ) * η ^ ((N : ℝ) / 2) * (J * g ^ 2)
      = N.factorial * (J * g ^ 2) * (η ^ c * η ^ ((N : ℝ) / 2 - c)) := by rw [hsplit]; ring
    _ ≤ N.factorial * (J * g ^ 2) * (η ^ c * (b ^ N / (N.factorial * (J * g ^ 2)))) := by
        gcongr
    _ = η ^ c * b ^ N := by
        field_simp

/-- **Deduction of Theorem 1 from Proposition 2.1** (Section 2.2): for `ε = η^c` with
`c > (3P + 2)/2` and `Δ = (Jg)² F` with the parameters (2.1),
`Δ = [-(8ω₂/g³) A G(μ) + o(1)] η^{2c - 1/2} exp[-πω₂/(2g√η)]` as `η → 0+`, uniformly in
`|ε'| ≤ K` (formula (1.7)). -/
theorem theorem_1_of_prop_2_1 {F : ℝ → ℝ → ℝ → ℂ → ℂ} {A : ℝ} {G : ℝ → ℂ} {P : ℕ}
    (hF : Prop21Concl F A G P) {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : ((3 * P + 2 : ℕ) : ℝ) / 2 < c) {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      ‖((J * g) ^ 2 : ℂ) * F (g * √η / ω₂) (ε' / (J * g ^ 2)) (ω₁ * √η / g)
          ((η ^ c / (J * g ^ 2) : ℝ) : ℂ)
        - (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) *
            ((η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η))) : ℝ) : ℂ)‖
        ≤ ε * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
  set R₀ := K / (J * g ^ 2) + 1 with hR₀
  set ν₀ := |ω₁| * ω₂ / g ^ 2 + 1 with hν₀
  obtain ⟨h₀, hh₀, hmain⟩ := hF R₀ ν₀ (by positivity) (by positivity) (ε * g ^ 3 / ω₂)
    (by positivity)
  have hcont : Tendsto (fun η : ℝ => g * √η / ω₂) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun η : ℝ => g * √η / ω₂ := by fun_prop
    have := hc'.tendsto (0 : ℝ)
    simpa using this
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), g * √η / ω₂ < h₀ :=
    (hcont.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hh₀)
  filter_upwards [self_mem_nhdsWithin, hsmall, eventually_tau_le hJ hg hω₂ hc,
    eventually_exp_le_tau (c := c) hJ hg hω₂] with η hη h1 h2 h3
  intro ε' hε'
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  set h := g * √η / ω₂ with hh
  have hh0 : 0 < h := by positivity
  set τ := η ^ c / (J * g ^ 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hnorm : ‖((τ : ℝ) : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  -- the parameters lie in the ranges of Proposition 2.1
  have hμ : ε' / (J * g ^ 2) ∈ Icc (-R₀) R₀ := by
    have hJg : 0 < J * g ^ 2 := by positivity
    constructor
    · rw [hR₀, le_div_iff₀ hJg]
      have := hε'.1
      have : -(K / (J * g ^ 2) + 1) * (J * g ^ 2) = -K - J * g ^ 2 := by field_simp; ring
      nlinarith
    · rw [hR₀, div_le_iff₀ hJg]
      have := hε'.2
      have : (K / (J * g ^ 2) + 1) * (J * g ^ 2) = K + J * g ^ 2 := by field_simp
      nlinarith
  have hν : |ω₁ * √η / g| ≤ ν₀ * h := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hg, hν₀, hh]
    have e : (|ω₁| * ω₂ / g ^ 2 + 1) * (g * √η / ω₂) = |ω₁| * √η / g + g * √η / ω₂ := by
      field_simp
    rw [e]
    have : 0 ≤ g * √η / ω₂ := by positivity
    linarith
  have key := hmain h hh0 h1 _ hμ _ hν ((τ : ℝ) : ℂ) (by rw [hnorm]; exact h3)
    (by rw [hnorm]; exact h2)
  rw [hnorm] at key
  -- `(Jg)² τ² L_h = (ω₂/g³) η^{2c - 1/2} exp[-πω₂/(2g√η)]`
  set X := η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hid : (J * g) ^ 2 * (τ ^ 2 * Lh h) = ω₂ / g ^ 3 * X := by
    have e1 : τ ^ 2 = η ^ (2 * c) / (J * g ^ 2) ^ 2 := by
      rw [hτ, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]
      congr 2
      push_cast
      ring
    have e2 : η ^ (2 * c - 1 / 2) = η ^ (2 * c) / √η := by
      rw [Real.rpow_sub hη0, Real.sqrt_eq_rpow]
    have e3 : aSing / h = π * ω₂ / (2 * g * √η) := by
      rw [aSing, hh]
      field_simp
    rw [Lh, e1, hX, e2, e3, hh]
    field_simp
  -- conclude
  have hdiff : ((J * g) ^ 2 : ℂ) * F h (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((τ : ℝ) : ℂ)
        - (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) * ((X : ℝ) : ℂ)
      = ((J * g) ^ 2 : ℂ) * (F h (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((τ : ℝ) : ℂ)
        - (-8 * A * G (ε' / (J * g ^ 2))) * ((τ : ℝ) : ℂ) ^ 2 * (Lh h : ℂ)) := by
    have hidC : ((J * g) ^ 2 : ℂ) * (((τ : ℝ) : ℂ) ^ 2 * (Lh h : ℂ))
        = ((ω₂ / g ^ 3 : ℝ) : ℂ) * ((X : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hid
    have e : (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) * ((X : ℝ) : ℂ)
        = (-8 * A * G (ε' / (J * g ^ 2))) * (((ω₂ / g ^ 3 : ℝ) : ℂ) * ((X : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [e, ← hidC]
    ring
  rw [hdiff, norm_mul]
  have hJg2 : ‖((J * g) ^ 2 : ℂ)‖ = (J * g) ^ 2 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hJ.le,
      Real.norm_of_nonneg hg.le]
  rw [hJg2]
  calc (J * g) ^ 2 * ‖F h (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((τ : ℝ) : ℂ)
        - (-8 * A * G (ε' / (J * g ^ 2))) * ((τ : ℝ) : ℂ) ^ 2 * (Lh h : ℂ)‖
      ≤ (J * g) ^ 2 * (ε * g ^ 3 / ω₂ * τ ^ 2 * Lh h) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = ε * g ^ 3 / ω₂ * ((J * g) ^ 2 * (τ ^ 2 * Lh h)) := by ring
    _ = ε * X := by
        rw [hid]
        field_simp

end Separatrix.Dynamics
