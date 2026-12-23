module

public import Separatrix.Dynamics.PaperSec132A
public import Separatrix.Dynamics.CylEntries
public import Separatrix.Dynamics.Main
public import Separatrix.Dynamics.AllCTheorem1

/-!
# Section 13.2: the entries of the matrix `D` and the factor (13.4)

The formulas of the heuristic argument of Section 13.2 on the exponent `c`. For the problem frozen
in the slow angle, `K = (1 + s) + μM(θ) + r cos θ`, they are proved here.

* `sec132_slow_integral`: `-s ∫ 2 cosh^{-2}(t√(1 + s)) dt = -4s/√(1 + s)`.
* `sec132_slow_entry`: this number is exactly the slow entry `∂²_x 𝒟(0, 0)` for `K = 1 + s cos x`,
  `ω = (0, 1/h)`.
* `sec132_fast_entry`: the fast entry is `-2√(1 + s) L_{h'} (r' G(μ') + o(|r'|))` for
  `|r| ≥ e^{-a/(2h)}`, the lower bound of Proposition 2.1.
* `Theta134`: the factor `Θ(s)` of (13.4). `Theta134_product`: the product of the two expressions is
  exactly `8 G(μ) s r L_h Θ(s)`. `sec132_formula_13_4`: the product of the slow entry and of the
  fast entry of the frozen problem is `8 G(μ) s r L_h Θ(s)` with a small relative error.
* `Main.eq_13_4`: **formula (13.4) for the splitting itself**, in the original variables, for every
  `f` and for all small `ε`.
* `Theta134_asymp`: **`Θ(s) = exp[as/(2h)](1 + O(s + s²/h))`**, uniformly in `h > 0`;
  `Theta134_example`: for `G = G_{cos 4θ, cos θ}`.
* `Theta134_exponent`, `Theta134_limits`: `aτ/(2h) = (π|ω̄₂|/(4Jg³)) η^{c - 1/2}`; along `ε = η^c`
  the factor tends to `1` for `c > 1/2`, to `exp[π|ω̄₂|/(4Jg³)] ≠ 1` for `c = 1/2`, and to `+∞`
  for `c < 1/2`.

What these formulas predict for the exponent `c` is proved in `Dynamics/AllCTheorem1.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The factor (13.4) -/

/-- **The slow entry in Section 13.2**: `-s ∫ 2 cosh^{-2}(t√(1 + s)) dt = -4s/√(1 + s)`. -/
theorem sec132_slow_integral {s : ℝ} (hs : 0 < 1 + s) :
    -s * ∫ t : ℝ, 2 / Real.cosh (t * √(1 + s)) ^ 2 = -4 * s / √(1 + s) := by
  have h1 := Measure.integral_comp_mul_right (fun t : ℝ => 2 / Real.cosh t ^ 2) (√(1 + s))
  rw [integral_two_div_cosh_sq] at h1
  have h2 : 0 < √(1 + s) := Real.sqrt_pos.mpr hs
  rw [h1, abs_of_pos (inv_pos.mpr h2), smul_eq_mul]
  field_simp

/-- **The factor `Θ(s)` of (13.4)** for a coefficient `G`:
`Θ(s) = (1 + s)^{-3/2} exp[(a/h)(1 - (1 + s)^{-1/2})] G(μ/(1 + s))/G(μ)`. -/
def Theta134 (G : ℝ → ℝ) (μ h s : ℝ) : ℝ :=
  (1 + s) ^ (-(3 / 2) : ℝ) * Real.exp (aSing / h * (1 - 1 / √(1 + s))) * (G (μ / (1 + s)) / G μ)

/-- `(1 + s)^{-3/2} = 1/√(1 + s)³`. -/
theorem s133_rpow {s : ℝ} (hs : 0 < 1 + s) : (1 + s) ^ (-(3 / 2) : ℝ) = (√(1 + s) ^ 3)⁻¹ := by
  rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num

/-- **Formula (13.4) as an identity**: the product of the slow entry
`-s ∫ 2 cosh^{-2}(t√(1 + s)) dt` and of the fast entry `-2√(1 + s) r' L_{h'} G(μ')`,
`h' = h√(1 + s)`, `μ' = μ/(1 + s)`, `r' = r/(1 + s)`, is exactly `8 G(μ) s r L_h Θ(s)`. -/
theorem Theta134_product (G : ℝ → ℝ) {μ h s : ℝ} (r : ℝ) (hs : 0 < 1 + s) (hh : 0 < h)
    (hG : G μ ≠ 0) :
    (-s * ∫ t : ℝ, 2 / Real.cosh (t * √(1 + s)) ^ 2)
        * (-2 * √(1 + s) * (r / (1 + s)) * Lh (h * √(1 + s)) * G (μ / (1 + s)))
      = 8 * G μ * s * r * Lh h * Theta134 G μ h s := by
  rw [sec132_slow_integral hs]
  unfold Theta134 Lh
  rw [s133_rpow hs]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs
  have hρ2 : 1 + s = ρ ^ 2 := by rw [hρ]; exact (Real.sq_sqrt hs.le).symm
  rw [← hρ]
  have e : Real.exp (-(aSing / (h * ρ)))
      = Real.exp (-(aSing / h)) * Real.exp (aSing / h * (1 - 1 / ρ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e, hρ2]
  field_simp
  ring

/-- `1 - 1/√(1 + s) - s/2 = -(√(1 + s) - 1)²(√(1 + s) + 2)/(2√(1 + s))`; for `|s| ≤ 1/2` it lies
between `-s²` and `0`. -/
theorem s133_exponent {s : ℝ} (hs : |s| ≤ 1 / 2) :
    1 - 1 / √(1 + s) - s / 2 ≤ 0 ∧ -s ^ 2 ≤ 1 - 1 / √(1 + s) - s / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  have hs0 : 0 < 1 + s := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs0
  have hρ2 : ρ ^ 2 = 1 + s := by rw [hρ]; exact Real.sq_sqrt hs0.le
  have hρ1 : 7 / 10 ≤ ρ := by nlinarith
  have hsρ : s = ρ ^ 2 - 1 := by linarith
  rw [← hρ, hsρ]
  have e : 1 - 1 / ρ - (ρ ^ 2 - 1) / 2 = -((ρ - 1) ^ 2 * (ρ + 2) / (2 * ρ)) := by
    field_simp
    ring
  rw [e]
  constructor
  · have : 0 ≤ (ρ - 1) ^ 2 * (ρ + 2) / (2 * ρ) := by positivity
    linarith
  · rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have e2 : (ρ ^ 2 - 1) ^ 2 * (2 * ρ) = (ρ - 1) ^ 2 * ((ρ + 1) ^ 2 * (2 * ρ)) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [mul_pos hρ0 hρ0]

/-- The factor `A(s) = (1 + s)^{-3/2} G(μ/(1 + s))/G(μ)` is differentiable at `s = 0`, and
`A(0) = 1`. -/
theorem s133_prefactor {G : ℝ → ℝ} {μ : ℝ} (hG : DifferentiableAt ℝ G μ) (hG0 : G μ ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ => (1 + s) ^ (-(3 / 2) : ℝ) * (G (μ / (1 + s)) / G μ)) 0 ∧
      (1 + (0 : ℝ)) ^ (-(3 / 2) : ℝ) * (G (μ / (1 + 0)) / G μ) = 1 := by
  constructor
  · have h1 : DifferentiableAt ℝ (fun s : ℝ => 1 + s) 0 := by fun_prop
    have h2 : DifferentiableAt ℝ (fun s : ℝ => μ / (1 + s)) 0 :=
      (differentiableAt_const μ).div h1 (by norm_num)
    have h3 : DifferentiableAt ℝ G (μ / (1 + 0)) := by rwa [add_zero, div_one]
    exact (h1.rpow_const (Or.inl (by norm_num))).mul
      ((DifferentiableAt.comp (g := G) (f := fun s : ℝ => μ / (1 + s)) 0 h3 h2).div_const _)
  · rw [add_zero, div_one, div_self hG0, Real.one_rpow, mul_one]

/-- **`Θ(s) = exp[as/(2h)](1 + O(s + s²/h))` as `s → 0`** (Section 13.2), uniformly in `h > 0`. -/
theorem Theta134_asymp {G : ℝ → ℝ} {μ : ℝ} (hG : DifferentiableAt ℝ G μ) (hG0 : G μ ≠ 0) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → ∀ s : ℝ, |s| ≤ s₀ →
      |Theta134 G μ h s * Real.exp (-(aSing * s / (2 * h))) - 1| ≤ C * (|s| + s ^ 2 / h) := by
  obtain ⟨hAd, hA0⟩ := s133_prefactor hG hG0
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun s : ℝ => (1 + s) ^ (-(3 / 2) : ℝ)
    * (G (μ / (1 + s)) / G μ) := ⟨_, rfl⟩
  have hA0' : A 0 = 1 := by rw [hA]; exact hA0
  rw [← hA] at hAd
  obtain ⟨C₁, hC₁, hO⟩ := hAd.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hO
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hO
  have ha := aSing_pos
  refine ⟨C₁ + aSing, min (ε / 2) (1 / 2), by positivity, by positivity, fun h hh s hs => ?_⟩
  have hs1 : |s| ≤ ε / 2 := hs.trans (min_le_left _ _)
  have hs2 : |s| ≤ 1 / 2 := hs.trans (min_le_right _ _)
  have h1 : |A s - 1| ≤ C₁ * |s| := by
    have h2 := hball (y := s) (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [sub_zero, hA0', Real.norm_eq_abs, Real.norm_eq_abs] at h2
    exact h2
  obtain ⟨hE1, hE2⟩ := s133_exponent hs2
  obtain ⟨E, hE⟩ : ∃ E, E = aSing / h * (1 - 1 / √(1 + s) - s / 2) := ⟨_, rfl⟩
  have hah : 0 < aSing / h := by positivity
  have hE0 : E ≤ 0 := by rw [hE]; exact mul_nonpos_of_nonneg_of_nonpos hah.le hE1
  have hEl : -(aSing * (s ^ 2 / h)) ≤ E := by
    rw [hE]
    calc -(aSing * (s ^ 2 / h)) = aSing / h * -s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE2 hah.le
  have e1 : Theta134 G μ h s * Real.exp (-(aSing * s / (2 * h))) = A s * Real.exp E := by
    unfold Theta134
    rw [hA, hE]
    have e2 : Real.exp (aSing / h * (1 - 1 / √(1 + s) - s / 2))
        = Real.exp (aSing / h * (1 - 1 / √(1 + s))) * Real.exp (-(aSing * s / (2 * h))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e2]
    ring
  rw [e1]
  have h3 : Real.exp E ≤ 1 := Real.exp_le_one_iff.mpr hE0
  have h4 : 0 < Real.exp E := Real.exp_pos E
  have h5 : E + 1 ≤ Real.exp E := Real.add_one_le_exp E
  have e3 : A s * Real.exp E - 1 = (A s - 1) * Real.exp E + (Real.exp E - 1) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have h6 : |(A s - 1) * Real.exp E| ≤ C₁ * |s| := by
    rw [abs_mul, abs_of_pos h4]
    calc |A s - 1| * Real.exp E ≤ |A s - 1| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ C₁ * |s| := by rw [mul_one]; exact h1
  have h7 : |Real.exp E - 1| ≤ aSing * (s ^ 2 / h) := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h8 : 0 ≤ aSing * |s| := by positivity
  have h9 : 0 ≤ C₁ * (s ^ 2 / h) := by positivity
  linarith

/-- **The example of Proposition 2.2**: for `G = G_{cos 4θ, cos θ}`, which is positive, the factor
(13.4) has the asymptotics `Θ(s) = exp[as/(2h)](1 + O(s + s²/h))` for every real `μ`. -/
theorem Theta134_example (μ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → ∀ s : ℝ, |s| ≤ s₀ →
      |Theta134 (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) μ h s
        * Real.exp (-(aSing * s / (2 * h))) - 1| ≤ C * (|s| + s ^ 2 / h) := by
  obtain ⟨-, ⟨G, hG, -, hreal⟩, hbd, ⟨hT, -⟩, -⟩ := Main.theorem_2 (J := 1) (g := 1) (ω₁ := 1)
    (ω₂ := 1) (c := 5) (K := 1) one_pos one_pos one_ne_zero (by norm_num) one_pos
  have h1 : Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) = fun μ : ℝ => (G μ).re := by
    funext μ
    rw [← hreal μ, Complex.ofReal_re]
  have hd : DifferentiableAt ℝ (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) μ := by
    rw [h1]
    have h2 : HasDerivAt (fun μ : ℝ => G μ) (deriv G μ) μ := ((hG μ).hasDerivAt).comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt μ h2).differentiableAt
  refine Theta134_asymp hd (ne_of_gt (lt_of_lt_of_le ?_ (hbd μ).2.2))
  have h3 := hT 1
  positivity

/-! ## The factor in the original variables -/

/-- **The exponent of (13.4) in the original variables**: for `h = g√η/|ω̄₂|` and `s = τ = ε/(Jg²)`,
`ε = η^c`, one has `aτ/(2h) = (π|ω̄₂|/(4Jg³)) η^{c - 1/2}`. -/
theorem Theta134_exponent {J g ω₂ c η : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hη : 0 < η) :
    aSing * (η ^ c / (J * g ^ 2)) / (2 * (g * √η / |ω₂|))
      = π * |ω₂| / (4 * J * g ^ 3) * η ^ (c - 1 / 2) := by
  have hω : 0 < |ω₂| := abs_pos.mpr hω₂
  have h1 : 0 < √η := Real.sqrt_pos.mpr hη
  have h2 : η ^ (c - 1 / 2) = η ^ c / √η := by
    rw [Real.rpow_sub hη, Real.sqrt_eq_rpow]
  rw [h2]
  unfold aSing
  field_simp
  ring

/-- `Θ(s) = A(s) exp[(as/(2h)) B(s)]` with `B(s) = 2/(√(1 + s)(√(1 + s) + 1))`, `B(0) = 1`. -/
theorem Theta134_eq (G : ℝ → ℝ) (μ : ℝ) {h s : ℝ} (hs : 0 < 1 + s) :
    Theta134 G μ h s = (1 + s) ^ (-(3 / 2) : ℝ) * (G (μ / (1 + s)) / G μ)
      * Real.exp (aSing * s / (2 * h) * (2 / (√(1 + s) * (√(1 + s) + 1)))) := by
  unfold Theta134
  have e : aSing / h * (1 - 1 / √(1 + s))
      = aSing * s / (2 * h) * (2 / (√(1 + s) * (√(1 + s) + 1))) := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs
    have hρ2 : ρ ^ 2 = 1 + s := by rw [hρ]; exact Real.sq_sqrt hs.le
    have hsρ : s = (ρ - 1) * (ρ + 1) := by linear_combination -hρ2
    rw [← hρ, hsρ]
    have h1 : ρ + 1 ≠ 0 := by positivity
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    field_simp
  rw [e]
  ring

/-- **The factor (13.4) along `ε = η^c`** (Section 13.2, the example `s = r = τ`): as `η → 0+` it
tends to `1` for `c > 1/2`, to `exp[π|ω̄₂|/(4Jg³)] ≠ 1` for `c = 1/2`, and to `+∞` for
`0 < c < 1/2`. -/
theorem Theta134_limits {G : ℝ → ℝ} {μ : ℝ} (hG : DifferentiableAt ℝ G μ) (hG0 : G μ ≠ 0)
    {J g ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) :
    (1 / 2 < c → Tendsto (fun η : ℝ => Theta134 G μ (g * √η / |ω₂|) (η ^ c / (J * g ^ 2)))
      (𝓝[>] 0) (𝓝 1)) ∧
    (c = 1 / 2 → Tendsto (fun η : ℝ => Theta134 G μ (g * √η / |ω₂|) (η ^ c / (J * g ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.exp (π * |ω₂| / (4 * J * g ^ 3)))) ∧
        Real.exp (π * |ω₂| / (4 * J * g ^ 3)) ≠ 1) ∧
    (c < 1 / 2 → Tendsto (fun η : ℝ => Theta134 G μ (g * √η / |ω₂|) (η ^ c / (J * g ^ 2)))
      (𝓝[>] 0) atTop) := by
  have hω : 0 < |ω₂| := abs_pos.mpr hω₂
  have hx0 : 0 < π * |ω₂| / (4 * J * g ^ 3) := by
    have := Real.pi_pos
    positivity
  obtain ⟨x, hx⟩ : ∃ x, x = π * |ω₂| / (4 * J * g ^ 3) := ⟨_, rfl⟩
  rw [← hx] at hx0 ⊢
  -- `s(η) → 0`
  have hs : Tendsto (fun η : ℝ => η ^ c / (J * g ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => η ^ c) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
      rw [Real.zero_rpow hc.ne'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 := h1.div_const (J * g ^ 2)
    rwa [zero_div] at h3
  obtain ⟨hAd, hA0⟩ := s133_prefactor hG hG0
  have hA := hAd.continuousAt.tendsto.comp hs
  rw [hA0] at hA
  have hB : Tendsto (fun η : ℝ => 2 / (√(1 + η ^ c / (J * g ^ 2))
      * (√(1 + η ^ c / (J * g ^ 2)) + 1))) (𝓝[>] 0) (𝓝 1) := by
    have h1 : ContinuousAt (fun s : ℝ => 2 / (√(1 + s) * (√(1 + s) + 1))) 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      norm_num
    have h2 := h1.tendsto.comp hs
    have e : (2 : ℝ) / (√(1 + 0) * (√(1 + 0) + 1)) = 1 := by norm_num
    rw [e] at h2
    exact h2
  have heq : (fun η : ℝ => ((1 + η ^ c / (J * g ^ 2)) ^ (-(3 / 2) : ℝ)
        * (G (μ / (1 + η ^ c / (J * g ^ 2))) / G μ))
        * Real.exp (x * η ^ (c - 1 / 2) * (2 / (√(1 + η ^ c / (J * g ^ 2))
          * (√(1 + η ^ c / (J * g ^ 2)) + 1)))))
      =ᶠ[𝓝[>] 0] fun η : ℝ => Theta134 G μ (g * √η / |ω₂|) (η ^ c / (J * g ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : 0 < η := hη
    have h1 : 0 < 1 + η ^ c / (J * g ^ 2) := by positivity
    rw [Theta134_eq G μ h1, Theta134_exponent hJ hg hω₂ hη0, hx]
  refine ⟨fun hc1 => ?_, fun hc1 => ⟨?_, ?_⟩, fun hc1 => ?_⟩
  · refine Tendsto.congr' heq ?_
    have h1 : Tendsto (fun η : ℝ => η ^ (c - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : 0 < c - 1 / 2 := by linarith
      have h2 := (Real.continuousAt_rpow_const 0 (c - 1 / 2) (Or.inr h3.le)).tendsto
      rw [Real.zero_rpow h3.ne'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h2 := ((h1.const_mul x).mul hB).rexp
    rw [mul_zero, zero_mul, Real.exp_zero] at h2
    have h3 := hA.mul h2
    rw [one_mul] at h3
    exact h3
  · refine Tendsto.congr' heq ?_
    have h1 : Tendsto (fun η : ℝ => η ^ (c - 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
      rw [hc1, sub_self]
      simp only [Real.rpow_zero]
      exact tendsto_const_nhds
    have h2 := ((h1.const_mul x).mul hB).rexp
    rw [mul_one, mul_one] at h2
    have h3 := hA.mul h2
    rw [one_mul] at h3
    exact h3
  · exact fun h1 => hx0.ne' (Real.exp_eq_one_iff x |>.mp h1)
  · refine Tendsto.congr' heq ?_
    have h1 : Tendsto (fun η : ℝ => η ^ (c - 1 / 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have h2 := (h1.const_mul_atTop hx0).atTop_mul_pos one_pos hB
    exact hA.pos_mul_atTop one_pos (Real.tendsto_exp_atTop.comp h2)

/-! ## The slow entry -/

/-- The Fourier coefficients of `s cos x`. -/
def cSlow (s : ℝ) (k : ℤ × ℤ) : ℂ := if k = (1, 0) ∨ k = (-1, 0) then (s : ℂ) / 2 else 0

/-- `1 + Σ_k c_k e^{ik·α} = 1 + s cos x`. -/
theorem Kc_cSlow (s : ℝ) (α : ℂ × ℂ) : Two.Kc (cSlow s) α = 1 + s * Complex.cos α.1 := by
  have h1 : ∀ k ∉ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)), cSlow s k * Two.eK k α = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    unfold cSlow
    rw [ite_eq_right hk, zero_mul]
  unfold Two.Kc
  rw [tsum_eq_sum h1, Finset.sum_pair (by decide)]
  unfold cSlow Two.eK
  rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), Complex.cos]
  have e1 : I * (((1 : ℤ) : ℂ) * α.1 + ((0 : ℤ) : ℂ) * α.2) = α.1 * I := by push_cast; ring
  have e2 : I * (((-1 : ℤ) : ℂ) * α.1 + ((0 : ℤ) : ℂ) * α.2) = -α.1 * I := by push_cast; ring
  simp only [e1, e2]
  ring

/-- The square root `√(1 + s cos x)` for complex `x`. -/
def rhoS (s : ℝ) (x : ℂ) : ℂ := (1 + s * Complex.cos x) ^ (1 / 2 : ℂ)

/-- `Re(1 + s cos x) > 0`, `ρ² = 1 + s cos x`, `|ρ - 1| ≤ 1/10` for `|Im x| < 1`, `|s| ≤ 1/20`. -/
theorem rhoS_facts {s : ℝ} (hs : |s| ≤ 1 / 20) {x : ℂ} (hx : |x.im| < 1) :
    0 < (1 + s * Complex.cos x).re ∧ rhoS s x ^ 2 = 1 + s * Complex.cos x ∧
      ‖rhoS s x - 1‖ ≤ 1 / 10 := by
  have hcos : ‖Complex.cos x‖ ≤ 2 := by
    have h1 : ‖Complex.cos x‖ ≤ Real.cosh x.im := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat, Real.cosh_eq]
      refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
      have e1 : (x * I).re = -x.im := by simp
      have e2 : (-x * I).re = x.im := by simp
      rw [Complex.norm_exp, Complex.norm_exp, e1, e2, add_comm]
    have h2 : Real.cosh x.im ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_one]
      exact hx.le
    have h3 : Real.cosh 1 ≤ 2 := by
      rw [Real.cosh_eq]
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    linarith
  have hsc : ‖(s : ℂ) * Complex.cos x‖ ≤ 1 / 10 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |s| * ‖Complex.cos x‖ ≤ 1 / 20 * 2 := mul_le_mul hs hcos (norm_nonneg _) (by norm_num)
      _ = 1 / 10 := by norm_num
  have hre : 0 < (1 + s * Complex.cos x).re := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hsc)).1
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hsq : rhoS s x ^ 2 = 1 + s * Complex.cos x := by
    unfold rhoS
    rw [← Complex.cpow_nat_mul]
    norm_num
  refine ⟨hre, hsq, ?_⟩
  -- `ρ - 1 = s cos x/(ρ + 1)` and `Re ρ ≥ 0`
  have hρre : 0 ≤ (rhoS s x).re := by
    have h1 : rhoS s x = Complex.exp (Complex.log (1 + s * Complex.cos x) * (1 / 2)) := by
      unfold rhoS
      rw [Complex.cpow_def_of_ne_zero (by
        intro h2
        rw [h2] at hre
        simp at hre)]
    rw [h1, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have h2 : (Complex.log (1 + s * Complex.cos x) * (1 / 2)).im
        = Complex.arg (1 + s * Complex.cos x) / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, mul_comm,
        Complex.im_ofReal_mul, Complex.log_im]
      ring
    rw [h2]
    have h3 := Complex.neg_pi_lt_arg (1 + s * Complex.cos x)
    have h4 := Complex.arg_le_pi (1 + s * Complex.cos x)
    exact ⟨by linarith, by linarith⟩
  have h1 : 1 ≤ ‖rhoS s x + 1‖ := by
    have h2 := Complex.re_le_norm (rhoS s x + 1)
    rw [Complex.add_re, Complex.one_re] at h2
    linarith
  have h2 : (rhoS s x - 1) * (rhoS s x + 1) = s * Complex.cos x := by
    linear_combination hsq
  have h3 := congrArg norm h2
  rw [norm_mul] at h3
  calc ‖rhoS s x - 1‖ = ‖rhoS s x - 1‖ * 1 := (mul_one _).symm
    _ ≤ ‖rhoS s x - 1‖ * ‖rhoS s x + 1‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ 1 / 10 := by rw [h3]; exact hsc

/-- `ρ' = -s sin x/(2ρ)`. -/
theorem hasDerivAt_rhoS {s : ℝ} (hs : |s| ≤ 1 / 20) {x : ℂ} (hx : |x.im| < 1) :
    HasDerivAt (rhoS s) (-(s * Complex.sin x) / (2 * rhoS s x)) x := by
  obtain ⟨hre, hsq, -⟩ := rhoS_facts hs hx
  have hsl : 1 + s * Complex.cos x ∈ Complex.slitPlane := Or.inl hre
  have h1 : HasDerivAt (fun x : ℂ => 1 + s * Complex.cos x) (s * -Complex.sin x) x :=
    ((Complex.hasDerivAt_cos x).const_mul (s : ℂ)).const_add 1
  have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) hsl
  refine h2.congr_deriv ?_
  have hρ0 : rhoS s x ≠ 0 := by
    intro h3
    rw [h3] at hsq
    rw [← hsq] at hre
    simp at hre
  have h3 : (1 + s * Complex.cos x) ^ ((1 / 2 : ℂ) - 1) = (rhoS s x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    unfold rhoS
    have hne : 1 + s * Complex.cos x ≠ 0 := Complex.slitPlane_ne_zero hsl
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  rw [h3]
  field_simp

/-- `8ρ''(0) = -4s/√(1 + s)`: the second derivative of `8ρ(x) - 8` at `x = 0`. -/
theorem rhoS_second {s : ℝ} (hs : |s| ≤ 1 / 20) :
    deriv (deriv fun x : ℂ => 8 * rhoS s x - 8) 0 = ((-4 * s / √(1 + s) : ℝ) : ℂ) := by
  have hO : {x : ℂ | |x.im| < 1} ∈ 𝓝 (0 : ℂ) := (isOpen_strip 1).mem_nhds (by
    change |(0 : ℂ).im| < 1
    simp)
  have h1 : deriv (fun x : ℂ => 8 * rhoS s x - 8)
      =ᶠ[𝓝 0] fun x => 8 * (-(s * Complex.sin x) / (2 * rhoS s x)) := by
    filter_upwards [hO] with x hx
    exact (((hasDerivAt_rhoS hs hx).const_mul 8).sub_const 8).deriv
  have h0 : |(0 : ℂ).im| < 1 := by simp
  obtain ⟨hre, hsq, -⟩ := rhoS_facts hs h0
  have hρ0 : rhoS s 0 = (√(1 + s) : ℝ) := by
    unfold rhoS
    obtain ⟨hs0, -, -, -, -⟩ := s133_sqrt hs
    rw [Complex.cos_zero, mul_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow hs0.le]
    push_cast
    rfl
  have hρne : 2 * rhoS s 0 ≠ 0 := by
    obtain ⟨hs0, h2, -, -, -⟩ := s133_sqrt hs
    rw [hρ0]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne')
  have h2 : HasDerivAt (fun x : ℂ => 8 * (-(s * Complex.sin x) / (2 * rhoS s x)))
      (8 * ((-(s * Complex.cos 0) * (2 * rhoS s 0) - -(s * Complex.sin 0)
        * (2 * (-(s * Complex.sin 0) / (2 * rhoS s 0)))) / (2 * rhoS s 0) ^ 2)) 0 :=
    ((((Complex.hasDerivAt_sin 0).const_mul (s : ℂ)).neg).div
      ((hasDerivAt_rhoS hs h0).const_mul 2) hρne).const_mul 8
  rw [h1.deriv_eq, h2.deriv, Complex.sin_zero, Complex.cos_zero, hρ0]
  obtain ⟨hs0, h3, h4, -, -⟩ := s133_sqrt hs
  have h5 : ((√(1 + s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h3.ne'
  push_cast
  field_simp
  ring

/-- **The slow entry of the matrix `D` in Section 13.2.** For the problem frozen in the slow angle
without the fast terms, `K = 1 + s cos x`, `ω = (0, 1/h)`, the entry `∂²_x 𝒟(0, 0)` is exactly
`-s ∫ 2 cosh^{-2}(t√(1 + s)) dt = -4s/√(1 + s)`. -/
theorem sec132_slow_entry :
    ∃ s₀ h₁ : ℝ, 0 < s₀ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ s : ℝ, |s| ≤ s₀ →
      (∀ α : ℂ × ℂ, Two.Kc (cSlow s) α = 1 + s * Complex.cos α.1) ∧
      hes11 (Two.Dsym (Two.TF (cSlow s) (0, 1 / h)) 0)
        = ((-s * ∫ t : ℝ, 2 / Real.cosh (t * √(1 + s)) ^ 2 : ℝ) : ℂ) := by
  have hb0 : ∀ k : ℤ × ℤ, (0 : ℝ) ≤ if k = (1, 0) ∨ k = (-1, 0) then 1 / 2 else 0 := fun k => by
    split_ifs <;> norm_num
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := Two.exists_gen_sol (M := TrigPoly.cos 1)
    (b := fun k => if k = (1, 0) ∨ k = (-1, 0) then 1 / 2 else 0) (R₀ := 0) Two.cos1_meanZero hb0
    (summable_of_ne_finset_zero (s := {(1, 0), (-1, 0)}) fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [ite_eq_right hk, mul_zero]) le_rfl
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 + 1 / Real.sinh 1 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQC : 0 < Q * C := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 20 + 8 * K₀ + 20 * (Q * C) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨1 / X, 1 / X, by positivity, by positivity, fun h hh hlt s hs =>
    ⟨Kc_cSlow s, ?_⟩⟩
  have hXi : 1 / X * X = 1 := by field_simp
  have hx0 : 0 < 1 / X := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / X := ⟨_, rfl⟩
  rw [← hx] at hs hlt hXi hx0
  have hx1 : 20 * x ≤ 1 := by
    rw [hX] at hXi
    nlinarith
  have hx2 : 8 * K₀ * x ≤ 1 := by
    rw [hX] at hXi
    nlinarith [mul_pos hx0 hQC, mul_pos hx0 (by linarith : 0 < K₀)]
  have hx3 : 20 * (Q * C) * x ≤ 1 := by
    rw [hX] at hXi
    nlinarith [mul_pos hx0 hQC, mul_pos hx0 (by linarith : 0 < K₀)]
  have hs20 : |s| ≤ 1 / 20 := by linarith
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', hnS, -, hone, -⟩ := hsol (1 / (4 * h)) h x hh (by linarith)
    (by rw [e]; norm_num) (by rw [e]; norm_num) hx0.le (by
      rw [e]
      nlinarith) 0
  rw [Two.Dreal_eq hh.ne'] at hone
  obtain ⟨H, hIs, -⟩ := hone (cSlow s) (fun k => by
    have h1 : Two.aM (TrigPoly.cos 1) 0 k = 0 := by
      unfold Two.aM
      split_ifs <;> simp
    change ‖cSlow s k‖ ≤ Two.aM (TrigPoly.cos 1) 0 k
      + x * (if k = (1, 0) ∨ k = (-1, 0) then 1 / 2 else 0)
    rw [h1, zero_add]
    unfold cSlow
    split_ifs with hk
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      linarith
    · simp)
  have hfar₁ := hIs.far Two.Dloc_subset_Dreal (Two.nrmS_nonneg H.S0) (by
    rw [← hQ]
    calc Q * Two.nrmS 1 S ≤ Q * (C * (h + x)) := mul_le_mul_of_nonneg_left hnS hQ0.le
      _ = Q * C * (h + x) := by ring
      _ ≤ Q * C * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hQC.le
      _ ≤ 1 / 10 := by linarith)
  -- the explicit solution `4ρ(x)(tanh u + 1) - 4`
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℂ × ℂ × ℂ → ℂ, F₂ = fun p =>
      4 * rhoS s p.2.1 * (Complex.sinh p.1 / Complex.cosh p.1 + 1) - 4 := ⟨_, rfl⟩
  have hρa : ∀ x : ℂ, |x.im| < 1 → AnalyticAt ℂ (rhoS s) x := by
    intro x hx'
    have hO : IsOpen {x : ℂ | |x.im| < 1} := isOpen_strip 1
    exact DifferentiableOn.analyticAt (s := {x : ℂ | |x.im| < 1})
      (fun y hy => (hasDerivAt_rhoS hs20 hy).differentiableAt.differentiableWithinAt)
      (hO.mem_nhds hx')
  have ha₂ : AnalyticOnNhd ℂ F₂ (Two.Dreal ×ˢ polyStrip 1) := by
    intro p hp
    have hc := Two.cosh_ne_zero_Dreal hp.1
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => rhoS s p.2.1) p :=
      (hρa p.2.1 hp.2.1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl
    have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Complex.sinh p.1 / Complex.cosh p.1) p :=
      ((Complex.differentiable_sinh.analyticAt p.1).comp_of_eq analyticAt_fst rfl).div
        ((Complex.differentiable_cosh.analyticAt p.1).comp_of_eq analyticAt_fst rfl) hc
    rw [hF₂]
    exact ((analyticAt_const.mul h1).mul (h2.add analyticAt_const)).sub analyticAt_const
  have hdu : ∀ p ∈ Two.Dreal ×ˢ polyStrip 1,
      dirD (1, 0, 0) F₂ p = rhoS s p.2.1 * psi0 p.1 ^ 2 := by
    intro p hp
    have hc := Two.cosh_ne_zero_Dreal hp.1
    have h1 := hasDerivAt_dirU (F := F₂) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (ha₂ p hp).differentiableAt
    have h2 : HasDerivAt (fun u => F₂ (u, p.2.1, p.2.2))
        (4 * rhoS s p.2.1 * ((Complex.cosh p.1 * Complex.cosh p.1
          - Complex.sinh p.1 * Complex.sinh p.1) / Complex.cosh p.1 ^ 2)) p.1 := by
      rw [hF₂]
      exact ((((Complex.hasDerivAt_sinh p.1).div (Complex.hasDerivAt_cosh p.1) hc).add_const
        1).const_mul (4 * rhoS s p.2.1)).sub_const 4
    have h3 := h1.unique h2
    change dirD (1, 0, 0) F₂ p = _ at h3
    rw [h3]
    unfold psi0
    have hcs := Complex.cosh_sq_sub_sinh_sq p.1
    field_simp
    linear_combination 4 * rhoS s p.2.1 * hcs
  have hdθ : ∀ p ∈ Two.Dreal ×ˢ polyStrip 1, dirD (0, 0, 1) F₂ p = 0 := by
    intro p hp
    have h1 := hasDerivAt_dirZ (F := F₂) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (ha₂ p hp).differentiableAt
    have h2 : (fun z' => F₂ (p.1, p.2.1, z')) = fun _ => F₂ (p.1, p.2.1, p.2.2) := by rw [hF₂]
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hsub : Dloc 1 ×ˢ polyStrip 1 ⊆ Two.Dreal ×ˢ polyStrip 1 :=
    prod_mono Two.Dloc_subset_Dreal subset_rfl
  have hfar₂ : Two.HJfar (Two.Kc (cSlow s)) (0, 1 / h) 1 F₂ := by
    refine ⟨ha₂.mono hsub, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨-, hsq, -⟩ := rhoS_facts hs20 hp.2.1
      have hψ : psi0 p.1 ≠ 0 := Two.psi0_ne_zero_Dloc hp.1
      rw [Two.dirD_angles, hdθ p (hsub hp), hdu p (hsub hp), Kc_cSlow, ← hsq]
      push_cast
      field_simp
      ring
    · obtain ⟨-, -, h1⟩ := rhoS_facts hs20 hp.2.1
      rw [hdu p (hsub hp), show rhoS s p.2.1 * psi0 p.1 ^ 2 - psi0 p.1 ^ 2
        = psi0 p.1 ^ 2 * (rhoS s p.2.1 - 1) by ring, norm_mul, norm_pow]
      calc ‖psi0 p.1‖ ^ 2 * ‖rhoS s p.2.1 - 1‖ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ‖psi0 p.1‖ ^ 2 / 10 := by ring
  have key : ∀ α ∈ polyStrip 1, Two.TF (cSlow s) (0, 1 / h) (0, α) = F₂ (0, α) := by
    intro α hα
    obtain ⟨C₁, hC₁⟩ := s133_decay hIs Two.Dloc_subset_Dreal hα
    refine s133_unique hfar₁ hfar₂ Two.isOpen_Dreal Two.isPreconnected_Dreal Two.Dloc_subset_Dreal
      hIs.analytic ha₂ hα hC₁ (C₂ := 8 * ‖rhoS s α.1‖) (fun L hL => ?_) Two.zero_mem_Dreal
    have hcosh : Real.cosh L ≠ 0 := (Real.cosh_pos L).ne'
    have e1 : Complex.sinh ((-L : ℝ) : ℂ) / Complex.cosh ((-L : ℝ) : ℂ) + 1
        = ((Real.exp (-L) / Real.cosh L : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Real.sinh_neg, Real.cosh_neg,
        ← Real.cosh_sub_sinh]
      push_cast
      have h2 : Complex.cosh (L : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_cosh]
        exact Complex.ofReal_ne_zero.mpr hcosh
      field_simp
      ring
    have e2 : F₂ (((-L : ℝ) : ℂ), α) + 4
        = 4 * rhoS s α.1 * ((Real.exp (-L) / Real.cosh L : ℝ) : ℂ) := by
      rw [← e1, hF₂]
      ring
    have hE := Real.exp_pos (-L)
    rw [e2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h3 : Real.exp (-L) / Real.cosh L ≤ Real.exp (-L) :=
      div_le_self hE.le (Real.one_le_cosh L)
    have h4 : 0 ≤ ‖rhoS s α.1‖ := norm_nonneg _
    calc 4 * ‖rhoS s α.1‖ * (Real.exp (-L) / Real.cosh L) ≤ 4 * ‖rhoS s α.1‖ * Real.exp (-L) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 8 * ‖rhoS s α.1‖ * Real.exp (-L) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
  -- the entry
  have hev : Two.Dsym (Two.TF (cSlow s) (0, 1 / h)) 0 =ᶠ[𝓝 0] fun α => 8 * rhoS s α.1 - 8 := by
    filter_upwards [(isOpen_polyStrip 1).mem_nhds (Two.zero_mem_polyStrip one_pos)] with α hα
    have h1 := key α hα
    have h2 := key (-α) (Two.neg_mem_polyStrip hα)
    have h3 : rhoS s (-α.1) = rhoS s α.1 := by unfold rhoS; rw [Complex.cos_neg]
    unfold Two.Dsym
    rw [neg_zero, h1, h2, hF₂]
    simp only [Complex.sinh_zero, Prod.fst_neg, h3]
    ring
  have han : AnalyticAt ℂ (Two.Dsym (Two.TF (cSlow s) (0, 1 / h)) 0) 0 :=
    Two.Dsym_analyticAt hIs Two.zero_mem_Dreal (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0
      (Two.zero_mem_polyStrip one_pos)
  rw [(Two.hes_congr han hev).1]
  unfold hes11
  simp only
  rw [rhoS_second hs20, sec132_slow_integral (s133_sqrt hs20).1]

/-! ## The fast entry -/

/-- The frozen profile of the example `f = cos x + cos θ` is `μM(θ) + r cos θ`. -/
theorem cFr_fEx {M : TrigPoly} (hM : M.MeanZero) (μ r : ℝ) :
    Cyl.cFr M fEx μ r = cPer M μ 0 r := by
  have hM0 : M.coeff 0 = 0 := hM
  have hI : Finset.Icc (-(fEx.deg : ℤ)) fEx.deg = {-1, 0, 1} := by decide
  funext k
  obtain ⟨a, b⟩ := k
  unfold Cyl.cFr cPer
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst ha hb
      simp [hM0, TrigPoly.cos]
    · subst ha
      rw [ite_eq_left ⟨rfl, hb⟩, hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp only [ite_true, hb, ite_false, zero_add]
      congr 2
      unfold fEx TrigPoly.cos
      by_cases h1 : b = 1
      · subst h1
        norm_num
      · by_cases h2 : b = -1
        · subst h2
          norm_num
        · simp [hb, h1, h2]
  · simp [ha]

/-- **The fast entry of the matrix `D` in Section 13.2.** For the frozen problem
`K = (1 + s) + μM(θ) + r cos θ`, with `h' = h√(1 + s)`, `μ' = μ/(1 + s)`, `r' = r/(1 + s)`:
`∂²_θ 𝒟(0, 0) = -2√(1 + s) L_{h'} (r' G_{M, cos θ}(μ') + o(|r'|))` as `h, r → 0`,
`|r| ≥ e^{-a/(2h)}`, uniformly in `|s| ≤ s₀`, `|μ| ≤ R₀`. -/
theorem sec132_fast_entry {M : TrigPoly} (hM : M.MeanZero) (hMpi : M.PeriodPi) {R₀ ε : ℝ}
    (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ h₀ r₀ s₀ : ℝ, 0 < h₀ ∧ 0 < r₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ s r : ℝ, |μ| ≤ R₀ →
      |s| ≤ s₀ → Real.exp (-(aSing / (2 * h))) ≤ |r| → |r| ≤ r₀ →
        ‖hes22 (Two.Dsym (Two.TF (cPer M μ s r) (0, 1 / h)) 0)
            - ((-2 * √(1 + s) * (r / (1 + s)) * Lh (h * √(1 + s))
              * Gfun M (TrigPoly.cos 1) (μ / (1 + s)) : ℝ) : ℂ)‖
          ≤ ε * √(1 + s) * |r / (1 + s)| * Lh (h * √(1 + s)) := by
  obtain ⟨r₁, h₁, hr₁, hh₁, H⟩ := sec132_periodic hM hR₀.le
  obtain ⟨C, h₂, z₀, hC, hh₂, hz₀, -, hF⟩ := Cyl.frozen_fast_entry_of_exp hM hMpi fEx
    (R₀ := 2 * R₀) (ε := ε) (by positivity) hε
  have hpf : fEx.pf = TrigPoly.cos 1 := (Main.theorem_2 (J := 1) (g := 1) (ω₁ := 1) (ω₂ := 1)
    (c := 5) (K := 1) one_pos one_pos one_ne_zero (by norm_num) one_pos).1.2.2.2.1
  have ha := aSing_pos
  refine ⟨min h₁ (min (h₂ / 2) (aSing / (8 * C))), min r₁ (z₀ / 2), min r₁ (1 / 20),
    by positivity, by positivity, by positivity, fun h hh hlt μ s r hμ hs hr2 hr => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  rw [le_min_iff] at hs hr
  obtain ⟨hs0, hρ0, hρ2, -, hρ3⟩ := s133_sqrt hs.2
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs.2
  obtain ⟨-, h22⟩ := H h hh hlt.1 μ s r hμ hs.1 hr.1
  have hh' : 0 < h * √(1 + s) := mul_pos hh hρ0
  have hlt' : h * √(1 + s) < h₂ := by
    calc h * √(1 + s) ≤ h * 2 := mul_le_mul_of_nonneg_left (by linarith) hh.le
      _ < h₂ := by linarith [hlt.2.1]
  have hinv : 1 / (1 + s) ≤ 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  have hμ' : μ / (1 + s) ∈ Icc (-(2 * R₀)) (2 * R₀) := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hs0, div_eq_mul_one_div]
    calc |μ| * (1 / (1 + s)) ≤ R₀ * 2 := mul_le_mul hμ hinv (by positivity) hR₀.le
      _ = 2 * R₀ := by ring
  have hr' : |r / (1 + s)| = |r| / (1 + s) := by rw [abs_div, abs_of_pos hs0]
  have hz1 : C * Real.exp (-(aSing / (h * √(1 + s)))) ≤ |r / (1 + s)| := by
    rw [hr', le_div_iff₀ hs0]
    have hρ4 : √(1 + s) ≤ 4 / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    -- `a/(h√(1 + s)) ≥ 3a/(4h)`
    have k1 : Real.exp (-(aSing / (h * √(1 + s))))
        ≤ Real.exp (-(aSing / (4 * h))) * Real.exp (-(aSing / (2 * h))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have k2 : aSing / (4 * h) + aSing / (2 * h) ≤ aSing / (h * √(1 + s)) := by
        rw [le_div_iff₀ hh']
        calc (aSing / (4 * h) + aSing / (2 * h)) * (h * √(1 + s))
            = 3 / 4 * aSing * √(1 + s) := by field_simp; ring
          _ ≤ 3 / 4 * aSing * (4 / 3) := by gcongr
          _ = aSing := by ring
      linarith
    have k3 : Real.exp (-(aSing / (4 * h))) ≤ 4 * h / aSing := by
      have k4 := Real.add_one_le_exp (aSing / (4 * h))
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith
    have k5 : C * (4 * h / aSing) * (1 + s) ≤ 1 := by
      have k6 : h * (8 * C) ≤ aSing := by
        have := hlt.2.2.le
        rwa [le_div_iff₀ (by positivity)] at this
      have k7 : C * (4 * h / aSing) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ ha]
        linarith
      calc C * (4 * h / aSing) * (1 + s) ≤ 1 / 2 * 2 := by gcongr; linarith
        _ = 1 := by norm_num
    calc C * Real.exp (-(aSing / (h * √(1 + s)))) * (1 + s)
        ≤ C * (4 * h / aSing * Real.exp (-(aSing / (2 * h)))) * (1 + s) := by
          gcongr
          exact k1.trans (mul_le_mul_of_nonneg_right k3 (Real.exp_pos _).le)
      _ = C * (4 * h / aSing) * (1 + s) * Real.exp (-(aSing / (2 * h))) := by ring
      _ ≤ 1 * Real.exp (-(aSing / (2 * h))) := by gcongr
      _ ≤ |r| := by rw [one_mul]; exact hr2
  have hz2 : |r / (1 + s)| ≤ z₀ := by
    rw [hr', div_eq_mul_one_div]
    calc |r| * (1 / (1 + s)) ≤ z₀ / 2 * 2 := mul_le_mul hr.2 hinv (by positivity) (by positivity)
      _ = z₀ := by ring
  have h3 := hF (h * √(1 + s)) hh' hlt' (μ / (1 + s)) hμ' 0 (r / (1 + s)) hz1 hz2
  unfold Cyl.FF at h3
  rw [cFr_fEx hM, hpf] at h3
  rw [h22]
  have e : ((√(1 + s) : ℝ) : ℂ) * hes22 (Two.Dsym (Two.TF (cPer M (μ / (1 + s)) 0 (r / (1 + s)))
        (0, 1 / (h * √(1 + s)))) 0)
      - ((-2 * √(1 + s) * (r / (1 + s)) * Lh (h * √(1 + s))
        * Gfun M (TrigPoly.cos 1) (μ / (1 + s)) : ℝ) : ℂ)
      = ((√(1 + s) : ℝ) : ℂ) * (hes22 (Two.Dsym (Two.TF (cPer M (μ / (1 + s)) 0 (r / (1 + s)))
        (0, 1 / (h * √(1 + s)))) 0) - ((-2 * Lh (h * √(1 + s)) * (r / (1 + s))
          * Gfun M (TrigPoly.cos 1) (μ / (1 + s)) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  calc √(1 + s) * _ ≤ √(1 + s) * (ε * |r / (1 + s)| * Lh (h * √(1 + s))) :=
        mul_le_mul_of_nonneg_left h3 hρ0.le
    _ = ε * √(1 + s) * |r / (1 + s)| * Lh (h * √(1 + s)) := by ring

/-- `L_{h√(1 + s)} = L_h (1 + s)^{-1/2} exp[(a/h)(1 - (1 + s)^{-1/2})]`. -/
theorem s133_Lh_change {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) :
    Lh (h * ρ) = Lh h / ρ * Real.exp (aSing / h * (1 - 1 / ρ)) := by
  unfold Lh
  have h3 : Real.exp (-(aSing / (h * ρ)))
      = Real.exp (-(aSing / h)) * Real.exp (aSing / h * (1 - 1 / ρ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h3]
  field_simp

/-- **The product of the two entries in Section 13.2 is the right-hand side of (13.4).** The product
of the slow entry `-s ∫ 2 cosh^{-2}(t√(1 + s)) dt` and of the fast entry `∂²_θ 𝒟(0, 0)` of the
frozen problem `K = (1 + s) + μM(θ) + r cos θ` is `8 G(μ) s r L_h Θ(s)`, `G = G_{M, cos θ}`, with an
error of at most `ε |s r| L_h (1 + s)^{-3/2} exp[(a/h)(1 - (1 + s)^{-1/2})]`, for small `h`, `r`,
`s` with `|r| ≥ e^{-a/(2h)}`, uniformly in `|μ| ≤ R₀`, `G(μ) ≠ 0`. The last two factors are those of
`Θ(s)`, so the error is relative. For the determinant itself see `Main.eq_13_4`. -/
theorem sec132_formula_13_4 {M : TrigPoly} (hM : M.MeanZero) (hMpi : M.PeriodPi) {R₀ ε : ℝ}
    (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ h₀ r₀ s₀ : ℝ, 0 < h₀ ∧ 0 < r₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ s r : ℝ, |μ| ≤ R₀ →
      Gfun M (TrigPoly.cos 1) μ ≠ 0 → |s| ≤ s₀ → Real.exp (-(aSing / (2 * h))) ≤ |r| → |r| ≤ r₀ →
        ‖((-s * ∫ t : ℝ, 2 / Real.cosh (t * √(1 + s)) ^ 2 : ℝ) : ℂ)
            * hes22 (Two.Dsym (Two.TF (cPer M μ s r) (0, 1 / h)) 0)
            - ((8 * Gfun M (TrigPoly.cos 1) μ * s * r * Lh h
              * Theta134 (Gfun M (TrigPoly.cos 1)) μ h s : ℝ) : ℂ)‖
          ≤ ε * |s| * |r| * Lh h
            * ((1 + s) ^ (-(3 / 2) : ℝ) * Real.exp (aSing / h * (1 - 1 / √(1 + s)))) := by
  obtain ⟨h₀, r₀, s₀, hh₀, hr₀, hs₀, H⟩ := sec132_fast_entry hM hMpi (ε := ε / 4) hR₀
    (by positivity)
  refine ⟨h₀, r₀, min s₀ (1 / 20), hh₀, hr₀, by positivity,
    fun h hh hlt μ s r hμ hG hs hr2 hr => ?_⟩
  rw [le_min_iff] at hs
  obtain ⟨hs0, hρ0, hρ2, -, -⟩ := s133_sqrt hs.2
  have h1 := H h hh hlt μ s r hμ hs.1 hr2 hr
  obtain ⟨X, hX⟩ : ∃ X, X = -4 * s / √(1 + s) := ⟨_, rfl⟩
  rw [← Theta134_product (Gfun M (TrigPoly.cos 1)) r hs0 hh hG, sec132_slow_integral hs0, ← hX,
    Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hX]
  rw [s133_rpow hs0]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
  rw [← hρ] at h1 hρ0 hρ2 ⊢
  have hL := Lh_pos hh
  have e1 : |-4 * s / ρ| = 4 * |s| / ρ := by
    rw [abs_div, abs_mul, abs_of_pos hρ0]
    norm_num
  have e2 : |r / (1 + s)| = |r| / (ρ * ρ) := by rw [abs_div, abs_of_pos hs0, hρ2]
  rw [e1, s133_Lh_change hh hρ0]
  rw [e2, s133_Lh_change hh hρ0] at h1
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (aSing / h * (1 - 1 / ρ)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  rw [← hE] at h1 ⊢
  calc 4 * |s| / ρ * _ ≤ 4 * |s| / ρ * (ε / 4 * ρ * (|r| / (ρ * ρ)) * (Lh h / ρ * E)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε * |s| * |r| * Lh h * ((ρ ^ 3)⁻¹ * E) := by field_simp

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Formula (13.4) for the splitting itself**, in the original variables, for every even `f`. Let
`h = g√η/|ω̄₂|`, `μ = ε'/(Jg²)`, `σ = εf̄₀/(Jg²)`, `f̄₀ = Σ_j f̂_{j,0}` (`f̄₀ = 1` for the example
`f = cos α₁ + cos α₂` of Theorem 2, then `σ = τ`). If `G(μ) ≠ 0`, `G = G_{M,p_f}`, then
`Δ = -(8|ω̄₂|/g³) A_f G(μ) ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)] · Θ(σ)`,
`Θ(σ) = (1 + σ)^{-3/2} exp[(a/h)(1 - (1 + σ)^{-1/2})] G(μ/(1 + σ))/G(μ)`,
with an error that is small relative to the exponential of the product, uniformly in `|ε'| ≤ K` and
in real `ε` with `e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ ρ`. In particular this holds for `ε = η^c` with every
`c > 0`. -/
theorem eq_13_4 (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) ≠ 0 → ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) → |ε| / (J * g ^ 2) ≤ ρ →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))
            * Theta134 (Gfun (dilate2 m) f.pf) (ε' / (J * g ^ 2)) (g * √η / |ω₂|)
              (ε * f.f0 / (J * g ^ 2)))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η))))) := by
  have hw : 0 < |ω₂| := abs_pos.mpr hω₂
  obtain ⟨ρ₀, hρ₀, hU⟩ := remark_1_3_all f hm (ω₁ := ω₁) hJ hg hω₂ hK (by positivity : 0 < δ / 2)
  obtain ⟨ρ₁, hρ₁, hC⟩ := s10_coeff_close (continuous_Gfun_pf f hm) hJ hg (-(8 * |ω₂|) * f.Af) K
    (by positivity : 0 < δ / 2)
  obtain ⟨d, hd⟩ : ∃ d, d = |f.f0| + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdf : |f.f0| ≤ d := by rw [hd]; linarith
  refine ⟨min ρ₀ (min (1 / (2 * d)) (ρ₁ / (2 * g ^ 2 * d))), by positivity, ?_⟩
  filter_upwards [hU, self_mem_nhdsWithin] with η hη hη' ε' hε' hGμ ε h1 h2
  have hη0 : 0 < η := hη'
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  obtain ⟨r1, r23⟩ := le_min_iff.mp h2
  obtain ⟨r2, r3⟩ := le_min_iff.mp r23
  have h5 := hη ε' hε' ε h1 r1
  obtain ⟨t, ht⟩ : ∃ t, t = |ε| / (J * g ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  rw [← ht] at r2 r3
  -- `|ε f̄₀/J| ≤ t g² d`
  have hsd : |ε * f.f0 / J| ≤ t * g ^ 2 * d := by
    rw [abs_div, abs_mul, abs_of_pos hJ, ht]
    calc |ε| * |f.f0| / J ≤ |ε| * d / J := by gcongr
      _ = |ε| / (J * g ^ 2) * g ^ 2 * d := by field_simp
  have hs1 : |ε * f.f0 / J| ≤ g ^ 2 / 2 := by
    refine hsd.trans ?_
    calc t * g ^ 2 * d ≤ 1 / (2 * d) * g ^ 2 * d := by gcongr
      _ = g ^ 2 / 2 := by field_simp
  have hs2 : |ε * f.f0 / J| < ρ₁ := by
    refine lt_of_le_of_lt hsd ?_
    calc t * g ^ 2 * d ≤ ρ₁ / (2 * g ^ 2 * d) * g ^ 2 * d := by gcongr
      _ = ρ₁ / 2 := by field_simp
      _ < ρ₁ := by linarith
  obtain ⟨b1, b2, -⟩ := gEff_bounds hg hs1
  have h7 := hC _ hs2 ε' hε'
  change |-(8 * |ω₂|) * f.Af / gEff J g f.f0 ε ^ 3
    * Gfun (dilate2 m) f.pf (ε' / (J * gEff J g f.f0 ε ^ 2))
      - -(8 * |ω₂|) * f.Af / g ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))| < δ / 2 at h7
  obtain ⟨G, hG⟩ : ∃ G, G = gEff J g f.f0 ε := ⟨_, rfl⟩
  rw [← hG] at b1 b2 h5 h7 ⊢
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
  -- `1 + σ = (g_ε/g)²`
  have e1 : 1 + ε * f.f0 / (J * g ^ 2) = (G / g) ^ 2 := by
    rw [div_pow, b1]
    field_simp
  have hpos : 0 < 1 + ε * f.f0 / (J * g ^ 2) := by rw [e1]; positivity
  have e2 : √(1 + ε * f.f0 / (J * g ^ 2)) = G / g := by rw [e1, Real.sqrt_sq (by positivity)]
  have e3 : ε' / (J * g ^ 2) / (1 + ε * f.f0 / (J * g ^ 2)) = ε' / (J * G ^ 2) := by
    rw [e1]
    field_simp
  have e4 : Real.exp (-(π * |ω₂| / (2 * G * √η))) = Real.exp (-(π * |ω₂| / (2 * g * √η)))
      * Real.exp (aSing / (g * √η / |ω₂|) * (1 - 1 / (G / g))) := by
    rw [← Real.exp_add]
    congr 1
    unfold aSing
    field_simp
    ring
  have key : -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
      * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))
      * Theta134 (Gfun (dilate2 m) f.pf) (ε' / (J * g ^ 2)) (g * √η / |ω₂|)
        (ε * f.f0 / (J * g ^ 2))
      = -(8 * |ω₂|) * f.Af / G ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * G ^ 2))
        * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * G * √η)))) := by
    unfold Theta134
    rw [s133_rpow hpos, e2, e3, e4]
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := ⟨_, rfl⟩
    obtain ⟨γ', hγ'⟩ : ∃ γ', γ' = Gfun (dilate2 m) f.pf (ε' / (J * G ^ 2)) := ⟨_, rfl⟩
    have hγ0 : γ ≠ 0 := by rw [hγ]; exact hGμ
    rw [← hγ, ← hγ']
    field_simp
  rw [key]
  refine h5.mono ?_
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * G * √η))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hX, ← sub_mul, abs_mul, abs_of_nonneg hX0, abs_sub_comm]
  have e5 : -(8 * |ω₂|) * f.Af / G ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * G ^ 2))
      - -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
      = -(8 * |ω₂|) * f.Af / G ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * G ^ 2))
        - -(8 * |ω₂|) * f.Af / g ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := by ring
  rw [e5]
  have h8 := mul_le_mul_of_nonneg_right h7.le hX0
  linarith

end Separatrix.Main
