module

public import Separatrix.Dynamics.Theorem1
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Proposition 2.1 from the Taylor coefficients of `F(τ)` (Section 10.1, Steps 5–6)

* `taylor_two_remainder`: Cauchy's inequality for the Taylor remainder of order three.
* `prop_2_1_of_coeffs`: **Step 6 of Section 10.1.** If `F(τ)` is analytic in the disc
  `|τ| < h^P` with `|F| ≤ C h^{-2} e^{-a/h}` (Lemma 7.3 with `N = 1`), `F(0) = 0`,
  `|[τ¹] F| ≤ C h^{-1} e^{-2a/h}` and `[τ²] F = (-8 A G(μ) + o(1)) L_h` (formula (10.7)), then
  the conclusion (2.9)–(2.10) of Proposition 2.1 holds.
* `tau2_coeff`: **Step 5 of Section 10.1**, formula (10.7) for `[τ²] F` from the bounds (10.3),
  (10.4), (10.5), the bound (10.6) of Step 4 for `det H_E` and the bounds of Step 1.
* `det_coeffs`: **formula (10.2)**, the coefficients `[τ⁰]`, `[τ¹]`, `[τ²]` of `det D(τ)` for
  `D(0) = diag(0, d_B)`.
* `prop_2_1_of_section_10`: **Proposition 2.1 from the inputs of Section 10.1** for
  `F = det D`: Lemma 7.3 (Steps 1 and 6), formulas (10.3)–(10.5) and the bound of Step 4. These
  inputs come from Lemmas 7.3, 9.1, 9.2, 10.1 and are hypotheses here.
* `theorem_1_of_section_10`: the same inputs give formula (1.7) of Theorem 1 through
  `theorem_1_of_prop_2_1`.
* `step4_detHE`, `step4_detHE_bound`: **Step 4 of Section 10.1**: the bound of `det H_E` from
  Lemma 7.3 with `N = 2` for `f_E` and Cauchy's inequality.
* `taylor_coeff_tendsto`: the Taylor coefficients of a uniform limit of analytic functions
  converge (the last claim of Lemma 8.2(4); also used in Lemma 9.2(3)).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric
open scoped Real Nat

/-- **Cauchy's inequality for the Taylor remainder**: if `f` is analytic in the disc `|τ| < r`,
continuous on its closure and `|f| ≤ M` on the circle `|τ| = r`, then for `|τ| ≤ r/2`
`|f(τ) - f(0) - f'(0) τ - f''(0) τ²/2| ≤ 2M (|τ|/r)³`. -/
theorem taylor_two_remainder {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) {τ : ℂ}
    (hτ : ‖τ‖ ≤ r / 2) :
    ‖f τ - f 0 - deriv f 0 * τ - iteratedDeriv 2 f 0 / 2 * τ ^ 2‖
      ≤ 2 * M * (‖τ‖ / r) ^ 3 := by
  have hτb : τ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    linarith
  have hs := hasSum_taylorSeries_on_ball hf.differentiableOn hτb
  have hM0 : 0 ≤ M := by
    have h := hM (r : ℂ) (by simp [abs_of_pos hr])
    exact (norm_nonneg _).trans h
  set q := ‖τ‖ / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hr]
    linarith
  -- the terms of the Taylor series
  have hgn : ∀ n : ℕ, ‖(n ! : ℂ)⁻¹ • (τ - 0) ^ n • iteratedDeriv n f 0‖ ≤ M * q ^ n := by
    intro n
    have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hM
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_inv, norm_pow, sub_zero,
      Complex.norm_natCast, hq, div_pow]
    calc (n ! : ℝ)⁻¹ * (‖τ‖ ^ n * ‖iteratedDeriv n f 0‖)
        ≤ (n ! : ℝ)⁻¹ * (‖τ‖ ^ n * (n ! * M / r ^ n)) := by gcongr
      _ = M * (‖τ‖ ^ n / r ^ n) := by
          field_simp
  -- the tail of the series
  have hs3 := (hasSum_nat_add_iff' 3).mpr hs
  have hgeom : HasSum (fun n : ℕ => M * q ^ 3 * q ^ n) (M * q ^ 3 * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (M * q ^ 3)
  have htail := hs3.norm_le_of_bounded hgeom fun n => by
    calc ‖((n + 3) ! : ℂ)⁻¹ • (τ - 0) ^ (n + 3) • iteratedDeriv (n + 3) f 0‖
        ≤ M * q ^ (n + 3) := hgn (n + 3)
      _ = M * q ^ 3 * q ^ n := by ring
  have hsum3 : ∑ i ∈ Finset.range 3, (i ! : ℂ)⁻¹ • (τ - 0) ^ i • iteratedDeriv i f 0
      = f 0 + deriv f 0 * τ + iteratedDeriv 2 f 0 / 2 * τ ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, smul_eq_mul,
      sub_zero, iteratedDeriv_zero, iteratedDeriv_one]
    norm_num
    ring
  rw [hsum3] at htail
  have h1q : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ‖f τ - f 0 - deriv f 0 * τ - iteratedDeriv 2 f 0 / 2 * τ ^ 2‖
      = ‖f τ - (f 0 + deriv f 0 * τ + iteratedDeriv 2 f 0 / 2 * τ ^ 2)‖ := by ring_nf
    _ ≤ M * q ^ 3 * (1 - q)⁻¹ := htail
    _ ≤ M * q ^ 3 * 2 := by gcongr
    _ = 2 * M * q ^ 3 := by ring

/-- `e^{-x} ≤ 1/x` for `x > 0`. -/
theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-- **Step 6 of Section 10.1: Proposition 2.1 from the Taylor coefficients of `F(τ)`.** Assume
that for `μ ∈ [-R₀, R₀]`, `|ν| ≤ ν₀ h` and small `h` the function `τ ↦ F(h, μ, ν, τ)` is
analytic in the disc `|τ| < h^P` and continuous on its closure, `|F| ≤ C h^{-2} e^{-a/h}` on the
circle `|τ| = h^P` (Lemma 7.3 with `N = 1`), `F(0) = 0` and `|[τ¹] F| ≤ C h^{-1} e^{-2a/h}`
(formula (10.2) with `|d_B| ≤ C h^{-1} e^{-2a/h}`), and that `[τ²] F = (-8 A G(μ) + o(1)) L_h`
uniformly (formula (10.7)). Then `F` satisfies the conclusion (2.9)–(2.10) of
Proposition 2.1. -/
theorem prop_2_1_of_coeffs {F : ℝ → ℝ → ℝ → ℂ → ℂ} {A : ℝ} {G : ℝ → ℂ} {P : ℕ}
    (hF : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        DiffContOnCl ℂ (F h μ ν) (ball 0 (h ^ P)) ∧
        (∀ τ ∈ sphere (0 : ℂ) (h ^ P), ‖F h μ ν τ‖ ≤ C / h ^ 2 * Real.exp (-(aSing / h))) ∧
        F h μ ν 0 = 0 ∧
        ‖deriv (F h μ ν) 0‖ ≤ C / h * Real.exp (-(2 * aSing / h)))
    (hquad : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h‖ ≤ ε * Lh h) :
    Prop21Concl F A G P := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨C, h₁, hh₁, hb⟩ := hF R₀ ν₀ hR₀ hν₀
  obtain ⟨h₂, hh₂, hq⟩ := hquad R₀ ν₀ hR₀ hν₀ (ε / 3) (by positivity)
  have ha : 0 < aSing := by unfold aSing; positivity
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hCC' : C ≤ C' := by
    have := le_abs_self C
    linarith
  refine ⟨min (min h₁ h₂) (min (1 / 2) (min (ε / (6 * C')) (ε * aSing / (6 * C')))),
    by positivity, ?_⟩
  intro h hh hlt μ hμ ν hν τ hτ1 hτ2
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hlt1, hlt2⟩, hlt3, hlt4, hlt5⟩ := hlt
  obtain ⟨hdc, hsph, hF0, hd1⟩ := hb h hh hlt1 μ hμ ν hν
  have hq' := hq h hh hlt2 μ hμ ν hν
  set E := Real.exp (-(aSing / h)) with hE
  set e2 := Real.exp (-(aSing / (2 * h))) with he2
  have hE0 : 0 < E := Real.exp_pos _
  have he20 : 0 < e2 := Real.exp_pos _
  have hEe : E = e2 ^ 2 := by
    rw [hE, he2, sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hE2 : Real.exp (-(2 * aSing / h)) = E ^ 2 := by
    rw [hE, sq, ← Real.exp_add]
    congr 1
    ring
  have hL : Lh h = E / h := by
    rw [Lh, hE]
    ring
  have hLpos : 0 < Lh h := by
    rw [hL]
    positivity
  have ht0 : 0 < ‖τ‖ := lt_of_lt_of_le he20 hτ1
  have hh1 : h ≤ 1 / 2 := hlt3.le
  -- `e^{-a/(2h)} ≤ 2h/a`, hence `C' e^{-a/(2h)} ≤ ε/3`
  have he2le : C' * e2 ≤ ε / 3 := by
    have h1 : e2 ≤ (aSing / (2 * h))⁻¹ := exp_neg_le_inv (by positivity)
    have h2 : (aSing / (2 * h))⁻¹ = 2 * h / aSing := by
      field_simp
    rw [h2] at h1
    have h3 : h * (6 * C') ≤ ε * aSing := by
      have := hlt5
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    calc C' * e2 ≤ C' * (2 * h / aSing) := by gcongr
      _ = (h * (6 * C')) / (3 * aSing) := by field_simp; ring
      _ ≤ (ε * aSing) / (3 * aSing) := by gcongr
      _ = ε / 3 := by field_simp
  -- `|τ| ≤ h^P/2`
  have hpow0 : 0 < h ^ P := pow_pos hh P
  have hsmall : ‖τ‖ ≤ h ^ P / 2 := by
    have hhP : h ^ (2 * P) ≤ 1 := pow_le_one₀ hh.le (by linarith)
    have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
    calc ‖τ‖ ≤ h ^ (3 * P + 2) := hτ2
      _ = h ^ P * (h ^ (2 * P) * h ^ 2) := by ring
      _ ≤ h ^ P * (1 * (1 / 4)) := by gcongr
      _ ≤ h ^ P / 2 := by nlinarith
  -- (1) the Taylor remainder
  have hrem := taylor_two_remainder hpow0 hdc hsph hsmall
  have b1 : 2 * (C / h ^ 2 * E) * (‖τ‖ / h ^ P) ^ 3 ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
    have hpow : (‖τ‖ / h ^ P) ^ 3 ≤ ‖τ‖ ^ 2 * h ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc ‖τ‖ ^ 3 = ‖τ‖ ^ 2 * ‖τ‖ := by ring
        _ ≤ ‖τ‖ ^ 2 * h ^ (3 * P + 2) := by gcongr
        _ = ‖τ‖ ^ 2 * h ^ 2 * (h ^ P) ^ 3 := by ring
    have h6 : h * (6 * C') ≤ ε := by
      have := hlt4
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    calc 2 * (C / h ^ 2 * E) * (‖τ‖ / h ^ P) ^ 3
        ≤ 2 * (C' / h ^ 2 * E) * (‖τ‖ ^ 2 * h ^ 2) := by gcongr
      _ = (2 * C' * h) * (‖τ‖ ^ 2 * (E / h)) := by field_simp
      _ ≤ ε / 3 * (‖τ‖ ^ 2 * (E / h)) := by gcongr; linarith
      _ = ε / 3 * (‖τ‖ ^ 2 * Lh h) := by rw [hL]
  -- (2) the linear term
  have b2 : ‖deriv (F h μ ν) 0 * τ‖ ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul]
    rw [hE2] at hd1
    have hEle : E ≤ e2 * ‖τ‖ := by
      rw [hEe, sq]
      exact mul_le_mul_of_nonneg_left hτ1 he20.le
    calc ‖deriv (F h μ ν) 0‖ * ‖τ‖ ≤ C' / h * E ^ 2 * ‖τ‖ := by
          gcongr
          exact hd1.trans (by gcongr)
      _ ≤ C' / h * (E * (e2 * ‖τ‖)) * ‖τ‖ := by
          gcongr
          rw [sq]
          exact mul_le_mul_of_nonneg_left hEle hE0.le
      _ = (C' * e2) * (‖τ‖ ^ 2 * (E / h)) := by ring
      _ ≤ ε / 3 * (‖τ‖ ^ 2 * (E / h)) := by gcongr
      _ = ε / 3 * (‖τ‖ ^ 2 * Lh h) := by rw [hL]
  -- (3) the quadratic term
  have b3 : ‖τ ^ 2 * (iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h)‖
      ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul, norm_pow]
    calc ‖τ‖ ^ 2 * ‖iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h‖
        ≤ ‖τ‖ ^ 2 * (ε / 3 * Lh h) := by gcongr
      _ = ε / 3 * (‖τ‖ ^ 2 * Lh h) := by ring
  -- assembly
  have hdec : F h μ ν τ - (-8 * A * G μ) * τ ^ 2 * Lh h
      = (F h μ ν τ - F h μ ν 0 - deriv (F h μ ν) 0 * τ - iteratedDeriv 2 (F h μ ν) 0 / 2 * τ ^ 2)
        + deriv (F h μ ν) 0 * τ
        + τ ^ 2 * (iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h) := by
    rw [hF0]
    ring
  rw [hdec]
  calc ‖(F h μ ν τ - F h μ ν 0 - deriv (F h μ ν) 0 * τ
          - iteratedDeriv 2 (F h μ ν) 0 / 2 * τ ^ 2) + deriv (F h μ ν) 0 * τ
          + τ ^ 2 * (iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h)‖
      ≤ ‖F h μ ν τ - F h μ ν 0 - deriv (F h μ ν) 0 * τ
          - iteratedDeriv 2 (F h μ ν) 0 / 2 * τ ^ 2‖ + ‖deriv (F h μ ν) 0 * τ‖
          + ‖τ ^ 2 * (iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h)‖ :=
        norm_add₃_le
    _ ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) + ε / 3 * (‖τ‖ ^ 2 * Lh h) + ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
        gcongr
        exact hrem.trans b1
    _ = ε * ‖τ‖ ^ 2 * Lh h := by ring

/-- `h^{-1-2P} e^{-a/h} ≤ K h` with `K = (2P+2)!/a^{2P+2}`. -/
theorem exp_div_pow_le {h : ℝ} (hh : 0 < h) (P : ℕ) :
    Real.exp (-(aSing / h)) / h ^ (2 * P + 1)
      ≤ (2 * P + 2).factorial / aSing ^ (2 * P + 2) * h := by
  have ha : 0 < aSing := by unfold aSing; positivity
  have h1 := exp_neg_le_factorial_div (x := aSing / h) (by positivity) (2 * P + 2)
  rw [div_pow] at h1
  calc Real.exp (-(aSing / h)) / h ^ (2 * P + 1)
      ≤ ((2 * P + 2).factorial / (aSing ^ (2 * P + 2) / h ^ (2 * P + 2))) / h ^ (2 * P + 1) := by
        gcongr
    _ = (2 * P + 2).factorial / aSing ^ (2 * P + 2) * h := by
        field_simp
        ring

/-- **Step 5 of Section 10.1: the quadratic coefficient (10.7).** Let `H_E`, `H_O` be symmetric
`2 × 2` matrices with entries `E_{ij}`, `O_{ij}`, let `(K₂)₁₁` and `d_B` be numbers, all depending
on `(h, μ, ν)`, and let `c₂ = det (H_E + H_O) + d_B (K₂)₁₁` (formula (10.2) for `[τ²] F`).
Assume `|H_O| ≤ C L_h` (formula (10.3)), `H_E = diag(4A, 0) + O(h)` (formula (10.5)),
`|det H_E| ≤ C h^{-2-2P} e^{-2a/h}` (Step 4), `|d_B| ≤ C h^{-1} e^{-2a/h}`, `|(K₂)₁₁| ≤ C`
(Step 1), and `(H_O)₂₂ = -2 L_h (G(μ) + o(1))` uniformly (formula (10.4)). Then
`c₂ = (-8 A G(μ) + o(1)) L_h` uniformly. -/
theorem tau2_coeff {c₂ dB K11 E11 E12 E22 O11 O12 O22 : ℝ → ℝ → ℝ → ℂ} {A : ℝ} {G : ℝ → ℂ}
    {P : ℕ}
    (hbd : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        c₂ h μ ν = (E11 h μ ν + O11 h μ ν) * (E22 h μ ν + O22 h μ ν)
          - (E12 h μ ν + O12 h μ ν) ^ 2 + dB h μ ν * K11 h μ ν ∧
        ‖O11 h μ ν‖ ≤ C * Lh h ∧ ‖O12 h μ ν‖ ≤ C * Lh h ∧ ‖O22 h μ ν‖ ≤ C * Lh h ∧
        ‖E11 h μ ν - 4 * A‖ ≤ C * h ∧ ‖E12 h μ ν‖ ≤ C * h ∧ ‖E22 h μ ν‖ ≤ C * h ∧
        ‖E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2‖
          ≤ C / h ^ (2 * P + 2) * Real.exp (-(2 * aSing / h)) ∧
        ‖dB h μ ν‖ ≤ C / h * Real.exp (-(2 * aSing / h)) ∧ ‖K11 h μ ν‖ ≤ C)
    (hO22 : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖O22 h μ ν - (-2 * G μ) * Lh h‖ ≤ ε * Lh h) :
    ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖c₂ h μ ν - (-8 * A * G μ) * Lh h‖ ≤ ε * Lh h := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨C, h₁, hh₁, hb⟩ := hbd R₀ ν₀ hR₀ hν₀
  set ε' := ε / (2 * (4 * |A| + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨h₂, hh₂, hO⟩ := hO22 R₀ ν₀ hR₀ hν₀ ε' hε'0
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hCC' : C ≤ C' := by
    have := le_abs_self C
    linarith
  set K : ℝ := (2 * P + 2).factorial / aSing ^ (2 * P + 2) with hK
  have hK0 : 0 ≤ K := by
    have ha : 0 < aSing := by unfold aSing; positivity
    positivity
  set B : ℝ := C' * K + 3 * C' ^ 2 * K + 4 * C' ^ 2 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min (min h₁ h₂) (min 1 (ε / (2 * B))), by positivity, ?_⟩
  intro h hh hlt μ hμ ν hν
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hlt1, hlt2⟩, hlt3, hlt4⟩ := hlt
  obtain ⟨hc₂, b11, b12, b22, e11, e12, e22, bdetE, bdB, bK⟩ := hb h hh hlt1 μ hμ ν hν
  have bO := hO h hh hlt2 μ hμ ν hν
  set L := Lh h with hL
  set S := Real.exp (-(aSing / h)) with hS
  have hS0 : 0 < S := Real.exp_pos _
  have hLS : L = S / h := by
    rw [hL, Lh, hS]
    ring
  have hL0 : 0 < L := by
    rw [hLS]
    positivity
  have hE2 : Real.exp (-(2 * aSing / h)) = S * S := by
    rw [hS, ← Real.exp_add]
    congr 1
    ring
  -- smallness: `S / h^{2P+1} ≤ K h`, `L ≤ K h`, `S ≤ K h`
  have hsm := exp_div_pow_le hh P
  rw [← hS] at hsm
  have hpow1 : h ^ (2 * P + 1) ≤ h := by
    calc h ^ (2 * P + 1) = h ^ (2 * P) * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le hlt3.le
      _ = h := one_mul h
  have hLK : L ≤ K * h := by
    calc L = S / h := hLS
      _ ≤ S / h ^ (2 * P + 1) := by gcongr
      _ ≤ K * h := hsm
  have hSK : S ≤ K * h := by
    calc S = S / 1 := (div_one S).symm
      _ ≤ S / h ^ (2 * P + 1) := by
          gcongr
          exact pow_le_one₀ hh.le hlt3.le
      _ ≤ K * h := hsm
  have hhB : B * h ≤ ε / 2 := by
    have := hlt4
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  -- the seven terms
  have t1 : ‖E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2‖ ≤ C' * K * h * L := by
    calc ‖E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2‖
        ≤ C / h ^ (2 * P + 2) * Real.exp (-(2 * aSing / h)) := bdetE
      _ ≤ C' / h ^ (2 * P + 2) * (S * S) := by rw [hE2]; gcongr
      _ = C' * (S / h ^ (2 * P + 1)) * (S / h) := by field_simp; ring
      _ ≤ C' * (K * h) * L := by rw [← hLS]; gcongr
      _ = C' * K * h * L := by ring
  have t2 : ‖O11 h μ ν * O22 h μ ν - O12 h μ ν ^ 2‖ ≤ 2 * C' ^ 2 * K * h * L := by
    have h11 : ‖O11 h μ ν‖ ≤ C' * L := b11.trans (by gcongr)
    have h12 : ‖O12 h μ ν‖ ≤ C' * L := b12.trans (by gcongr)
    have h22 : ‖O22 h μ ν‖ ≤ C' * L := b22.trans (by gcongr)
    calc ‖O11 h μ ν * O22 h μ ν - O12 h μ ν ^ 2‖
        ≤ ‖O11 h μ ν‖ * ‖O22 h μ ν‖ + ‖O12 h μ ν‖ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow]
      _ ≤ (C' * L) * (C' * L) + (C' * L) ^ 2 := by gcongr
      _ = 2 * C' ^ 2 * L * L := by ring
      _ ≤ 2 * C' ^ 2 * (K * h) * L := by gcongr
      _ = 2 * C' ^ 2 * K * h * L := by ring
  have t3 : ‖(E11 h μ ν - 4 * A) * O22 h μ ν‖ ≤ C' ^ 2 * h * L := by
    rw [norm_mul]
    calc ‖E11 h μ ν - 4 * A‖ * ‖O22 h μ ν‖ ≤ (C' * h) * (C' * L) := by
          gcongr
          · exact e11.trans (by gcongr)
          · exact b22.trans (by gcongr)
      _ = C' ^ 2 * h * L := by ring
  have t4 : ‖(4 * A : ℂ) * (O22 h μ ν - (-2 * G μ) * L)‖ ≤ ε / 2 * L := by
    rw [norm_mul]
    have hA : ‖(4 * A : ℂ)‖ = 4 * |A| := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    rw [hA]
    calc 4 * |A| * ‖O22 h μ ν - (-2 * G μ) * L‖ ≤ 4 * |A| * (ε' * L) := by gcongr
      _ ≤ ε / 2 * L := by
          have : 4 * |A| * ε' ≤ ε / 2 := by
            rw [hε']
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [abs_nonneg A]
          nlinarith
  have t5 : ‖E22 h μ ν * O11 h μ ν‖ ≤ C' ^ 2 * h * L := by
    rw [norm_mul]
    calc ‖E22 h μ ν‖ * ‖O11 h μ ν‖ ≤ (C' * h) * (C' * L) := by
          gcongr
          · exact e22.trans (by gcongr)
          · exact b11.trans (by gcongr)
      _ = C' ^ 2 * h * L := by ring
  have t6 : ‖2 * E12 h μ ν * O12 h μ ν‖ ≤ 2 * C' ^ 2 * h * L := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖E12 h μ ν‖ * ‖O12 h μ ν‖ ≤ 2 * (C' * h) * (C' * L) := by
          gcongr
          · exact e12.trans (by gcongr)
          · exact b12.trans (by gcongr)
      _ = 2 * C' ^ 2 * h * L := by ring
  have t7 : ‖dB h μ ν * K11 h μ ν‖ ≤ C' ^ 2 * K * h * L := by
    rw [norm_mul]
    calc ‖dB h μ ν‖ * ‖K11 h μ ν‖ ≤ (C' / h * (S * S)) * C' := by
          gcongr
          · exact bdB.trans (by rw [hE2]; gcongr)
          · exact bK.trans hCC'
      _ = C' ^ 2 * S * (S / h) := by ring
      _ ≤ C' ^ 2 * (K * h) * L := by rw [← hLS]; gcongr
      _ = C' ^ 2 * K * h * L := by ring
  -- the decomposition
  have hdec : c₂ h μ ν - (-8 * A * G μ) * L
      = (E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2) + (O11 h μ ν * O22 h μ ν - O12 h μ ν ^ 2)
        + (E11 h μ ν - 4 * A) * O22 h μ ν + (4 * A : ℂ) * (O22 h μ ν - (-2 * G μ) * L)
        + E22 h μ ν * O11 h μ ν - 2 * E12 h μ ν * O12 h μ ν + dB h μ ν * K11 h μ ν := by
    rw [hc₂]
    ring
  rw [hdec]
  calc ‖(E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2) + (O11 h μ ν * O22 h μ ν - O12 h μ ν ^ 2)
        + (E11 h μ ν - 4 * A) * O22 h μ ν + (4 * A : ℂ) * (O22 h μ ν - (-2 * G μ) * L)
        + E22 h μ ν * O11 h μ ν - 2 * E12 h μ ν * O12 h μ ν + dB h μ ν * K11 h μ ν‖
      ≤ ‖E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2‖ + ‖O11 h μ ν * O22 h μ ν - O12 h μ ν ^ 2‖
        + ‖(E11 h μ ν - 4 * A) * O22 h μ ν‖ + ‖(4 * A : ℂ) * (O22 h μ ν - (-2 * G μ) * L)‖
        + ‖E22 h μ ν * O11 h μ ν‖ + ‖2 * E12 h μ ν * O12 h μ ν‖ + ‖dB h μ ν * K11 h μ ν‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ C' * K * h * L + 2 * C' ^ 2 * K * h * L + C' ^ 2 * h * L + ε / 2 * L
        + C' ^ 2 * h * L + 2 * C' ^ 2 * h * L + C' ^ 2 * K * h * L := by
        gcongr
    _ = B * h * L + ε / 2 * L := by rw [hB]; ring
    _ ≤ ε / 2 * L + ε / 2 * L := by gcongr
    _ = ε * L := by ring

theorem iteratedDeriv_two_eq (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- **Formula (10.2).** Let `D(τ)` be a symmetric `2 × 2` matrix with entries `D₁₁`, `D₁₂`, `D₂₂`
analytic in a disc around `0`, with `D(0) = diag(0, d_B)`. Then `F = det D` satisfies `F(0) = 0`,
`[τ¹] F = d_B H₁₁` and `[τ²] F = det H + d_B (K₂)₁₁`, where `H = D'(0)` and `K₂ = D''(0)/2`. -/
theorem det_coeffs {D11 D12 D22 : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h11 : DifferentiableOn ℂ D11 (ball 0 r)) (h12 : DifferentiableOn ℂ D12 (ball 0 r))
    (h22 : DifferentiableOn ℂ D22 (ball 0 r)) (h0₁₁ : D11 0 = 0) (h0₁₂ : D12 0 = 0) :
    D11 0 * D22 0 - D12 0 ^ 2 = 0 ∧
      deriv (fun τ => D11 τ * D22 τ - D12 τ ^ 2) 0 = D22 0 * deriv D11 0 ∧
      iteratedDeriv 2 (fun τ => D11 τ * D22 τ - D12 τ ^ 2) 0 / 2
        = (deriv D11 0 * deriv D22 0 - deriv D12 0 ^ 2)
          + D22 0 * (iteratedDeriv 2 D11 0 / 2) := by
  have hU : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hd : ∀ {D : ℂ → ℂ}, DifferentiableOn ℂ D (ball 0 r) → ∀ τ ∈ ball (0 : ℂ) r,
      HasDerivAt D (deriv D τ) τ := fun hD τ hτ =>
    ((hD τ hτ).differentiableAt (hU.mem_nhds hτ)).hasDerivAt
  have hD' : ∀ {D : ℂ → ℂ}, DifferentiableOn ℂ D (ball 0 r) →
      HasDerivAt (deriv D) (deriv (deriv D) 0) 0 := fun hD => hd (hD.deriv hU) 0 h0
  -- the first derivative near `0`
  have hdF : deriv (fun τ => D11 τ * D22 τ - D12 τ ^ 2)
      =ᶠ[𝓝 0] fun τ => deriv D11 τ * D22 τ + D11 τ * deriv D22 τ
        - 2 * D12 τ * deriv D12 τ := by
    filter_upwards [hU.mem_nhds h0] with τ hτ
    have := ((hd h11 τ hτ).mul (hd h22 τ hτ)).sub ((hd h12 τ hτ).mul (hd h12 τ hτ))
    simp only [sq]
    refine this.deriv.trans ?_
    ring
  refine ⟨by rw [h0₁₁, h0₁₂]; ring, ?_, ?_⟩
  · rw [hdF.eq_of_nhds, h0₁₁, h0₁₂]
    ring
  · rw [iteratedDeriv_two_eq, hdF.deriv_eq, iteratedDeriv_two_eq]
    have := (((hD' h11).mul (hd h22 0 h0)).add ((hd h11 0 h0).mul (hD' h22))).sub
      (((hd h12 0 h0).const_mul (2 : ℂ)).mul (hD' h12))
    refine (congrArg (· / 2) this.deriv).trans ?_
    simp only [h0₁₁, h0₁₂]
    ring

/-- **Proposition 2.1 from the inputs of Section 10.1.** Let `D(h, μ, ν, τ)` be the symmetric
matrix `∂²_α 𝒟(0, 0)` with entries `D₁₁`, `D₁₂`, `D₂₂`, and `F = det D`. Assume that for
`μ ∈ [-R₀, R₀]`, `|ν| ≤ ν₀ h` and small `h`:
* the entries are analytic in the disc `|τ| < h^P` and continuous on its closure, and
  `|F| ≤ C h^{-2} e^{-a/h}` on the circle `|τ| = h^P` (Lemma 7.3 with `N = 1`);
* `D(0) = diag(0, d_B)` with `|d_B| ≤ C h^{-1} e^{-2a/h}` (Step 1, Lemma 7.3 with `N = 2`);
* `H = D'(0) = H_E + H_O`, where `H_E` has entries `E_{ij}`, `|H_O| ≤ C L_h` (formula (10.3)),
  `H_E = diag(4A, 0) + O(h)` (formula (10.5)), `|det H_E| ≤ C h^{-2-2P} e^{-2a/h}` (Step 4),
  and `|H₁₁| ≤ C`, `|(K₂)₁₁| ≤ C` for `K₂ = D''(0)/2`;
* `(H_O)₂₂ = -2 L_h (G(μ) + o(1))` uniformly (formula (10.4)).
Then `F` satisfies the conclusion (2.9)–(2.10) of Proposition 2.1. -/
theorem prop_2_1_of_section_10 {D11 D12 D22 : ℝ → ℝ → ℝ → ℂ → ℂ}
    {E11 E12 E22 : ℝ → ℝ → ℝ → ℂ} {A : ℝ} {G : ℝ → ℂ} {P : ℕ}
    (hD : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        DiffContOnCl ℂ (D11 h μ ν) (ball 0 (h ^ P)) ∧
        DiffContOnCl ℂ (D12 h μ ν) (ball 0 (h ^ P)) ∧
        DiffContOnCl ℂ (D22 h μ ν) (ball 0 (h ^ P)) ∧
        (∀ τ ∈ sphere (0 : ℂ) (h ^ P), ‖D11 h μ ν τ * D22 h μ ν τ - D12 h μ ν τ ^ 2‖
          ≤ C / h ^ 2 * Real.exp (-(aSing / h))) ∧
        D11 h μ ν 0 = 0 ∧ D12 h μ ν 0 = 0 ∧
        ‖D22 h μ ν 0‖ ≤ C / h * Real.exp (-(2 * aSing / h)) ∧
        ‖deriv (D11 h μ ν) 0‖ ≤ C ∧ ‖iteratedDeriv 2 (D11 h μ ν) 0 / 2‖ ≤ C ∧
        ‖deriv (D11 h μ ν) 0 - E11 h μ ν‖ ≤ C * Lh h ∧
        ‖deriv (D12 h μ ν) 0 - E12 h μ ν‖ ≤ C * Lh h ∧
        ‖deriv (D22 h μ ν) 0 - E22 h μ ν‖ ≤ C * Lh h ∧
        ‖E11 h μ ν - 4 * A‖ ≤ C * h ∧ ‖E12 h μ ν‖ ≤ C * h ∧ ‖E22 h μ ν‖ ≤ C * h ∧
        ‖E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2‖
          ≤ C / h ^ (2 * P + 2) * Real.exp (-(2 * aSing / h)))
    (hO22 : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(deriv (D22 h μ ν) 0 - E22 h μ ν) - (-2 * G μ) * Lh h‖ ≤ ε * Lh h) :
    Prop21Concl (fun h μ ν τ => D11 h μ ν τ * D22 h μ ν τ - D12 h μ ν τ ^ 2) A G P := by
  refine prop_2_1_of_coeffs (fun R₀ ν₀ hR₀ hν₀ => ?_)
    (tau2_coeff (c₂ := fun h μ ν =>
        iteratedDeriv 2 (fun τ => D11 h μ ν τ * D22 h μ ν τ - D12 h μ ν τ ^ 2) 0 / 2)
      (dB := fun h μ ν => D22 h μ ν 0) (K11 := fun h μ ν => iteratedDeriv 2 (D11 h μ ν) 0 / 2)
      (E11 := E11) (E12 := E12) (E22 := E22) (P := P)
      (O11 := fun h μ ν => deriv (D11 h μ ν) 0 - E11 h μ ν)
      (O12 := fun h μ ν => deriv (D12 h μ ν) 0 - E12 h μ ν)
      (O22 := fun h μ ν => deriv (D22 h μ ν) 0 - E22 h μ ν) (fun R₀ ν₀ hR₀ hν₀ => ?_) hO22)
  · obtain ⟨C, h₁, hh₁, hb⟩ := hD R₀ ν₀ hR₀ hν₀
    set C' : ℝ := |C| + 1 with hC'
    have hCC' : C ≤ C' := by
      have := le_abs_self C
      linarith
    have hC'1 : 1 ≤ C' := by
      have := abs_nonneg C
      linarith
    refine ⟨C' * C', h₁, hh₁, fun h hh hlt μ hμ ν hν => ?_⟩
    obtain ⟨hc11, hc12, hc22, hsph, h0₁₁, h0₁₂, hdB, hH11, -⟩ := hb h hh hlt μ hμ ν hν
    have hpos : 0 < h ^ P := pow_pos hh P
    obtain ⟨hF0, hF1, -⟩ := det_coeffs hpos hc11.differentiableOn hc12.differentiableOn
      hc22.differentiableOn h0₁₁ h0₁₂
    refine ⟨⟨(hc11.differentiableOn.mul hc22.differentiableOn).sub
        (hc12.differentiableOn.pow 2),
      (hc11.continuousOn.mul hc22.continuousOn).sub (hc12.continuousOn.pow 2)⟩,
      fun τ hτ => (hsph τ hτ).trans ?_, hF0, ?_⟩
    · have : C ≤ C' * C' := hCC'.trans (le_mul_of_one_le_left (by linarith) hC'1)
      gcongr
    · rw [hF1, norm_mul]
      calc ‖D22 h μ ν 0‖ * ‖deriv (D11 h μ ν) 0‖
          ≤ (C' / h * Real.exp (-(2 * aSing / h))) * C' := by
            gcongr
            · exact hdB.trans (by gcongr)
            · exact hH11.trans hCC'
        _ = C' * C' / h * Real.exp (-(2 * aSing / h)) := by ring
  · obtain ⟨C, h₁, hh₁, hb⟩ := hD R₀ ν₀ hR₀ hν₀
    refine ⟨C, h₁, hh₁, fun h hh hlt μ hμ ν hν => ?_⟩
    obtain ⟨hc11, hc12, hc22, -, h0₁₁, h0₁₂, hdB, -, hK, b11, b12, b22, e11, e12, e22, hdetE⟩ :=
      hb h hh hlt μ hμ ν hν
    have hpos : 0 < h ^ P := pow_pos hh P
    obtain ⟨-, -, hF2⟩ := det_coeffs hpos hc11.differentiableOn hc12.differentiableOn
      hc22.differentiableOn h0₁₁ h0₁₂
    refine ⟨?_, b11, b12, b22, e11, e12, e22, hdetE, hdB, hK⟩
    rw [hF2]
    ring

/-- **Theorem 1 from the inputs of Section 10.1**: the chain Section 10.1 → Proposition 2.1 →
Section 2.2 in one statement, for `Δ = (Jg)² det D` with the parameters (2.1). -/
theorem theorem_1_of_section_10 {D11 D12 D22 : ℝ → ℝ → ℝ → ℂ → ℂ}
    {E11 E12 E22 : ℝ → ℝ → ℝ → ℂ} {A : ℝ} {G : ℝ → ℂ} {P : ℕ}
    (hD : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        DiffContOnCl ℂ (D11 h μ ν) (ball 0 (h ^ P)) ∧
        DiffContOnCl ℂ (D12 h μ ν) (ball 0 (h ^ P)) ∧
        DiffContOnCl ℂ (D22 h μ ν) (ball 0 (h ^ P)) ∧
        (∀ τ ∈ sphere (0 : ℂ) (h ^ P), ‖D11 h μ ν τ * D22 h μ ν τ - D12 h μ ν τ ^ 2‖
          ≤ C / h ^ 2 * Real.exp (-(aSing / h))) ∧
        D11 h μ ν 0 = 0 ∧ D12 h μ ν 0 = 0 ∧
        ‖D22 h μ ν 0‖ ≤ C / h * Real.exp (-(2 * aSing / h)) ∧
        ‖deriv (D11 h μ ν) 0‖ ≤ C ∧ ‖iteratedDeriv 2 (D11 h μ ν) 0 / 2‖ ≤ C ∧
        ‖deriv (D11 h μ ν) 0 - E11 h μ ν‖ ≤ C * Lh h ∧
        ‖deriv (D12 h μ ν) 0 - E12 h μ ν‖ ≤ C * Lh h ∧
        ‖deriv (D22 h μ ν) 0 - E22 h μ ν‖ ≤ C * Lh h ∧
        ‖E11 h μ ν - 4 * A‖ ≤ C * h ∧ ‖E12 h μ ν‖ ≤ C * h ∧ ‖E22 h μ ν‖ ≤ C * h ∧
        ‖E11 h μ ν * E22 h μ ν - E12 h μ ν ^ 2‖
          ≤ C / h ^ (2 * P + 2) * Real.exp (-(2 * aSing / h)))
    (hO22 : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(deriv (D22 h μ ν) 0 - E22 h μ ν) - (-2 * G μ) * Lh h‖ ≤ ε * Lh h)
    {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : ((3 * P + 2 : ℕ) : ℝ) / 2 < c) {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      ‖((J * g) ^ 2 : ℂ) * ((fun h μ ν τ => D11 h μ ν τ * D22 h μ ν τ - D12 h μ ν τ ^ 2)
            (g * √η / ω₂) (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((η ^ c / (J * g ^ 2) : ℝ) : ℂ))
        - (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) *
            ((η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η))) : ℝ) : ℂ)‖
        ≤ ε * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η)))) :=
  theorem_1_of_prop_2_1 (prop_2_1_of_section_10 hD hO22) hJ hg hω₂ hc hK hε

/-- **Step 4 of Section 10.1**: if `F_E` is analytic in `|τ| < r`, continuous on the closure,
`|F_E| ≤ M` on `|τ| = r` (Lemma 7.3 with `N = 2` for `f_E`) and
`[τ²] F_E = det H_E + d_B (K₂^E)₁₁` (formula (10.2) for `f_E`), then
`|det H_E| ≤ M/r² + |d_B| |(K₂^E)₁₁|` (Cauchy's inequality). -/
theorem step4_detHE {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) {detE dB K : ℂ}
    (hcoef : iteratedDeriv 2 f 0 / 2 = detE + dB * K) :
    ‖detE‖ ≤ M / r ^ 2 + ‖dB‖ * ‖K‖ := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hf hM
  have h1 : ‖iteratedDeriv 2 f 0 / 2‖ ≤ M / r ^ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    calc ‖iteratedDeriv 2 f 0‖ / 2 ≤ ((Nat.factorial 2 : ℕ) * M / r ^ 2) / 2 := by gcongr
      _ = M / r ^ 2 := by norm_num [Nat.factorial]; ring
  have e : detE = iteratedDeriv 2 f 0 / 2 - dB * K := by rw [hcoef]; ring
  rw [e]
  calc ‖iteratedDeriv 2 f 0 / 2 - dB * K‖ ≤ ‖iteratedDeriv 2 f 0 / 2‖ + ‖dB * K‖ :=
        norm_sub_le _ _
    _ ≤ M / r ^ 2 + ‖dB‖ * ‖K‖ := by
        rw [norm_mul]
        gcongr

/-- **Step 4 of Section 10.1, the bound used in Step 5**: with `r = h^P`,
`M = C h^{-2} e^{-2a/h}`, `|d_B| ≤ C h^{-1} e^{-2a/h}`, `|(K₂^E)₁₁| ≤ C` and `h ≤ 1`,
`|det H_E| ≤ (C + C²) h^{-2-2P} e^{-2a/h}` (formula (10.6) of the paper). -/
theorem step4_detHE_bound {f : ℂ → ℂ} {h C : ℝ} {P : ℕ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (hf : DiffContOnCl ℂ f (ball 0 (h ^ P)))
    (hM : ∀ z ∈ sphere (0 : ℂ) (h ^ P), ‖f z‖ ≤ C / h ^ 2 * Real.exp (-(2 * aSing / h)))
    {detE dB K : ℂ} (hcoef : iteratedDeriv 2 f 0 / 2 = detE + dB * K)
    (hdB : ‖dB‖ ≤ C / h * Real.exp (-(2 * aSing / h))) (hK : ‖K‖ ≤ C) :
    ‖detE‖ ≤ (C + C ^ 2) / h ^ (2 * P + 2) * Real.exp (-(2 * aSing / h)) := by
  have hr : 0 < h ^ P := pow_pos hh P
  set e := Real.exp (-(2 * aSing / h)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 := step4_detHE hr hf hM hcoef
  have hp1 : h ^ (2 * P + 2) ≤ h := by
    calc h ^ (2 * P + 2) = h ^ (2 * P + 1) * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le hh1
      _ = h := one_mul h
  have hpos : 0 < h ^ (2 * P + 2) := pow_pos hh _
  calc ‖detE‖ ≤ C / h ^ 2 * e / (h ^ P) ^ 2 + ‖dB‖ * ‖K‖ := h1
    _ ≤ C / h ^ 2 * e / (h ^ P) ^ 2 + C / h * e * C := by gcongr
    _ = C / h ^ (2 * P + 2) * e + C ^ 2 / h * e := by
        have : (h ^ P) ^ 2 * h ^ 2 = h ^ (2 * P + 2) := by ring
        field_simp
        ring_nf
    _ ≤ C / h ^ (2 * P + 2) * e + C ^ 2 / h ^ (2 * P + 2) * e := by
        gcongr
    _ = (C + C ^ 2) / h ^ (2 * P + 2) * e := by ring

/-- **The Taylor coefficients of a uniform limit** (Lemma 8.2(4), Lemma 9.2(3)): if analytic
functions `F_i` converge to an analytic `f` uniformly on the circle `|z| = r`, then
`F_i^{(k)}(0) → f^{(k)}(0)` for every `k` (Cauchy's inequality for `F_i - f`). -/
theorem taylor_coeff_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 r)) (hf : DiffContOnCl ℂ f (ball 0 r))
    (hconv : TendstoUniformlyOn F f l (sphere 0 r)) (k : ℕ) :
    Tendsto (fun i => iteratedDeriv k (F i) 0) l (𝓝 (iteratedDeriv k f 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  set ε' := ε * r ^ k / (2 * k.factorial) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε' hε'0] with i hi
  have hU : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hcF : ContDiffAt ℂ k (F i) 0 :=
    ((hF i).differentiableOn.contDiffOn hU).contDiffAt (hU.mem_nhds h0)
  have hcf : ContDiffAt ℂ k f 0 := (hf.differentiableOn.contDiffOn hU).contDiffAt (hU.mem_nhds h0)
  have hdiff := iteratedDeriv_sub hcF hcf
  have hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖(F i - f) z‖ ≤ ε' := fun z hz => by
    have := hi z hz
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr ((hF i).sub hf)
    hbound
  rw [hdiff] at hc
  rw [dist_eq_norm]
  calc ‖iteratedDeriv k (F i) 0 - iteratedDeriv k f 0‖ ≤ k.factorial * ε' / r ^ k := hc
    _ = ε / 2 := by
        rw [hε']
        field_simp
    _ < ε := by linarith

end Separatrix.Dynamics
