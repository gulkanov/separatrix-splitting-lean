module

public import Separatrix.Laplace.Prop111
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Theorem 4, items (1) and (2), and the function part of Proposition 1.2(i)

The background `M` has zero mean and period `π`, and `p` contains only odd
harmonics; the inner equation has the solutions of (E2) for all the profiles `M + t p`
(hypothesis `H1` for all `t`).

* `theorem_4_item_2`: **item (2), formula (1.18)**: `[t^1][z^{k+1}] χ[z(M + t p)]` equals the
  coefficient `4π Σ_m p̂_m Ê^{[1-m]}_{(k)}(1)` of `μ^k` in the series (1.12); it follows from
  Proposition 11.1. The polynomial dependence on `t` is Lemma 11.4.
* `H2`: **hypothesis H2** (Lemma 9.2(3) with Corollary 8.3, proved in
  `Dynamics/Lemma92TSol.lean`): an entire function `G_{M,p}` whose Taylor coefficients are given by
  formula (9.10).
* `theorem_4_item_1_analytic`: **item (1), the first claim**, without hypotheses on the inner
  equation: the functions `Ŷ^{[n]}_{(j)}`, `Ê^{[n]}_{(j)}` are analytic in `Ω₂` (with the bounds of
  `𝔸₂`).
* `theorem_4_item_1`: **item (1)**: the same, and under `H2` the series (1.12) converges for all
  complex `μ` with sum `G_{M,p}(μ)`; for real `μ` its sum is the function `Gfun` of Definition 1.1.
* `prop_1_2_i`: the part of Proposition 1.2(i) about `G`: `G_{M,p}(0) = 4π p̂_1`, and if `p̂_1 ≠ 0`
  then `G_{M,p}(μ) ≠ 0` for small `|μ|`, and the zeros of `G_{M,p}` have no finite accumulation
  points.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology Finset Separatrix.Borel
open scoped Real Nat

/-! ## The coefficients of (1.12) through the complex `Ê` -/

/-- For `M` of period `π` and `p` with only odd harmonics the coefficient of `μ^k` in (1.12) is
`Σ_m p̂_m Ê^{[1-m]}_{(k)}(1)` with the complex functions `Ê`. -/
theorem Gterm_eq_EhatC {M p : TrigPoly} (hM : M.PeriodPi) (hp : p.OddHarmonics) (k : ℕ) :
    ((Gterm M p k : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, (p.coeff m : ℂ) * EhatC M k (1 - m) 1 := by
  rw [Gterm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : Even m
  · rw [hp m hm]
    simp
  · have h1m : Even (1 - m) := by
      rcases Int.not_even_iff_odd.mp hm with ⟨r, rfl⟩
      exact ⟨-r, by ring⟩
    have h := EhatC_ofReal hM k h1m (x := 1) one_pos one_lt_two
    rw [Complex.ofReal_mul, Complex.ofReal_one] at *
    rw [h]

theorem OddHarmonics.meanZero {p : TrigPoly} (hp : p.OddHarmonics) : p.MeanZero :=
  hp 0 ⟨0, rfl⟩

section Family

variable {M p : TrigPoly} (H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ))

/-- **Theorem 4, item (2), formula (1.18)**: `t ↦ [z^{k+1}] χ[z(M + t p)]` is a polynomial of
degree at most `k + 1`, and its coefficient of `t` is the coefficient
`4π Σ_m p̂_m Ê^{[1-m]}_{(k)}(1)` of `μ^k` in the series (1.12). -/
theorem theorem_4_item_2 (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k + 1 ∧
      (∀ t : ℝ, coeffZ (H t).rc (k + 1) (H t).χ = P.eval (t : ℂ)) ∧
      P.coeff 1 = 4 * π * (Gterm M p k : ℂ) := by
  obtain ⟨P, hdeg, hval, h1⟩ := prop_11_1 H hM0 hM.gap (OddHarmonics.meanZero hp) k
  exact ⟨P, hdeg, hval, by rw [h1, Gterm_eq_EhatC hM hp k]⟩

/-- The coefficient of `t` of the polynomial `t ↦ [z^{k+1}] χ[z(M + t p)]` is determined by its
values at the real points. -/
theorem coeff_one_unique {k : ℕ} {P Q : Polynomial ℂ}
    (hP : ∀ t : ℝ, coeffZ (H t).rc (k + 1) (H t).χ = P.eval (t : ℂ))
    (hQ : ∀ t : ℝ, coeffZ (H t).rc (k + 1) (H t).χ = Q.eval (t : ℂ)) : P = Q := by
  have hz : ∀ t : ℝ, (P - Q).eval (t : ℂ) = 0 := fun t => by
    rw [Polynomial.eval_sub, ← hP t, ← hQ t, sub_self]
  have h0 : P - Q = 0 := by
    by_contra hne
    have hfin := (P - Q).roots.toFinset.finite_toSet
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono _ hfin
    rintro _ ⟨t, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hne).mpr (hz t)
  exact sub_eq_zero.mp h0

/-- **Hypothesis H2** (Lemma 9.2(3) with Corollary 8.3): an entire function `G_{M,p}`
whose Taylor coefficients are given by formula (9.10),
`[μ^k] G_{M,p} = [t^1][z^{k+1}] χ[z(M + t p)]`. -/
structure H2 where
  /-- The function `G_{M,p}` of Lemma 9.2(3). -/
  G : ℂ → ℂ
  entire : Differentiable ℂ G
  /-- Formula (9.10), with `[t^1]` the coefficient of `t` of the polynomial
  `t ↦ [z^{k+1}] χ[z(M + t p)]`. -/
  taylor : ∀ k : ℕ, ∀ P : Polynomial ℂ,
    (∀ t : ℝ, coeffZ (H t).rc (k + 1) (H t).χ = P.eval (t : ℂ)) →
      iteratedDeriv k G 0 / (k ! : ℂ) = P.coeff 1

variable {H}

/-- Under `H2`, the Taylor coefficients of `G_{M,p}` are the coefficients of (1.12). -/
theorem H2.taylor_eq (h2 : H2 H) (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics)
    (k : ℕ) : iteratedDeriv k h2.G 0 / (k ! : ℂ) = 4 * π * (Gterm M p k : ℂ) := by
  obtain ⟨P, -, hval, h1⟩ := theorem_4_item_2 H hM0 hM hp k
  rw [h2.taylor k P hval, h1]

/-! ## The lattice of the spectrum -/

/-- `Ŷ^{[n]}_{(j)} = 0` for `N ∤ n` if the harmonics of `M` are divisible by `N`. -/
theorem Yhat_eq_zero_of_not_dvd {M : TrigPoly} {N : ℤ} (hM : ∀ n, ¬N ∣ n → M.coeff n = 0) :
    ∀ (j : ℕ) (n : ℤ), ¬N ∣ n → ∀ s, Yhat M j n s = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn s
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · exact Yhat_zero _ n s
      · rw [Yhat_one, hM n hn]
        simp
    · have hQ : ∀ t, Qhat M j n t = 0 := by
        intro t
        rw [Qhat_eq]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ hj₁ => ?_)
        refine Finset.sum_eq_zero fun n₁ _ => ?_
        have hj₁' := Finset.mem_Ioo.mp hj₁
        by_cases h1 : N ∣ n₁
        · have h2 : ¬N ∣ (n - n₁) := fun h2 => hn (by
            have := dvd_add h1 h2
            rwa [add_sub_cancel] at this)
          simp [ih (j - j₁) (by omega) (n - n₁) h2]
        · simp [ih j₁ hj₁'.2 n₁ h1]
      rw [Yhat_of_two_le _ hj]
      simp [hQ]

theorem Ypow_eq_zero_of_not_dvd {M : TrigPoly} {N : ℤ} (hM : ∀ n, ¬N ∣ n → M.coeff n = 0)
    (r : ℕ) : ∀ (j : ℕ) (n : ℤ), ¬N ∣ n → ∀ s, Ypow M (r + 1) j n s = 0 := by
  induction r with
  | zero => exact fun j n hn s => Yhat_eq_zero_of_not_dvd hM j n hn s
  | succ r ih =>
    intro j n hn s
    change Ypow M (r + 2) j n s = 0
    rw [Ypow]
    refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun n₁ _ => ?_
    by_cases h1 : N ∣ n₁
    · have h2 : ¬N ∣ (n - n₁) := fun h2 => hn (by
        have := dvd_add h1 h2
        rwa [add_sub_cancel] at this)
      have hz : Ypow M (r + 1) (j - j₁) (n - n₁) = fun _ => 0 := funext (ih (j - j₁) (n - n₁) h2)
      simp [hz, conv]
    · have hz : Yhat M j₁ n₁ = fun _ => 0 := funext (Yhat_eq_zero_of_not_dvd hM j₁ n₁ h1)
      simp [hz, conv]

/-- `Ê^{[n]}_{(j)} = 0` for `N ∤ n` if the harmonics of `M` are divisible by `N`. -/
theorem Ehat_eq_zero_of_not_dvd {M : TrigPoly} {N : ℤ} (hM : ∀ n, ¬N ∣ n → M.coeff n = 0)
    {j : ℕ} {n : ℤ} (hn : ¬N ∣ n) (s : ℝ) : Ehat M j n s = 0 := by
  rw [Ehat]
  split_ifs with hj hn0
  · subst hn0
    exact absurd (dvd_zero N) hn
  · rfl
  · refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    have hz : Ypow M (r' + 1) j n = fun _ => 0 := funext (Ypow_eq_zero_of_not_dvd hM r' j n hn)
    simp [hz, conv]

/-- **The functions `YC`, `EhatC` of a complex variable agree with the functions `Ŷ`, `Ê` of
Definition 1.1 on `(0, 2)`** for every `n`; for odd `n` both are zero. -/
theorem YC_EhatC_ofReal_all {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ) {x : ℝ} (hx0 : 0 < x)
    (hx2 : x < 2) : YC M j n x = (Yhat M j n x : ℂ) ∧ EhatC M j n x = (Ehat M j n x : ℂ) := by
  rcases Int.even_or_odd n with hn | hn
  · exact YC_EhatC_ofReal hM j hn hx0 hx2
  · have h2 : ¬((2 : ℤ) ∣ n) := fun h => (Int.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
    have hM2 : ∀ k : ℤ, ¬(2 : ℤ) ∣ k → M.coeff k = 0 := fun k hk =>
      hM k (Int.not_even_iff_odd.mp fun h => hk h.two_dvd)
    have hN : M.PeriodN 2 := fun k hk => hM2 k (by exact_mod_cast hk)
    have h2' : ¬(((2 : ℕ) : ℤ) ∣ n) := by exact_mod_cast h2
    rw [(YC_QC_eq_zero_of_not_dvd hN j h2').2, EhatC_eq_zero_of_not_dvd hN j h2',
      Yhat_eq_zero_of_not_dvd hM2 j n h2, Ehat_eq_zero_of_not_dvd hM2 h2]
    simp

/-- **Theorem 4, item (1), the first claim** (no hypotheses on the inner equation): the functions
`Ŷ^{[n]}_{(j)}`, `Ê^{[n]}_{(j)}` lie in `𝔸₂`; in particular they are analytic in
`Ω₂ = ℂ ∖ {s ∈ ℝ : |s| ≥ 2}`. -/
theorem theorem_4_item_1_analytic (hM : M.PeriodPi) (j : ℕ) (n : ℤ) :
    ClassA 2 (YC M j n) ∧ ClassA 2 (EhatC M j n) :=
  ⟨classA_YC' M hM.gap j n, classA_EhatC' M hM.gap j n⟩

/-- **Theorem 4, item (1)**: the functions `Ŷ`, `Ê` lie in `𝔸₂`, and under `H2` the series (1.12)
converges for all complex `μ`, with sum `G_{M,p}(μ)`; for real `μ` the series of Definition 1.1
converges and its sum `Gfun M p μ` is `G_{M,p}(μ)`. -/
theorem theorem_4_item_1 (h2 : H2 H) (hM0 : M.MeanZero) (hM : M.PeriodPi)
    (hp : p.OddHarmonics) :
    (∀ (j : ℕ) (n : ℤ), ClassA 2 (YC M j n) ∧ ClassA 2 (EhatC M j n)) ∧
      (∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M p j : ℂ))) (h2.G μ)) ∧
      ∀ μ : ℝ, GSummable M p μ ∧ (Gfun M p μ : ℂ) = h2.G μ := by
  have hsum : ∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M p j : ℂ))) (h2.G μ) := by
    intro μ
    have h := Complex.hasSum_taylorSeries_of_entire h2.entire 0 μ
    refine h.congr_fun fun j => ?_
    rw [sub_zero, smul_eq_mul, smul_eq_mul, ← h2.taylor_eq hM0 hM hp j]
    field_simp
  refine ⟨fun j n => ⟨classA_YC' M hM.gap j n, classA_EhatC' M hM.gap j n⟩, hsum, fun μ => ?_⟩
  have hc := hsum μ
  have e : (fun j : ℕ => (μ : ℂ) ^ j * (4 * π * (Gterm M p j : ℂ)))
      = fun j : ℕ => (((4 * π) * (μ ^ j * Gterm M p j) : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  rw [e] at hc
  have hs : Summable fun j : ℕ => (4 * π) * (μ ^ j * Gterm M p j) :=
    Complex.summable_ofReal.mp hc.summable
  have hs' : Summable fun j : ℕ => μ ^ j * Gterm M p j := by
    have h4 : (4 * π : ℝ) ≠ 0 := by positivity
    have := hs.mul_left (4 * π)⁻¹
    refine this.congr fun j => ?_
    field_simp
  refine ⟨hs', ?_⟩
  rw [Gfun, ← hc.tsum_eq, ← Complex.ofReal_tsum, tsum_mul_left]

/-- **The part of Proposition 1.2(i) about `G`**: `G_{M,p}(0) = 4π p̂_1`; if `p̂_1 ≠ 0`, then
`G_{M,p}(μ) ≠ 0` for small `|μ|`, and the zeros of `G_{M,p}` are isolated. -/
theorem prop_1_2_i (h2 : H2 H) (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    h2.G 0 = 4 * π * (p.coeff 1 : ℂ) ∧
      ((p.coeff 1 : ℂ) ≠ 0 → (∀ᶠ μ in 𝓝 0, h2.G μ ≠ 0) ∧
        ∀ μ₀ : ℂ, ∀ᶠ μ in 𝓝[≠] μ₀, h2.G μ ≠ 0) := by
  have hG0 : h2.G 0 = 4 * π * (p.coeff 1 : ℂ) := by
    have h := ((theorem_4_item_1 h2 hM0 hM hp).2.1 0).tsum_eq
    rw [tsum_eq_single 0 fun j hj => by rw [zero_pow hj, zero_mul]] at h
    rw [← h, pow_zero, one_mul, Gterm]
    congr 1
    rw [Complex.ofReal_sum]
    have e : ∀ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, ((p.coeff m * Ehat M 0 (1 - m) 1 : ℝ) : ℂ)
        = if m = 1 then (p.coeff 1 : ℂ) else 0 := fun m _ => by
      by_cases hm : m = 1
      · subst hm
        simp [Ehat]
      · have h1m : (1 : ℤ) - m ≠ 0 := by omega
        simp [Ehat, h1m, hm]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    split_ifs with h1
    · rfl
    · rw [p.coeff_eq_zero 1 (by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h1
        rcases h1 with h1 | h1
        · omega
        · simpa using h1)]
      simp
  refine ⟨hG0, fun hp1 => ⟨?_, fun μ₀ => ?_⟩⟩
  · have hne : h2.G 0 ≠ 0 := by
      rw [hG0]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) hp1
    exact h2.entire.continuous.continuousAt.eventually_ne hne
  · have han : AnalyticOnNhd ℂ h2.G univ := fun z _ => h2.entire.analyticAt z
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    simp only [not_not] at hcon
    have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ μ₀) hcon
    have := hzero (mem_univ 0)
    rw [hG0, Pi.zero_apply] at this
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) hp1 this

end Family

end Separatrix.Laplace
