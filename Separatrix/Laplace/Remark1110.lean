module

public import Separatrix.Laplace.Theorem2
public import Separatrix.Borel.Theorem3

/-!
# Remark 11.10: the first order in the background amplitude

* `integral_sq_div_pow_four`: `∫₀¹ t²/(c + t)⁴ dt = 1/(3 (c + 1)³ c)` when `c + t ≠ 0` on
  `[0, 1]`.
* `Ehat_one_one`: **`Ê^{[n]}_{(1)}(1) = M̂_n/(3n(n - 1))`** for `n ≠ 0, 1`.
* `Gterm_one`: the coefficient of `μ` in the series (1.12),
  `Σ_k p̂_k Ê^{[1-k]}_{(1)}(1) = -(1/3) Σ_{k ≠ 0, 1} p̂_k M̂_{1-k}/(k(1 - k))` for `p` with zero
  mean.
* `Gterm_one_B`: for `G_B` this coefficient is `1/24`, that is, `G_B(μ) = 2π (1 + μ/12 + O(μ²))`.
* `H2.deriv_G_zero`: under the hypotheses `H1`, `H2` of Theorem 4,
  `G'_{M,p}(0) = -(4π/3) Σ_{k ≠ 0, 1} p̂_k M̂_{1-k}/(k(1 - k))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace Separatrix.Borel

theorem integral_sq_div_pow_four {c : ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, c + t ≠ 0) :
    ∫ t in (0 : ℝ)..1, t ^ 2 / (c + t) ^ 4 = 1 / (3 * (c + 1) ^ 3 * c) := by
  have hc0 : c ≠ 0 := by simpa using hc 0 ⟨le_rfl, zero_le_one⟩
  have hc1 : c + 1 ≠ 0 := hc 1 ⟨zero_le_one, le_rfl⟩
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => -(c + t)⁻¹ + c * ((c + t) ^ 2)⁻¹ - c ^ 2 / 3 * ((c + t) ^ 3)⁻¹)
      (t ^ 2 / (c + t) ^ 4) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hne := hc t ht
    have h1 : HasDerivAt (fun y : ℝ => c + y) 1 t := (hasDerivAt_id' t).const_add c
    have hA := (h1.fun_inv hne).neg
    have hB := ((h1.fun_pow 2).fun_inv (pow_ne_zero 2 hne)).const_mul c
    have hC := ((h1.fun_pow 3).fun_inv (pow_ne_zero 3 hne)).const_mul (c ^ 2 / 3)
    convert (hA.add hB).sub hC using 1
    norm_num
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2 / (c + t) ^ 4) (uIcc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact pow_ne_zero 4 (hc t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  simp only [add_zero]
  field_simp
  ring

/-- **`Ê^{[n]}_{(1)}(1) = M̂_n/(3n(n - 1))`** for `n ≠ 0, 1` (Remark 11.10). -/
theorem Ehat_one_one (M : TrigPoly) {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    Ehat M 1 n 1 = M.coeff n / (3 * n * (n - 1)) := by
  have hY : ∀ s, Yhat M 1 n s = (n : ℝ) ^ 2 * M.coeff n / ((n : ℝ) - s) ^ 4 := fun s => by
    rw [Yhat_one]
    simp [hn0]
  have hn0' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hn1' : (n : ℝ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn1
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ((n : ℝ) - 1) + t ≠ 0 := by
    intro t ht
    rcases lt_or_gt_of_ne hn0 with h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith [ht.2]
    · have : (2 : ℝ) ≤ n := by
        have : (2 : ℤ) ≤ n := by omega
        exact_mod_cast this
      linarith [ht.1]
  have hint : ∫ t in (0 : ℝ)..1, t ^ (1 + 1) / ((1 : ℕ).factorial : ℝ) * Ypow M 1 1 n (1 - t)
      = (n : ℝ) ^ 2 * M.coeff n * ∫ t in (0 : ℝ)..1, t ^ 2 / (((n : ℝ) - 1) + t) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change t ^ (1 + 1) / ((1 : ℕ).factorial : ℝ) * Yhat M 1 n (1 - t) = _
    rw [hY, show (n : ℝ) - (1 - t) = ((n : ℝ) - 1) + t by ring]
    simp only [Nat.factorial_one, Nat.cast_one, div_one]
    ring
  rw [Ehat]
  simp only [one_ne_zero, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton]
  rw [conv, hint, integral_sq_div_pow_four hc, sub_add_cancel]
  field_simp

theorem coeff_identity {x : ℝ} (hx : x ≠ 0) (hx1 : 1 - x ≠ 0) (a b : ℝ) :
    a * (b / (3 * (1 - x) * ((1 - x) - 1))) = -(1 / 3) * (a * b / (x * (1 - x))) := by
  rw [show (1 - x) - 1 = -x by ring]
  field_simp

theorem Ehat_one_zero (M : TrigPoly) : Ehat M 1 0 1 = 0 := by
  have hY : Yhat M 1 0 = fun _ => 0 := funext fun s => by
    rw [Yhat_one]
    simp
  rw [Ehat]
  simp only [one_ne_zero, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton]
  change conv _ (Yhat M 1 0) 1 = 0
  rw [hY]
  simp [conv]

/-- **The coefficient of `μ` in the series (1.12)** (Remark 11.10). -/
theorem Gterm_one (M p : TrigPoly) (hp0 : p.MeanZero) :
    Gterm M p 1 = -(1 / 3) * ∑ k ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
      if k = 0 ∨ k = 1 then 0 else p.coeff k * M.coeff (1 - k) / (k * (1 - k)) := by
  rw [Gterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk0 : k = 0
  · subst hk0
    rw [show p.coeff 0 = 0 from hp0]
    simp
  by_cases hk1 : k = 1
  · subst hk1
    rw [sub_self, Ehat_one_zero]
    simp
  have hk0' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hk1' : (1 : ℝ) - k ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (Ne.symm hk1)
  rw [Ehat_one_one M (by omega) (by omega)]
  simp only [hk0, hk1, or_self, ↓reduceIte]
  push_cast
  exact coeff_identity hk0' hk1' _ _

/-- **For `G_B` the coefficient of `μ` is `1/24`**: `G_B(μ) = 2π (1 + μ/12 + O(μ²))`. -/
theorem Gterm_one_B : Gterm (TrigPoly.cos 2) (TrigPoly.cos 1) 1 = 1 / 24 := by
  have h := Gterm_cos_two 1 1
  rw [one_pow, one_mul, one_mul, Ehat_zero_of_odd odd_one,
    Ehat_one_one _ (by norm_num) (by norm_num)] at h
  rw [h]
  simp only [TrigPoly.cos]
  norm_num

end Separatrix.Borel

namespace Separatrix.Laplace

open Complex Separatrix.Borel

variable {M p : TrigPoly} {H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ)}

/-- **Remark 11.10 for the entire function**: under the hypotheses `H1`, `H2` of Theorem 4,
`G'_{M,p}(0) = -(4π/3) Σ_{k ≠ 0, 1} p̂_k M̂_{1-k}/(k(1 - k))`. -/
theorem H2.deriv_G_zero (h2 : H2 H) (hM0 : M.MeanZero) (hM : M.PeriodPi)
    (hp : p.OddHarmonics) :
    deriv h2.G 0 = ((-(4 * π / 3) * ∑ k ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
      if k = 0 ∨ k = 1 then 0 else p.coeff k * M.coeff (1 - k) / (k * (1 - k)) : ℝ) : ℂ) := by
  have h := h2.taylor_eq hM0 hM hp 1
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
    Gterm_one M p (OddHarmonics.meanZero hp)] at h
  rw [h]
  push_cast
  ring

end Separatrix.Laplace
