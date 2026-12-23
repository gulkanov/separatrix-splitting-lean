module

public import Separatrix.Borel.Defs

/-!
# Lemma 11.9 and first properties of the functions of Definition 1.1

* `Yhat_one`, `Yhat_of_two_le`, `Qhat_eq`: the formulas (1.8)-(1.10) as equalities.
* `Yhat_eq_zero_of_deg_lt`: `Ŷ^{[n]}_{(j)} = 0` for `|n| > j d`, so the finite sums over modes
  in `Defs.lean` contain all nonzero terms.
* `lemma_11_9`: Lemma 11.9 (for the frequency lattice step `N = 2`).
* `Ehat_smul`: `Ê^{[n]}_{(j)}` is homogeneous of degree `j` in `M` (text after Lemma 11.9).
* `Gfun_ge`: the second statement of item (3) of Theorem 4, given the convergence of (1.12).
* `GB_eq`: the second equality (1.16).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open scoped Real

/-! ## The formulas (1.8)-(1.10) -/

theorem Yhat_zero (M : TrigPoly) (n : ℤ) (s : ℝ) : Yhat M 0 n s = 0 := by
  rw [Yhat]
  simp

/-- Formula (1.8). -/
theorem Yhat_one (M : TrigPoly) (n : ℤ) (s : ℝ) :
    Yhat M 1 n s = if n = 0 then 0 else (n : ℝ) ^ 2 * M.coeff n / ((n : ℝ) - s) ^ 4 := by
  rw [Yhat]
  simp

/-- Formula (1.9). -/
theorem Yhat_of_two_le (M : TrigPoly) {j : ℕ} (hj : 2 ≤ j) (n : ℤ) (s : ℝ) :
    Yhat M j n s = 1 / ((n : ℝ) - s) ^ 4 * ∫ t in (0 : ℝ)..s, ((n : ℝ) - t) ^ 2 * Qhat M j n t := by
  rw [Yhat]
  split_ifs <;> first | rfl | omega

/-- Formula (1.10), with the sum over `0 < j₁ < j` written without `attach`. -/
theorem Qhat_eq (M : TrigPoly) (j : ℕ) (n : ℤ) (t : ℝ) :
    Qhat M j n t = 1 / 2 * ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ evens (j * M.deg),
      ∫ u in (0 : ℝ)..t, (((n₁ : ℝ) - u) - (((n - n₁ : ℤ) : ℝ) - t + u)) ^ 2
        * Yhat M j₁ n₁ u * Yhat M (j - j₁) (n - n₁) (t - u) := by
  rw [Qhat]
  congr 1
  exact Finset.sum_attach (Finset.Ioo 0 j) fun j₁ => ∑ n₁ ∈ evens (j * M.deg),
    ∫ u in (0 : ℝ)..t, (((n₁ : ℝ) - u) - (((n - n₁ : ℤ) : ℝ) - t + u)) ^ 2
      * Yhat M j₁ n₁ u * Yhat M (j - j₁) (n - n₁) (t - u)

/-! ## High modes vanish -/

/-- `Ŷ^{[n]}_{(j)} = 0` if `|n| > j d`, where `d` bounds the degree of `M`. -/
theorem Yhat_eq_zero_of_deg_lt (M : TrigPoly) :
    ∀ (j : ℕ) (n : ℤ), ((j * M.deg : ℕ) : ℤ) < |n| → ∀ s, Yhat M j n s = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn s
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · exact Yhat_zero M n s
      · rw [Yhat_one, M.coeff_eq_zero n (by simpa using hn)]
        simp
    · have hQ : ∀ t, Qhat M j n t = 0 := by
        intro t
        rw [Qhat_eq]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ hj₁ => ?_)
        refine Finset.sum_eq_zero fun n₁ _ => ?_
        have hj₁' := Finset.mem_Ioo.mp hj₁
        by_cases h1 : ((j₁ * M.deg : ℕ) : ℤ) < |n₁|
        · simp [ih j₁ hj₁'.2 n₁ h1]
        by_cases h2 : (((j - j₁) * M.deg : ℕ) : ℤ) < |n - n₁|
        · simp [ih (j - j₁) (by omega) (n - n₁) h2]
        exfalso
        have hsplit : (((j - j₁) * M.deg : ℕ) : ℤ)
            = ((j * M.deg : ℕ) : ℤ) - ((j₁ * M.deg : ℕ) : ℤ) := by
          rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right _ hj₁'.2.le)]
        have htri : |n| ≤ |n₁| + |n - n₁| := by
          calc |n| = |n₁ + (n - n₁)| := by ring_nf
            _ ≤ |n₁| + |n - n₁| := abs_add_le _ _
        rw [not_lt] at h1 h2
        linarith
      rw [Yhat_of_two_le M hj]
      simp [hQ]

/-! ## Nonnegativity: Lemma 11.9 -/

theorem conv_nonneg {a b : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (ha : ∀ t ∈ Set.Icc 0 s, 0 ≤ a t)
    (hb : ∀ t ∈ Set.Icc 0 s, 0 ≤ b t) : 0 ≤ conv a b s := by
  apply intervalIntegral.integral_nonneg hs
  intro t ht
  exact mul_nonneg (ha t ht) (hb (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

theorem Yhat_nonneg (M : TrigPoly) (hM : ∀ n, 0 ≤ M.coeff n) :
    ∀ (j : ℕ) (n : ℤ) {s : ℝ}, 0 ≤ s → 0 ≤ Yhat M j n s := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n s hs
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · rw [Yhat_zero]
      · rw [Yhat_one]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (sq_nonneg _) (hM n)) (by positivity)
    · rw [Yhat_of_two_le M hj]
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs fun t ht => ?_)
      refine mul_nonneg (sq_nonneg _) ?_
      rw [Qhat_eq]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j₁ hj₁ => ?_)
      refine Finset.sum_nonneg fun n₁ _ => ?_
      have hj₁' := Finset.mem_Ioo.mp hj₁
      refine intervalIntegral.integral_nonneg ht.1 fun u hu => ?_
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (ih j₁ hj₁'.2 n₁ hu.1))
        (ih (j - j₁) (by omega) (n - n₁) (by linarith [hu.2]))

theorem Ypow_nonneg (M : TrigPoly) (hM : ∀ n, 0 ≤ M.coeff n) :
    ∀ (r j : ℕ) (n : ℤ) {s : ℝ}, 0 ≤ s → 0 ≤ Ypow M r j n s
  | 0, j, n, s, hs => by simp [Ypow]
  | 1, j, n, s, hs => by simpa [Ypow] using Yhat_nonneg M hM j n hs
  | r + 2, j, n, s, hs => by
    rw [Ypow]
    refine Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun n₁ _ => ?_
    exact conv_nonneg hs (fun t ht => Yhat_nonneg M hM _ _ ht.1)
      (fun t ht => Ypow_nonneg M hM (r + 1) _ _ ht.1)

theorem Ehat_nonneg (M : TrigPoly) (hM : ∀ n, 0 ≤ M.coeff n) (j : ℕ) (n : ℤ) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ Ehat M j n s := by
  rw [Ehat]
  split_ifs
  · exact hs
  · exact le_rfl
  · refine Finset.sum_nonneg fun r _ => conv_nonneg hs (fun t ht => ?_)
      (fun t ht => Ypow_nonneg M hM r j n ht.1)
    exact div_nonneg (pow_nonneg ht.1 _) (Nat.cast_nonneg _)

/-- **Lemma 11.9** (for the frequency lattice step `N = 2`). If `M̂_n ≥ 0` for all `n`, then
`Ŷ^{[n]}_{(j)}(s) ≥ 0` and `Ê^{[n]}_{(j)}(s) ≥ 0` for `0 ≤ s < 2`. -/
theorem lemma_11_9 (M : TrigPoly) (hM : ∀ n, 0 ≤ M.coeff n) (j : ℕ) (n : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 2) : 0 ≤ Yhat M j n s ∧ 0 ≤ Ehat M j n s :=
  ⟨Yhat_nonneg M hM j n hs.1, Ehat_nonneg M hM j n hs.1⟩

/-! ## Homogeneity in `M` -/

theorem conv_const_mul (a b : ℝ → ℝ) (c₁ c₂ s : ℝ) :
    conv (fun t => c₁ * a t) (fun t => c₂ * b t) s = c₁ * c₂ * conv a b s := by
  rw [conv, conv, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

theorem conv_mul_right (a b : ℝ → ℝ) (c s : ℝ) :
    conv a (fun t => c * b t) s = c * conv a b s := by
  rw [conv, conv, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

theorem Yhat_smul (c : ℝ) (M : TrigPoly) :
    ∀ (j : ℕ) (n : ℤ) (s : ℝ), Yhat (M.smul c) j n s = c ^ j * Yhat M j n s := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n s
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · simp [Yhat_zero]
      · rw [Yhat_one, Yhat_one]
        split_ifs
        · simp
        · simp only [TrigPoly.smul]
          ring
    · have hQ : ∀ t, Qhat (M.smul c) j n t = c ^ j * Qhat M j n t := by
        intro t
        rw [Qhat_eq, Qhat_eq, mul_left_comm (c ^ j)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        have hj₁' := Finset.mem_Ioo.mp hj₁
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext u
        rw [ih j₁ hj₁'.2, ih (j - j₁) (by omega)]
        have hpow : c ^ j = c ^ j₁ * c ^ (j - j₁) := by
          rw [← pow_add, Nat.add_sub_cancel' hj₁'.2.le]
        rw [hpow]
        ring
      rw [Yhat_of_two_le _ hj, Yhat_of_two_le _ hj]
      simp only [hQ]
      rw [mul_left_comm (c ^ j)]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring

theorem Ypow_smul (c : ℝ) (M : TrigPoly) :
    ∀ (r j : ℕ) (n : ℤ) (s : ℝ), Ypow (M.smul c) r j n s = c ^ j * Ypow M r j n s
  | 0, j, n, s => by simp [Ypow]
  | 1, j, n, s => by simp [Ypow, Yhat_smul]
  | r + 2, j, n, s => by
    rw [Ypow, Ypow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    have hj₁' := Finset.mem_Ioo.mp hj₁
    have h1 : Yhat (M.smul c) j₁ n₁ = fun t => c ^ j₁ * Yhat M j₁ n₁ t :=
      funext (Yhat_smul c M j₁ n₁)
    have h2 : Ypow (M.smul c) (r + 1) (j - j₁) (n - n₁)
        = fun t => c ^ (j - j₁) * Ypow M (r + 1) (j - j₁) (n - n₁) t :=
      funext (Ypow_smul c M (r + 1) (j - j₁) (n - n₁))
    have hpow : c ^ j = c ^ j₁ * c ^ (j - j₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hj₁'.2.le]
    simp only [TrigPoly.smul] at h1 h2 ⊢
    rw [h1, h2, conv_const_mul, hpow]

/-- `Ê^{[n]}_{(j)}` is homogeneous of degree `j` in `M`:
`Ê^{[n]}_{(j)}[cM] = c^j Ê^{[n]}_{(j)}[M]`. -/
theorem Ehat_smul (c : ℝ) (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℝ) :
    Ehat (M.smul c) j n s = c ^ j * Ehat M j n s := by
  rw [Ehat, Ehat]
  split_ifs with hj hn
  · subst hj
    simp
  · simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h : Ypow (M.smul c) r j n = fun t => c ^ j * Ypow M r j n t := funext (Ypow_smul c M r j n)
    rw [h, conv_mul_right]

theorem Gterm_smul (c : ℝ) (M p : TrigPoly) (j : ℕ) :
    Gterm (M.smul c) p j = c ^ j * Gterm M p j := by
  rw [Gterm, Gterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ehat_smul]
  ring

/-! ## Consequences for `G_{M,p}` -/

theorem Gterm_zero (M p : TrigPoly) : Gterm M p 0 = p.coeff 1 := by
  rw [Gterm, Finset.sum_eq_single (1 : ℤ)]
  · simp [Ehat]
  · intro k _ hk
    have : (1 : ℤ) - k ≠ 0 := by omega
    simp [Ehat, this]
  · intro h1
    have hd : p.deg = 0 := by
      by_contra hd
      exact h1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [p.coeff_eq_zero 1 (by simp [hd])]
    simp

/-- The second statement of item (3) of Theorem 4, for real `μ`: if `μ M̂_n ≥ 0` and `p̂_k ≥ 0`
for all `n`, `k`, then all terms of the series (1.12) are nonnegative and, if the series
converges, `G_{M,p}(μ) ≥ 4π p̂_1`. -/
theorem Gfun_ge (M p : TrigPoly) {μ : ℝ} (hM : ∀ n, 0 ≤ μ * M.coeff n) (hp : ∀ k, 0 ≤ p.coeff k)
    (hsum : GSummable M p μ) : 4 * π * p.coeff 1 ≤ Gfun M p μ := by
  have hterm : ∀ j, 0 ≤ μ ^ j * Gterm M p j := by
    intro j
    rw [← Gterm_smul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (Ehat_nonneg _ hM _ _ zero_le_one)
  have h := hsum.le_tsum 0 fun j _ => hterm j
  rw [pow_zero, one_mul, Gterm_zero] at h
  rw [Gfun]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The second equality (1.16): `G_B(μ) = 2π Σ_j μ^j [Ê^{[0]}_{(j)}(1) + Ê^{[2]}_{(j)}(1)]`. -/
theorem GB_eq (μ : ℝ) :
    GB μ = 2 * π * ∑' j : ℕ,
      μ ^ j * (Ehat (TrigPoly.cos 2) j 0 1 + Ehat (TrigPoly.cos 2) j 2 1) := by
  have hIcc : Finset.Icc (-((TrigPoly.cos 1).deg : ℤ)) ((TrigPoly.cos 1).deg : ℤ)
      = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  have h : ∀ j : ℕ, μ ^ j * Gterm (TrigPoly.cos 2) (TrigPoly.cos 1) j
      = μ ^ j * (Ehat (TrigPoly.cos 2) j 0 1 + Ehat (TrigPoly.cos 2) j 2 1) / 2 := by
    intro j
    rw [Gterm, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [TrigPoly.cos]
    norm_num
    ring
  rw [GB, Gfun, tsum_congr h, tsum_div_const]
  ring

end Separatrix.Borel
