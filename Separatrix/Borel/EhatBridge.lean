module

public import Separatrix.Borel.Lemma121

/-!
# The functions `Ê` of (1.11) as coefficients of `EZ`

* `YZ_pow_apply`: on `(0, 1]` the coefficients of `Ŷ^{r+1}` are the iterated convolutions
  `Ypow M (r + 1)` of (1.11).
* `e1Z_mul_e0Z_pow`: `s * 1^{*r} = s^{r+1}/(r+1)!` (the Beta integral).
* `EZ_apply`: on `(0, 1]` the coefficients of `EZ M = s * Σ_r (r + 1) (1 * Ŷ)^r` are the functions
  `Ê^{[n]}_{(j)}` of (1.11).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

/-! ## Products with `Ŷ` and powers of `Ŷ` -/

theorem snd_inr_mul (F : ConvFn) (w : CU) : ((F : CU) * w).snd = w.fst • F + F * w.snd := by
  simp [Unitization.snd_mul]

theorem coeff_coeff_YZ_mul (M : TrigPoly) (G : CZ) (j : ℕ) (n : ℤ) :
    (coeff j (YZ M * G)).coeff n = ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ evens (j * M.deg),
      ((YF M p.1 m : ConvFn) : CU) * (coeff p.2 G).coeff (n - m) := by
  rw [coeff_coeff_mul _ _ j n (evens (j * M.deg)) fun i hi m hm =>
    coeff_coeff_YZ_eq_zero M hi hm]
  simp only [coeff_coeff_YZ]

theorem fst_coeff_coeff_YZ_mul (M : TrigPoly) (G : CZ) (j : ℕ) (n : ℤ) :
    ((coeff j (YZ M * G)).coeff n).fst = 0 := by
  rw [coeff_coeff_YZ_mul, fst_finset_sum]
  simp [fst_finset_sum]

theorem snd_coeff_coeff_YZ_mul (M : TrigPoly) (G : CZ)
    (hG : ∀ i k, ((coeff i G).coeff k).fst = 0) (j : ℕ) (n : ℤ) :
    ((coeff j (YZ M * G)).coeff n).snd = ∑ p ∈ Finset.antidiagonal j,
      ∑ m ∈ evens (j * M.deg), YF M p.1 m * ((coeff p.2 G).coeff (n - m)).snd := by
  rw [coeff_coeff_YZ_mul, snd_finset_sum]
  simp only [snd_finset_sum, snd_inr_mul, hG, zero_smul, zero_add]

theorem fst_coeff_coeff_YZ_pow (M : TrigPoly) (r j : ℕ) (n : ℤ) :
    ((coeff j (YZ M ^ (r + 1))).coeff n).fst = 0 := by
  rw [pow_succ']
  exact fst_coeff_coeff_YZ_mul M _ j n

theorem coeff_zero_YZ_pow (M : TrigPoly) (r : ℕ) : coeff 0 (YZ M ^ (r + 1)) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_YZ, zero_pow (Nat.succ_ne_zero r)]

theorem Ypow_zero_order (M : TrigPoly) : ∀ (r : ℕ) (n : ℤ) (s : ℝ), Ypow M (r + 1) 0 n s = 0
  | 0, n, s => by simp [Ypow, Yhat_zero]
  | r + 1, n, s => by simp [Ypow]

theorem conv_zero_left (g : ℝ → ℝ) (s : ℝ) : conv (fun _ => 0) g s = 0 := by
  simp [conv]

/-- On `(0, 1]` the coefficients of `Ŷ^{r+1}` are the iterated convolutions of (1.11). -/
theorem YZ_pow_apply (M : TrigPoly) : ∀ (r j : ℕ) {n : ℤ}, Even n → ∀ {s : ℝ},
    s ∈ Ioc (0 : ℝ) 1 → ((coeff j (YZ M ^ (r + 1))).coeff n).snd s = Ypow M (r + 1) j n s
  | 0, j, n, hn, s, hs => by
    rw [zero_add, pow_one, coeff_coeff_YZ, Unitization.snd_inr, YF_apply M j hn hs]
    rfl
  | r + 1, j, n, hn, s, hs => by
    classical
    rw [pow_succ', snd_coeff_coeff_YZ_mul M _ (fun i k => fst_coeff_coeff_YZ_pow M r i k) j n,
      ConvFn.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        (∑ m ∈ evens (j * M.deg), YF M a m * ((coeff b (YZ M ^ (r + 1))).coeff (n - m)).snd) s)]
    simp only [Ypow]
    rw [← Finset.sum_subset (s₁ := Finset.Ioo 0 j) (s₂ := Finset.range j.succ)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hk; omega))
      (fun k hk hk' => ?_)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ConvFn.sum_apply]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hme : Even m := (Finset.mem_filter.mp hm).2
      exact mul_apply_eq_conv (fun t ht => YF_apply M k hme ht)
        (fun t ht => YZ_pow_apply M r (j - k) (hn.sub hme) ht) hs
    · have hk0 : k = 0 ∨ k = j := by
        have h1 := Finset.mem_range.mp hk
        have h2 : ¬(0 < k ∧ k < j) := fun h => hk' (Finset.mem_Ioo.mpr h)
        omega
      rw [ConvFn.sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases hk0 with rfl | rfl
      · rw [YF_zero_order, zero_mul]
        rfl
      · rw [Nat.sub_self, coeff_zero_YZ_pow]
        simp

/-! ## The Beta integral `s * 1^{*r} = s^{r+1}/(r+1)!` -/

theorem C_smul (c : ℝ) (x : CM) : (C (c • x) : CZ) = c • C x := by
  ext k : 1
  rw [coeff_C, coeff_smul, coeff_C]
  split_ifs <;> simp

theorem ιZ_smul (c : ℝ) (F : ConvFn) : ιZ (c • F) = c • ιZ F := by
  rw [ιZ, ιZ, Unitization.inr_smul, ← AddMonoidAlgebra.smul_single, C_smul]

theorem e1Z_mul_e0Z_pow (r : ℕ) :
    e1Z * e0Z ^ r = ((1 : ℝ) / (r + 1).factorial) • ιZ (powF (r + 1)) := by
  induction r with
  | zero => simp [e1Z]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, e0Z_eq, ← ιZ_mul, powF_mul_powF, ιZ_smul,
      smul_smul]
    congr 1
    simp only [Poly.beta, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    push_cast
    rw [show r + 1 + 1 = r + 2 by ring]
    have h1 : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((r + 2).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-! ## The coefficients of `Ê` -/

theorem coeff_hE_subst {a : CZ} (ha : constantCoeff a = 0) (j : ℕ) :
    coeff j (hE.subst a) = ∑ r ∈ Finset.range (j + 1), ((r : ℝ) + 1) • coeff j (a ^ r) := by
  rw [coeff_subst' (hasSubst_of ha)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) ?_]
  · simp only [coeff_hE]
  · intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hr (by rw [coeff_pow_eq_zero ha (by omega : j < r), smul_zero])

theorem coeff_EZ (M : TrigPoly) (j : ℕ) :
    coeff j (EZ M) = ∑ r ∈ Finset.range (j + 1),
      ((1 : ℝ) / r.factorial) • coeff j (ιZ (powF (r + 1)) * YZ M ^ r) := by
  have ha := constantCoeff_aZ M
  have hC : ∀ F : CZ, e1Z * F = C (AddMonoidAlgebra.single 0 ((powF 1 : ConvFn) : CU)) * F :=
    fun F => rfl
  rw [EZ, hC, coeff_C_mul, coeff_hE_subst ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, ← coeff_C_mul, ← hC, aZ, mul_pow, ← mul_assoc, e1Z_mul_e0Z_pow, smul_mul_assoc,
    coeff_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem coeff_coeff_ιZ_mul (G : ConvFn) (F : CZ) (j : ℕ) (n : ℤ) :
    (coeff j (ιZ G * F)).coeff n = (G : CU) * (coeff j F).coeff n := by
  rw [ιZ, coeff_C_mul, AddMonoidAlgebra.coeff_single_zero_mul]

/-- The term `r = k + 1` of `coeff_EZ`, in the mode `n`, at `s ∈ (0, 1]`. -/
theorem term_succ_apply (M : TrigPoly) (k j : ℕ) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((coeff j (ιZ (powF (k + 1 + 1)) * YZ M ^ (k + 1))).coeff n).snd s
      = conv (fun t => t ^ (k + 1 + 1)) (Ypow M (k + 1) j n) s := by
  rw [coeff_coeff_ιZ_mul, snd_inr_mul, fst_coeff_coeff_YZ_pow, zero_smul, zero_add]
  exact mul_apply_eq_conv (fun t ht => powF_apply_of_mem _ ht)
    (fun t ht => YZ_pow_apply M k j hn ht) hs

/-- The term `r = 0` of `coeff_EZ` vanishes in the orders `j ≥ 1`. -/
theorem term_zero_of_ne (M : TrigPoly) (G : ConvFn) {j : ℕ} (hj : j ≠ 0) (n : ℤ) :
    (coeff j (ιZ G * YZ M ^ 0)).coeff n = 0 := by
  rw [pow_zero, mul_one, ιZ, coeff_C]
  simp [hj]

theorem term_zero_zero (M : TrigPoly) (G : ConvFn) (n : ℤ) (s : ℝ) :
    ((coeff 0 (ιZ G * YZ M ^ 0)).coeff n).snd s = if n = 0 then G s else 0 := by
  classical
  rw [pow_zero, mul_one, ιZ, coeff_C]
  simp only [↓reduceIte]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · simp [hn0, Ne.symm hn0]

/-- On `(0, 1]` the coefficients of `EZ` are the functions `Ê^{[n]}_{(j)}` of (1.11). -/
theorem EZ_apply (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : ((coeff j (EZ M)).coeff n).snd s = Ehat M j n s := by
  classical
  have hsum : ((coeff j (EZ M)).coeff n).snd s = ∑ r ∈ Finset.range (j + 1),
      (1 / (r.factorial : ℝ)) * ((coeff j (ιZ (powF (r + 1)) * YZ M ^ r)).coeff n).snd s := by
    rw [coeff_EZ, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply, snd_finset_sum,
      ConvFn.sum_apply]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Unitization.snd_smul, coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Ehat, ↓reduceIte]
    rw [term_zero_zero]
    split_ifs
    · rw [powF_apply_of_mem 1 hs, pow_one]
    · rfl
  · have hj' : j ≠ 0 := by omega
    rw [Finset.sum_range_succ', term_zero_of_ne M _ hj' n]
    simp only [Unitization.snd_zero, coe_zero, Pi.zero_apply, mul_zero, add_zero, Ehat, hj',
      ↓reduceIte]
    have hIcc : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show j + 1 - 1 = j by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [term_succ_apply M k j hn hs, add_comm 1 k]
    simp only [conv]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring

end Separatrix.Borel
