module

public import Separatrix.Borel.Positivity
public import Separatrix.Borel.ConvFn

/-!
# The functions of Definition 1.1 on `(0, 1]`

For even `n` the function `Ŷ^{[n]}_{(j)}` coincides on
`(0, 1]` with an element of the convolution algebra `ConvFn`, that is, it is bounded and
measurable there (`exists_convFn_Yhat`). The proof is by induction on `j`:

* the integral in (1.10) is a combination of three products in `ConvFn` (`kernel_integral`);
* hence `Q̂^{[n]}_{(j)}` is an element of `ConvFn` with `|Q̂(t)| ≤ C t` on `(0, 1]`;
* for `n ≠ 0` the factor `(n - s)^{-4}` in (1.9) is bounded on `(0, 1]`, since `|n| ≥ 2`, and for
  `n = 0` the bound `|Q̂(t)| ≤ C t` gives `|s^{-4} ∫₀ˢ t² Q̂(t) dt| ≤ C`.

`YF M j n` is the element of `ConvFn` equal to `Ŷ^{[n]}_{(j)}` on `(0, 1]` (and `0` for odd `n`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set

namespace ConvFn

theorem sum_apply {ι : Type*} (S : Finset ι) (F : ι → ConvFn) (s : ℝ) :
    (∑ i ∈ S, F i) s = ∑ i ∈ S, F i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coe_add, Pi.add_apply, ih]

/-- If `F = φ` and `G = ψ` on `(0, 1]`, then on `(0, 1]` the product `F * G` is the convolution
`conv φ ψ` of Definition 1.1. -/
theorem mul_apply_eq_conv {F G : ConvFn} {φ ψ : ℝ → ℝ} (hF : ∀ s ∈ Ioc (0 : ℝ) 1, F s = φ s)
    (hG : ∀ s ∈ Ioc (0 : ℝ) 1, G s = ψ s) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (F * G) s = conv φ ψ s := by
  rw [mul_apply_eq_setIntegral _ _ hs, conv, intervalIntegral.integral_of_le hs.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
  have h2 : s - t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
  rw [hF t h1, hG (s - t) h2]

/-- Multiplication by `n - s`. -/
def mulLin (n : ℝ) (F : ConvFn) : ConvFn := n • F - smulS F

theorem mulLin_apply (n : ℝ) (F : ConvFn) (s : ℝ) : mulLin n F s = (n - s) * F s := by
  simp only [mulLin, coe_sub, coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smulS_apply]
  ring

/-- `|(F * powF 0)(s)| ≤ K s` if `|F| ≤ K` on `(0, s)`. -/
theorem abs_mul_powF_zero_le (F : ConvFn) {s K : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hK : ∀ t ∈ Ioo 0 s, |F t| ≤ K) : |(F * powF 0) s| ≤ K * s := by
  rw [mul_apply_eq_setIntegral _ _ hs]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 s)
    (f := fun t => F t * powF 0 (s - t)) measure_Ioo_lt_top (C := K) fun t ht => by
      have h2 : s - t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
      rw [Real.norm_eq_abs, powF_apply_of_mem 0 h2, pow_zero, mul_one]
      exact hK t ht
  rw [Real.norm_eq_abs] at h
  simpa [Measure.real, Real.volume_Ioo, hs.1.le] using h

/-- `|(F * G)(t)| ≤ C t` on `(0, 1]`. -/
theorem exists_linBound_mul (F G : ConvFn) : ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, |(F * G) t| ≤ C * t := by
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  obtain ⟨D, -, hD⟩ := G.exists_bound
  refine ⟨C * D, fun t ht => ?_⟩
  rw [mul_apply_eq_setIntegral _ _ ht]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 t)
    (f := fun u => F u * G (t - u)) measure_Ioo_lt_top (C := C * D) fun u _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC u) (hD _) (abs_nonneg _) hC0
  rw [Real.norm_eq_abs] at h
  simpa [Measure.real, Real.volume_Ioo, ht.1.le] using h

end ConvFn

open ConvFn

/-- `F` is bounded by `C t` on `(0, 1]`. -/
def LinBound (F : ConvFn) : Prop := ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, |F t| ≤ C * t

theorem LinBound.mul (F G : ConvFn) : LinBound (F * G) := exists_linBound_mul F G

theorem LinBound.add {F G : ConvFn} (hF : LinBound F) (hG : LinBound G) : LinBound (F + G) := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG
  refine ⟨C + D, fun t ht => ?_⟩
  rw [coe_add, Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC t ht) (hD t ht))

theorem LinBound.smul (c : ℝ) {F : ConvFn} (hF : LinBound F) : LinBound (c • F) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨|c| * C, fun t ht => ?_⟩
  rw [coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg c)

theorem LinBound.sub {F G : ConvFn} (hF : LinBound F) (hG : LinBound G) : LinBound (F - G) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ G]
  exact hF.add (hG.smul (-1))

theorem LinBound.zero : LinBound 0 := ⟨0, fun t _ => by simp⟩

theorem LinBound.sum {ι : Type*} (S : Finset ι) {F : ι → ConvFn} (hF : ∀ i ∈ S, LinBound (F i)) :
    LinBound (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LinBound.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i S)).add
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

/-- The combination of products that represents the integral in (1.10):
`(n₁ - s)² F₁ * F₂ - 2 (n₁ - s) F₁ * (n₂ - s) F₂ + F₁ * (n₂ - s)² F₂`. -/
def kernelCombo (n₁ n₂ : ℝ) (F₁ F₂ : ConvFn) : ConvFn :=
  mulLin n₁ (mulLin n₁ F₁) * F₂ - (2 : ℝ) • (mulLin n₁ F₁ * mulLin n₂ F₂)
    + F₁ * mulLin n₂ (mulLin n₂ F₂)

theorem LinBound.kernelCombo (n₁ n₂ : ℝ) (F₁ F₂ : ConvFn) :
    LinBound (kernelCombo n₁ n₂ F₁ F₂) :=
  ((LinBound.mul _ _).sub ((LinBound.mul _ _).smul 2)).add (LinBound.mul _ _)

/-- The integral in (1.10) is `kernelCombo` evaluated at `t`. -/
theorem kernel_integral {φ₁ φ₂ : ℝ → ℝ} {F₁ F₂ : ConvFn}
    (h₁ : ∀ s ∈ Ioc (0 : ℝ) 1, F₁ s = φ₁ s) (h₂ : ∀ s ∈ Ioc (0 : ℝ) 1, F₂ s = φ₂ s)
    (n₁ n₂ : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..t, ((n₁ - u) - (n₂ - t + u)) ^ 2 * φ₁ u * φ₂ (t - u)
      = kernelCombo n₁ n₂ F₁ F₂ t := by
  set A := mulLin n₁ (mulLin n₁ F₁)
  set B := mulLin n₁ F₁
  set C := mulLin n₂ F₂
  set D := mulLin n₂ (mulLin n₂ F₂)
  have hA : IntegrableOn (fun u => A u * F₂ (t - u)) (Ioo 0 t) :=
    (integrable_mul_sub A F₂ t).integrableOn
  have hB : IntegrableOn (fun u => 2 * (B u * C (t - u))) (Ioo 0 t) :=
    (integrable_mul_sub B C t).integrableOn.const_mul 2
  have hAB : IntegrableOn (fun u => A u * F₂ (t - u) - 2 * (B u * C (t - u))) (Ioo 0 t) :=
    hA.sub hB
  have hD : IntegrableOn (fun u => F₁ u * D (t - u)) (Ioo 0 t) :=
    (integrable_mul_sub F₁ D t).integrableOn
  have hsplit : ∫ u in Ioo 0 t, (A u * F₂ (t - u) - 2 * (B u * C (t - u)) + F₁ u * D (t - u))
      = (∫ u in Ioo 0 t, A u * F₂ (t - u)) - 2 * (∫ u in Ioo 0 t, B u * C (t - u))
        + ∫ u in Ioo 0 t, F₁ u * D (t - u) := by
    rw [integral_add hAB hD, integral_sub hA hB, integral_const_mul]
  rw [kernelCombo, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_apply_eq_setIntegral _ _ ht, mul_apply_eq_setIntegral _ _ ht,
    mul_apply_eq_setIntegral _ _ ht, ← hsplit, intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hu1 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans ht.2⟩
  have hu2 : t - u ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩
  simp only [A, B, C, D, mulLin_apply, h₁ u hu1, h₂ (t - u) hu2]
  ring

theorem two_le_abs_of_even {n : ℤ} (hn : Even n) (h0 : n ≠ 0) : 2 ≤ |n| := by
  obtain ⟨k, hk⟩ := hn
  rcases lt_trichotomy k 0 with h | h | h
  · rw [abs_of_neg (by omega)]
    omega
  · omega
  · rw [abs_of_pos (by omega)]
    omega

/-- For even `n ≠ 0` and `s ∈ (0, 1]`, `|n - s| ≥ 1`. -/
theorem one_le_abs_sub_of_even {n : ℤ} (hn : Even n) (h0 : n ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : 1 ≤ |(n : ℝ) - s| := by
  have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast two_le_abs_of_even hn h0
  have h3 := abs_sub_abs_le_abs_sub (n : ℝ) s
  rw [abs_of_pos hs.1] at h3
  linarith [hs.2]

theorem one_le_abs_sub_pow_of_even {n : ℤ} (hn : Even n) (h0 : n ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : 1 ≤ |((n : ℝ) - s) ^ 4| := by
  rw [abs_pow]
  exact one_le_pow₀ (one_le_abs_sub_of_even hn h0 hs)

/-- For even `n`, `Ŷ^{[n]}_{(j)}` coincides on `(0, 1]` with an element of `ConvFn`. -/
theorem exists_convFn_Yhat (M : TrigPoly) :
    ∀ (j : ℕ) (n : ℤ), Even n → ∃ F : ConvFn, ∀ s ∈ Ioc (0 : ℝ) 1, F s = Yhat M j n s := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · exact ⟨0, fun s _ => by simp [Yhat_zero]⟩
      · by_cases hn0 : n = 0
        · exact ⟨0, fun s _ => by simp [Yhat_one, hn0]⟩
        · refine ⟨ConvFn.ofFun (fun s => (n : ℝ) ^ 2 * M.coeff n / ((n : ℝ) - s) ^ 4)
            ((measurable_const.div ((measurable_const.sub measurable_id).pow_const 4)).indicator
              measurableSet_Ioc) ((n : ℝ) ^ 2 * |M.coeff n|) (fun s hs => ?_), fun s hs => ?_⟩
          · rw [abs_div, abs_mul, abs_pow, sq_abs]
            exact div_le_self (by positivity) (one_le_abs_sub_pow_of_even hn hn0 hs)
          · rw [ConvFn.ofFun_apply, indicator_of_mem hs, Yhat_one]
            simp [hn0]
    · -- the step `j ≥ 2`
      choose Y hY using ih
      let Y' : ℕ → ℤ → ConvFn := fun m k => if h : m < j ∧ Even k then Y m h.1 k h.2 else 0
      have hY' : ∀ m k, m < j → Even k → ∀ s ∈ Ioc (0 : ℝ) 1, Y' m k s = Yhat M m k s := by
        intro m k hm hk s hs
        simp only [Y', hm, hk, and_self, ↓reduceDIte]
        exact hY m hm k hk s hs
      -- `Q̂` as an element of `ConvFn`
      let QF : ConvFn := (1 / 2 : ℝ) • ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ evens (j * M.deg),
        kernelCombo (n₁ : ℝ) ((n - n₁ : ℤ) : ℝ) (Y' j₁ n₁) (Y' (j - j₁) (n - n₁))
      have hQF : ∀ t ∈ Ioc (0 : ℝ) 1, QF t = Qhat M j n t := by
        intro t ht
        rw [Qhat_eq]
        simp only [QF, coe_smul, Pi.smul_apply, smul_eq_mul, sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun n₁ hn₁ => ?_
        have hj₁' := Finset.mem_Ioo.mp hj₁
        have hn₁' : Even n₁ := (Finset.mem_filter.mp hn₁).2
        exact (kernel_integral (hY' j₁ n₁ hj₁'.2 hn₁')
          (hY' (j - j₁) (n - n₁) (by omega) (hn.sub hn₁')) _ _ ht).symm
      have hQlin : LinBound QF := by
        refine LinBound.smul _ (LinBound.sum _ fun j₁ _ => LinBound.sum _ fun n₁ _ => ?_)
        exact LinBound.kernelCombo _ _ _ _
      -- the integral in (1.9)
      let G : ConvFn := mulLin (n : ℝ) (mulLin (n : ℝ) QF) * powF 0
      have hG : ∀ s ∈ Ioc (0 : ℝ) 1,
          G s = ∫ t in (0 : ℝ)..s, ((n : ℝ) - t) ^ 2 * Qhat M j n t := by
        intro s hs
        rw [ConvFn.mul_apply_eq_conv (φ := fun t => ((n : ℝ) - t) ^ 2 * Qhat M j n t)
          (ψ := fun _ => 1) (fun t ht => by rw [mulLin_apply, mulLin_apply, hQF t ht]; ring)
          (fun t ht => by rw [powF_apply_of_mem 0 ht, pow_zero]) hs, conv]
        simp only [mul_one]
      have hYeq : ∀ s ∈ Ioc (0 : ℝ) 1, Yhat M j n s = 1 / ((n : ℝ) - s) ^ 4 * G s := by
        intro s hs
        rw [Yhat_of_two_le M hj, hG s hs]
      -- the bound
      have hbound : ∃ C, ∀ s ∈ Ioc (0 : ℝ) 1, |1 / ((n : ℝ) - s) ^ 4 * G s| ≤ C := by
        by_cases hn0 : n = 0
        · obtain ⟨C, hC⟩ := hQlin
          refine ⟨max C 0, fun s hs => ?_⟩
          have hK : ∀ t ∈ Ioo 0 s, |mulLin (n : ℝ) (mulLin (n : ℝ) QF) t| ≤ max C 0 * s ^ 3 := by
            intro t ht
            have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
            rw [mulLin_apply, mulLin_apply, hn0, Int.cast_zero, zero_sub, abs_mul, abs_mul,
              abs_neg, abs_of_pos ht.1]
            have h2 : |QF t| ≤ max C 0 * s := by
              calc |QF t| ≤ C * t := hC t ht1
                _ ≤ max C 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le
                _ ≤ max C 0 * s := mul_le_mul_of_nonneg_left ht.2.le (le_max_right _ _)
            have hC0 : 0 ≤ max C 0 := le_max_right _ _
            calc t * (t * |QF t|) ≤ s * (s * (max C 0 * s)) :=
                  mul_le_mul ht.2.le (mul_le_mul ht.2.le h2 (abs_nonneg _) hs.1.le)
                    (mul_nonneg ht.1.le (abs_nonneg _)) hs.1.le
              _ = max C 0 * s ^ 3 := by ring
          have h3 : |G s| ≤ max C 0 * s ^ 3 * s :=
            abs_mul_powF_zero_le (mulLin (n : ℝ) (mulLin (n : ℝ) QF)) hs hK
          have hs0 : s ≠ 0 := hs.1.ne'
          have hs4 : 0 < s ^ 4 := pow_pos hs.1 4
          rw [hn0, Int.cast_zero, zero_sub, neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num,
            one_mul, abs_mul, abs_div, abs_one, abs_of_pos hs4]
          calc 1 / s ^ 4 * |G s| ≤ 1 / s ^ 4 * (max C 0 * s ^ 3 * s) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = max C 0 := by field_simp
        · obtain ⟨C, hC0, hC⟩ := G.exists_bound
          refine ⟨C, fun s hs => ?_⟩
          have hden := one_le_abs_sub_pow_of_even hn hn0 hs
          rw [abs_mul, abs_div, abs_one]
          calc 1 / |((n : ℝ) - s) ^ 4| * |G s| ≤ 1 / 1 * C :=
                mul_le_mul (div_le_div_of_nonneg_left zero_le_one zero_lt_one hden) (hC s)
                  (abs_nonneg _) (by norm_num)
            _ = C := by ring
      obtain ⟨C, hC⟩ := hbound
      refine ⟨ConvFn.ofFun (fun s => 1 / ((n : ℝ) - s) ^ 4 * G s)
        (((measurable_const.div ((measurable_const.sub measurable_id).pow_const 4)).mul
          G.measurable).indicator measurableSet_Ioc) C hC, fun s hs => ?_⟩
      rw [ConvFn.ofFun_apply, indicator_of_mem hs, hYeq s hs]

/-- The element of `ConvFn` equal to `Ŷ^{[n]}_{(j)}` on `(0, 1]` for even `n`, and `0` for odd
`n`. -/
def YF (M : TrigPoly) (j : ℕ) (n : ℤ) : ConvFn :=
  if h : Even n then Classical.choose (exists_convFn_Yhat M j n h) else 0

theorem YF_apply (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : YF M j n s = Yhat M j n s := by
  simp only [YF, hn, ↓reduceDIte]
  exact Classical.choose_spec (exists_convFn_Yhat M j n hn) s hs

theorem YF_odd (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : ¬Even n) : YF M j n = 0 := by
  simp only [YF, hn, ↓reduceDIte]

end Separatrix.Borel
