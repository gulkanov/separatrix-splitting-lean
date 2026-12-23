module

public import Separatrix.Borel.Prop129
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 12.5: the values of `Φ[A]` are finite

Lemma 12.5 of the paper states, for an admissible family `A`, that the values of `A' = Φ[A]` are
finite (so that the remainders of `A'` are defined). The rest of Lemma 12.5 is `lemma_12_5`.

* `tsum_fmul`: the sum over the modes of a product of families is the convolution of the sums.
* `tsum_sPow_le`: if the sum over the modes of `A` is at most `C` on `(0, 1]`, then the sum over
  the modes of `s * A^{*r}` is at most `C^r` there.
* `calE_ne_top_of_bdd`: then `ℰ[A]` is finite on `(0, 1]`, being at most `Σ_r C^r / r! = e^C`.
* `lemma_12_5_fin`: then `Φ[A]` is finite on `(0, 1]` in the modes `k ∈ 2ℤ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-- The sum over the modes of a product of families is the convolution of the sums. -/
theorem tsum_fmul {A B : Fam} (hA : FamMeas A) (hB : FamMeas B) (s : ℝ) :
    ∑' k, fmul A B k s = econv (fun t => ∑' k, A k t) (fun t => ∑' k, B k t) s := by
  simp only [fmul]
  rw [tsum_comm]
  have h1 : ∀ k₁ : ℤ, ∑' k, econv (A k₁) (B (k - k₁)) s = ∑' j, econv (A k₁) (B j) s :=
    fun k₁ => (Equiv.subRight k₁).tsum_eq (fun j => econv (A k₁) (B j) s)
  simp_rw [h1]
  rw [econv_tsum_left hA (measurable_tsum' hB) s]
  congr 1
  funext k₁
  rw [econv_tsum_right (hA k₁) hB s]

/-- The convolution of two functions bounded on `(0, 1]` by `a` and `b` is at most `a * b`. -/
theorem econv_le_mul_of_le {f g : ℝ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≤ a) (hg : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ b) (s : ℝ) :
    econv f g s ≤ a * b := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs]
    calc ∫⁻ t in Ioo 0 s, f t * g (s - t) ≤ ∫⁻ _ in Ioo 0 s, a * b :=
          setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul'
            (hf t ⟨ht.1, ht.2.le.trans hs.2⟩)
            (hg _ ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩)
      _ = a * b * ENNReal.ofReal (s - 0) := by rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ a * b * 1 := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr (by linarith [hs.2])
      _ = a * b := mul_one _
  · rw [econv_of_notMem _ _ hs]
    exact zero_le

/-- If the sum over the modes of `A` is at most `C` on `(0, 1]`, then the sum over the modes of
`s * A^{*r}` is at most `C^r` there. -/
theorem tsum_sPow_le {A : Fam} (hA : FamMeas A) {C : ℝ≥0∞}
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, ∑' k, A k t ≤ C) (r : ℕ) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∑' k, sPow A r k s ≤ C ^ r := by
  induction r with
  | zero =>
    intro s hs
    have h : ∀ k : ℤ, sPow A 0 k s = if k = 0 then ENNReal.ofReal s else 0 := fun k => by
      simp only [sPow, sFam, indicator_of_mem hs]
    rw [pow_zero, tsum_congr h, tsum_ite_eq]
    exact ENNReal.ofReal_le_one.mpr hs.2
  | succ r ih =>
    intro s hs
    rw [show sPow A (r + 1) = fmul (sPow A r) A from rfl, tsum_fmul (hA.sPow r) hA s, pow_succ]
    exact econv_le_mul_of_le ih hC s

/-- The exponential series `Σ_r C^r / r!` is finite for finite `C`. -/
theorem tsum_inv_factorial_mul_pow_ne_top {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∑' r : ℕ, ((r.factorial : ℝ≥0∞))⁻¹ * C ^ r ≠ ∞ := by
  have h : ∀ r : ℕ, ((r.factorial : ℝ≥0∞))⁻¹ * C ^ r
      = ENNReal.ofReal (C.toReal ^ r / r.factorial) := by
    intro r
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  rw [tsum_congr h, ← ENNReal.ofReal_tsum_of_nonneg
    (fun r => div_nonneg (pow_nonneg ENNReal.toReal_nonneg r) (Nat.cast_nonneg _))
    (Real.summable_pow_div_factorial C.toReal)]
  exact ENNReal.ofReal_ne_top

/-- If the sum over the modes of `A` is bounded on `(0, 1]`, then `ℰ[A]` is finite there. -/
theorem calE_ne_top_of_bdd {A : Fam} (hA : FamMeas A) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, ∑' k, A k t ≤ C) (k : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    calE A k s ≠ ∞ := by
  refine ne_top_of_le_ne_top (tsum_inv_factorial_mul_pow_ne_top hCtop) ?_
  exact tsum_le_tsum fun r => mul_le_mul' le_rfl
    ((le_tsum (fun k' => sPow A r k' s) k).trans (tsum_sPow_le hA hC r s hs))

/-- If the sum over the modes of `A` is bounded on `(0, 1]`, then `Φ[A]` is finite on `(0, 1]`
in the modes `k ∈ 2ℤ`. -/
theorem Phi_ne_top_of_bdd {ε : ℝ≥0∞} (hε : ε ≠ ∞) {A : Fam} (hA : FamMeas A) {C : ℝ≥0∞}
    (hCtop : C ≠ ∞) (hC : ∀ t ∈ Ioc (0 : ℝ) 1, ∑' k, A k t ≤ C) {k : ℤ} (hk : Even k)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Phi ε A k s ≠ ∞ := by
  rw [Phi, indicator_of_mem hs]
  have hE : ∀ j, calE A j s ≠ ∞ := fun j => calE_ne_top_of_bdd hA hCtop hC j hs
  have hEp : calEplus A k s ≠ ∞ := by
    refine ne_top_of_le_ne_top (hE k) ?_
    rw [calE_eq]
    exact le_add_self
  have hden : ENNReal.ofReal (((k : ℝ) - s) ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_lt_of_le (by nlinarith [hs.1] : (0 : ℝ) < s ^ 2) (sq_le_sub_sq_of_even hk hs)
  refine (ENNReal.div_lt_top ?_ hden).ne
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEp,
    ENNReal.mul_ne_top hε (ENNReal.add_ne_top.mpr ⟨hE _, hE _⟩)⟩

/-- **Lemma 12.5, the clause on finite values**: if the sum over the modes of a measurable family
`A` is bounded on `(0, 1]` (the second half of "admissible"), then the values of `A' = Φ[A]` in
the modes `k ∈ 2ℤ` are finite on `(0, 1]`. The bound `A ≥ H⁽⁰⁾` is not needed. -/
theorem lemma_12_5_fin (lam : ℝ) {A : Fam} (hA : FamMeas A)
    (hbdd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∑' k, A k s ≤ C)
    {k : ℤ} (hk : Even k) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Phi (ENNReal.ofReal (2 * √2 * lam)) A k s ≠ ∞ := by
  obtain ⟨C, hCtop, hC⟩ := hbdd
  exact Phi_ne_top_of_bdd ENNReal.ofReal_ne_top hA hCtop hC hk hs

end Separatrix.Borel
