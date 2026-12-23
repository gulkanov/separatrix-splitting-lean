module

public import Separatrix.Borel.EhatBridge

/-!
# Lemma 12.1 for the functions on `(0, 1]`

`Hhat M j n` is the function `Ĥ^{[n]}_{(j)}` on `(0, 1]`: the coefficient of `z^j e^{inθ}` of the
series `Ĥ = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^{*ℓ}/ℓ` of (12.2).

* `lemma_12_1_a`: `Ê^{[n]}_{(j)} = (s * exp_* Ĥ)^{[n]}_{(j)}`, the first identity (12.3).
* `lemma_12_1_b`: for `M = cos 2θ`, `j ≥ 1` and even `n`,
  `(n - s)² Ĥ^{[n]}_{(j)} = 2 Ê^{[n]}_{(j)} + Ê^{[n-2]}_{(j-1)} + Ê^{[n+2]}_{(j-1)}` on `(0, 1]`,
  the second identity (12.3).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

theorem cos_two_meanZero : (TrigPoly.cos 2).MeanZero := by
  simp [TrigPoly.MeanZero, TrigPoly.cos]

theorem cos_two_periodPi : (TrigPoly.cos 2).PeriodPi := by
  intro n hn
  have h1 : n ≠ 2 := by
    rintro rfl
    exact absurd hn (by decide)
  have h2 : n ≠ -2 := by
    rintro rfl
    exact absurd hn (by decide)
  simp [TrigPoly.cos, h1, h2]

/-- `Ĥ^{[n]}_{(j)}` on `(0, 1]`: the coefficient of `z^j e^{inθ}` of the series (12.2). -/
def Hhat (M : TrigPoly) (j : ℕ) (n : ℤ) : ConvFn := ((coeff j (HZ M)).coeff n).snd

/-- **Lemma 12.1, first identity (12.3)**: `Ê^{[n]}_{(j)} = (s * exp_* Ĥ)^{[n]}_{(j)}` on
`(0, 1]`, where `exp_* Ĥ = Σ_r Ĥ^{*r}/r!`. -/
theorem lemma_12_1_a (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    Ehat M j n s = ((coeff j (e1Z * (PowerSeries.exp ℝ).subst (HZ M))).coeff n).snd s := by
  rw [← lemma_12_1_a_CZ, EZ_apply M j hn hs]

theorem snd_dU (n : ℤ) (c : CU) : (dU n c).snd = mulLin (n : ℝ) c.snd := by
  rw [dU, intCast_CU, snd_sub', sU, Unitization.snd_inr]
  ext s
  simp [Unitization.snd_mul, mulLin_apply, smulS_apply]
  ring

theorem snd_inl_mul (r : ℝ) (w : CU) : (Unitization.inl r * w).snd = r • w.snd := by
  simp [Unitization.snd_mul]

theorem coeff_MZ_mul_cos_two (x : CM) (n : ℤ) :
    ((MZ (TrigPoly.cos 2) * x).coeff n).snd
      = (1 / 2 : ℝ) • (x.coeff (n - 2)).snd + (1 / 2 : ℝ) • (x.coeff (n + 2)).snd := by
  classical
  have hS : ∀ m ∉ Finset.Icc (-(2 : ℤ)) 2, (MZ (TrigPoly.cos 2)).coeff m = 0 := by
    intro m hm
    rw [coeff_MZ, (TrigPoly.cos 2).coeff_eq_zero m ?_, map_zero]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    change ((2 : ℕ) : ℤ) < |m|
    rcases hm with h | h
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      omega
  rw [coeff_mul_of_support _ _ n _ hS, snd_finset_sum]
  simp only [coeff_MZ, Unitization.algebraMap_eq_inl, snd_inl_mul]
  rw [show Finset.Icc (-(2 : ℤ)) 2 = {-2, -1, 0, 1, 2} by decide]
  simp [TrigPoly.cos, Finset.sum_insert, sub_neg_eq_add]
  abel

/-- **Lemma 12.1, second identity (12.3)**, for `M = cos 2θ`: for `j ≥ 1`, even `n` and
`s ∈ (0, 1]`, `(n - s)² Ĥ^{[n]}_{(j)}(s) = 2 Ê^{[n]}_{(j)}(s) + Ê^{[n-2]}_{(j-1)}(s) +
Ê^{[n+2]}_{(j-1)}(s)`. -/
theorem lemma_12_1_b {j : ℕ} (hj : 1 ≤ j) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((n : ℝ) - s) ^ 2 * Hhat (TrigPoly.cos 2) j n s
      = 2 * Ehat (TrigPoly.cos 2) j n s + Ehat (TrigPoly.cos 2) (j - 1) (n - 2) s
        + Ehat (TrigPoly.cos 2) (j - 1) (n + 2) s := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := lemma_12_1_b_CZ (TrigPoly.cos 2) cos_two_meanZero cos_two_periodPi
  rw [two_mul, two_mul, two_mul, mul_assoc] at h
  -- the coefficient of `z^{k+1} e^{inθ}`, evaluated at `s`
  have hc := congrArg (fun F : CZ => ((coeff (k + 1) F).coeff n).snd s) h
  simp only [coeff_DZ, coeff_dM, snd_dU, map_add, map_sub, coeff_succ_X_mul, coeff_C_mul,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, Unitization.snd_add, snd_sub', coeff_MZ_mul_cos_two, coe_add, coe_sub,
    coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have he1 : ((coeff (k + 1) e1Z).coeff n).snd = 0 := by
    simp [e1Z, ιZ]
  rw [he1, coe_zero, Pi.zero_apply, add_zero, sub_zero] at hc
  rw [mulLin_apply, mulLin_apply, ← mul_assoc, ← sq] at hc
  rw [Hhat, hc, EZ_apply _ _ hn hs, EZ_apply _ _ (hn.sub (by decide)) hs,
    EZ_apply _ _ (hn.add (by decide)) hs, Nat.add_sub_cancel]
  ring

end Separatrix.Borel
