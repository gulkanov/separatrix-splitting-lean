module

public import Separatrix.Dynamics.Main

/-!
# Proposition 1.2, item (iii): the coefficient of the asymptotics may vanish identically

* `Af_eq_zero`: `A_f = 0` if `f` has no harmonics depending only on `α₁`.
* `f3`: the polynomial `cos α₁ + cos 3α₂`; `Main.prop_1_2_iii`: `G_{M, p_f} ≡ 0` for `f = f3` and
  `m = cos 4θ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The two examples -/

/-- `A_f = 0` if `f` has no harmonics that depend only on `α₁`. -/
theorem Af_eq_zero {f : TrigPoly2} (hf : ∀ j : ℤ, j ≠ 0 → f.coeff (j, 0) = 0) : f.Af = 0 := by
  unfold TrigPoly2.Af
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · rw [hj]
    simp
  · rw [hf j hj, mul_zero]

/-- **`f = cos α₁ + cos 3α₂`**. -/
def f3 : TrigPoly2 where
  coeff k := (if k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1) then 1 / 2 else 0)
    + (if k.1 = 0 ∧ (k.2 = 3 ∨ k.2 = -3) then 1 / 2 else 0)
  deg := 3
  coeff_neg k := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    congr 1
    · exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    · exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  coeff_eq_zero k hk := by
    have hk' : 3 < k.1 ∨ 3 < -k.1 ∨ 3 < k.2 ∨ 3 < -k.2 := by
      simp only [Nat.cast_ofNat, lt_abs] at hk
      tauto
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem Icc_f3 : Finset.Icc (-((f3.deg : ℕ) : ℤ)) (f3.deg : ℤ) = {-3, -2, -1, 0, 1, 2, 3} := by
  change Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3}
  decide

theorem trigR2_f3 (α : ℝ × ℝ) : trigR2 f3 α = Real.cos α.1 + Real.cos (3 * α.2) := by
  unfold trigR2
  rw [Icc_f3]
  simp [f3]
  norm_num
  ring

theorem dilate2_cos_four_coeff (n : ℤ) (hn : ¬(8 : ℤ) ∣ n) :
    (dilate2 (TrigPoly.cos 4)).coeff n = 0 := by
  change (if n % 2 = 0 then (TrigPoly.cos 4).coeff (n / 2) else 0) = 0
  split_ifs with h
  · simp only [TrigPoly.cos, Nat.cast_ofNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rfl

end Separatrix.Dynamics

namespace Separatrix.Main

open Separatrix.Borel Separatrix.Dynamics
open scoped Real

/-- **Proposition 1.2, item (iii)**: `A_f = 0` if `f` has no harmonics depending only on `α₁`, and
`G_{M, p_f} ≡ 0` for `f = cos α₁ + cos 3α₂`, `m(θ) = cos 4θ`. -/
theorem prop_1_2_iii :
    (∀ f : TrigPoly2, (∀ j : ℤ, j ≠ 0 → f.coeff (j, 0) = 0) → f.Af = 0) ∧
      (∀ α : ℝ × ℝ, trigR2 f3 α = Real.cos α.1 + Real.cos (3 * α.2)) ∧
      (∀ θ : ℝ, trigR (TrigPoly.cos 4) θ = Real.cos (4 * θ)) ∧
      ∀ μ : ℝ, Gfun (dilate2 (TrigPoly.cos 4)) f3.pf μ = 0 := by
  refine ⟨fun f hf => Af_eq_zero hf, trigR2_f3, fun θ => ?_, fun μ => ?_⟩
  · have := trigR_cos 4 (by norm_num) θ
    push_cast at this
    exact this
  · have hterm : ∀ j, Gterm (dilate2 (TrigPoly.cos 4)) f3.pf j = 0 := by
      intro j
      unfold Gterm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : -3 ≤ k ∧ k ≤ 3 := by
        have h1 := Finset.mem_Icc.mp hk
        change -((3 : ℕ) : ℤ) ≤ k ∧ k ≤ ((3 : ℕ) : ℤ) at h1
        push_cast at h1
        exact h1
      by_cases h1 : k = 1
      · have h2 : f3.pf.coeff k = 0 := by
          rw [h1]
          change (if (1 : ℤ) % 2 = 1 then ∑ i ∈ Finset.Icc (-((f3.deg : ℕ) : ℤ)) (f3.deg : ℤ),
            f3.coeff (i, 1) else 0) = 0
          rw [Icc_f3]
          simp [f3]
        rw [h2, zero_mul]
      · rw [Laplace.Ehat_eq_zero_of_not_dvd dilate2_cos_four_coeff (by omega), mul_zero]
    unfold Gfun
    simp [hterm]

end Separatrix.Main
