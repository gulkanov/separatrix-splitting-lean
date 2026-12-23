module

public import Separatrix.Borel.Growth
public import Separatrix.Dynamics.Main

/-!
# The growth of the functions `G` and `G_B` (Remark 12.12 and Section 13)

* `Main.remark_12_12`: **Remark 12.12**, `G(μ)/2π ≥ sinh λ'/λ'`, `λ' = |μ|/√32`, for the background
  `cos 4θ`, from the scaling of `Borel/Growth.lean` and the bound `E₀ ≥ Z_b` of Lemma 12.4;
* `Main.GB_growth`: `G_B(μ)/2π ≥ sinh λ/λ`, `λ = μ/√8`, for `μ > 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Main

open Set MeasureTheory Filter Topology Separatrix.Borel Separatrix.Laplace Separatrix.Dynamics
open scoped Real

/-- **Remark 12.12**, the first bound (13.5): for the function `G = G_{cos 4θ, cos θ}` of Theorem 2
and `μ ≠ 0`, `G(μ)/2π ≥ sinh λ'/λ'` with `λ' = |μ|/√32`. -/
theorem remark_12_12 {μ : ℝ} (hμ : μ ≠ 0) :
    2 * π * (Real.sinh (|μ| / √32) / (|μ| / √32))
      ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ := by
  obtain ⟨G, -, -, hreal, -⟩ := theorem_4_item_1_TSol E2_holds cos4_meanZero cos4_periodPi
    cos1_oddHarmonics
  have hS : Summable fun j : ℕ => μ ^ j * Ehat (TrigPoly.cos 2) j 0 (1 / 2) :=
    (hreal μ).1.congr fun j => by rw [Gterm_cos_four_eq]
  have habs : ∀ j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 (1 / 2)
      = μ ^ j * Ehat (TrigPoly.cos 2) j 0 (1 / 2) := by
    intro j
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.pow_abs]
    · rw [Ehat_zero_of_odd hj, mul_zero, mul_zero]
  have hS' : Summable fun j : ℕ => |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 (1 / 2) :=
    hS.congr fun j => (habs j).symm
  have h := Zb_le_tsum hμ (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hS'
  have hG : Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ
      = 4 * π * ∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 (1 / 2) := by
    unfold Gfun
    congr 1
    refine tsum_congr fun j => ?_
    rw [habs, Gterm_cos_four_eq]
  have h32 : √32 = 2 * √8 := by
    rw [show (32 : ℝ) = 2 ^ 2 * 8 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h8 : 0 < √8 := by positivity
  have hm : 0 < |μ| := abs_pos.mpr hμ
  have e : Real.sinh (|μ| / √32) / (|μ| / √32)
      = 2 * (Real.sinh (|μ| / √8 * (1 / 2)) / (|μ| / √8)) := by
    rw [h32, show |μ| / (2 * √8) = |μ| / √8 * (1 / 2) by field_simp]
    field_simp
  rw [hG, e]
  have hπ := Real.pi_pos
  nlinarith

/-- **The second bound (13.5)**: `G_B(μ)/2π ≥ sinh λ/λ`, `λ = μ/√8`, for `μ > 0`. -/
theorem GB_growth {μ : ℝ} (hμ : 0 < μ) :
    2 * π * (Real.sinh (|μ| / √8) / (|μ| / √8)) ≤ GB μ := by
  have hE : ∀ k : ℤ, (k = 0 ∨ k = 2) →
      Summable fun j : ℕ => |μ| ^ j * Ehat (TrigPoly.cos 2) j k 1 := by
    intro k hk
    have hfin : Esum (ENNReal.ofReal |μ|) k 1 ≠ ⊤ := by
      rcases hk with rfl | rfl
      · exact (Esum_one_ne_top hμ.ne').1
      · exact (Esum_one_ne_top hμ.ne').2
    refine (ENNReal.summable_toReal hfin).congr fun j => ?_
    rw [← ENNReal.ofReal_pow (abs_nonneg μ), ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg μ) j),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (abs_nonneg μ) j)
        (Ehat_cos_two_nonneg j k zero_le_one))]
  have h := Zb_le_tsum hμ.ne' (s := 1) ⟨one_pos, le_rfl⟩ (hE 0 (Or.inl rfl))
  rw [mul_one] at h
  have hG : GB μ = 2 * π * ((∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 1)
      + ∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 2 1) := by
    rw [GB_eq, ← (hE 0 (Or.inl rfl)).tsum_add (hE 2 (Or.inr rfl))]
    congr 1
    refine tsum_congr fun j => ?_
    rw [abs_of_pos hμ]
    ring
  have h2 : 0 ≤ ∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 2 1 := tsum_nonneg fun j =>
    mul_nonneg (pow_nonneg (abs_nonneg μ) j) (Ehat_cos_two_nonneg j 2 zero_le_one)
  rw [hG]
  have hπ := Real.pi_pos
  nlinarith

end Separatrix.Main
