module

public import Separatrix.Laplace.Theorem4

/-!
# Theorem 2: the function `G = G_{cos 4θ, cos θ}`

The part of Theorem 2 that does not involve the dynamics (for Theorem 1 see `Dynamics/Main.lean`).

* Parity (`Ehat_cos_four_eq_zero`): for `M = cos 4θ` a term of order `j` contains only the modes
  `n ≡ 4j (mod 8)`, so `Ê^{[2]}_{(j)} = 0` and `Ê^{[0]}_{(j)} = 0` for odd `j`
  (proof of Theorem 2 in Section 11.5).
* `theorem_2_G`: **formula (1.15)** for real `μ` at which the series (1.12) converges:
  `G(μ) = 2π (1 + Σ_{j ≥ 1} T_j μ^{2j})` with `T_j = Ê^{[0]}_{(2j)}(1) ≥ 0`, hence
  `G(μ) ≥ 2π (1 + T_1 μ²) ≥ 2π`.
* `theorem_2_entire`: under the hypotheses `H1`, `H2` of Theorem 4 the series converges for every
  real `μ`, so (1.15) and the bounds hold for all real `μ`, and `G` is an even entire function.
The numerical value of `T_1` is found in `Borel/ValueT1.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace Separatrix.Borel

/-! ## Parity of the modes for `M = cos 4θ` -/

/-- For `M = cos 4θ`, `Ŷ^{[n]}_{(j)} = 0` unless `n ≡ 4j (mod 8)`. -/
theorem Yhat_cos_four_eq_zero :
    ∀ (j : ℕ) (n : ℤ), ¬ (8 : ℤ) ∣ n - 4 * j → ∀ s, Yhat (TrigPoly.cos 4) j n s = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn s
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · exact Yhat_zero _ n s
      · have h4 : n ≠ 4 := by
          rintro rfl
          exact hn (by norm_num)
        have hm4 : n ≠ -4 := by
          rintro rfl
          exact hn (by norm_num)
        rw [Yhat_one]
        simp [TrigPoly.cos, h4, hm4]
    · have hQ : ∀ t, Qhat (TrigPoly.cos 4) j n t = 0 := by
        intro t
        rw [Qhat_eq]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ hj₁ => ?_)
        refine Finset.sum_eq_zero fun n₁ _ => ?_
        have hj₁' := Finset.mem_Ioo.mp hj₁
        by_cases h1 : (8 : ℤ) ∣ n₁ - 4 * (j₁ : ℤ)
        · have h2 : ¬ (8 : ℤ) ∣ (n - n₁) - 4 * ((j - j₁ : ℕ) : ℤ) := by
            intro h2
            have hc : ((j - j₁ : ℕ) : ℤ) = (j : ℤ) - j₁ := by omega
            rw [hc] at h2
            exact hn (by convert dvd_add h1 h2 using 1; ring)
          simp [ih (j - j₁) (by omega) (n - n₁) h2]
        · simp [ih j₁ hj₁'.2 n₁ h1]
      rw [Yhat_of_two_le _ hj]
      simp [hQ]

/-- For `M = cos 4θ`, `(Ŷ^{*(r+1)})^{[n]}_{(j)} = 0` unless `n ≡ 4j (mod 8)`. -/
theorem Ypow_cos_four_eq_zero (r : ℕ) :
    ∀ (j : ℕ) (n : ℤ), ¬ (8 : ℤ) ∣ n - 4 * j → ∀ s, Ypow (TrigPoly.cos 4) (r + 1) j n s = 0 := by
  induction r with
  | zero => exact fun j n hn s => Yhat_cos_four_eq_zero j n hn s
  | succ r ih =>
    intro j n hn s
    change Ypow (TrigPoly.cos 4) (r + 2) j n s = 0
    rw [Ypow]
    refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun n₁ _ => ?_
    have hj₁' := Finset.mem_Ioo.mp hj₁
    by_cases h1 : (8 : ℤ) ∣ n₁ - 4 * (j₁ : ℤ)
    · have h2 : ¬ (8 : ℤ) ∣ (n - n₁) - 4 * ((j - j₁ : ℕ) : ℤ) := by
        intro h2
        have hc : ((j - j₁ : ℕ) : ℤ) = (j : ℤ) - j₁ := by omega
        rw [hc] at h2
        exact hn (by convert dvd_add h1 h2 using 1; ring)
      have hz : Ypow (TrigPoly.cos 4) (r + 1) (j - j₁) (n - n₁) = fun _ => 0 :=
        funext (ih (j - j₁) (n - n₁) h2)
      simp [hz, conv]
    · have hz : Yhat (TrigPoly.cos 4) j₁ n₁ = fun _ => 0 :=
        funext (Yhat_cos_four_eq_zero j₁ n₁ h1)
      simp [hz, conv]

/-- For `M = cos 4θ`, `Ê^{[n]}_{(j)} = 0` unless `n ≡ 4j (mod 8)`. -/
theorem Ehat_cos_four_eq_zero {j : ℕ} {n : ℤ} (h : ¬ (8 : ℤ) ∣ n - 4 * j) (s : ℝ) :
    Ehat (TrigPoly.cos 4) j n s = 0 := by
  rw [Ehat]
  split_ifs with hj hn0
  · subst hj
    subst hn0
    exact absurd (by norm_num) h
  · rfl
  · refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    have hz : Ypow (TrigPoly.cos 4) (r' + 1) j n = fun _ => 0 :=
      funext (Ypow_cos_four_eq_zero r' j n h)
    simp [hz, conv]

theorem Ehat_cos_four_two (j : ℕ) (s : ℝ) : Ehat (TrigPoly.cos 4) j 2 s = 0 :=
  Ehat_cos_four_eq_zero (by omega) s

theorem Ehat_cos_four_zero_of_odd {j : ℕ} (hj : Odd j) (s : ℝ) :
    Ehat (TrigPoly.cos 4) j 0 s = 0 :=
  Ehat_cos_four_eq_zero (by obtain ⟨k, rfl⟩ := hj; omega) s

theorem cos_four_coeff_nonneg : ∀ n, 0 ≤ (TrigPoly.cos 4).coeff n := by
  intro n
  simp only [TrigPoly.cos]
  split_ifs <;> norm_num

/-- `T_j = Ê^{[0]}_{(2j)}(1)` of formula (1.15). -/
def Tex (j : ℕ) : ℝ := Ehat (TrigPoly.cos 4) (2 * j) 0 1

theorem Tex_nonneg (j : ℕ) : 0 ≤ Tex j :=
  Ehat_nonneg _ cos_four_coeff_nonneg _ _ zero_le_one

theorem Tex_zero : Tex 0 = 1 := by
  simp [Tex, Ehat]

/-- `Σ_k p̂_k Ê^{[1-k]}_{(j)}(1) = Ê^{[0]}_{(j)}(1)/2` for `p = cos θ`, `M = cos 4θ`. -/
theorem Gterm_cos_four (j : ℕ) :
    Gterm (TrigPoly.cos 4) (TrigPoly.cos 1) j = Ehat (TrigPoly.cos 4) j 0 1 / 2 := by
  have hIcc : Finset.Icc (-((TrigPoly.cos 1).deg : ℤ)) ((TrigPoly.cos 1).deg : ℤ)
      = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  rw [Gterm, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show (1 : ℤ) - -1 = 2 by norm_num, Ehat_cos_four_two, sub_self]
  simp only [TrigPoly.cos]
  norm_num
  ring

theorem Gterm_cos_four_odd {j : ℕ} (hj : Odd j) :
    Gterm (TrigPoly.cos 4) (TrigPoly.cos 1) j = 0 := by
  rw [Gterm_cos_four, Ehat_cos_four_zero_of_odd hj, zero_div]

theorem Gterm_cos_four_even (i : ℕ) :
    Gterm (TrigPoly.cos 4) (TrigPoly.cos 1) (2 * i) = Tex i / 2 := by
  rw [Gterm_cos_four, Tex]

/-- **Formula (1.15) and the bounds of Theorem 2** for real `μ` at which the series (1.12)
converges: `G(μ) = 2π (1 + Σ_{j ≥ 1} T_j μ^{2j})` with `T_j ≥ 0`, hence
`G(μ) ≥ 2π (1 + T_1 μ²) ≥ 2π`. -/
theorem theorem_2_G {μ : ℝ} (hs : GSummable (TrigPoly.cos 4) (TrigPoly.cos 1) μ) :
    Summable (fun j : ℕ => Tex (j + 1) * μ ^ (2 * (j + 1))) ∧
      Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ
        = 2 * π * (1 + ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1))) ∧
      (∀ j, 0 ≤ Tex j) ∧
      2 * π * (1 + Tex 1 * μ ^ 2) ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ ∧
      2 * π ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ := by
  set f : ℕ → ℝ := fun j => μ ^ j * Gterm (TrigPoly.cos 4) (TrigPoly.cos 1) j with hf
  have hfs : Summable f := hs
  have hodd : ∀ k, f (2 * k + 1) = 0 := fun k => by
    simp only [hf, Gterm_cos_four_odd (odd_two_mul_add_one k), mul_zero]
  have heven : ∀ k, f (2 * k) = Tex k * μ ^ (2 * k) / 2 := fun k => by
    simp only [hf, Gterm_cos_four_even]
    ring
  have hse : Summable fun k => f (2 * k) :=
    hfs.comp_injective (mul_right_injective₀ two_ne_zero)
  have hso : Summable fun k => f (2 * k + 1) := by
    simp only [hodd]
    exact summable_zero
  have hsplit := tsum_even_add_odd hse hso
  simp only [hodd, tsum_zero, add_zero] at hsplit
  have hT : Summable fun k : ℕ => Tex k * μ ^ (2 * k) := by
    have := hse.mul_left 2
    refine this.congr fun k => ?_
    rw [heven]
    ring
  have hT1 : Summable fun j : ℕ => Tex (j + 1) * μ ^ (2 * (j + 1)) :=
    (summable_nat_add_iff 1).mpr hT
  have htsum : ∑' k : ℕ, Tex k * μ ^ (2 * k)
      = 1 + ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1)) := by
    rw [hT.tsum_eq_zero_add, Tex_zero, mul_zero, pow_zero, mul_one]
  have hG : Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ
      = 2 * π * (1 + ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1))) := by
    rw [Gfun, ← htsum, ← hsplit]
    simp only [heven]
    rw [tsum_div_const]
    ring
  have hnn : ∀ j : ℕ, 0 ≤ Tex (j + 1) * μ ^ (2 * (j + 1)) := fun j => by
    rw [pow_mul]
    exact mul_nonneg (Tex_nonneg _) (pow_nonneg (sq_nonneg μ) _)
  have hle : Tex 1 * μ ^ 2 ≤ ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1)) := by
    have h := hT1.le_tsum 0 fun j _ => hnn j
    simpa using h
  have hT1nn : 0 ≤ Tex 1 * μ ^ 2 := mul_nonneg (Tex_nonneg 1) (sq_nonneg μ)
  refine ⟨hT1, hG, Tex_nonneg, ?_, ?_⟩
  · rw [hG]
    gcongr
  · rw [hG]
    have := Real.pi_pos
    nlinarith [hle, hT1nn]

theorem cos_four_meanZero : (TrigPoly.cos 4).MeanZero := by
  simp [TrigPoly.MeanZero, TrigPoly.cos]

theorem cos_four_periodPi : (TrigPoly.cos 4).PeriodPi := by
  intro n hn
  have h1 : n ≠ 4 := by
    rintro rfl
    exact (Int.not_odd_iff_even.mpr (by decide)) hn
  have h2 : n ≠ -4 := by
    rintro rfl
    exact (Int.not_odd_iff_even.mpr (by decide)) hn
  simp [TrigPoly.cos, h1, h2]

theorem cos_one_oddHarmonics : (TrigPoly.cos 1).OddHarmonics := by
  intro k hk
  have h1 : k ≠ 1 := by
    rintro rfl
    exact (Int.not_even_iff_odd.mpr (by decide)) hk
  have h2 : k ≠ -1 := by
    rintro rfl
    exact (Int.not_even_iff_odd.mpr (by decide)) hk
  simp [TrigPoly.cos, h1, h2]

end Separatrix.Borel

namespace Separatrix.Laplace

open Complex Filter Topology Separatrix.Borel

variable {H : ∀ t : ℝ, H1 (fun θ => (TrigPoly.cos 4).evalC θ + t * (TrigPoly.cos 1).evalC θ)}

/-- **Theorem 2, the function `G`**: under the hypotheses `H1`, `H2` of Theorem 4,
`G = G_{cos 4θ, cos θ}` is an even entire function, and for every real `μ` the series (1.12)
converges, formula (1.15) holds and `G(μ) ≥ 2π (1 + T_1 μ²) ≥ 2π`. -/
theorem theorem_2_entire (h2 : H2 H) :
    Differentiable ℂ h2.G ∧ (∀ μ : ℂ, h2.G (-μ) = h2.G μ) ∧
      ∀ μ : ℝ, h2.G μ = ((2 * π * (1 + ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1))) : ℝ) : ℂ) ∧
        2 * π * (1 + Tex 1 * μ ^ 2) ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ ∧
        2 * π ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ := by
  have h1 := theorem_4_item_1 h2 cos_four_meanZero cos_four_periodPi cos_one_oddHarmonics
  refine ⟨h2.entire, fun μ => ?_, fun μ => ?_⟩
  · have ha := h1.2.1 (-μ)
    have hb := h1.2.1 μ
    refine ha.unique (hb.congr_fun fun j => ?_)
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_pow]
    · rw [Gterm_cos_four_odd hj]
      simp
  · obtain ⟨hs, hG⟩ := h1.2.2 μ
    obtain ⟨-, hform, -, hb1, hb2⟩ := theorem_2_G hs
    exact ⟨by rw [← hG, hform], hb1, hb2⟩

end Separatrix.Laplace
