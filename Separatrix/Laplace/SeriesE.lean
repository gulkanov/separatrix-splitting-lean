module

public import Separatrix.Laplace.Vtilde
public import Separatrix.Laplace.FormalTransport

/-!
# The series `ℰ^± = (ξ - Y^±)^{-2}` (Section 11.4, Step 4)

* `holInv`, `coordInvR`: `1/x` on `Ω` (`0 ∉ Ω`), the inverse of the coordinate.
* `classA_YpowC'`, `LapT.mv_Yser_pow`: the mode `n` of the order `j` of `(Y^±)^{r+1}` is the
  transform of `(Ŷ^{*(r+1)})^{[n]}_{(j)}` (`YpowC`), for every `n`.
* `LapT.Eser`: `ℰ^± = Σ_r (r + 1) ξ^{-2-r} (Y^±)^r`. It is the inverse of `(ξ - Y^±)²`
  (`LapT.Eser_mul_sq`), and `ℰ^± = 𝓛^± Ê` mode by mode and order by order (`LapT.mv_Eser`), as in
  the paper by Lemma 11.6(1) and definition (1.11).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

/-! ## `1/x` -/

section Inv

variable {Ω : Set ℂ}

theorem holInv_mem (h0 : (0 : ℂ) ∉ Ω) : (fun x : Ω => (x : ℂ)⁻¹) ∈ holSub Ω := by
  refine (DifferentiableOn.inv differentiableOn_id fun x hx => ?_).congr fun x hx =>
    extO_of_mem _ hx
  rintro rfl
  exact h0 hx

/-- `1/x` on `Ω`, for `0 ∉ Ω`. -/
def holInv (Ω : Set ℂ) (h0 : (0 : ℂ) ∉ Ω) : Hol Ω :=
  Hol.mk (fun x => (x : ℂ)⁻¹) (holInv_mem h0)

theorem holCoord_mul_holInv (h0 : (0 : ℂ) ∉ Ω) : holCoord Ω * holInv Ω h0 = 1 :=
  Hol.ext fun x => by
    change (x : ℂ) * (x : ℂ)⁻¹ = 1
    exact mul_inv_cancel₀ fun h => h0 (h ▸ x.property)

/-- `1/x` in `TR Ω`. -/
def coordInvR (Ω : Set ℂ) (h0 : (0 : ℂ) ∉ Ω) : TR Ω := single 0 (holInv Ω h0)

theorem coordR_mul_coordInvR (h0 : (0 : ℂ) ∉ Ω) : coordR Ω * coordInvR Ω h0 = 1 := by
  rw [coordR, coordInvR, single_mul_single, zero_add, holCoord_mul_holInv, one_def]

theorem mv_coordInvR_pow_mul (h0 : (0 : ℂ) ∉ Ω) (m : ℕ) (P : TR Ω) (n : ℤ) (x : Ω) :
    mv (coordInvR Ω h0 ^ m * P) n x = (x : ℂ)⁻¹ ^ m * mv P n x := by
  induction m with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
  | succ m ih =>
    have h : coordInvR Ω h0 ^ (m + 1) * P = coordInvR Ω h0 * (coordInvR Ω h0 ^ m * P) := by ring
    rw [h, coordInvR, mv_single_zero_mul, ← coordInvR, ih]
    change (x : ℂ)⁻¹ * ((x : ℂ)⁻¹ ^ m * mv P n x) = (x : ℂ)⁻¹ ^ (m + 1) * mv P n x
    ring

theorem mv_natCast_mul (k : ℕ) (P : TR Ω) (n : ℤ) (x : Ω) :
    mv ((k : TR Ω) * P) n x = k * mv P n x := by
  rw [natCast_def, mv_single_zero_mul]
  rfl

theorem mv_one (n : ℤ) (x : Ω) : mv (1 : TR Ω) n x = if n = 0 then 1 else 0 := by
  rw [one_def, mv_single]
  by_cases h : n = 0
  · subst h
    rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

end Inv

/-! ## The convolution powers `Ŷ^{*r}` -/

theorem YpowC_one (M : TrigPoly) (j : ℕ) (n : ℤ) : YpowC M 1 j n = YC M j n := rfl

theorem YpowC_succ_succ (M : TrigPoly) (r j : ℕ) (n : ℤ) :
    YpowC M (r + 2) j n = fun s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
      convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) s := rfl

theorem YC_zero_ord (M : TrigPoly) (m : ℤ) : YC M 0 m = fun _ => 0 := by
  funext s
  rw [YC]
  simp

theorem YpowC_zero_ord (M : TrigPoly) (r : ℕ) (m : ℤ) : YpowC M r 0 m = fun _ => 0 := by
  rcases r with _ | _ | r
  · rfl
  · rw [YpowC_one, YC_zero_ord]
  · rw [YpowC_succ_succ]
    simp

theorem classA_YpowC_succ (M : TrigPoly) (hM : M.Gap) :
    ∀ (r j : ℕ) (n : ℤ), ClassA 2 (YpowC M (r + 1) j n) := by
  intro r
  induction r with
  | zero =>
    intro j n
    rw [YpowC_one]
    exact classA_YC' M hM j n
  | succ r ih =>
    intro j n
    rw [YpowC_succ_succ]
    exact ClassA.sum _ fun j₁ _ => ClassA.sum _ fun n₁ _ =>
      (classA_YC' M hM j₁ n₁).convA two_pos (ih _ _)

theorem classA_YpowC' (M : TrigPoly) (hM : M.Gap) (r j : ℕ) (n : ℤ) :
    ClassA 2 (YpowC M r j n) := by
  rcases r with _ | r
  · exact ClassA.zero
  · exact classA_YpowC_succ M hM r j n

theorem classA_pow_div_fact (r : ℕ) : ClassA 2 (fun t : ℂ => t ^ (r + 1) / (r.factorial : ℂ)) := by
  have h := (ClassA.pow (N := 2) (r + 1)).const_mul ((r.factorial : ℂ)⁻¹)
  have e : (fun s : ℂ => (r.factorial : ℂ)⁻¹ * s ^ (r + 1))
      = fun t => t ^ (r + 1) / (r.factorial : ℂ) := by
    funext t
    ring
  rwa [e] at h

theorem EhatC_zero_zero (M : TrigPoly) :
    EhatC M 0 0 = fun s => s ^ 1 / ((1 : ℕ).factorial : ℂ) := by
  funext s
  simp [EhatC]

theorem EhatC_zero_ne (M : TrigPoly) {n : ℤ} (hn : n ≠ 0) : EhatC M 0 n = fun _ => 0 := by
  funext s
  simp [EhatC, hn]

theorem EhatC_pos (M : TrigPoly) {j : ℕ} (hj : j ≠ 0) (n : ℤ) :
    EhatC M j n = fun s => ∑ r ∈ Finset.Icc 1 j,
      convA (fun t => t ^ (r + 1) / (r.factorial : ℂ)) (YpowC M r j n) s := by
  funext s
  simp [EhatC, hj]

namespace LapT

variable (L : LapT)

theorem T_pow_div_fact (r : ℕ) {x : ℂ} (hx : x ∈ L.Ω) :
    L.T (fun t => t ^ (r + 1) / (r.factorial : ℂ)) x = ((r : ℂ) + 1) * x⁻¹ ^ (r + 1 + 1) := by
  have hf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have e : (fun t : ℂ => t ^ (r + 1) / (r.factorial : ℂ))
      = fun t => ((r : ℂ) + 1) * (t ^ (r + 1) / ((r + 1).factorial : ℂ)) := by
    funext t
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [e, L.const_mul, L.pow_div (r + 1) hx]

variable {M : TrigPoly}

/-- **The modes of the powers of `Y^±`**: the mode `n` of the order `j` of `(Y^±)^{r+1}` is
`𝓛^± (Ŷ^{*(r+1)})^{[n]}_{(j)}`. -/
theorem mv_Yser_pow (hM : M.Gap) (r j : ℕ) (n : ℤ) (x : L.Ω) :
    mv (PowerSeries.coeff j (L.Yser M ^ (r + 1))) n x = L.T (YpowC M (r + 1) j n) x := by
  induction r generalizing j n with
  | zero =>
    rw [zero_add, pow_one, coeff_Yser, YpowC_one]
    exact L.mv_yR hM j n x
  | succ r ih =>
    have hk : ∀ a b : ℕ, ∀ m : ℤ,
        ClassA 2 (convA (YC M a m) (YpowC M (r + 1) b (n - m))) := fun a b m =>
      (classA_YC' M hM a m).convA two_pos (classA_YpowC_succ M hM r b (n - m))
    rw [pow_succ', PowerSeries.coeff_mul, mv_sum, YpowC_succ_succ,
      L.T_sum _ (fun j₁ _ => ClassA.sum _ fun m _ => hk j₁ (j - j₁) m) x.property]
    have hterm : ∀ p ∈ antidiagonal j,
        mv (PowerSeries.coeff p.1 (L.Yser M) * PowerSeries.coeff p.2 (L.Yser M ^ (r + 1))) n x
          = ∑ m ∈ ints (j * M.deg), L.T (YC M p.1 m) x * L.T (YpowC M (r + 1) p.2 (n - m)) x := by
      intro p hp
      have ha : p.1 ≤ j := by
        have := mem_antidiagonal.mp hp
        omega
      rw [coeff_Yser, mv_mul _ _ (L.support_yR ha)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [L.mv_yR hM, ih]
    rw [Finset.sum_congr rfl hterm, sum_antidiagonal_eq_sum_Ioo (fun a b =>
      ∑ m ∈ ints (j * M.deg), L.T (YC M a m) x * L.T (YpowC M (r + 1) b (n - m)) x) j]
    · refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [L.T_sum _ (fun m _ => hk j₁ (j - j₁) m) x.property]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [L.conv (classA_YC' M hM j₁ m) (classA_YpowC_succ M hM r (j - j₁) (n - m)) x.property]
    · intro b
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [YC_zero_ord, L.T_zero, zero_mul]
    · intro a
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [YpowC_zero_ord, L.T_zero, mul_zero]

/-! ## The series `ℰ^±` -/

variable (M)

/-- `U = Y/ξ`. -/
def User : (TR L.Ω)⟦X⟧ := PowerSeries.C (coordInvR L.Ω L.zero_not_mem) * L.Yser M

/-- **`ℰ^± = Σ_r (r + 1) ξ^{-2-r} (Y^±)^r`** (Step 4 of Section 11.4). -/
def Eser : (TR L.Ω)⟦X⟧ :=
  PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2)
    * evZ (L.User M) (fun m => ((m + 1 : ℕ) : (TR L.Ω)⟦X⟧))

theorem constantCoeff_User : PowerSeries.constantCoeff (L.User M) = 0 := by
  rw [User, map_mul, PowerSeries.constantCoeff_C, L.constantCoeff_Yser M, mul_zero]

/-- **`ℰ^± = (ξ - Y^±)^{-2}`**. -/
theorem Eser_mul_sq : L.Eser M * (PowerSeries.C (coordR L.Ω) - L.Yser M) ^ 2 = 1 := by
  have hsplit : PowerSeries.C (coordR L.Ω) - L.Yser M
      = PowerSeries.C (coordR L.Ω) * (1 - L.User M) := by
    rw [User, mul_sub, mul_one, ← mul_assoc, ← map_mul, coordR_mul_coordInvR, map_one, one_mul]
  have hinv : PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2) * PowerSeries.C (coordR L.Ω) ^ 2
      = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_comm, coordR_mul_coordInvR, one_pow, map_one]
  rw [Eser, hsplit, mul_pow]
  calc PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2)
        * evZ (L.User M) (fun m => ((m + 1 : ℕ) : (TR L.Ω)⟦X⟧))
        * (PowerSeries.C (coordR L.Ω) ^ 2 * (1 - L.User M) ^ 2)
      = (PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2) * PowerSeries.C (coordR L.Ω) ^ 2)
        * (evZ (L.User M) (fun m => ((m + 1 : ℕ) : (TR L.Ω)⟦X⟧)) * (1 - L.User M) ^ 2) := by
        ring
    _ = 1 := by rw [hinv, evZ_succ_mul_sq (L.constantCoeff_User M), one_mul]

theorem coeff_Eser (j : ℕ) : PowerSeries.coeff j (L.Eser M)
    = ∑ m ∈ range (j + 1), coordInvR L.Ω L.zero_not_mem ^ 2
      * (((m + 1 : ℕ) : TR L.Ω) * (coordInvR L.Ω L.zero_not_mem ^ m
        * PowerSeries.coeff j (L.Yser M ^ m))) := by
  rw [Eser, PowerSeries.coeff_C_mul, evZ, PowerSeries.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have e : (PowerSeries.C (coordInvR L.Ω L.zero_not_mem) * L.Yser M) ^ m
        * ((m + 1 : ℕ) : (TR L.Ω)⟦X⟧)
      = PowerSeries.C (((m + 1 : ℕ) : TR L.Ω) * coordInvR L.Ω L.zero_not_mem ^ m)
        * L.Yser M ^ m := by
    rw [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [User, e, PowerSeries.coeff_C_mul, mul_assoc]

variable {M}

/-- **`ℰ^± = 𝓛^± Ê` mode by mode and order by order.** -/
theorem mv_Eser (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    mv (PowerSeries.coeff j (L.Eser M)) n x = L.T (EhatC M j n) x := by
  rw [L.coeff_Eser M, mv_sum]
  simp only [mv_coordInvR_pow_mul, mv_natCast_mul]
  rw [Finset.sum_range_succ', pow_zero (L.Yser M), PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [↓reduceIte, mv_one]
    by_cases hn : n = 0
    · subst hn
      rw [EhatC_zero_zero, L.pow_div 1 x.property]
      simp only [↓reduceIte]
      push_cast
      ring
    · rw [EhatC_zero_ne M hn, L.T_zero]
      simp only [hn, ↓reduceIte]
      ring
  · have hj0 : j ≠ 0 := hj.ne'
    simp only [hj0, ↓reduceIte, mv_zero, mul_zero, add_zero]
    rw [EhatC_pos M hj0, L.T_sum _ (fun r _ =>
      (classA_pow_div_fact r).convA two_pos (classA_YpowC' M hM r j n)) x.property]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [L.conv (classA_pow_div_fact _) (classA_YpowC' M hM _ j n) x.property,
      L.T_pow_div_fact _ x.property, add_comm 1 m, L.mv_Yser_pow hM m j n x]
    push_cast
    ring

end LapT

end Separatrix.Laplace
