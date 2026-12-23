module

public import Separatrix.Borel.FamAlgebra
public import Separatrix.Borel.XbZb
public import Separatrix.Borel.Minimal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lemma 12.4: the lower bound for the zero mode

* `Xb`, `Zb`: the functions (12.8). `ev_gr_XbZ`, `ev_gr_ZbZ`: the series of `XbZb.lean`, summed at
  `|μ| = 2√2 λ`, are `X_b` and `Z_b` (the Taylor series of `cosh` and `sinh`).
* `identity_12_9_a`, `identity_12_9_b`: the identities (12.9) for the functions with values in
  `[0, +∞]`.
* `gmul_calEG_le`: in `ℰ[x + y]` keep only the terms in which one factor is `y` (in a mode `m ≠ 0`)
  and the others are `x` (in the mode `0`). This gives the inequalities (12.11).
* `x0_ineq`: the inequality (12.12) in every order in `|μ|`, for the coefficients of `X = H_0`.
* `le_of_L0`, `grXbZ_le_x0`: the comparison of the orders, `X_j ≥ X_{b,j}`.
* `lemma_12_4`.

The proof follows the paper. In each order the paper inverts `1 - 𝖫₀` by the Neumann series in the
norm `sup |g|/s`. Here, as in Lemma 12.3, the iterates of `g ↦ 𝖫₀ g + 𝗀` are compared with `X_j`,
and the Volterra estimate `𝖫₀ g ≤ (C/2) s` for `g ≤ C s` controls the difference.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn Filter Topology
open scoped ENNReal

/-! ## The functions (12.8) -/

/-- `X_b(s) = 2 (cosh λs - 1) / s`, formula (12.8). -/
def Xb (lam s : ℝ) : ℝ := 2 * (Real.cosh (lam * s) - 1) / s

/-- `Z_b(s) = sinh(λs) / λ`, formula (12.8). -/
def Zb (lam s : ℝ) : ℝ := Real.sinh (lam * s) / lam

theorem hasSum_Xb (lam : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasSum (fun m : ℕ => lam ^ (2 * (m + 1)) * s ^ (2 * m + 1) /
      (((m : ℝ) + 1) * (2 * m + 1).factorial)) (Xb lam s) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (lam * s))
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h
  have h2 := h.mul_left (2 / s)
  convert h2 using 1
  · funext m
    have hf : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ (2 * m + 1)]
    push_cast
    field_simp
    ring
  · rw [Xb]
    ring

theorem hasSum_Zb {lam : ℝ} (hlam : lam ≠ 0) (s : ℝ) :
    HasSum (fun m : ℕ => lam ^ (2 * m) * s ^ (2 * m + 1) / (2 * m + 1).factorial) (Zb lam s) := by
  have h := (Real.hasSum_sinh (lam * s)).div_const lam
  convert h using 1
  · funext m
    have hf : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · rfl

theorem ofReal_pow_two_mul {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    ENNReal.ofReal (2 * √2 * lam) ^ (2 * m) = ENNReal.ofReal ((8 * lam ^ 2) ^ m) := by
  rw [← ENNReal.ofReal_pow (by positivity), pow_mul]
  congr 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem gr_eq_zero_of_notMem (F : CZ) (j : ℕ) (k : ℤ) {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) 1) :
    gr F j k s = 0 := by
  simp only [gr]
  rw [ConvFn.eq_zero _ hs, ENNReal.ofReal_zero]

theorem gr_XbZ_zero_order : gr XbZ 0 = fun _ _ => 0 := by
  funext k s
  exact gr_XbZ_of_ne (fun m h => by omega) s

/-- The coefficients of `X_b` are `O(s)`: `X_{b,j} ≤ s` on `(0, 1]`. -/
theorem gr_XbZ_le (j : ℕ) (k : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    gr XbZ j k s ≤ ENNReal.ofReal (1 * s) := by
  by_cases h : ∃ m, j = 2 * (m + 1) ∧ k = 0
  · obtain ⟨m, rfl, rfl⟩ := h
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have h2 : ((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial ≤ 1 := by
      have hf : (1 : ℝ) ≤ (2 * m + 1).factorial := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      calc ((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial ≤ ((1 : ℝ) / 8) ^ (m + 1) :=
            div_le_self (by positivity) hf
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : s ^ (2 * m + 1) ≤ s := by
      calc s ^ (2 * m + 1) ≤ s ^ 1 := pow_le_pow_of_le_one hs.1.le hs.2 (by omega)
        _ = s := pow_one s
    rw [gr_XbZ_two_mul, powF_apply_of_mem _ hs,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 0 ≤ ((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial := by positivity
    have h5 : 0 ≤ s ^ (2 * m + 1) := by positivity [hs.1]
    calc 1 / ((m : ℝ) + 1) * (((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial * s ^ (2 * m + 1))
        ≤ 1 * (1 * s) := by gcongr
      _ = 1 * s := by ring
  · rw [gr_XbZ_of_ne (fun m hm => h ⟨m, hm⟩)]
    exact zero_le

theorem ev_gr_XbZ {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ev (ENNReal.ofReal (2 * √2 * lam)) (gr XbZ) 0 s = ENNReal.ofReal (Xb lam s) := by
  set ε := ENNReal.ofReal (2 * √2 * lam)
  have hsupp : Function.support (fun j => ε ^ j * gr XbZ j 0 s)
      ⊆ Set.range (fun m : ℕ => 2 * (m + 1)) := by
    intro j hj
    by_contra hcon
    apply hj
    have h0 : ∀ m, ¬(j = 2 * (m + 1) ∧ (0 : ℤ) = 0) := fun m h => hcon ⟨m, h.1.symm⟩
    simp only [gr_XbZ_of_ne h0, mul_zero]
  have hinj : Function.Injective (fun m : ℕ => 2 * (m + 1)) := fun a b h => by
    simp only at h
    omega
  rw [ev, ← hinj.tsum_eq hsupp]
  have hterm : ∀ m : ℕ, ε ^ (2 * (m + 1)) * gr XbZ (2 * (m + 1)) 0 s
      = ENNReal.ofReal (lam ^ (2 * (m + 1)) * s ^ (2 * m + 1) /
        (((m : ℝ) + 1) * (2 * m + 1).factorial)) := by
    intro m
    rw [gr_XbZ_two_mul, powF_apply_of_mem _ hs, ofReal_pow_two_mul hlam,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1)),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (8 * lam ^ 2) ^ (m + 1))]
    congr 1
    have hf : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp
    ring
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity [hs.1])
    (hasSum_Xb lam hs.1.ne').summable, (hasSum_Xb lam hs.1.ne').tsum_eq]

theorem ev_gr_ZbZ {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ev (ENNReal.ofReal (2 * √2 * lam)) (gr ZbZ) 0 s = ENNReal.ofReal (Zb lam s) := by
  set ε := ENNReal.ofReal (2 * √2 * lam)
  have hsupp : Function.support (fun j => ε ^ j * gr ZbZ j 0 s)
      ⊆ Set.range (fun m : ℕ => 2 * m) := by
    intro j hj
    by_contra hcon
    apply hj
    have h0 : ∀ m, ¬(j = 2 * m ∧ (0 : ℤ) = 0) := fun m h => hcon ⟨m, h.1.symm⟩
    simp only [gr_ZbZ_of_ne h0, mul_zero]
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
    simp only at h
    omega
  rw [ev, ← hinj.tsum_eq hsupp]
  have hterm : ∀ m : ℕ, ε ^ (2 * m) * gr ZbZ (2 * m) 0 s
      = ENNReal.ofReal (lam ^ (2 * m) * s ^ (2 * m + 1) / (2 * m + 1).factorial) := by
    intro m
    rw [gr_ZbZ_two_mul, powF_apply_of_mem _ hs, ofReal_pow_two_mul hlam.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (8 * lam ^ 2) ^ m)]
    congr 1
    have hf : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp
    ring
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity [hs.1])
    (hasSum_Zb hlam.ne' s).summable, (hasSum_Zb hlam.ne' s).tsum_eq]

/-! ## The identities (12.9) for the functions -/

/-- A function of `s` as the family with the single mode `0`, cut off to `(0, 1]`. -/
def scal (f : ℝ → ℝ≥0∞) : Fam := fun k t => if k = 0 then cut f t else 0

theorem ev_gr_XbZ_fam {lam : ℝ} (hlam : 0 ≤ lam) :
    ev (ENNReal.ofReal (2 * √2 * lam)) (gr XbZ) = scal fun t => ENNReal.ofReal (Xb lam t) := by
  funext k t
  by_cases hk : k = 0
  · subst hk
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [scal, ↓reduceIte, cut_of_mem _ ht]
      exact ev_gr_XbZ hlam ht
    · simp only [scal, ↓reduceIte, cut_of_notMem _ ht, ev, gr_eq_zero_of_notMem _ _ _ ht,
        mul_zero, tsum_zero]
  · have h0 : ∀ j, gr XbZ j k t = 0 := fun j => gr_XbZ_of_ne (fun m h => hk h.2) t
    simp only [scal, hk, ↓reduceIte, ev, h0, mul_zero, tsum_zero]

theorem ev_gr_ZbZ_fam {lam : ℝ} (hlam : 0 < lam) :
    ev (ENNReal.ofReal (2 * √2 * lam)) (gr ZbZ) = scal fun t => ENNReal.ofReal (Zb lam t) := by
  funext k t
  by_cases hk : k = 0
  · subst hk
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [scal, ↓reduceIte, cut_of_mem _ ht]
      exact ev_gr_ZbZ hlam ht
    · simp only [scal, ↓reduceIte, cut_of_notMem _ ht, ev, gr_eq_zero_of_notMem _ _ _ ht,
        mul_zero, tsum_zero]
  · have h0 : ∀ j, gr ZbZ j k t = 0 := fun j => gr_ZbZ_of_ne (fun m h => hk h.2) t
    simp only [scal, hk, ↓reduceIte, ev, h0, mul_zero, tsum_zero]

/-- **(12.9), first identity**: `Z_b = s * exp_* X_b` on `(0, 1]`. -/
theorem identity_12_9_a {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    calE (scal fun t => ENNReal.ofReal (Xb lam t)) 0 s = ENNReal.ofReal (Zb lam s) := by
  rw [← ev_gr_XbZ_fam hlam.le, ← ev_calEG _ (gMeas_gr _), calEG_gr_XbZ, ev_gr_ZbZ hlam hs]

theorem tsum_pow_mul_shift_two (ε : ℝ≥0∞) (y : ℕ → ℝ≥0∞) :
    ∑' j, ε ^ j * (if 2 ≤ j then y (j - 2) else 0) = ε ^ 2 * ∑' j, ε ^ j * y j := by
  have hinj : Function.Injective (fun j : ℕ => j + 2) := fun a b h => by
    simp only at h
    omega
  have hsupp : Function.support (fun j => ε ^ j * (if 2 ≤ j then y (j - 2) else 0))
      ⊆ Set.range (fun j : ℕ => j + 2) := by
    intro j hj
    by_contra hcon
    apply hj
    have h2 : ¬2 ≤ j := fun h => hcon ⟨j - 2, by simp only; omega⟩
    simp only [h2, ↓reduceIte, mul_zero]
  rw [← hinj.tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  simp only [show 2 ≤ j + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  ring

/-- **(12.9), second identity**: `s² X_b = 2 (Z_b - s) + 4 λ² Z_b * Z_b` on `(0, 1]`. Here
`Z_b - s = ℰ⁺[X_b]` (`calEplus`, the sum over `r ≥ 1` in `ℰ[X_b] = Z_b`), and `Z_b * Z_b` is the
product of families. -/
theorem identity_12_9_b {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (Xb lam s)
      = 2 * calEplus (scal fun t => ENNReal.ofReal (Xb lam t)) 0 s
        + ENNReal.ofReal (4 * lam ^ 2) * fmul (scal fun t => ENNReal.ofReal (Zb lam t))
          (scal fun t => ENNReal.ofReal (Zb lam t)) 0 s := by
  set ε := ENNReal.ofReal (2 * √2 * lam)
  have hsum : ∑' j, ε ^ j * (ENNReal.ofReal (s ^ 2) * gr XbZ j 0 s)
      = ∑' j, ε ^ j * (2 * calEplusG (gr XbZ) j 0 s
        + (if 2 ≤ j then 2⁻¹ * gmul (gr ZbZ) (gr ZbZ) (j - 2) 0 s else 0)) := by
    congr 1
    funext j
    rw [gr_XbZ_eq]
  have hL : ∑' j, ε ^ j * (ENNReal.ofReal (s ^ 2) * gr XbZ j 0 s)
      = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (Xb lam s) := by
    simp_rw [mul_left_comm (ε ^ _)]
    rw [ENNReal.tsum_mul_left, ← ev_gr_XbZ hlam.le hs]
    rfl
  have hR1 : ∑' j, ε ^ j * (2 * calEplusG (gr XbZ) j 0 s)
      = 2 * calEplus (scal fun t => ENNReal.ofReal (Xb lam t)) 0 s := by
    simp_rw [mul_left_comm (ε ^ _)]
    rw [ENNReal.tsum_mul_left, ← ev_gr_XbZ_fam hlam.le, ← ev_calEplusG _ (gMeas_gr _)]
    rfl
  have hR2 : ∑' j, ε ^ j * (if 2 ≤ j then 2⁻¹ * gmul (gr ZbZ) (gr ZbZ) (j - 2) 0 s else 0)
      = ENNReal.ofReal (4 * lam ^ 2) * fmul (scal fun t => ENNReal.ofReal (Zb lam t))
          (scal fun t => ENNReal.ofReal (Zb lam t)) 0 s := by
    have hsh := tsum_pow_mul_shift_two ε (fun i => 2⁻¹ * gmul (gr ZbZ) (gr ZbZ) i 0 s)
    rw [hsh]
    simp_rw [mul_left_comm (ε ^ _) (2⁻¹ : ℝ≥0∞)]
    rw [ENNReal.tsum_mul_left, ← ev_gr_ZbZ_fam hlam, ← ev_gmul _ (gMeas_gr _) (gMeas_gr _)]
    have h8 : ε ^ 2 * 2⁻¹ = ENNReal.ofReal (4 * lam ^ 2) := by
      have := ofReal_pow_two_mul hlam.le 1
      rw [mul_one, pow_one] at this
      rw [this, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [← mul_assoc, h8]
    rfl
  rw [← hL, hsum]
  simp_rw [mul_add]
  rw [tsum_add, hR1, hR2]

/-! ## Modes -/

theorem fmul_mode_zero_left {A : Fam} (hA : ∀ k, k ≠ 0 → ∀ t, A k t = 0) (B : Fam) (k : ℤ)
    (s : ℝ) : fmul A B k s = econv (A 0) (B k) s := by
  rw [fmul, tsum_eq_single 0]
  · rw [sub_zero]
  · intro k₁ hk₁
    have h : A k₁ = fun _ => 0 := funext (hA k₁ hk₁)
    rw [h, econv_zero_left]

theorem fmul_mode_right {B : Fam} {m : ℤ} (hB : ∀ k, k ≠ m → ∀ t, B k t = 0) (A : Fam) (k : ℤ)
    (s : ℝ) : fmul A B k s = econv (A (k - m)) (B m) s := by
  rw [fmul, tsum_eq_single (k - m)]
  · rw [sub_sub_cancel]
  · intro k₁ hk₁
    have h : B (k - k₁) = fun _ => 0 := funext (hB _ fun h => hk₁ (by omega))
    rw [h, econv_zero_right]

theorem sPowG_mode_zero {a : GFam} (ha : ∀ j k, k ≠ 0 → ∀ t, a j k t = 0) (r : ℕ) :
    ∀ j k, k ≠ 0 → ∀ t, sPowG a r j k t = 0 := by
  induction r with
  | zero =>
    intro j k hk t
    by_cases hj : j = 0 <;> simp [sPowG, sG, sFam, hj, hk]
  | succ r ih =>
    intro j k hk t
    simp only [sPowG, gmul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [fmul_mode_right (m := 0) (fun k hk t => ha p.2 k hk t), sub_zero]
    have h : sPowG a r p.1 k = fun _ => 0 := funext (ih p.1 k hk)
    rw [h, econv_zero_left]

theorem calEG_mode_zero {a : GFam} (ha : ∀ j k, k ≠ 0 → ∀ t, a j k t = 0) :
    ∀ j k, k ≠ 0 → ∀ t, calEG a j k t = 0 := by
  intro j k hk t
  simp only [calEG, sPowG_mode_zero ha _ j k hk t, mul_zero, tsum_zero]

theorem factorial_succ_inv_mul (r : ℕ) :
    (((r + 1).factorial : ℝ≥0∞))⁻¹ * ((r : ℝ≥0∞) + 1) = ((r.factorial : ℝ≥0∞))⁻¹ := by
  have h1 : ((r : ℝ≥0∞) + 1) ≠ 0 := by simp
  have h2 : ((r : ℝ≥0∞) + 1) ≠ ∞ := by simp
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ENNReal.mul_inv (Or.inl h1) (Or.inl h2), mul_comm ((r : ℝ≥0∞) + 1)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel h1 h2, mul_one]

/-- **The inequalities (12.11)** in the form used below: in `ℰ[x + y]`, with `x` in the mode `0`
and `y` in the mode `m ≠ 0`, keep only the terms with exactly one factor `y`:
`(ℰ[x] * y)_m ≤ ℰ[x + y]_m`. -/
theorem gmul_calEG_le {x y : GFam} (hx : GMeas x) (hy : GMeas y)
    (hx0 : ∀ j k, k ≠ 0 → ∀ t, x j k t = 0) {m : ℤ} (hm : m ≠ 0)
    (hym : ∀ j k, k ≠ m → ∀ t, y j k t = 0) (j : ℕ) (s : ℝ) :
    gmul (calEG x) y j m s ≤ calEG (fun j k t => x j k t + y j k t) j m s := by
  set a : GFam := fun j k t => x j k t + y j k t with ha_def
  have hxa : x ≤ a := fun j k t => le_self_add
  have hya : y ≤ a := fun j k t => le_add_self
  have hfm : ∀ (A B : Fam) (s : ℝ),
      econv (A m) (B 0) s + econv (A 0) (B m) s ≤ fmul A B m s := by
    intro A B s
    have h : ∑ k₁ ∈ ({m, 0} : Finset ℤ), econv (A k₁) (B (m - k₁)) s
        ≤ ∑' k₁ : ℤ, econv (A k₁) (B (m - k₁)) s := sum_le_tsum _
    rw [Finset.sum_pair hm, sub_self, sub_zero] at h
    exact h
  have key : ∀ (r j : ℕ) (s : ℝ),
      ((r : ℝ≥0∞) + 1) * gmul (sPowG x r) y j m s ≤ sPowG a (r + 1) j m s := by
    intro r
    induction r with
    | zero =>
      intro j s
      rw [Nat.cast_zero, zero_add, one_mul]
      exact gmul_mono le_rfl hya j m s
    | succ r ih =>
      intro j s
      have hS : ∀ i t, ((r : ℝ≥0∞) + 1) * gmul (sPowG x r) y i m t ≤ sPowG a (r + 1) i m t :=
        fun i t => ih i t
      have hP : GMeas (gmul (sPowG x r) y) := ((hx.sPowG r).gmul hy)
      calc ((↑(r + 1) : ℝ≥0∞) + 1) * gmul (sPowG x (r + 1)) y j m s
          = ((r : ℝ≥0∞) + 1) * gmul (gmul (sPowG x r) y) x j m s
            + gmul (sPowG x (r + 1)) y j m s := by
            have hc : gmul (gmul (sPowG x r) y) x = gmul (sPowG x (r + 1)) y := by
              change gmul (gmul (sPowG x r) y) x = gmul (gmul (sPowG x r) x) y
              rw [gmul_assoc (hx.sPowG r) hy hx, gmul_comm y x,
                ← gmul_assoc (hx.sPowG r) hx hy]
            rw [hc]
            push_cast
            ring
        _ = ∑ p ∈ Finset.antidiagonal j,
              (((r : ℝ≥0∞) + 1) * econv (gmul (sPowG x r) y p.1 m) (x p.2 0) s
                + econv (sPowG x (r + 1) p.1 0) (y p.2 m) s) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              simp only [gmul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [fmul_mode_right (m := 0) (fun k hk t => hx0 p.2 k hk t), sub_zero]
            · simp only [gmul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [fmul_mode_right (fun k hk t => hym p.2 k hk t), sub_self]
        _ ≤ ∑ p ∈ Finset.antidiagonal j,
              (econv (sPowG a (r + 1) p.1 m) (a p.2 0) s
                + econv (sPowG a (r + 1) p.1 0) (a p.2 m) s) := by
            refine Finset.sum_le_sum fun p _ => add_le_add ?_ ?_
            · rw [← econv_const_mul_left _ (hP p.1 m) (hx p.2 0)]
              exact econv_mono (fun t => hS p.1 t) (fun t => hxa p.2 0 t) s
            · exact econv_mono (fun t => sPowG_mono hxa (r + 1) p.1 0 t)
                (fun t => hya p.2 m t) s
        _ ≤ ∑ p ∈ Finset.antidiagonal j, fmul (sPowG a (r + 1) p.1) (a p.2) m s :=
            Finset.sum_le_sum fun p _ => hfm _ _ s
        _ = sPowG a (r + 1 + 1) j m s := rfl
  calc gmul (calEG x) y j m s
      = ∑' r : ℕ, ((r.factorial : ℝ≥0∞))⁻¹ * gmul (sPowG x r) y j m s :=
        gmul_tsum_const_left (fun r => hx.sPowG r) _ hy j m s
    _ = ∑' r : ℕ, (((r + 1).factorial : ℝ≥0∞))⁻¹
          * (((r : ℝ≥0∞) + 1) * gmul (sPowG x r) y j m s) := by
        congr 1
        funext r
        rw [← mul_assoc, factorial_succ_inv_mul]
    _ ≤ ∑' r : ℕ, (((r + 1).factorial : ℝ≥0∞))⁻¹ * sPowG a (r + 1) j m s :=
        tsum_le_tsum fun r => mul_le_mul' le_rfl (key r j s)
    _ ≤ calEG a j m s := by
        have h : calEG a j m s = ((Nat.factorial 0 : ℝ≥0∞))⁻¹ * sPowG a 0 j m s
            + ∑' r : ℕ, (((r + 1).factorial : ℝ≥0∞))⁻¹ * sPowG a (r + 1) j m s :=
          tsum_eq_zero_add' CompleteLattice.summable
        rw [h]
        exact le_add_self

/-! ## The coefficients of `H` in the modes `0`, `±2` -/

/-- The restriction of a graded family to the mode `m`. -/
def restr (m : ℤ) (a : GFam) : GFam := fun j k t => if k = m then a j k t else 0

theorem gMeas_restr (m : ℤ) {a : GFam} (ha : GMeas a) : GMeas (restr m a) := by
  intro j k
  by_cases hk : k = m
  · have h : restr m a j k = a j k := by
      funext t
      simp [restr, hk]
    rw [h]
    exact ha j k
  · have h : restr m a j k = fun _ => 0 := by
      funext t
      simp [restr, hk]
    rw [h]
    exact measurable_const

theorem restr_le (m : ℤ) (a : GFam) : restr m a ≤ a := fun j k t => by
  unfold restr
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- The coefficients `X_j` of `X = H_0`, as a graded family in the mode `0`. -/
abbrev x0 : GFam := restr 0 (gr (HZ (TrigPoly.cos 2)))

theorem x0_mode (j : ℕ) (k : ℤ) (hk : k ≠ 0) (t : ℝ) : x0 j k t = 0 := by
  simp [restr, hk]

theorem x0_zero_order : x0 0 = fun _ _ => 0 := by
  funext k t
  simp [restr, gr_HZ_zero]

/-- `h_q(±2) ≥ ℰ[x]_{q-1}(0) / (2 ∓ s)²`, from the modes `±2` of `H = Φ[H]`. -/
theorem hco_two_ge {q : ℕ} {k : ℤ} (hk : k = 2 ∨ k = -2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    calEG x0 q 0 t / ENNReal.ofReal (((k : ℝ) - t) ^ 2)
      ≤ gr (HZ (TrigPoly.cos 2)) (q + 1) k t := by
  rw [← PhiG_grHZ]
  simp only [PhiG, indicator_of_mem ht, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  refine ENNReal.div_le_div_right ?_ _
  have hx : calEG x0 q 0 t ≤ calEG (gr (HZ (TrigPoly.cos 2))) q 0 t :=
    calEG_mono (restr_le 0 _) q 0 t
  rcases hk with rfl | rfl
  · have h0 : calEG x0 q 0 t ≤ calEG (gr (HZ (TrigPoly.cos 2))) q (2 - 2) t := by simpa using hx
    exact h0.trans (le_self_add.trans le_add_self)
  · have h0 : calEG x0 q 0 t ≤ calEG (gr (HZ (TrigPoly.cos 2))) q (-2 + 2) t := by simpa using hx
    exact h0.trans (le_add_self.trans le_add_self)

theorem inv_sq_add_inv_sq {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (2⁻¹ : ℝ≥0∞) ≤ (ENNReal.ofReal ((2 - t) ^ 2))⁻¹ + (ENNReal.ofReal ((2 + t) ^ 2))⁻¹ := by
  have h1 : 0 < (2 - t) ^ 2 := by nlinarith [ht.2]
  have h2 : 0 < (2 + t) ^ 2 := by nlinarith [ht.1]
  rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ h1.ne' h2.ne',
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ 12 - t ^ 2 by nlinarith [ht.1, ht.2])]

/-- **The inequality (12.12) in every order in `|μ|`**, for `X = H_0`. -/
theorem x0_ineq (j : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    2 * calEplusG x0 j 0 s + (if 2 ≤ j then 2⁻¹ * gmul (calEG x0) (calEG x0) (j - 2) 0 s else 0)
      ≤ ENNReal.ofReal (s ^ 2) * x0 j 0 s := by
  have hm : GMeas (gr (HZ (TrigPoly.cos 2))) := gMeas_gr _
  have hxm : GMeas x0 := gMeas_restr 0 hm
  have hc0 : ENNReal.ofReal (s ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity [hs.1]
  -- `s² h_j(0) = 2 ℰ⁺[h]_j(0) + ℰ[h]_{j-1}(-2) + ℰ[h]_{j-1}(2)`
  have hPhi : ENNReal.ofReal (s ^ 2) * x0 j 0 s = 2 * calEplusG (gr (HZ (TrigPoly.cos 2))) j 0 s
      + (if j = 0 then 0 else calEG (gr (HZ (TrigPoly.cos 2))) (j - 1) (0 - 2) s
          + calEG (gr (HZ (TrigPoly.cos 2))) (j - 1) (0 + 2) s) := by
    have e : x0 j 0 s = PhiG (gr (HZ (TrigPoly.cos 2))) j 0 s := by
      rw [PhiG_grHZ]
      simp [restr]
    rw [e]
    simp only [PhiG, indicator_of_mem hs, Int.cast_zero, zero_sub, neg_sq]
    exact ENNReal.mul_div_cancel hc0 ENNReal.ofReal_ne_top
  rw [hPhi]
  refine add_le_add (mul_le_mul' le_rfl (calEplusG_mono (restr_le 0 _) j 0 s)) ?_
  by_cases hj : 2 ≤ j
  swap
  · simp only [hj, ↓reduceIte]
    exact zero_le
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  simp only [hj, ↓reduceIte, show i + 2 ≠ 0 by omega, Nat.add_sub_cancel,
    show i + 2 - 1 = i + 1 by omega, zero_sub, zero_add]
  -- the modes `±2` of `ℰ[h]`
  have hE : ∀ k : ℤ, (k = 2 ∨ k = -2) →
      ∑ p ∈ Finset.antidiagonal (i + 1), econv (calEG x0 p.1 0) ((gr (HZ (TrigPoly.cos 2))) p.2 k) s
        ≤ calEG (gr (HZ (TrigPoly.cos 2))) (i + 1) k s := by
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
    have h1 := gmul_calEG_le hxm (gMeas_restr k hm) (fun j k' hk' t => x0_mode j k' hk' t) hk0
      (fun j k' hk' t => by simp [restr, hk']) (i + 1) s
    have h2 : calEG (fun j k' t => x0 j k' t + restr k (gr (HZ (TrigPoly.cos 2))) j k' t)
        ≤ calEG (gr (HZ (TrigPoly.cos 2))) := by
      refine calEG_mono fun j' k' t => ?_
      by_cases hk' : k' = 0
      · subst hk'
        simp [restr, hk0.symm]
      · by_cases hkk : k' = k
        · subst hkk
          simp [restr, hk0]
        · simp [restr, hk', hkk]
    have h3 : gmul (calEG x0) (restr k (gr (HZ (TrigPoly.cos 2)))) (i + 1) k s
        = ∑ p ∈ Finset.antidiagonal (i + 1),
            econv (calEG x0 p.1 0) ((gr (HZ (TrigPoly.cos 2))) p.2 k) s := by
      simp only [gmul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [fmul_mode_right (m := k) (fun k' hk' t => by simp [restr, hk']), sub_self]
      have e : restr k (gr (HZ (TrigPoly.cos 2))) p.2 k = (gr (HZ (TrigPoly.cos 2))) p.2 k := by
        funext t
        simp [restr]
      rw [e]
    rw [← h3]
    exact h1.trans (h2 (i + 1) k s)
  -- the lower bound for `h_q(2) + h_q(-2)`
  have hlow : ∀ q, ∀ t ∈ Ioc (0 : ℝ) 1,
      (if q = 0 then 0 else 2⁻¹ * calEG x0 (q - 1) 0 t)
        ≤ (gr (HZ (TrigPoly.cos 2))) q 2 t + (gr (HZ (TrigPoly.cos 2))) q (-2) t := by
    intro q t ht
    rcases q with _ | q
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have e2 := hco_two_ge (q := q) (k := 2) (Or.inl rfl) ht
      have e3 := hco_two_ge (q := q) (k := -2) (Or.inr rfl) ht
      push_cast at e2 e3
      rw [show ((-2 : ℝ) - t) ^ 2 = (2 + t) ^ 2 by ring] at e3
      calc 2⁻¹ * calEG x0 q 0 t
          ≤ ((ENNReal.ofReal ((2 - t) ^ 2))⁻¹ + (ENNReal.ofReal ((2 + t) ^ 2))⁻¹)
              * calEG x0 q 0 t := mul_le_mul' (inv_sq_add_inv_sq ht) le_rfl
        _ = calEG x0 q 0 t / ENNReal.ofReal ((2 - t) ^ 2)
              + calEG x0 q 0 t / ENNReal.ofReal ((2 + t) ^ 2) := by
            rw [add_mul, div_eq_mul_inv, div_eq_mul_inv, mul_comm _ (calEG x0 q 0 t),
              mul_comm _ (calEG x0 q 0 t)]
        _ ≤ (gr (HZ (TrigPoly.cos 2))) (q + 1) 2 t + (gr (HZ (TrigPoly.cos 2))) (q + 1) (-2) t :=
            add_le_add e2 e3
  have hEm : ∀ p : ℕ × ℕ, Measurable (calEG x0 p.1 0) := fun p => hxm.calEG p.1 0
  calc 2⁻¹ * gmul (calEG x0) (calEG x0) i 0 s
      = ∑ p ∈ Finset.antidiagonal i,
          econv (calEG x0 p.1 0) (fun t => 2⁻¹ * calEG x0 p.2 0 t) s := by
        simp only [gmul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [fmul_mode_zero_left
          (fun k hk t => calEG_mode_zero (fun j k hk t => x0_mode j k hk t) p.1 k hk t),
          econv_const_mul_right _ (hEm p) (hxm.calEG p.2 0)]
    _ = ∑ p ∈ Finset.antidiagonal (i + 1), econv (calEG x0 p.1 0)
          (fun t => if p.2 = 0 then 0 else 2⁻¹ * calEG x0 (p.2 - 1) 0 t) s := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp only [↓reduceIte, econv_zero_right, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    _ ≤ ∑ p ∈ Finset.antidiagonal (i + 1), econv (calEG x0 p.1 0)
          (fun t => (gr (HZ (TrigPoly.cos 2))) p.2 2 t + (gr (HZ (TrigPoly.cos 2))) p.2 (-2) t) s :=
        Finset.sum_le_sum fun p _ => econv_mono_on (fun t _ => le_rfl) (hlow p.2) s
    _ = ∑ p ∈ Finset.antidiagonal (i + 1),
            econv (calEG x0 p.1 0) ((gr (HZ (TrigPoly.cos 2))) p.2 (-2)) s
          + ∑ p ∈ Finset.antidiagonal (i + 1),
            econv (calEG x0 p.1 0) ((gr (HZ (TrigPoly.cos 2))) p.2 2) s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [econv_add_right (hEm p) (hm p.2 2), add_comm]
    _ ≤ calEG (gr (HZ (TrigPoly.cos 2))) (i + 1) (-2) s
          + calEG (gr (HZ (TrigPoly.cos 2))) (i + 1) 2 s :=
        add_le_add (hE (-2) (Or.inr rfl)) (hE 2 (Or.inl rfl))

/-! ## The comparison in each order -/

/-- `𝖫₀ g = 2 (s * g) / s²`, the mode `0` of the operator `𝖫` of (12.7). -/
def L0 (g : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ := Lop (fun _ => g) 0

theorem L0_apply (g : ℝ → ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    L0 g s = 2 * econv (sFam 0) g s / ENNReal.ofReal (s ^ 2) := by
  simp [L0, Lop, indicator_of_mem hs]

theorem L0_of_notMem (g : ℝ → ℝ≥0∞) {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) 1) : L0 g s = 0 := by
  simp [L0, Lop, indicator_of_notMem hs]

theorem measurable_L0 {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (L0 g) := by
  refine Measurable.indicator ?_ measurableSet_Ioc
  refine Measurable.div ?_ ?_
  · exact (measurable_econv (famMeas_sFam 0) hg).const_mul 2
  · exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)

theorem L0_mono_on {u v : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ioc (0 : ℝ) 1, u t ≤ v t) (s : ℝ) :
    L0 u s ≤ L0 v s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [L0_apply _ hs, L0_apply _ hs]
    exact ENNReal.div_le_div_right (mul_le_mul' le_rfl (econv_mono_on (fun t _ => le_rfl) h s)) _
  · rw [L0_of_notMem _ hs, L0_of_notMem _ hs]

theorem L0_congr_on {u v : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ioc (0 : ℝ) 1, u t = v t) (s : ℝ) :
    L0 u s = L0 v s :=
  le_antisymm (L0_mono_on (fun t ht => (h t ht).le) s) (L0_mono_on (fun t ht => (h t ht).ge) s)

theorem L0_add {u : ℝ → ℝ≥0∞} (hu : Measurable u) (v : ℝ → ℝ≥0∞) (s : ℝ) :
    L0 (fun t => u t + v t) s = L0 u s + L0 v s :=
  Lop_add (f := fun _ => u) (g := fun _ => v) (fun _ => hu) 0 s

theorem L0_le {g : ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, g s ≤ ENNReal.ofReal (C * s)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    L0 g s ≤ ENNReal.ofReal (C / 2 * s) :=
  Lop_le hC (fun _ => hg) ⟨0, rfl⟩ hs

/-- **Comparison in one order.** If `f = 𝖫₀ f + G` with `f ≤ C s`, and `𝖫₀ g + G ≤ g`, then
`f ≤ g` on `(0, 1]`. This replaces the Neumann series `(1 - 𝖫₀)^{-1} = Σ_m 𝖫₀^m` of the paper. -/
theorem le_of_L0 {f g G : ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (hfm : Measurable f)
    (hfC : ∀ s ∈ Ioc (0 : ℝ) 1, f s ≤ ENNReal.ofReal (C * s))
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, f s = L0 f s + G s)
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, L0 g s + G s ≤ g s) :
    ∀ s ∈ Ioc (0 : ℝ) 1, f s ≤ g s := by
  let T : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞ := fun u s => L0 u s + G s
  have hmeas : ∀ n, Measurable (L0^[n] f) := by
    intro n
    induction n with
    | zero => exact hfm
    | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_L0 ih
  have hTle : ∀ n, ∀ s ∈ Ioc (0 : ℝ) 1, T^[n] (fun _ => 0) s ≤ g s := by
    intro n
    induction n with
    | zero => exact fun s _ => zero_le
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply']
      exact (add_le_add (L0_mono_on ih s) le_rfl).trans (hg s hs)
  have hdec : ∀ n, ∀ s ∈ Ioc (0 : ℝ) 1, f s = L0^[n] f s + T^[n] (fun _ => 0) s := by
    intro n
    induction n with
    | zero => exact fun s _ => by simp
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf s hs,
        L0_congr_on (v := fun t => L0^[n] f t + T^[n] (fun _ => 0) t) ih s,
        L0_add (hmeas n)]
      change L0 (L0^[n] f) s + L0 (T^[n] fun _ => 0) s + G s
        = L0 (L0^[n] f) s + (L0 (T^[n] fun _ => 0) s + G s)
      rw [add_assoc]
  have hbound : ∀ n, ∀ s ∈ Ioc (0 : ℝ) 1, L0^[n] f s ≤ ENNReal.ofReal (C / 2 ^ n * s) := by
    intro n
    induction n with
    | zero => simpa using hfC
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply']
      calc L0 (L0^[n] f) s ≤ ENNReal.ofReal (C / 2 ^ n / 2 * s) :=
            L0_le (div_nonneg hC (by positivity)) ih hs
        _ = ENNReal.ofReal (C / 2 ^ (n + 1) * s) := by rw [pow_succ, div_div]
  intro s hs
  have hle : ∀ n : ℕ, f s ≤ ENNReal.ofReal (C / 2 ^ n * s) + g s := fun n =>
    (hdec n s hs).le.trans (add_le_add (hbound n s hs) (hTle n s hs))
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (C / 2 ^ n * s)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (C * s)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
    ring
  have ht2 := ht.add (tendsto_const_nhds (x := g s))
  rw [zero_add] at ht2
  exact ge_of_tendsto' ht2 hle

/-- The part of both sides of (12.12) in the order `j` that depends only on the lower orders. -/
def restX (a : GFam) (j : ℕ) (s : ℝ) : ℝ≥0∞ :=
  2 * ∑' r, (((r + 1 + 1).factorial : ℝ≥0∞))⁻¹ * sPowG a (r + 1 + 1) j 0 s
    + (if 2 ≤ j then 2⁻¹ * gmul (calEG a) (calEG a) (j - 2) 0 s else 0)

theorem calEplusG_split (a : GFam) (j : ℕ) (s : ℝ) :
    2 * calEplusG a j 0 s + (if 2 ≤ j then 2⁻¹ * gmul (calEG a) (calEG a) (j - 2) 0 s else 0)
      = 2 * econv (sFam 0) (a j 0) s + restX a j s := by
  rw [calEplusG, tsum_eq_zero_add' CompleteLattice.summable, restX]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, sPowG_one]
  ring

theorem restX_mono {a b : GFam} (hab : a ≤ b) (j : ℕ) (s : ℝ) : restX a j s ≤ restX b j s := by
  unfold restX
  refine add_le_add (mul_le_mul' le_rfl (tsum_le_tsum fun r =>
    mul_le_mul' le_rfl (sPowG_mono hab _ j 0 s))) ?_
  split_ifs
  · exact mul_le_mul' le_rfl (gmul_mono (calEG_mono hab) (calEG_mono hab) _ 0 s)
  · exact le_rfl

theorem restX_eq_of_lt {a b : GFam} (ha0 : a 0 = fun _ _ => 0) (hb0 : b 0 = fun _ _ => 0)
    {j : ℕ} (hab : ∀ i < j, a i = b i) (s : ℝ) : restX a j s = restX b j s := by
  unfold restX
  simp only [sPowG_top_eq ha0 hb0 hab]
  split_ifs with hj
  · have hE : ∀ i < j, calEG a i = calEG b i := by
      intro i hi
      funext k t
      simp only [calEG, sPowG_eq_of_lt hab _ i hi]
    have hG : gmul (calEG a) (calEG a) (j - 2) = gmul (calEG b) (calEG b) (j - 2) := by
      funext k t
      simp only [gmul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [hE p.1 (by omega), hE p.2 (by omega)]
    rw [hG]
  · rfl

theorem restX_le {a b : GFam} (ha0 : a 0 = fun _ _ => 0) (hb0 : b 0 = fun _ _ => 0) {j : ℕ}
    (hab : ∀ i < j, a i ≤ b i) (s : ℝ) : restX a j s ≤ restX b j s := by
  let c : GFam := fun i => if i < j then b i else a i
  have hac : a ≤ c := fun i => by
    by_cases hi : i < j
    · simp only [c, hi, ↓reduceIte]
      exact hab i hi
    · simp only [c, hi, ↓reduceIte]
      exact le_rfl
  have hc0 : c 0 = fun _ _ => 0 := by
    by_cases h : 0 < j
    · simp only [c, h, ↓reduceIte, hb0]
    · simp only [c, h, ↓reduceIte, ha0]
  have hcb : ∀ i < j, c i = b i := fun i hi => by simp only [c, hi, ↓reduceIte]
  exact (restX_mono hac j s).trans (restX_eq_of_lt hc0 hb0 hcb s).le

/-- **`X_j ≥ X_{b,j}` in every order**, on `(0, 1]`. -/
theorem grXbZ_le_x0 (j : ℕ) : ∀ s ∈ Ioc (0 : ℝ) 1, gr XbZ j 0 s ≤ x0 j 0 s := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hle : ∀ i < j, gr XbZ i ≤ x0 i := by
      intro i hi k t
      by_cases hk : k = 0
      · subst hk
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · exact ih i hi t ht
        · rw [gr_eq_zero_of_notMem _ _ _ ht]
          exact zero_le
      · rw [gr_XbZ_of_ne (fun m h => hk h.2)]
        exact zero_le
    have hR : ∀ s, restX (gr XbZ) j s ≤ restX x0 j s :=
      restX_le gr_XbZ_zero_order x0_zero_order hle
    have hc0 : ∀ s ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ 2) ≠ 0 := fun s hs => by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity [hs.1]
    refine le_of_L0 (G := fun s => restX (gr XbZ) j s / ENNReal.ofReal (s ^ 2)) zero_le_one
      (gMeas_gr _ j 0) (fun s hs => gr_XbZ_le j 0 hs) ?_ ?_
    · intro s hs
      have h := gr_XbZ_eq j s
      rw [← calEG_gr_XbZ, calEplusG_split] at h
      rw [L0_apply _ hs, ← ENNReal.add_div, ENNReal.eq_div_iff (hc0 s hs) ENNReal.ofReal_ne_top,
        h]
    · intro s hs
      rw [L0_apply _ hs, ← ENNReal.add_div]
      refine ENNReal.div_le_of_le_mul ?_
      calc 2 * econv (sFam 0) (x0 j 0) s + restX (gr XbZ) j s
          ≤ 2 * econv (sFam 0) (x0 j 0) s + restX x0 j s := add_le_add le_rfl (hR s)
        _ = 2 * calEplusG x0 j 0 s
            + (if 2 ≤ j then 2⁻¹ * gmul (calEG x0) (calEG x0) (j - 2) 0 s else 0) :=
            (calEplusG_split x0 j s).symm
        _ ≤ ENNReal.ofReal (s ^ 2) * x0 j 0 s := x0_ineq j hs
        _ = x0 j 0 s * ENNReal.ofReal (s ^ 2) := mul_comm _ _

theorem grXbZ_le_x0' : gr XbZ ≤ x0 := by
  intro j k t
  by_cases hk : k = 0
  · subst hk
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · exact grXbZ_le_x0 j t ht
    · rw [gr_eq_zero_of_notMem _ _ _ ht]
      exact zero_le
  · rw [gr_XbZ_of_ne (fun m h => hk h.2)]
    exact zero_le

/-! ## Lemma 12.4 -/

/-- `H_{±2} ≥ 2√2 λ E_0 / (2 ∓ s)²`, from the modes `±2` of `H = Φ[H]`. -/
theorem Hsum_two_ge (ε : ℝ≥0∞) {k : ℤ} (hk : k = 2 ∨ k = -2) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ε * Esum ε 0 s / ENNReal.ofReal (((k : ℝ) - s) ^ 2) ≤ Hsum ε k s := by
  have h2a := lemma_12_2_a ε
  rw [h2a.1 0 ⟨0, rfl⟩ s hs]
  conv_rhs => rw [← h2a.2]
  rw [Phi, indicator_of_mem hs]
  refine ENNReal.div_le_div_right ?_ _
  refine le_add_left (mul_le_mul' le_rfl ?_)
  rcases hk with rfl | rfl
  · exact le_add_right (le_of_eq (by norm_num))
  · exact le_add_left (le_of_eq (by norm_num))

/-- **Lemma 12.4**: on `(0, 1]`, `H_0 ≥ X_b`, `E_0 ≥ Z_b` and `H_{±2} ≥ 2√2 λ Z_b / (2 ∓ s)²`. Here
`|μ| = 2√2 λ` and `λ > 0`; the sums `H_k`, `E_k` of (12.4) are `Hsum`, `Esum`. -/
theorem lemma_12_4 {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (Xb lam s) ≤ Hsum (ENNReal.ofReal (2 * √2 * lam)) 0 s
      ∧ ENNReal.ofReal (Zb lam s) ≤ Esum (ENNReal.ofReal (2 * √2 * lam)) 0 s
      ∧ ENNReal.ofReal (2 * √2 * lam * Zb lam s / (2 - s) ^ 2)
          ≤ Hsum (ENNReal.ofReal (2 * √2 * lam)) 2 s
      ∧ ENNReal.ofReal (2 * √2 * lam * Zb lam s / (2 + s) ^ 2)
          ≤ Hsum (ENNReal.ofReal (2 * √2 * lam)) (-2) s := by
  set ε := ENNReal.ofReal (2 * √2 * lam)
  have hxh : x0 ≤ gr (HZ (TrigPoly.cos 2)) := restr_le 0 _
  have hX : ENNReal.ofReal (Xb lam s) ≤ Hsum ε 0 s := by
    rw [← ev_gr_XbZ hlam.le hs, Hsum_eq_ev]
    exact ev_mono ε (grXbZ_le_x0'.trans hxh) 0 s
  have hZ : ENNReal.ofReal (Zb lam s) ≤ Esum ε 0 s := by
    rw [← ev_gr_ZbZ hlam hs, ← calEG_gr_XbZ, (lemma_12_2_a ε).1 0 ⟨0, rfl⟩ s hs, calE_Hsum,
      gr_EZ cos_two_coeff_nonneg]
    exact ev_mono ε (calEG_mono (grXbZ_le_x0'.trans hxh)) 0 s
  have hmode : ∀ k : ℤ, (k = 2 ∨ k = -2) →
      ENNReal.ofReal (2 * √2 * lam * Zb lam s / ((k : ℝ) - s) ^ 2) ≤ Hsum ε k s := by
    intro k hk
    have hpos : 0 < ((k : ℝ) - s) ^ 2 := by
      rcases hk with rfl | rfl
      · push_cast
        nlinarith [hs.2]
      · push_cast
        nlinarith [hs.1]
    refine le_trans ?_ (Hsum_two_ge ε hk hs)
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.div_le_div_right (mul_le_mul' le_rfl hZ) _
  refine ⟨hX, hZ, ?_, ?_⟩
  · have h := hmode 2 (Or.inl rfl)
    push_cast at h
    exact h
  · have h := hmode (-2) (Or.inr rfl)
    push_cast at h
    rw [show (-2 - s) ^ 2 = (2 + s) ^ 2 by ring] at h
    exact h

end Separatrix.Borel
