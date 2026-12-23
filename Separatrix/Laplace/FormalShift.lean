module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Basic

/-!
# Formal Taylor shifts of series in `z` (Section 11.3)

Abstract algebra.

`R` is a commutative `ℂ`-algebra with a derivation `D` (in the application `R` consists of
functions of `(x, θ)` and `D = ∂ₓ`). Formal series in `z` are elements of `R⟦X⟧`, and `liftD D`
applies `D` to every coefficient. For `Z ∈ R⟦X⟧` with `Z(0) = 0` the formal Taylor shift
`tshift D Z F = Σ_m Z^m ∂^m F/m!` is the series of `F(x + Z(x))`. This is how Section 11.3 of the
paper understands compositions with series `Y = O(z)`.
* `tshiftHom`: the shift is a ring homomorphism (`tshift_mul` by the Leibniz rule); it fixes
  the series whose coefficients have zero derivative (`tshift_of_liftD_eq_zero`) and takes the
  coordinate `e` (`D e = 1`) to `e + Z` (`tshift_coord`).
* `liftD_tshift`, `liftD_tshift_comm`: the chain rules `∂(F(x + Z)) = (∂F)(x + Z) (1 + ∂Z)` and
  `δ(F(x + Z)) = (δF)(x + Z) + (∂F)(x + Z) δZ` for a derivation `δ` commuting with `D`.
* `fixZ`: the solution of `Z = Y(x + Z)`, so that `ξ = x + Z` inverts `x = ξ - Y(ξ)`.
* `newton_to_gamma`: if `Y` satisfies (11.14), `ξ 𝒟²Y - 2𝒟Y = zM + Y 𝒟²Y - (𝒟Y)²` with
  `𝒟 = ∂_ξ - i∂_θ`, then `ṽ = (𝒟Y)(x + Z)` satisfies `x [(1 - ṽ) ṽₓ - i ṽ_θ] = 2ṽ - ṽ² + zM`,
  equation (11.6) with `g = M`. This is the computation of Step 3 of Section 11.3.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Formal

open PowerSeries Finset

/-! ## The iterated Leibniz rule -/

theorem iterate_leibniz {S : Type*} [CommRing S] (d : S →+ S)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b) (hnat : ∀ k : ℕ, d (k : S) = 0) (m : ℕ)
    (a b : S) :
    d^[m] (a * b) = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : S) * (d^[ij.1] a * d^[ij.2] b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have h1 : ∀ ij ∈ antidiagonal m, d ((m.choose ij.1 : S) * (d^[ij.1] a * d^[ij.2] b))
        = (m.choose ij.1 : S) * (d^[ij.1] a * d^[ij.2 + 1] b)
          + (m.choose ij.2 : S) * (d^[ij.1 + 1] a * d^[ij.2] b) := by
      intro ij hij
      rw [← Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, hmul, hnat, zero_mul,
        zero_add, hmul, Function.iterate_succ_apply', Function.iterate_succ_apply']
      ring
    rw [sum_congr rfl h1, sum_add_distrib,
      sum_antidiagonal_choose_succ_mul (fun i j => d^[i] a * d^[j] b) m]

variable {R : Type*} [CommRing R]

/-! ## Evaluation of `Σ_m Z^m c_m` -/

/-- `Σ_m Z^m c_m`, computed coefficientwise; for `Z(0) = 0` only `m ≤ n` contribute to `z^n`. -/
def evZ (Z : R⟦X⟧) (c : ℕ → R⟦X⟧) : R⟦X⟧ :=
  mk fun n => ∑ m ∈ range (n + 1), coeff n (Z ^ m * c m)

theorem coeff_pow_mul_eq_zero {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) {m n : ℕ} (h : n < m)
    (W : R⟦X⟧) : coeff n (Z ^ m * W) = 0 := by
  obtain ⟨Z', rfl⟩ := X_dvd_iff.mpr hZ
  rw [mul_pow, mul_assoc, coeff_X_pow_mul']
  exact ite_eq_right (by omega)

theorem coeff_evZ {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (c : ℕ → R⟦X⟧) {n N : ℕ} (hN : n ≤ N) :
    coeff n (evZ Z c) = ∑ m ∈ range (N + 1), coeff n (Z ^ m * c m) := by
  rw [evZ, coeff_mk]
  refine sum_subset (range_subset_range.mpr (by omega)) fun m hm hm' => ?_
  rw [mem_range] at hm hm'
  exact coeff_pow_mul_eq_zero hZ (by omega) _

theorem coeff_mul_evZ {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (W : R⟦X⟧) (c : ℕ → R⟦X⟧) (n : ℕ) :
    coeff n (W * evZ Z c) = ∑ m ∈ range (n + 1), coeff n (W * (Z ^ m * c m)) := by
  rw [coeff_mul]
  have e : ∀ p ∈ antidiagonal n, coeff p.1 W * coeff p.2 (evZ Z c)
      = ∑ m ∈ range (n + 1), coeff p.1 W * coeff p.2 (Z ^ m * c m) := by
    intro p hp
    have hp' := mem_antidiagonal.mp hp
    rw [coeff_evZ hZ c (show p.2 ≤ n by omega), mul_sum]
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_mul]

theorem evZ_add (Z : R⟦X⟧) (a b : ℕ → R⟦X⟧) : evZ Z (fun m => a m + b m) = evZ Z a + evZ Z b := by
  ext n
  simp only [evZ, coeff_mk, map_add, mul_add, sum_add_distrib]

/-- **The Cauchy product**: `Σ_m Z^m (a ⋆ b)_m = (Σ_k Z^k a_k)(Σ_l Z^l b_l)`. -/
theorem evZ_mul {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (a b : ℕ → R⟦X⟧) :
    evZ Z (fun m => ∑ kl ∈ antidiagonal m, a kl.1 * b kl.2) = evZ Z a * evZ Z b := by
  ext n
  have hL : coeff n (evZ Z fun m => ∑ kl ∈ antidiagonal m, a kl.1 * b kl.2)
      = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1 - k), coeff n (Z ^ k * a k * (Z ^ l * b l)) := by
    rw [evZ, coeff_mk]
    have e : ∀ m ∈ range (n + 1), coeff n (Z ^ m * ∑ kl ∈ antidiagonal m, a kl.1 * b kl.2)
        = ∑ k ∈ range (m + 1), coeff n (Z ^ k * a k * (Z ^ (m - k) * b (m - k))) := by
      intro m _
      rw [mul_sum, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      dsimp only
      congr 1
      rw [show Z ^ m = Z ^ k * Z ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le hkm]]
      ring
    rw [sum_congr rfl e]
    exact sum_range_diag_flip (n + 1) fun k l => coeff n (Z ^ k * a k * (Z ^ l * b l))
  have hR : coeff n (evZ Z a * evZ Z b)
      = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1 - k), coeff n (Z ^ k * a k * (Z ^ l * b l)) := by
    have s1 : coeff n (evZ Z a * evZ Z b) = ∑ p ∈ antidiagonal n, ∑ k ∈ range (n + 1),
        ∑ l ∈ range (n + 1), coeff p.1 (Z ^ k * a k) * coeff p.2 (Z ^ l * b l) := by
      rw [coeff_mul]
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_antidiagonal.mp hp
      rw [coeff_evZ hZ a (show p.1 ≤ n by omega), coeff_evZ hZ b (show p.2 ≤ n by omega),
        sum_mul_sum]
    have s2 : ∑ p ∈ antidiagonal n, ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
        coeff p.1 (Z ^ k * a k) * coeff p.2 (Z ^ l * b l)
        = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), coeff n (Z ^ k * a k * (Z ^ l * b l)) := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [coeff_mul]
    have s3 : ∀ k ∈ range (n + 1), ∑ l ∈ range (n + 1), coeff n (Z ^ k * a k * (Z ^ l * b l))
        = ∑ l ∈ range (n + 1 - k), coeff n (Z ^ k * a k * (Z ^ l * b l)) := by
      intro k hk
      symm
      refine sum_subset (range_subset_range.mpr (by omega)) fun l hl hl' => ?_
      rw [mem_range] at hk hl hl'
      rw [show Z ^ k * a k * (Z ^ l * b l) = Z ^ (k + l) * (a k * b l) by ring]
      exact coeff_pow_mul_eq_zero hZ (by omega) _
    rw [s1, s2, sum_congr rfl s3]
  rw [hL, hR]

/-- `coeff a (Z^m)` depends only on the coefficients of `Z` of order at most `a`. -/
theorem coeff_pow_congr {Z₁ Z₂ : R⟦X⟧} {a : ℕ} (h : ∀ k ≤ a, coeff k Z₁ = coeff k Z₂) (m : ℕ) :
    coeff a (Z₁ ^ m) = coeff a (Z₂ ^ m) := by
  induction m generalizing a with
  | zero => simp only [pow_zero]
  | succ m ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.mp hp
    rw [ih (a := p.1) fun k hk => h k (by omega), h p.2 (by omega)]

/-- Cancellation of `1 - A` for `A(0) = 0`. -/
theorem eq_zero_of_mul_one_sub {W A : R⟦X⟧} (hA : constantCoeff A = 0) (h : W * (1 - A) = 0) :
    W = 0 := by
  have hu : IsUnit (1 - A) := by
    rw [isUnit_iff_constantCoeff, map_sub, map_one, hA, sub_zero]
    exact isUnit_one
  exact hu.mul_left_eq_zero.mp h

variable [Algebra ℂ R]

/-! ## Derivations applied to the coefficients -/

/-- The derivation `D` applied to every coefficient of a series in `z`. -/
def liftD (D : Derivation ℂ R R) : R⟦X⟧ →+ R⟦X⟧ where
  toFun F := mk fun n => D (coeff n F)
  map_zero' := by
    ext n
    simp
  map_add' F G := by
    ext n
    simp

section Lift

variable (D : Derivation ℂ R R)

@[simp] theorem coeff_liftD (F : R⟦X⟧) (n : ℕ) : coeff n (liftD D F) = D (coeff n F) := by
  simp only [liftD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk]

theorem liftD_mul (F G : R⟦X⟧) : liftD D (F * G) = liftD D F * G + F * liftD D G := by
  ext n
  simp only [coeff_liftD, coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem liftD_C (a : R) : liftD D (C a) = C (D a) := by
  ext n
  simp only [coeff_liftD, coeff_C]
  split_ifs <;> simp

theorem liftD_natCast (k : ℕ) : liftD D (k : R⟦X⟧) = 0 := by
  rw [← map_natCast (C (R := R)) k, liftD_C, Derivation.map_natCast, map_zero]

theorem liftD_one : liftD D (1 : R⟦X⟧) = 0 := by
  simpa using liftD_natCast D 1

theorem liftD_X : liftD D (X : R⟦X⟧) = 0 := by
  ext n
  simp only [coeff_liftD, coeff_X, map_zero]
  split_ifs <;> simp

theorem liftD_C_algebraMap (c : ℂ) : liftD D (C (algebraMap ℂ R c)) = 0 := by
  rw [liftD_C, Derivation.map_algebraMap, map_zero]

theorem liftD_C_mul (c : ℂ) (F : R⟦X⟧) :
    liftD D (C (algebraMap ℂ R c) * F) = C (algebraMap ℂ R c) * liftD D F := by
  rw [liftD_mul, liftD_C_algebraMap, zero_mul, zero_add]

theorem liftD_pow_succ (Z : R⟦X⟧) (m : ℕ) :
    liftD D (Z ^ (m + 1)) = ((m + 1 : ℕ) : R⟦X⟧) * Z ^ m * liftD D Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, liftD_mul, ih]
    push_cast
    ring

theorem iterate_liftD_mul (m : ℕ) (F G : R⟦X⟧) :
    (liftD D)^[m] (F * G) = ∑ ij ∈ antidiagonal m,
      (m.choose ij.1 : R⟦X⟧) * ((liftD D)^[ij.1] F * (liftD D)^[ij.2] G) :=
  iterate_leibniz (liftD D) (liftD_mul D) (liftD_natCast D) m F G

theorem coeff_zero_iterate_liftD (m : ℕ) (F : R⟦X⟧) :
    coeff 0 ((liftD D)^[m] F) = D^[m] (coeff 0 F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_liftD, ih]

theorem iterate_liftD_of_liftD_eq_zero {F : R⟦X⟧} (hF : liftD D F = 0) (m : ℕ) :
    (liftD D)^[m + 1] F = 0 := by
  rw [Function.iterate_succ_apply, hF]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

end Lift

theorem liftD_comm (D₁ D₂ : Derivation ℂ R R) (h : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (F : R⟦X⟧) :
    liftD D₁ (liftD D₂ F) = liftD D₂ (liftD D₁ F) := by
  ext n
  simp [h]

theorem liftD_iterate_comm (D₁ D₂ : Derivation ℂ R R) (h : ∀ a, D₁ (D₂ a) = D₂ (D₁ a))
    (m : ℕ) (F : R⟦X⟧) : liftD D₁ ((liftD D₂)^[m] F) = (liftD D₂)^[m] (liftD D₁ F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', liftD_comm D₁ D₂ h, ih]

/-- **The derivative of `Σ_m Z^m c_m`**, for any derivation `δ` of `R`:
`δ(Σ_m Z^m c_m) = Σ_m Z^m δc_m + δZ Σ_m Z^m (m + 1) c_{m+1}`. -/
theorem liftD_evZ (δ : Derivation ℂ R R) {Z : R⟦X⟧} (hZ : constantCoeff Z = 0)
    (c : ℕ → R⟦X⟧) :
    liftD δ (evZ Z c) = evZ Z (fun m => liftD δ (c m))
      + liftD δ Z * evZ Z (fun m => ((m + 1 : ℕ) : R⟦X⟧) * c (m + 1)) := by
  have hδZ : constantCoeff (liftD δ Z) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftD, coeff_zero_eq_constantCoeff_apply, hZ,
      map_zero]
  ext n
  rw [map_add, coeff_mul_evZ hZ, coeff_liftD, evZ, coeff_mk, evZ, coeff_mk, map_sum]
  -- the derivative of each term
  have e1 : ∀ m ∈ range (n + 1), δ (coeff n (Z ^ m * c m))
      = coeff n (Z ^ m * liftD δ (c m)) + coeff n (liftD δ (Z ^ m) * c m) := by
    intro m _
    rw [← coeff_liftD, liftD_mul, map_add, add_comm]
  rw [sum_congr rfl e1, sum_add_distrib]
  congr 1
  -- the terms with `δ(Z^m)`
  rw [sum_range_succ', pow_zero, liftD_one, zero_mul, map_zero, add_zero, sum_range_succ]
  have hlast : coeff n (liftD δ Z * (Z ^ n * (((n + 1 : ℕ) : R⟦X⟧) * c (n + 1)))) = 0 := by
    obtain ⟨W, hW⟩ := X_dvd_iff.mpr hδZ
    obtain ⟨Z', rfl⟩ := X_dvd_iff.mpr hZ
    rw [hW, mul_pow, show X * W * (X ^ n * Z' ^ n * (((n + 1 : ℕ) : R⟦X⟧) * c (n + 1)))
      = X ^ (n + 1) * (W * Z' ^ n * (((n + 1 : ℕ) : R⟦X⟧) * c (n + 1))) by ring,
      coeff_X_pow_mul']
    exact ite_eq_right (by omega)
  rw [hlast, add_zero]
  refine sum_congr rfl fun m _ => ?_
  rw [liftD_pow_succ]
  congr 1
  ring

/-! ## The Taylor shift -/

section Shift

variable (D : Derivation ℂ R R)

/-- The Taylor coefficients `∂^m F/m!`. -/
def taylorC (F : R⟦X⟧) (m : ℕ) : R⟦X⟧ :=
  C (algebraMap ℂ R (m.factorial : ℂ)⁻¹) * (liftD D)^[m] F

/-- **The formal Taylor shift** `F(x + Z) = Σ_m Z^m ∂^m F/m!`. -/
def tshift (Z F : R⟦X⟧) : R⟦X⟧ := evZ Z (taylorC D F)

theorem taylorC_add (F G : R⟦X⟧) (m : ℕ) :
    taylorC D (F + G) m = taylorC D F m + taylorC D G m := by
  rw [taylorC, taylorC, taylorC, iterate_map_add, mul_add]

theorem taylorC_mul (F G : R⟦X⟧) (m : ℕ) :
    taylorC D (F * G) m = ∑ kl ∈ antidiagonal m, taylorC D F kl.1 * taylorC D G kl.2 := by
  rw [taylorC, iterate_liftD_mul, mul_sum]
  refine sum_congr rfl fun kl hkl => ?_
  have hk : kl.1 + kl.2 = m := mem_antidiagonal.mp hkl
  have key : (m.factorial : ℂ)⁻¹ * (m.choose kl.1 : ℂ)
      = (kl.1.factorial : ℂ)⁻¹ * (kl.2.factorial : ℂ)⁻¹ := by
    have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_choose ℂ (show kl.1 ≤ m by omega), show m - kl.1 = kl.2 by omega,
      div_eq_mul_inv, mul_inv, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
  have hC : (m.choose kl.1 : R⟦X⟧) = C (algebraMap ℂ R (m.choose kl.1 : ℂ)) := by
    rw [map_natCast, map_natCast]
  simp only [taylorC]
  rw [hC, ← mul_assoc, ← map_mul C, ← map_mul (algebraMap ℂ R), key, map_mul (algebraMap ℂ R),
    map_mul C]
  ring

theorem taylorC_zero (F : R⟦X⟧) : taylorC D F 0 = F := by
  simp [taylorC]

theorem taylorC_of_liftD_eq_zero {F : R⟦X⟧} (hF : liftD D F = 0) (m : ℕ) :
    taylorC D F (m + 1) = 0 := by
  rw [taylorC, iterate_liftD_of_liftD_eq_zero D hF, mul_zero]

theorem tshift_add (Z F G : R⟦X⟧) : tshift D Z (F + G) = tshift D Z F + tshift D Z G := by
  rw [tshift, tshift, tshift, ← evZ_add]
  congr 1
  funext m
  exact taylorC_add D F G m

theorem tshift_mul {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (F G : R⟦X⟧) :
    tshift D Z (F * G) = tshift D Z F * tshift D Z G := by
  rw [tshift, tshift, tshift, ← evZ_mul hZ]
  congr 1
  funext m
  exact taylorC_mul D F G m

/-- **A series whose coefficients have zero derivative is not shifted.** -/
theorem tshift_of_liftD_eq_zero (Z : R⟦X⟧) {F : R⟦X⟧} (hF : liftD D F = 0) :
    tshift D Z F = F := by
  ext n
  rw [tshift, evZ, coeff_mk, sum_range_succ']
  have h0 : ∀ m ∈ range n, coeff n (Z ^ (m + 1) * taylorC D F (m + 1)) = 0 := fun m _ => by
    rw [taylorC_of_liftD_eq_zero D hF, mul_zero, map_zero]
  rw [sum_eq_zero h0, zero_add, pow_zero, one_mul, taylorC_zero]

theorem tshift_one (Z : R⟦X⟧) : tshift D Z 1 = 1 :=
  tshift_of_liftD_eq_zero D Z (liftD_one D)

/-- The Taylor shift as a ring homomorphism. -/
def tshiftHom {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) : R⟦X⟧ →+* R⟦X⟧ where
  toFun := tshift D Z
  map_one' := tshift_one D Z
  map_mul' := tshift_mul D hZ
  map_zero' := tshift_of_liftD_eq_zero D Z (map_zero _)
  map_add' := tshift_add D Z

theorem tshift_sub {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (F G : R⟦X⟧) :
    tshift D Z (F - G) = tshift D Z F - tshift D Z G :=
  map_sub (tshiftHom D hZ) F G

theorem tshift_pow {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (F : R⟦X⟧) (k : ℕ) :
    tshift D Z (F ^ k) = tshift D Z F ^ k :=
  map_pow (tshiftHom D hZ) F k

theorem tshift_natCast {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (k : ℕ) :
    tshift D Z (k : R⟦X⟧) = k :=
  map_natCast (tshiftHom D hZ) k

/-- **The coordinate**: if `D e = 1`, then `e(x + Z) = e + Z`. -/
theorem tshift_coord {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) {e : R} (he : D e = 1) :
    tshift D Z (C e) = C e + Z := by
  have h1 : liftD D (C e) = 1 := by rw [liftD_C, he, map_one]
  have t1 : taylorC D (C e) 1 = 1 := by
    simp only [taylorC, Function.iterate_one, h1, Nat.factorial_one, Nat.cast_one, inv_one,
      map_one, mul_one]
  have t2 : ∀ k : ℕ, taylorC D (C e) (k + 1 + 1) = 0 := by
    intro k
    rw [taylorC, Function.iterate_succ_apply, h1,
      iterate_liftD_of_liftD_eq_zero D (liftD_one D), mul_zero]
  ext n
  rw [tshift, coeff_evZ hZ _ (show n ≤ n + 1 by omega), sum_range_succ', sum_range_succ',
    map_add]
  have h0 : ∀ k ∈ range n, coeff n (Z ^ (k + 1 + 1) * taylorC D (C e) (k + 1 + 1)) = 0 :=
    fun k _ => by rw [t2, mul_zero, map_zero]
  rw [sum_eq_zero h0]
  simp only [zero_add, pow_one, t1, mul_one, pow_zero, one_mul, taylorC_zero]
  ring

theorem liftD_taylorC (F : R⟦X⟧) (m : ℕ) : liftD D (taylorC D F m) = taylorC D (liftD D F) m := by
  rw [taylorC, taylorC, liftD_C_mul, ← Function.iterate_succ_apply' (liftD D),
    Function.iterate_succ_apply]

theorem succ_mul_taylorC (F : R⟦X⟧) (m : ℕ) :
    ((m + 1 : ℕ) : R⟦X⟧) * taylorC D F (m + 1) = taylorC D (liftD D F) m := by
  have key : ((m + 1 : ℕ) : ℂ) * ((m + 1).factorial : ℂ)⁻¹ = (m.factorial : ℂ)⁻¹ := by
    have h2 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hC : ((m + 1 : ℕ) : R⟦X⟧) = C (algebraMap ℂ R ((m + 1 : ℕ) : ℂ)) := by
    rw [map_natCast, map_natCast]
  rw [taylorC, taylorC, hC, ← mul_assoc, ← map_mul C, ← map_mul (algebraMap ℂ R), key,
    Function.iterate_succ_apply]

/-- **The chain rule** `∂(F(x + Z)) = (∂F)(x + Z) (1 + ∂Z)`. -/
theorem liftD_tshift {Z : R⟦X⟧} (hZ : constantCoeff Z = 0) (F : R⟦X⟧) :
    liftD D (tshift D Z F) = tshift D Z (liftD D F) * (1 + liftD D Z) := by
  rw [tshift, liftD_evZ D hZ]
  have e1 : (fun m => liftD D (taylorC D F m)) = taylorC D (liftD D F) :=
    funext (liftD_taylorC D F)
  have e2 : (fun m => ((m + 1 : ℕ) : R⟦X⟧) * taylorC D F (m + 1)) = taylorC D (liftD D F) :=
    funext (succ_mul_taylorC D F)
  rw [e1, e2, ← tshift]
  ring

/-- **The chain rule for a commuting derivation** `δ(F(x + Z)) = (δF)(x + Z) + (∂F)(x + Z) δZ`. -/
theorem liftD_tshift_comm (δ : Derivation ℂ R R) (hcomm : ∀ a, δ (D a) = D (δ a)) {Z : R⟦X⟧}
    (hZ : constantCoeff Z = 0) (F : R⟦X⟧) :
    liftD δ (tshift D Z F) = tshift D Z (liftD δ F) + liftD δ Z * tshift D Z (liftD D F) := by
  rw [tshift, liftD_evZ δ hZ]
  have e1 : (fun m => liftD δ (taylorC D F m)) = taylorC D (liftD δ F) := by
    funext m
    rw [taylorC, taylorC, liftD_C_mul, liftD_iterate_comm δ D hcomm]
  have e2 : (fun m => ((m + 1 : ℕ) : R⟦X⟧) * taylorC D F (m + 1)) = taylorC D (liftD D F) :=
    funext (succ_mul_taylorC D F)
  rw [e1, e2]
  rfl

/-! ## The solution of `Z = Y(x + Z)` -/

theorem coeff_zero_taylorC {Y : R⟦X⟧} (hY : constantCoeff Y = 0) (m : ℕ) :
    coeff 0 (taylorC D Y m) = 0 := by
  rw [taylorC, coeff_C_mul, coeff_zero_iterate_liftD, coeff_zero_eq_constantCoeff_apply, hY,
    Function.iterate_fixed (map_zero D), mul_zero]

/-- `coeff n (Y(x + Z))` depends only on the coefficients of `Z` of order `< n`, if `Y(0) = 0`. -/
theorem coeff_tshift_congr {Y : R⟦X⟧} (hY : constantCoeff Y = 0) {Z₁ Z₂ : R⟦X⟧} {n : ℕ}
    (h : ∀ k < n, coeff k Z₁ = coeff k Z₂) :
    coeff n (tshift D Z₁ Y) = coeff n (tshift D Z₂ Y) := by
  rw [tshift, tshift, evZ, evZ, coeff_mk, coeff_mk]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.2 with h0 | h0
  · rw [h0, coeff_zero_taylorC D hY, mul_zero, mul_zero]
  · rw [coeff_pow_congr (a := p.1) (fun k hk => h k (by omega)) m]

/-- The coefficients of the solution of `Z = Y(x + Z)`, by recursion on the order. -/
def fixCoeff (Y : R⟦X⟧) (n : ℕ) : R :=
  coeff n (tshift D (mk fun k => if _h : k < n then fixCoeff Y k else 0) Y)
termination_by n

/-- **The solution of `Z = Y(x + Z)`**; then `ξ = x + Z` inverts `x = ξ - Y(ξ)`. -/
def fixZ (Y : R⟦X⟧) : R⟦X⟧ := mk (fixCoeff D Y)

theorem fixZ_eq {Y : R⟦X⟧} (hY : constantCoeff Y = 0) : fixZ D Y = tshift D (fixZ D Y) Y := by
  ext n
  rw [fixZ, coeff_mk, fixCoeff]
  apply coeff_tshift_congr D hY
  intro k hk
  rw [coeff_mk, coeff_mk]
  simp [hk]

theorem constantCoeff_fixZ {Y : R⟦X⟧} (hY : constantCoeff Y = 0) :
    constantCoeff (fixZ D Y) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, fixZ_eq D hY, tshift, evZ, coeff_mk]
  simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, taylorC_zero]
  rw [coeff_zero_eq_constantCoeff_apply, hY]

end Shift

/-! ## From the Newtonian form to equation (11.6) -/

section Newton

variable (Dx Dθ : Derivation ℂ R R)

/-- `𝒟 = ∂ₓ - i ∂_θ` on series in `z`. -/
def calD (F : R⟦X⟧) : R⟦X⟧ := liftD Dx F - C (algebraMap ℂ R Complex.I) * liftD Dθ F

/-- **Step 3 of Section 11.3**: if `Y` satisfies (11.14),
`ξ 𝒟²Y - 2𝒟Y = zM + Y 𝒟²Y - (𝒟Y)²`, and `Z = Y(x + Z)`, then `ṽ = (𝒟Y)(x + Z)` satisfies
`x [(1 - ṽ) ṽₓ - i ṽ_θ] = 2ṽ - ṽ² + zM`, equation (11.6) with `g = M`. Here `e` is the coordinate
(`∂ₓ e = 1`) and `m` the profile (`∂ₓ m = 0`). -/
theorem newton_to_gamma (hcomm : ∀ a, Dθ (Dx a) = Dx (Dθ a)) {e m : R} (he : Dx e = 1)
    (hm : Dx m = 0) {Y : R⟦X⟧} (hY0 : constantCoeff Y = 0)
    (hY : C e * calD Dx Dθ (calD Dx Dθ Y) - 2 * calD Dx Dθ Y
      = X * C m + Y * calD Dx Dθ (calD Dx Dθ Y) - calD Dx Dθ Y ^ 2) :
    C e * ((1 - tshift Dx (fixZ Dx Y) (calD Dx Dθ Y))
        * liftD Dx (tshift Dx (fixZ Dx Y) (calD Dx Dθ Y))
      - C (algebraMap ℂ R Complex.I) * liftD Dθ (tshift Dx (fixZ Dx Y) (calD Dx Dθ Y)))
      = 2 * tshift Dx (fixZ Dx Y) (calD Dx Dθ Y) - tshift Dx (fixZ Dx Y) (calD Dx Dθ Y) ^ 2
        + X * C m := by
  have hZ0 := constantCoeff_fixZ Dx hY0
  have hZ := fixZ_eq Dx hY0
  generalize fixZ Dx Y = Z at hZ0 hZ ⊢
  -- constants are not shifted
  have hsI : ∀ F, tshift Dx Z (C (algebraMap ℂ R Complex.I) * F)
      = C (algebraMap ℂ R Complex.I) * tshift Dx Z F := fun F => by
    rw [tshift_mul Dx hZ0, tshift_of_liftD_eq_zero Dx Z (liftD_C_algebraMap Dx _)]
  have hXm : tshift Dx Z (X * C m) = X * C m := by
    refine tshift_of_liftD_eq_zero Dx Z ?_
    rw [liftD_mul, liftD_X, liftD_C, hm, map_zero, zero_mul, mul_zero, add_zero]
  -- `A = (∂ₓY)(x + Z)` has zero constant term
  have hA0 : constantCoeff (tshift Dx Z (liftD Dx Y)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, tshift, evZ, coeff_mk]
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, taylorC_zero, coeff_liftD]
    rw [coeff_zero_eq_constantCoeff_apply, hY0, map_zero]
  -- the relations for `Z = Y(x + Z)`
  have hP : liftD Dx Z = tshift Dx Z (liftD Dx Y) * (1 + liftD Dx Z) := by
    have h := liftD_tshift Dx hZ0 Y
    rw [← hZ] at h
    exact h
  have hQ : liftD Dθ Z = tshift Dx Z (liftD Dθ Y) + liftD Dθ Z * tshift Dx Z (liftD Dx Y) := by
    have h := liftD_tshift_comm Dx Dθ hcomm hZ0 Y
    rw [← hZ] at h
    exact h
  have hBPQ : tshift Dx Z (liftD Dθ Y) * (1 + liftD Dx Z) - liftD Dθ Z = 0 := by
    refine eq_zero_of_mul_one_sub hA0 ?_
    linear_combination (tshift Dx Z (liftD Dθ Y)) * hP - hQ
  -- `(1 - ṽ) ṽₓ - i ṽ_θ = (𝒟²Y)(x + Z)`
  have hv : tshift Dx Z (calD Dx Dθ Y)
      = tshift Dx Z (liftD Dx Y) - C (algebraMap ℂ R Complex.I) * tshift Dx Z (liftD Dθ Y) := by
    rw [calD, tshift_sub Dx hZ0, hsI]
  have hDD : tshift Dx Z (calD Dx Dθ (calD Dx Dθ Y))
      = tshift Dx Z (liftD Dx (calD Dx Dθ Y))
        - C (algebraMap ℂ R Complex.I) * tshift Dx Z (liftD Dθ (calD Dx Dθ Y)) := by
    rw [calD, tshift_sub Dx hZ0, hsI]
  have h1 : (1 - tshift Dx Z (calD Dx Dθ Y)) * liftD Dx (tshift Dx Z (calD Dx Dθ Y))
      - C (algebraMap ℂ R Complex.I) * liftD Dθ (tshift Dx Z (calD Dx Dθ Y))
      = tshift Dx Z (calD Dx Dθ (calD Dx Dθ Y)) := by
    rw [liftD_tshift Dx hZ0, liftD_tshift_comm Dx Dθ hcomm hZ0, hDD, hv]
    linear_combination (tshift Dx Z (liftD Dx (calD Dx Dθ Y))) * hP
      + C (algebraMap ℂ R Complex.I) * tshift Dx Z (liftD Dx (calD Dx Dθ Y)) * hBPQ
  -- `x = (ξ - Y)(x + Z)`
  have hCe : C e = tshift Dx Z (C e - Y) := by
    rw [tshift_sub Dx hZ0, tshift_coord Dx hZ0 he, ← hZ]
    ring
  have h2 : (C e - Y) * calD Dx Dθ (calD Dx Dθ Y)
      = calD Dx Dθ Y + calD Dx Dθ Y + X * C m - calD Dx Dθ Y ^ 2 := by
    linear_combination hY
  rw [h1, hCe, ← tshift_mul Dx hZ0, h2, tshift_sub Dx hZ0, tshift_add Dx, tshift_add Dx, hXm,
    tshift_pow Dx hZ0]
  ring

end Newton

end Separatrix.Formal
