module

public import Separatrix.Laplace.FormalShift
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# Coefficients in a subalgebra (Section 11.3, Step 3)

If the coefficients of `Y` lie in a non-unital subalgebra `A` closed under the derivation `D`,
then so do the coefficients of the solution `Z` of `Z = Y(x + Z)` (`coeff_fixZ_mem`) and of every
shift `F(x + Z)` (`coeff_tshift_mem`). In the application `A` consists of the Laplace transforms
of functions of `𝔸₂`; this is the remark of Step 3 that `𝒵_j`, `ṽ_j` are polynomials without
constant term in the derivatives of the transforms, which gives their decay `O(1/|x|)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Formal

open PowerSeries Finset

variable {R : Type*} [CommRing R] [Algebra ℂ R] (A : NonUnitalSubalgebra ℂ R)

theorem algebraMap_mul_mem (c : ℂ) {a : R} (ha : a ∈ A) : algebraMap ℂ R c * a ∈ A := by
  rw [← Algebra.smul_def]
  exact A.smul_mem c ha

theorem coeff_mul_mem {F G : R⟦X⟧} (hF : ∀ k, coeff k F ∈ A) (hG : ∀ k, coeff k G ∈ A) (n : ℕ) :
    coeff n (F * G) ∈ A := by
  rw [coeff_mul]
  exact sum_mem fun p _ => A.mul_mem (hF _) (hG _)

theorem coeff_pow_mem {Z : R⟦X⟧} (hZ : ∀ k, coeff k Z ∈ A) (m : ℕ) (n : ℕ) :
    coeff n (Z ^ (m + 1)) ∈ A := by
  induction m generalizing n with
  | zero => simpa using hZ n
  | succ m ih =>
    rw [pow_succ]
    exact coeff_mul_mem A ih hZ n

theorem coeff_iterate_liftD_mem (D : Derivation ℂ R R) (hD : ∀ a ∈ A, D a ∈ A) {F : R⟦X⟧}
    (hF : ∀ k, coeff k F ∈ A) (m : ℕ) (n : ℕ) : coeff n ((liftD D)^[m] F) ∈ A := by
  induction m generalizing n with
  | zero => exact hF n
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_liftD]
    exact hD _ (ih n)

theorem coeff_taylorC_mem (D : Derivation ℂ R R) (hD : ∀ a ∈ A, D a ∈ A) {F : R⟦X⟧}
    (hF : ∀ k, coeff k F ∈ A) (m : ℕ) (n : ℕ) : coeff n (taylorC D F m) ∈ A := by
  rw [taylorC, coeff_C_mul]
  exact algebraMap_mul_mem A _ (coeff_iterate_liftD_mem A D hD hF m n)

/-- **The coefficients of `F(x + Z)` lie in `A`** if those of `Z` and `F` do. -/
theorem coeff_tshift_mem (D : Derivation ℂ R R) (hD : ∀ a ∈ A, D a ∈ A) {Z F : R⟦X⟧}
    (hZ : ∀ k, coeff k Z ∈ A) (hF : ∀ k, coeff k F ∈ A) (n : ℕ) :
    coeff n (tshift D Z F) ∈ A := by
  rw [tshift, evZ, coeff_mk]
  refine sum_mem fun m _ => ?_
  rcases m with _ | m
  · rw [pow_zero, one_mul, taylorC_zero]
    exact hF n
  · exact coeff_mul_mem A (coeff_pow_mem A hZ m) (coeff_taylorC_mem A D hD hF (m + 1)) n

/-- **The coefficients of the solution of `Z = Y(x + Z)` lie in `A`** if those of `Y` do. -/
theorem coeff_fixZ_mem (D : Derivation ℂ R R) (hD : ∀ a ∈ A, D a ∈ A) {Y : R⟦X⟧}
    (hY0 : constantCoeff Y = 0) (hY : ∀ k, coeff k Y ∈ A) (n : ℕ) : coeff n (fixZ D Y) ∈ A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    classical
    let Z' : R⟦X⟧ := mk fun k => if k < n then coeff k (fixZ D Y) else 0
    have hZ' : ∀ k, coeff k Z' ∈ A := fun k => by
      simp only [Z', coeff_mk]
      split_ifs with h
      · exact ih k h
      · exact A.zero_mem
    rw [fixZ_eq D hY0, coeff_tshift_congr D hY0 (Z₂ := Z') fun k hk => by
      simp only [Z', coeff_mk, hk, ↓reduceIte]]
    exact coeff_tshift_mem A D hD hZ' hY n

theorem coeff_calD_mem (Dx Dθ : Derivation ℂ R R) (hx : ∀ a ∈ A, Dx a ∈ A)
    (hθ : ∀ a ∈ A, Dθ a ∈ A) {F : R⟦X⟧} (hF : ∀ k, coeff k F ∈ A) (n : ℕ) :
    coeff n (calD Dx Dθ F) ∈ A := by
  rw [calD, map_sub, coeff_C_mul, coeff_liftD, coeff_liftD]
  exact A.sub_mem (hx _ (hF n)) (algebraMap_mul_mem A _ (hθ _ (hF n)))

end Separatrix.Formal
