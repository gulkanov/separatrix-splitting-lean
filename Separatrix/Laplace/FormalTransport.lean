module

public import Separatrix.Laplace.FormalShift

/-!
# Transport of `𝒟` through the change of variables (Section 11.4, Step 4)

For `Z = Y(x + Z)` (`fixZ`) and `ṽ = (𝒟Y)(x + Z)`:
* `transport`: `(1 - ṽ) ∂ₓ(F(x + Z)) - i ∂_θ(F(x + Z)) = (𝒟F)(x + Z)` for every series `F`. In the
  paper this is the identity `𝒟B̃ = [(1 - ṽ) ∂ₓB - i ∂_θB] ∘ x` for `B = B̃(x + 𝒵)` of Step 4 (and
  the identity `𝒟²x = -[(1 - ṽ) ṽₓ - i ṽ_θ] ∘ x` of Step 3 of Section 11.3, `F = 𝒟Y`).
* `tshift_mul_eq_one`: the shift preserves inverses; `tshift_coord_sub_fixZ`: `(ξ - Y)(x + Z) = x`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Formal

open PowerSeries Finset

variable {R : Type*} [CommRing R] [Algebra ℂ R]

section Transport

variable (Dx Dθ : Derivation ℂ R R)

theorem tshift_algebraMap_mul {Z : R⟦X⟧} (hZ0 : constantCoeff Z = 0) (c : ℂ) (F : R⟦X⟧) :
    tshift Dx Z (C (algebraMap ℂ R c) * F) = C (algebraMap ℂ R c) * tshift Dx Z F := by
  rw [tshift_mul Dx hZ0, tshift_of_liftD_eq_zero Dx Z (liftD_C_algebraMap Dx _)]

/-- **Transport of `𝒟` through the change of variables**: for `Z = Y(x + Z)` and
`ṽ = (𝒟Y)(x + Z)`, `(1 - ṽ) ∂ₓ(F(x + Z)) - i ∂_θ(F(x + Z)) = (𝒟F)(x + Z)` for every `F`. -/
theorem transport (hcomm : ∀ a, Dθ (Dx a) = Dx (Dθ a)) {Y : R⟦X⟧} (hY0 : constantCoeff Y = 0)
    (F : R⟦X⟧) :
    (1 - tshift Dx (fixZ Dx Y) (calD Dx Dθ Y)) * liftD Dx (tshift Dx (fixZ Dx Y) F)
      - C (algebraMap ℂ R Complex.I) * liftD Dθ (tshift Dx (fixZ Dx Y) F)
      = tshift Dx (fixZ Dx Y) (calD Dx Dθ F) := by
  have hZ0 := constantCoeff_fixZ Dx hY0
  have hZ := fixZ_eq Dx hY0
  generalize fixZ Dx Y = Z at hZ0 hZ ⊢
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
  have hv : tshift Dx Z (calD Dx Dθ Y)
      = tshift Dx Z (liftD Dx Y) - C (algebraMap ℂ R Complex.I) * tshift Dx Z (liftD Dθ Y) := by
    rw [calD, tshift_sub Dx hZ0, tshift_algebraMap_mul Dx hZ0]
  have hF : tshift Dx Z (calD Dx Dθ F)
      = tshift Dx Z (liftD Dx F) - C (algebraMap ℂ R Complex.I) * tshift Dx Z (liftD Dθ F) := by
    rw [calD, tshift_sub Dx hZ0, tshift_algebraMap_mul Dx hZ0]
  rw [liftD_tshift Dx hZ0, liftD_tshift_comm Dx Dθ hcomm hZ0, hF, hv]
  linear_combination (tshift Dx Z (liftD Dx F)) * hP
    + C (algebraMap ℂ R Complex.I) * tshift Dx Z (liftD Dx F) * hBPQ

/-- **The shift preserves inverses.** -/
theorem tshift_mul_eq_one {Z : R⟦X⟧} (hZ0 : constantCoeff Z = 0) {F G : R⟦X⟧} (h : F * G = 1) :
    tshift Dx Z F * tshift Dx Z G = 1 := by
  rw [← tshift_mul Dx hZ0, h, tshift_one]

/-- **`(ξ - Y)(x + Z) = x`** for `Z = Y(x + Z)`; `e` is the coordinate. -/
theorem tshift_coord_sub_fixZ {e : R} (he : Dx e = 1) {Y : R⟦X⟧} (hY0 : constantCoeff Y = 0) :
    tshift Dx (fixZ Dx Y) (C e - Y) = C e := by
  rw [tshift_sub Dx (constantCoeff_fixZ Dx hY0), tshift_coord Dx (constantCoeff_fixZ Dx hY0) he,
    ← fixZ_eq Dx hY0]
  ring

end Transport

/-! ## The geometric series -/

omit [Algebra ℂ R] in
/-- `Σ_m U^m` is the inverse of `1 - U`. -/
theorem evZ_one_mul_one_sub {U : R⟦X⟧} (hU : constantCoeff U = 0) :
    evZ U (fun _ => 1) * (1 - U) = 1 := by
  ext n
  have h1 : coeff n (evZ U fun _ => 1) = ∑ m ∈ range (n + 1), coeff n (U ^ m) := by
    rw [evZ, coeff_mk]
    simp only [mul_one]
  have h2 : coeff n (U * evZ U fun _ => 1) = ∑ m ∈ range (n + 1), coeff n (U ^ (m + 1)) := by
    rw [coeff_mul_evZ hU]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_one, pow_succ']
  have h3 : coeff n (U ^ (n + 1)) = 0 := by
    simpa using coeff_pow_mul_eq_zero hU (Nat.lt_succ_self n) (1 : R⟦X⟧)
  rw [mul_sub, mul_one, map_sub, mul_comm (evZ U _) U, h1, h2, ← sum_sub_distrib,
    sum_range_sub' (fun m => coeff n (U ^ m)), h3, sub_zero, pow_zero]

omit [Algebra ℂ R] in
theorem evZ_succ {U : R⟦X⟧} (hU : constantCoeff U = 0) :
    evZ U (fun m => ((m + 1 : ℕ) : R⟦X⟧)) = evZ U (fun _ => 1) * evZ U (fun _ => 1) := by
  rw [← evZ_mul hU]
  congr 1
  funext m
  simp [Finset.Nat.card_antidiagonal]

omit [Algebra ℂ R] in
/-- **`Σ_m (m + 1) U^m` is the inverse of `(1 - U)²`.** -/
theorem evZ_succ_mul_sq {U : R⟦X⟧} (hU : constantCoeff U = 0) :
    evZ U (fun m => ((m + 1 : ℕ) : R⟦X⟧)) * (1 - U) ^ 2 = 1 := by
  rw [evZ_succ hU, sq]
  have h := evZ_one_mul_one_sub hU
  calc (evZ U fun _ => 1) * (evZ U fun _ => 1) * ((1 - U) * (1 - U))
      = (evZ U fun _ => 1) * (1 - U) * ((evZ U fun _ => 1) * (1 - U)) := by ring
    _ = 1 := by rw [h, one_mul]

end Separatrix.Formal
