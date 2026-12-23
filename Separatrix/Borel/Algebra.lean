module

public import Separatrix.Borel.ConvFn
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Module.Rat

/-!
# Modes, orders in `z` and the derivation `D`

* `CU = Unitization ℝ ConvFn`: the convolution algebra on `(0, 1]` with the unit `δ` adjoined.
* `CM = AddMonoidAlgebra CU ℤ`: finite sums `Σ_n c_n e^{inθ}`; the product multiplies the modes.
* `CZ = CM⟦X⟧`: power series in the amplitude `z`, written `X`.
* `DM`, `DZ`: the derivation that multiplies the mode `n` by `n - s` (and `δ` in the mode `n` by
  `n`). In the Borel plane it is the operator `D = ∂_ξ - i ∂_θ` of Section 11.
* `derivPS_subst`: the chain rule `D (f(a)) = f'(a) D a` for a power series `f` with real
  coefficients and a series `a` without constant term.
* `hE_subst_mul`, `exp_hH_subst_mul`, `derivPS_hH_subst`: for the series
  `hE = Σ_r (r + 1) X^r` and `hH = 2 Σ_{ℓ ≥ 1} X^ℓ / ℓ`, substituted at `X = a`:
  `hE(a) (1 - a)^2 = 1`, `exp(hH(a)) (1 - a)^2 = 1`, `D (hH(a)) (1 - a) = 2 D a`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open PowerSeries

/-- The convolution algebra on `(0, 1]` with the unit `δ` adjoined. -/
abbrev CU : Type := Unitization ℝ ConvFn

/-- Finite sums `Σ_n c_n e^{inθ}` with coefficients in `CU`. -/
abbrev CM : Type := AddMonoidAlgebra CU ℤ

/-- Power series in the amplitude `z` (written `X`) with coefficients in `CM`. -/
abbrev CZ : Type := PowerSeries CM

/-! ## Multiplication by `s` on `CU` -/

theorem ConvFn.smulS_zero : ConvFn.smulS 0 = 0 := by
  ext s
  simp [ConvFn.smulS_apply]

/-- Multiplication by `s` on `CU`. It vanishes on `δ`. -/
def sU (x : CU) : CU := ((ConvFn.smulS x.snd : ConvFn) : CU)

theorem sU_zero : sU 0 = 0 := by
  simp [sU, ConvFn.smulS_zero]

theorem sU_one : sU 1 = 0 := by
  simp [sU, ConvFn.smulS_zero]

theorem sU_add (x y : CU) : sU (x + y) = sU x + sU y := by
  simp [sU, ConvFn.smulS_add]

theorem sU_smul (c : ℝ) (x : CU) : sU (c • x) = c • sU x := by
  simp [sU, ConvFn.smulS_smul]

theorem sU_mul (x y : CU) : sU (x * y) = sU x * y + x * sU y := by
  ext
  · simp [sU]
  · simp only [sU, Unitization.snd_mul, Unitization.snd_add, Unitization.fst_inr,
      Unitization.snd_inr, ConvFn.smulS_add, ConvFn.smulS_smul, ConvFn.smulS_mul, zero_smul,
      zero_add, add_zero]
    abel_nf

/-! ## The derivation `D` on `CM` -/

/-- `dU n c = (n - s) c`: the action of `D` on the coefficient of the mode `n`. -/
def dU (n : ℤ) (c : CU) : CU := (n : CU) * c - sU c

theorem dU_zero (n : ℤ) : dU n 0 = 0 := by
  simp [dU, sU_zero]

theorem dU_add (n : ℤ) (c d : CU) : dU n (c + d) = dU n c + dU n d := by
  simp only [dU, sU_add]
  ring

theorem dU_smul (n : ℤ) (r : ℝ) (c : CU) : dU n (r • c) = r • dU n c := by
  simp only [dU, sU_smul, mul_smul_comm, smul_sub]

theorem dU_mul (m n : ℤ) (c d : CU) : dU (m + n) (c * d) = dU m c * d + c * dU n d := by
  simp only [dU, sU_mul]
  push_cast
  ring

/-- `D` on `CM`: the coefficient of the mode `n` is multiplied by `n - s`. -/
def dM (x : CM) : CM := x.coeff.sum fun n c => AddMonoidAlgebra.single n (dU n c)

theorem dM_single (n : ℤ) (c : CU) :
    dM (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single n (dU n c) := by
  rw [dM, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  rw [dU_zero, AddMonoidAlgebra.single_zero]

theorem dM_zero : dM 0 = 0 := by
  simp [dM]

theorem dM_add (x y : CM) : dM (x + y) = dM x + dM y := by
  rw [dM, dM, dM, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro n
    rw [dU_zero, AddMonoidAlgebra.single_zero]
  · intro n c d
    rw [dU_add, AddMonoidAlgebra.single_add]

theorem dM_smul (r : ℝ) (x : CM) : dM (r • x) = r • dM x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [dM_zero]
  | add x y hx hy => rw [smul_add, dM_add, dM_add, hx, hy, smul_add]
  | single n c =>
    rw [AddMonoidAlgebra.smul_single, dM_single, dM_single, dU_smul,
      AddMonoidAlgebra.smul_single]

theorem dM_mul (x y : CM) : dM (x * y) = dM x * y + x * dM y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [dM_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [add_mul, dM_add, h₁, h₂, dM_add]
    ring
  | single m c =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp [dM_zero]
    | add y₁ y₂ h₁ h₂ =>
      rw [mul_add, dM_add, h₁, h₂, dM_add]
      ring
    | single n d =>
      rw [AddMonoidAlgebra.single_mul_single, dM_single, dM_single, dM_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add, dU_mul]

/-- The derivation `D` on `CM`. -/
def DM : Derivation ℝ CM CM where
  toFun := dM
  map_add' := dM_add
  map_smul' := dM_smul
  map_one_eq_zero' := by
    change dM 1 = 0
    rw [AddMonoidAlgebra.one_def, dM_single]
    simp [dU, sU_one]
  leibniz' x y := by
    change dM (x * y) = x * dM y + y * dM x
    rw [dM_mul]
    ring

theorem DM_single (n : ℤ) (c : CU) :
    DM (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single n (dU n c) :=
  dM_single n c

/-! ## Derivations acting on the coefficients of power series -/

section DerivPS

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A derivation of `A` acting on the coefficients of power series over `A`. -/
def derivPS (d : Derivation ℝ A A) : Derivation ℝ A⟦X⟧ A⟦X⟧ where
  toFun F := PowerSeries.mk fun j => d (coeff j F)
  map_add' F G := by
    ext j
    simp
  map_smul' c F := by
    ext j
    simp
  map_one_eq_zero' := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_one, map_zero]
    split_ifs <;> simp
  leibniz' F G := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, smul_eq_mul, map_add, coeff_mul,
      map_sum, Derivation.leibniz, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]

theorem coeff_derivPS (d : Derivation ℝ A A) (F : A⟦X⟧) (j : ℕ) :
    coeff j (derivPS d F) = d (coeff j F) := by
  change coeff j (mk fun j => d (coeff j F)) = _
  exact coeff_mk _ _

omit [Algebra ℝ A] in
/-- The coefficients of `a ^ m` below `m` vanish if `a` has no constant term. -/
theorem coeff_pow_eq_zero {a : A⟦X⟧} (ha : constantCoeff a = 0) {i m : ℕ} (him : i < m) :
    coeff i (a ^ m) = 0 := by
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr ha
  rw [hb, mul_pow, coeff_X_pow_mul']
  split_ifs with h
  · omega
  · rfl

/-- Low coefficients of a substitution depend only on low coefficients of the series. -/
theorem coeff_subst_trunc {a : A⟦X⟧} (ha : constantCoeff a = 0) (g : ℝ⟦X⟧) {N i : ℕ}
    (hi : i < N) : coeff i (g.subst a) = coeff i ((trunc N g : ℝ⟦X⟧).subst a) := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  rw [coeff_subst' hs, coeff_subst' hs]
  refine finsum_congr fun e => ?_
  rcases lt_or_ge e N with he | he
  · rw [coeff_coe_trunc_of_lt he]
  · rw [coeff_pow_eq_zero ha (show i < e by omega), smul_zero, smul_zero]

/-- The chain rule: `D (f(a)) = f'(a) D a` for `f` with real coefficients and `a` without
constant term. -/
theorem derivPS_subst (d : Derivation ℝ A A) {a : A⟦X⟧} (ha : constantCoeff a = 0)
    (f : ℝ⟦X⟧) : derivPS d (f.subst a) = (d⁄dX f).subst a * derivPS d a := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  have hpoly : ∀ p : Polynomial ℝ,
      derivPS d ((p : ℝ⟦X⟧).subst a) = (d⁄dX (p : ℝ⟦X⟧)).subst a * derivPS d a := by
    intro p
    rw [subst_coe hs, derivative_coe, subst_coe hs, Derivation.map_aeval, smul_eq_mul]
  ext n
  have hL : coeff n (derivPS d (f.subst a))
      = coeff n (derivPS d ((trunc (n + 2) f : ℝ⟦X⟧).subst a)) := by
    rw [coeff_derivPS, coeff_derivPS, coeff_subst_trunc ha f (show n < n + 2 by omega)]
  rw [hL, hpoly, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p.1 ≤ n := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  congr 1
  rw [derivative_coe, ← trunc_derivative f (n + 1),
    ← coeff_subst_trunc ha (d⁄dX f) (show p.1 < n + 1 by omega)]

end DerivPS

/-- The derivation `D` on `CZ`: the derivation `DM` acting on the coefficients. -/
abbrev DZ : Derivation ℝ CZ CZ := derivPS DM

/-! ## Two series with real coefficients -/

/-- `hE = Σ_{r ≥ 0} (r + 1) X^r`, the expansion of `(1 - X)^{-2}`. -/
def hE : ℝ⟦X⟧ := mk fun r => (r : ℝ) + 1

/-- `hH = 2 Σ_{ℓ ≥ 1} X^ℓ / ℓ`, the expansion of `-2 log (1 - X)`. -/
def hH : ℝ⟦X⟧ := mk fun ℓ => if ℓ = 0 then 0 else 2 / (ℓ : ℝ)

theorem coeff_hE (r : ℕ) : coeff r hE = (r : ℝ) + 1 := coeff_mk _ _

theorem coeff_hH (ℓ : ℕ) : coeff ℓ hH = if ℓ = 0 then 0 else 2 / (ℓ : ℝ) := coeff_mk _ _

theorem constantCoeff_hH : constantCoeff hH = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hH]
  simp

theorem one_sub_X_sq_mul_hE : (1 - X : ℝ⟦X⟧) ^ 2 * hE = 1 := by
  have h : (1 - X : ℝ⟦X⟧) ^ 2 * hE = hE - X * hE - X * hE + X ^ 2 * hE := by ring
  ext n
  rw [h, map_add, map_sub, map_sub, coeff_X_pow_mul', coeff_one]
  rcases n with _ | _ | n
  · simp [coeff_hE]
  · simp [coeff_hE, coeff_succ_X_mul]
  · simp only [coeff_hE, coeff_succ_X_mul, show 2 ≤ n + 1 + 1 by omega, ↓reduceIte,
      show n + 1 + 1 - 2 = n by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    push_cast
    ring

theorem derivative_hH : d⁄dX hH = mk fun _ => (2 : ℝ) := by
  ext n
  rw [coeff_derivative, coeff_hH, coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  push_cast
  field_simp

theorem derivative_hH_mul : d⁄dX hH * (1 - X) = 2 := by
  rw [derivative_hH, ← map_ofNat (C (R := ℝ)) 2]
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm, coeff_C]
  rcases n with _ | n
  · simp [coeff_mk]
  · simp [coeff_mk, coeff_succ_X_mul]

theorem exp_subst_hH_mul : (exp ℝ).subst hH * (1 - X) ^ 2 = 1 := by
  have hs : HasSubst hH := HasSubst.of_constantCoeff_zero' constantCoeff_hH
  have : HasUniqueDiv ℝ := .of_module_rat ℝ
  have hE' : d⁄dX ((exp ℝ).subst hH) = (exp ℝ).subst hH * d⁄dX hH := by
    rw [derivative_subst hs, derivative_exp]
  have h2 : d⁄dX ((1 - X : ℝ⟦X⟧) ^ 2) = -2 * (1 - X) := by
    rw [Derivation.leibniz_pow, map_sub, derivative_X, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  apply derivative.ext
  · rw [Derivation.leibniz, hE', h2, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
    linear_combination ((exp ℝ).subst hH * (1 - X)) * derivative_hH_mul
  · rw [map_mul, map_pow, map_sub, map_one, constantCoeff_X, sub_zero, one_pow, mul_one,
      constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero constantCoeff_hH,
      constantCoeff_exp, map_one]

/-! ## Substitution of a series without constant term -/

variable {a : CZ}

theorem hasSubst_of (ha : constantCoeff a = 0) : HasSubst a :=
  HasSubst.of_constantCoeff_zero' ha

/-- `hE(a) (1 - a)^2 = 1`. -/
theorem hE_subst_mul (ha : constantCoeff a = 0) : hE.subst a * (1 - a) ^ 2 = 1 := by
  have h := congrArg (substAlgHom (hasSubst_of ha)) one_sub_X_sq_mul_hE
  rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
  rw [mul_comm]
  exact h

/-- `exp(hH(a)) (1 - a)^2 = 1`. -/
theorem exp_hH_subst_mul (ha : constantCoeff a = 0) :
    (exp ℝ).subst (hH.subst a) * (1 - a) ^ 2 = 1 := by
  have hs := hasSubst_of ha
  have hH' : HasSubst hH := HasSubst.of_constantCoeff_zero' constantCoeff_hH
  rw [← subst_comp_subst_apply hH' hs]
  have h := congrArg (substAlgHom hs) exp_subst_hH_mul
  rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
  exact h

/-- `exp(hH(a)) = hE(a)`. -/
theorem exp_hH_subst (ha : constantCoeff a = 0) : (exp ℝ).subst (hH.subst a) = hE.subst a := by
  have h1 := exp_hH_subst_mul ha
  have h2 := hE_subst_mul ha
  calc (exp ℝ).subst (hH.subst a)
      = (exp ℝ).subst (hH.subst a) * ((1 - a) ^ 2 * hE.subst a) := by
        rw [mul_comm ((1 - a) ^ 2), h2, mul_one]
    _ = ((exp ℝ).subst (hH.subst a) * (1 - a) ^ 2) * hE.subst a := by ring
    _ = hE.subst a := by rw [h1, one_mul]

/-- `D (hH(a)) (1 - a) = 2 D a`. -/
theorem derivPS_hH_subst (ha : constantCoeff a = 0) :
    DZ (hH.subst a) * (1 - a) = 2 * DZ a := by
  rw [DZ, derivPS_subst DM ha hH]
  have h := congrArg (substAlgHom (hasSubst_of ha)) derivative_hH_mul
  rw [map_mul, map_sub, map_one, substAlgHom_X, map_ofNat, coe_substAlgHom] at h
  calc (d⁄dX hH).subst a * derivPS DM a * (1 - a)
      = ((d⁄dX hH).subst a * (1 - a)) * derivPS DM a := by ring
    _ = 2 * derivPS DM a := by rw [h]

end Separatrix.Borel
