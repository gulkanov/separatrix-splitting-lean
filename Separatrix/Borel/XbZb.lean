module

public import Separatrix.Borel.FamBridge

/-!
# The functions `X_b`, `Z_b` of (12.8) as series in `|μ|`

The paper checks the identities (12.9)

  `Z_b = s * exp_* X_b`,   `s² X_b = 2 (Z_b - s) + 4 λ² Z_b * Z_b`

through the Laplace transform. Here they are proved in the convolution algebra of Steps 2-4, as
Lemma 12.1 was. The variable `z` of the ring `CZ` stands for `|μ| = 2√2 λ`, so `λ² = z²/8`, and

  `X_b = -log_*(δ - λ² s) = Σ_{m ≥ 1} (λ² s)^{*m} / m`,   `Z_b = s * (δ - λ² s)^{-1}`.

The Laplace transforms of these series are `-log(1 - λ²/ξ²)` and `(ξ² - λ²)^{-1}`, the functions
`ℒ X_b`, `ℒ Z_b` of the paper. The identities (12.9) then hold in every order in `|μ|`; this is
the form in which the proof of Lemma 12.4 uses them.

* `hL`, `hG`: the series `-log(1 - X)` and `(1 - X)^{-1}` with real coefficients;
  `exp_subst_hL_mul`: `exp(hL) (1 - X) = 1`.
* `wZ = λ² s`, `XbZ`, `ZbZ`: the series `X_b`, `Z_b` in `CZ`.
* `ZbZ_eq`: `Z_b = s * exp_* X_b`; `two_DZ_DZ_XbZ`: `2 D² X_b = 4 (Z_b - s) + z² Z_b * Z_b`. In the
  mode `0` the derivation `D` is the multiplication by `-s`, so `D² X_b = s² X_b`.
* `wZ_pow`, `e1Z_mul_wZ_pow`: the coefficients. The coefficient of `|μ|^{2m+2}` in `X_b` is
  `s^{2m+1} / (8^{m+1} (m+1) (2m+1)!)`, that of `|μ|^{2m}` in `Z_b` is `s^{2m+1} / (8^m (2m+1)!)`.
* `gr_e1Z_mul_exp_subst`: for a series `F` with nonnegative coefficients and without constant term,
  the graded family of `s * exp_* F` is `ℰ` of the graded family of `F` (the argument of `gr_EZ`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn
open scoped ENNReal

/-! ## Two series with real coefficients -/

/-- `hL = Σ_{m ≥ 1} X^m / m`, the expansion of `-log(1 - X)`. -/
def hL : ℝ⟦X⟧ := mk fun m => if m = 0 then 0 else 1 / (m : ℝ)

/-- `hG = Σ_m X^m`, the expansion of `(1 - X)^{-1}`. -/
def hG : ℝ⟦X⟧ := mk fun _ => 1

theorem coeff_hL (m : ℕ) : coeff m hL = if m = 0 then 0 else 1 / (m : ℝ) := coeff_mk _ _

theorem coeff_hG (m : ℕ) : coeff m hG = 1 := coeff_mk _ _

theorem constantCoeff_hL : constantCoeff hL = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hL]
  simp

theorem hG_mul : hG * (1 - X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_one]
  rcases n with _ | n
  · simp [coeff_hG]
  · simp [coeff_hG, coeff_succ_mul_X]

theorem derivative_hL : d⁄dX hL = hG := by
  ext n
  rw [coeff_derivative, coeff_hL, coeff_hG]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  push_cast
  field_simp

theorem derivative_hG : d⁄dX hG = hE := by
  ext n
  rw [coeff_derivative, coeff_hG, coeff_hE, one_mul]

theorem exp_subst_hL_mul : (exp ℝ).subst hL * (1 - X) = 1 := by
  have hs : HasSubst hL := HasSubst.of_constantCoeff_zero' constantCoeff_hL
  have : HasUniqueDiv ℝ := .of_module_rat ℝ
  have hE' : d⁄dX ((exp ℝ).subst hL) = (exp ℝ).subst hL * d⁄dX hL := by
    rw [derivative_subst hs, derivative_exp]
  apply derivative.ext
  · rw [Derivation.leibniz, hE', derivative_hL, map_sub, derivative_X, Derivation.map_one_eq_zero,
      smul_eq_mul, smul_eq_mul]
    linear_combination ((exp ℝ).subst hL) * hG_mul
  · rw [map_mul, map_sub, map_one, constantCoeff_X, sub_zero, mul_one, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero constantCoeff_hL, constantCoeff_exp, map_one]

/-! ## Constants and derivatives in `CZ` -/

theorem DZ_X : DZ (X : CZ) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_DZ, coeff_X, map_zero]
  split_ifs
  · exact DM.map_one_eq_zero
  · exact dM_zero

theorem DZ_X_pow_two : DZ ((X : CZ) ^ 2) = 0 := by
  rw [Derivation.leibniz_pow, DZ_X, smul_zero, smul_zero]

/-- `s³` on `(0, 1]`, as a constant series. -/
def e3Z : CZ := ιZ (powF 3)

theorem DZ_e2Z : DZ e2Z = -e3Z := by
  rw [e2Z, DZ_ιZ, mulLin_zero_powF, ιZ_neg]
  rfl

theorem powF_one_mul_powF_one : (6 : ℝ) • (powF 1 * powF 1) = powF 3 := by
  rw [powF_mul_powF, smul_smul]
  norm_num [Poly.beta]

theorem powF_two_mul_powF_two : powF 2 * powF 2 = (4 : ℝ) • (powF 1 * powF 1 * powF 1) := by
  rw [powF_mul_powF, powF_mul_powF, smul_mul_assoc, powF_mul_powF, smul_smul, smul_smul]
  norm_num [Poly.beta]

theorem e2Z_mul_e2Z : e2Z * e2Z = 4 * (e1Z * e1Z * e1Z) := by
  rw [e2Z, e1Z, ← ιZ_mul, ← ιZ_mul, ← ιZ_mul, powF_two_mul_powF_two, ιZ_smul, Algebra.smul_def,
    map_ofNat]

theorem e3Z_eq : e3Z = 6 * (e1Z * e1Z) := by
  rw [e3Z, e1Z, ← ιZ_mul, ← powF_one_mul_powF_one, ιZ_smul, Algebra.smul_def, map_ofNat]

/-- The constant `1/8`. -/
def κZ : CZ := algebraMap ℝ CZ (1 / 8)

theorem eight_mul_κZ : (8 : CZ) * κZ = 1 := by
  rw [κZ, ← map_ofNat (algebraMap ℝ CZ) 8, ← map_mul]
  norm_num

theorem DZ_κZ : DZ κZ = 0 := Derivation.map_algebraMap _ _

/-- `λ² s`, with `λ² = z²/8`: the variable `z` of `CZ` stands for `|μ| = 2√2 λ`. -/
def wZ : CZ := κZ * X ^ 2 * e1Z

theorem constantCoeff_wZ : constantCoeff wZ = 0 := by
  rw [wZ, map_mul, map_mul, map_pow, constantCoeff_X]
  simp

theorem DZ_wZ : DZ wZ = -(κZ * X ^ 2 * e2Z) := by
  rw [wZ, Derivation.leibniz, Derivation.leibniz, DZ_X_pow_two, DZ_κZ, DZ_e1Z]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem DZ_DZ_wZ : DZ (DZ wZ) = κZ * X ^ 2 * e3Z := by
  rw [DZ_wZ, map_neg, Derivation.leibniz, Derivation.leibniz, DZ_X_pow_two, DZ_κZ, DZ_e2Z]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-! ## The series `X_b` and `Z_b` and the identities (12.9) -/

/-- `X_b = -log_*(δ - λ² s) = Σ_{m ≥ 1} (λ² s)^{*m} / m`. -/
def XbZ : CZ := hL.subst wZ

/-- `(δ - λ² s)^{-1} = Σ_m (λ² s)^{*m}`. -/
def GZ : CZ := hG.subst wZ

/-- `Z_b = s * (δ - λ² s)^{-1}`. -/
def ZbZ : CZ := e1Z * GZ

theorem GZ_mul : GZ * (1 - wZ) = 1 := by
  have h := congrArg (substAlgHom (hasSubst_of constantCoeff_wZ)) hG_mul
  rw [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
  exact h

theorem exp_XbZ : (exp ℝ).subst XbZ = GZ := by
  have hs := hasSubst_of constantCoeff_wZ
  have hL' : HasSubst hL := HasSubst.of_constantCoeff_zero' constantCoeff_hL
  have h1 : (exp ℝ).subst XbZ * (1 - wZ) = 1 := by
    rw [XbZ, ← subst_comp_subst_apply hL' hs]
    have h := congrArg (substAlgHom hs) exp_subst_hL_mul
    rw [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
    exact h
  calc (exp ℝ).subst XbZ = (exp ℝ).subst XbZ * (GZ * (1 - wZ)) := by rw [GZ_mul, mul_one]
    _ = ((exp ℝ).subst XbZ * (1 - wZ)) * GZ := by ring
    _ = GZ := by rw [h1, one_mul]

/-- **(12.9), first identity**, for the series in `|μ|`: `Z_b = s * exp_* X_b`. -/
theorem ZbZ_eq : ZbZ = e1Z * (exp ℝ).subst XbZ := by
  rw [ZbZ, exp_XbZ]

theorem hE_subst_wZ : hE.subst wZ = GZ * GZ := by
  have h2 := hE_subst_mul constantCoeff_wZ
  have h1 := GZ_mul
  linear_combination GZ ^ 2 * h2 - (hE.subst wZ * (1 + GZ * (1 - wZ))) * h1

theorem DZ_XbZ : DZ XbZ = GZ * DZ wZ := by
  rw [XbZ, DZ, derivPS_subst DM constantCoeff_wZ, derivative_hL]
  rfl

theorem DZ_GZ : DZ GZ = GZ * GZ * DZ wZ := by
  rw [GZ, DZ, derivPS_subst DM constantCoeff_wZ, derivative_hG, hE_subst_wZ]
  rfl

/-- **(12.9), second identity**, for the series in `|μ|`: `2 D² X_b = 4 (Z_b - s) + z² Z_b * Z_b`.
In the mode `0` the derivation `D` is the multiplication by `-s`, so `D² X_b = s² X_b`; and
`z²/2 = 4 λ²`. -/
theorem two_DZ_DZ_XbZ : 2 * DZ (DZ XbZ) = 4 * (ZbZ - e1Z) + X ^ 2 * ZbZ * ZbZ := by
  have hD2 : DZ (DZ XbZ) = GZ * DZ (DZ wZ) + DZ wZ * (GZ * GZ * DZ wZ) := by
    rw [DZ_XbZ, Derivation.leibniz, DZ_GZ, smul_eq_mul, smul_eq_mul]
  have hG1 : GZ * (1 - κZ * X ^ 2 * e1Z) = 1 := GZ_mul
  rw [hD2, ZbZ, DZ_DZ_wZ, DZ_wZ]
  linear_combination (2 * GZ ^ 2 * κZ ^ 2 * X ^ 4) * e2Z_mul_e2Z + (2 * GZ * κZ * X ^ 2) * e3Z_eq
    + (-4 * e1Z - GZ * X ^ 2 * e1Z ^ 2) * hG1
    + (GZ ^ 2 * κZ * X ^ 4 * e1Z ^ 3 + GZ * X ^ 2 * e1Z ^ 2) * eight_mul_κZ

/-! ## The coefficients -/

theorem coeff_coeff_X_pow_mul_ιZ (n j : ℕ) (k : ℤ) (F : ConvFn) :
    (coeff j ((X : CZ) ^ n * ιZ F)).coeff k = if j = n ∧ k = 0 then (F : CU) else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : n ≤ j
  · have e : (j - n = 0 ∧ k = 0) ↔ (j = n ∧ k = 0) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    simp only [h, ↓reduceIte, coeff_coeff_ιZ, e]
  · have e : ¬(j = n ∧ k = 0) := fun h' => h (by omega)
    simp [h, e]

theorem posZ_X_pow_mul_ιZ (n : ℕ) {F : ConvFn} (hF : ∀ s, 0 ≤ F s) :
    PosZ ((X : CZ) ^ n * ιZ F) := by
  refine ⟨fun j k => ?_, fun j k s => ?_⟩
  · rw [coeff_coeff_X_pow_mul_ιZ]
    split_ifs <;> simp
  · rw [coeff_coeff_X_pow_mul_ιZ]
    split_ifs
    · exact hF s
    · simp

theorem gr_X_pow_mul_ιZ (n j : ℕ) (k : ℤ) (F : ConvFn) (s : ℝ) :
    gr ((X : CZ) ^ n * ιZ F) j k s = if j = n ∧ k = 0 then ENNReal.ofReal (F s) else 0 := by
  simp only [gr, coeff_coeff_X_pow_mul_ιZ]
  split_ifs <;> simp

theorem nonneg_smul_powF {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (s : ℝ) : 0 ≤ (c • powF n) s := by
  rw [ConvFn.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (powF_nonneg n s)

/-- `s^{*(m+1)} = s^{2m+1} / (2m+1)!`. -/
theorem e1Z_pow (m : ℕ) :
    e1Z ^ (m + 1) = ιZ (((1 : ℝ) / (2 * m + 1).factorial) • powF (2 * m + 1)) := by
  induction m with
  | zero => simp [e1Z]
  | succ m ih =>
    rw [pow_succ, ih, e1Z, ← ιZ_mul, smul_mul_assoc, powF_mul_powF, smul_smul]
    have hidx : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by ring
    rw [hidx]
    congr 2
    have h1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * (m + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast [Poly.beta, Nat.factorial_one]
    rw [hidx]
    field_simp

theorem κZ_pow_mul_ιZ (m : ℕ) (F : ConvFn) : κZ ^ m * ιZ F = ιZ (((1 : ℝ) / 8) ^ m • F) := by
  rw [ιZ_smul, κZ, ← map_pow, Algebra.smul_def]

/-- `(λ² s)^{*(m+1)} = z^{2m+2} s^{2m+1} / (8^{m+1} (2m+1)!)`. -/
theorem wZ_pow (m : ℕ) :
    wZ ^ (m + 1) = X ^ (2 * (m + 1))
      * ιZ ((((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial) • powF (2 * m + 1)) := by
  have h : wZ ^ (m + 1) = X ^ (2 * (m + 1)) * (κZ ^ (m + 1) * e1Z ^ (m + 1)) := by
    rw [wZ, mul_pow, mul_pow, ← pow_mul]
    ring
  rw [h, e1Z_pow, κZ_pow_mul_ιZ, smul_smul, mul_one_div]

/-- `s * (λ² s)^{*m} = z^{2m} s^{2m+1} / (8^m (2m+1)!)`. -/
theorem e1Z_mul_wZ_pow (m : ℕ) :
    e1Z * wZ ^ m = X ^ (2 * m)
      * ιZ ((((1 : ℝ) / 8) ^ m / (2 * m + 1).factorial) • powF (2 * m + 1)) := by
  have h : e1Z * wZ ^ m = X ^ (2 * m) * (κZ ^ m * e1Z ^ (m + 1)) := by
    rw [wZ, mul_pow, mul_pow, ← pow_mul, pow_succ]
    ring
  rw [h, e1Z_pow, κZ_pow_mul_ιZ, smul_smul, mul_one_div]

theorem coeff_XbZ (j : ℕ) :
    coeff j XbZ = ∑ m ∈ Finset.range j, ((1 : ℝ) / ((m : ℝ) + 1)) • coeff j (wZ ^ (m + 1)) := by
  rw [XbZ, coeff_subst_range hL constantCoeff_wZ, Finset.sum_range_succ']
  simp only [coeff_hL, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, zero_smul,
    add_zero]

theorem constantCoeff_XbZ : constantCoeff XbZ = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_XbZ, Finset.range_zero, Finset.sum_empty]

theorem coeff_ZbZ (j : ℕ) :
    coeff j ZbZ = ∑ m ∈ Finset.range (j + 1), (1 : ℝ) • coeff j (e1Z * wZ ^ m) := by
  have hC : ∀ F : CZ, e1Z * F = C (AddMonoidAlgebra.single 0 ((powF 1 : ConvFn) : CU)) * F :=
    fun F => rfl
  rw [ZbZ, GZ, hC, coeff_C_mul, coeff_subst_range _ constantCoeff_wZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, ← coeff_C_mul, ← hC, coeff_hG]

theorem posZ_wZ_pow (m : ℕ) : PosZ (wZ ^ (m + 1)) := by
  rw [wZ_pow]
  exact posZ_X_pow_mul_ιZ _ (nonneg_smul_powF (by positivity) _)

theorem posZ_e1Z_mul_wZ_pow (m : ℕ) : PosZ (e1Z * wZ ^ m) := by
  rw [e1Z_mul_wZ_pow]
  exact posZ_X_pow_mul_ιZ _ (nonneg_smul_powF (by positivity) _)

theorem posZ_XbZ : PosZ XbZ :=
  PosZ.of_coeff (fun j => Finset.range j) (fun _ m => (1 : ℝ) / ((m : ℝ) + 1))
    (fun m => wZ ^ (m + 1)) (fun _ m => by positivity) posZ_wZ_pow coeff_XbZ

theorem posZ_ZbZ : PosZ ZbZ :=
  PosZ.of_coeff (fun j => Finset.range (j + 1)) (fun _ _ => (1 : ℝ)) (fun m => e1Z * wZ ^ m)
    (fun _ _ => zero_le_one) posZ_e1Z_mul_wZ_pow coeff_ZbZ

/-- The coefficients of `X_b`: only the orders `2(m+1)` in the mode `0`. -/
theorem gr_XbZ (j : ℕ) (k : ℤ) (s : ℝ) :
    gr XbZ j k s = ∑ m ∈ Finset.range j, ENNReal.ofReal (1 / ((m : ℝ) + 1)) *
      (if j = 2 * (m + 1) ∧ k = 0 then ENNReal.ofReal
        ((((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial) * powF (2 * m + 1) s) else 0) := by
  rw [gr_of_coeff (fun j => Finset.range j) (fun _ m => (1 : ℝ) / ((m : ℝ) + 1))
    (fun m => wZ ^ (m + 1)) (fun _ m => by positivity) posZ_wZ_pow coeff_XbZ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wZ_pow, gr_X_pow_mul_ιZ, ConvFn.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The coefficients of `Z_b`: only the orders `2m` in the mode `0`. -/
theorem gr_ZbZ (j : ℕ) (k : ℤ) (s : ℝ) :
    gr ZbZ j k s = ∑ m ∈ Finset.range (j + 1), ENNReal.ofReal 1 *
      (if j = 2 * m ∧ k = 0 then ENNReal.ofReal
        ((((1 : ℝ) / 8) ^ m / (2 * m + 1).factorial) * powF (2 * m + 1) s) else 0) := by
  rw [gr_of_coeff (fun j => Finset.range (j + 1)) (fun _ _ => (1 : ℝ)) (fun m => e1Z * wZ ^ m)
    (fun _ _ => zero_le_one) posZ_e1Z_mul_wZ_pow coeff_ZbZ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [e1Z_mul_wZ_pow, gr_X_pow_mul_ιZ, ConvFn.coe_smul, Pi.smul_apply, smul_eq_mul]

theorem gr_XbZ_of_ne {j : ℕ} {k : ℤ} (h : ∀ m, ¬(j = 2 * (m + 1) ∧ k = 0)) (s : ℝ) :
    gr XbZ j k s = 0 := by
  rw [gr_XbZ]
  exact Finset.sum_eq_zero fun m _ => by simp [h m]

theorem gr_XbZ_two_mul (m : ℕ) (s : ℝ) :
    gr XbZ (2 * (m + 1)) 0 s = ENNReal.ofReal (1 / ((m : ℝ) + 1)) *
      ENNReal.ofReal ((((1 : ℝ) / 8) ^ (m + 1) / (2 * m + 1).factorial) * powF (2 * m + 1) s) := by
  rw [gr_XbZ, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hm
    exact absurd (Finset.mem_range.mpr (by omega)) hm

theorem gr_ZbZ_of_ne {j : ℕ} {k : ℤ} (h : ∀ m, ¬(j = 2 * m ∧ k = 0)) (s : ℝ) :
    gr ZbZ j k s = 0 := by
  rw [gr_ZbZ]
  exact Finset.sum_eq_zero fun m _ => by simp [h m]

theorem gr_ZbZ_two_mul (m : ℕ) (s : ℝ) :
    gr ZbZ (2 * m) 0 s =
      ENNReal.ofReal ((((1 : ℝ) / 8) ^ m / (2 * m + 1).factorial) * powF (2 * m + 1) s) := by
  rw [gr_ZbZ, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hm
    exact absurd (Finset.mem_range.mpr (by omega)) hm

/-! ## The identities (12.9) for the graded families -/

theorem coeff_e1Z_mul_exp_subst {F : CZ} (hF0 : constantCoeff F = 0) (j : ℕ) :
    coeff j (e1Z * (exp ℝ).subst F) = ∑ r ∈ Finset.range (j + 1),
      ((1 : ℝ) / r.factorial) • coeff j (e1Z * F ^ r) := by
  have hC : ∀ G : CZ, e1Z * G = C (AddMonoidAlgebra.single 0 ((powF 1 : ConvFn) : CU)) * G :=
    fun G => rfl
  rw [hC, coeff_C_mul, coeff_subst_range _ hF0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, ← coeff_C_mul, ← hC, coeff_exp]
  congr 1
  simp

theorem posZ_e1Z_mul_pow {F : CZ} (hF : PosZ F) (r : ℕ) : PosZ (e1Z * F ^ r) := by
  induction r with
  | zero => rw [pow_zero, mul_one]; exact posZ_e1Z
  | succ r ih => rw [pow_succ, ← mul_assoc]; exact ih.mul hF

theorem gr_e1Z_mul_pow {F : CZ} (hF : PosZ F) (r : ℕ) : gr (e1Z * F ^ r) = sPowG (gr F) r := by
  induction r with
  | zero => rw [pow_zero, mul_one, gr_e1Z]; rfl
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, gr_mul (posZ_e1Z_mul_pow hF r) hF, ih]
    rfl

theorem gr_e1Z_mul_pow_eq_zero {F : CZ} (hF0 : constantCoeff F = 0) {j r : ℕ} (hjr : j < r)
    (k : ℤ) (s : ℝ) : gr (e1Z * F ^ r) j k s = 0 := by
  have hC : e1Z * F ^ r = C (AddMonoidAlgebra.single 0 ((powF 1 : ConvFn) : CU)) * F ^ r := rfl
  simp [gr, hC, coeff_C_mul, coeff_pow_eq_zero hF0 hjr]

/-- For a series `F` with nonnegative coefficients and without constant term, the graded family
of `s * exp_* F` is `ℰ` of the graded family of `F`. -/
theorem gr_e1Z_mul_exp_subst {F : CZ} (hF : PosZ F) (hF0 : constantCoeff F = 0) :
    gr (e1Z * (exp ℝ).subst F) = calEG (gr F) := by
  funext j k s
  rw [gr_of_coeff (fun j => Finset.range (j + 1)) (fun _ r => (1 : ℝ) / r.factorial)
    (fun r => e1Z * F ^ r) (fun _ r => by positivity) (posZ_e1Z_mul_pow hF)
    (coeff_e1Z_mul_exp_subst hF0), calEG, tsum_eq_sum (s := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [gr_e1Z_mul_pow hF, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  · intro r hr
    rw [Finset.mem_range, not_lt] at hr
    rw [← gr_e1Z_mul_pow hF, gr_e1Z_mul_pow_eq_zero hF0 (by omega), mul_zero]

/-- **(12.9), first identity, for the graded families**: `Z_b = s * exp_* X_b` in every order
in `|μ|`. -/
theorem calEG_gr_XbZ : calEG (gr XbZ) = gr ZbZ := by
  rw [← gr_e1Z_mul_exp_subst posZ_XbZ constantCoeff_XbZ, ← ZbZ_eq]

theorem snd_coeff_DZ_DZ (F : CZ) (j : ℕ) (s : ℝ) :
    ((coeff j (DZ (DZ F))).coeff 0).snd s = s ^ 2 * ((coeff j F).coeff 0).snd s := by
  rw [coeff_DZ, coeff_dM, snd_dU, coeff_DZ, coeff_dM, snd_dU, mulLin_apply, mulLin_apply]
  push_cast
  ring

/-- The second identity (12.9) in the order `j`, for the real coefficient functions. -/
theorem real_XbZ_eq (j : ℕ) (s : ℝ) :
    s ^ 2 * ((coeff j XbZ).coeff 0).snd s
      = 2 * (((coeff j ZbZ).coeff 0).snd s - ((coeff j e1Z).coeff 0).snd s)
        + (if 2 ≤ j then ((coeff (j - 2) (ZbZ * ZbZ)).coeff 0).snd s / 2 else 0) := by
  have h0 : (2 : ℝ) • DZ (DZ XbZ) = (4 : ℝ) • (ZbZ - e1Z) + X ^ 2 * (ZbZ * ZbZ) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat, two_DZ_DZ_XbZ, mul_assoc]
  have h := congrArg (fun F : CZ => ((coeff j F).coeff 0).snd s) h0
  simp only [coeff_smul, map_add, map_sub, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.sub_apply, Unitization.snd_smul, Unitization.snd_add, snd_sub',
    ConvFn.coe_smul, ConvFn.coe_add, ConvFn.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, snd_coeff_DZ_DZ, coeff_X_pow_mul'] at h
  by_cases hj : 2 ≤ j
  · simp only [hj, ↓reduceIte] at h ⊢
    linarith
  · simp only [hj, ↓reduceIte] at h ⊢
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      Unitization.snd_zero, ConvFn.coe_zero, add_zero] at h
    linarith

/-- **(12.9), second identity, for the graded families**: in every order `j` in `|μ|`,
`s² X_{b,j} = 2 (Z_{b,j} - s [j = 0]) + ½ Σ_{i + i' = j - 2} Z_{b,i} * Z_{b,i'}`. -/
theorem gr_XbZ_eq (j : ℕ) (s : ℝ) :
    ENNReal.ofReal (s ^ 2) * gr XbZ j 0 s
      = 2 * calEplusG (gr XbZ) j 0 s
        + (if 2 ≤ j then 2⁻¹ * gmul (gr ZbZ) (gr ZbZ) (j - 2) 0 s else 0) := by
  set z := ((coeff j ZbZ).coeff 0).snd s
  set e := ((coeff j e1Z).coeff 0).snd s
  have he0 : 0 ≤ e := posZ_e1Z.2 j 0 s
  have h1 := calEG_eq (gr XbZ) j 0 s
  rw [calEG_gr_XbZ, ← gr_e1Z] at h1
  have hze : e ≤ z := by
    have : ENNReal.ofReal e ≤ ENNReal.ofReal z := by
      change gr e1Z j 0 s ≤ gr ZbZ j 0 s
      rw [h1]
      exact le_self_add
    exact (ENNReal.ofReal_le_ofReal_iff (posZ_ZbZ.2 j 0 s)).mp this
  have hplus : calEplusG (gr XbZ) j 0 s = ENNReal.ofReal (z - e) := by
    rw [ENNReal.ofReal_sub _ he0]
    change calEplusG (gr XbZ) j 0 s = gr ZbZ j 0 s - gr e1Z j 0 s
    have hne : gr e1Z j 0 s ≠ ∞ := ENNReal.ofReal_ne_top
    rw [h1, ENNReal.add_sub_cancel_left hne]
  have hzz : ∀ i, 0 ≤ ((coeff i (ZbZ * ZbZ)).coeff 0).snd s :=
    fun i => (posZ_ZbZ.mul posZ_ZbZ).2 i 0 s
  rw [hplus, gr, ← ENNReal.ofReal_mul (sq_nonneg s), real_XbZ_eq]
  by_cases hj : 2 ≤ j
  · simp only [hj, ↓reduceIte]
    rw [ENNReal.ofReal_add (by linarith) (by linarith [hzz (j - 2)]),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← gr_mul posZ_ZbZ posZ_ZbZ, gr,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
    ring
  · simp only [hj, ↓reduceIte, add_zero]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end Separatrix.Borel
