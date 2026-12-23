module

public import Separatrix.Borel.Lift

/-!
# Lemma 12.1 in the ring `CZ`

* `ιZ F`: a function on `(0, 1]` as a constant series in the mode `0`; `e1Z`, `e2Z` are `s`, `s²`
  (`e0Z` is `1`). The Beta integral gives `e₀ e₀ = e₁`, `2 e₀ e₁ = e₂`, `e₀ e₂ = 2 e₁ e₁`, and
  `D e₀ = -e₁`, `D e₁ = -e₂`.
* `aZ M = 1 * Ŷ`, `HZ M = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^ℓ / ℓ` (the series `Ĥ` of (12.2)) and
  `EZ M = s * Σ_{r ≥ 0} (r + 1) (1 * Ŷ)^r` (the series `Ê`; `EZ_apply` in `EhatBridge.lean`
  shows that its coefficients are the functions (1.11)).
* `lemma_12_1_a_CZ`: `Ê = s * exp_*(Ĥ)`, the first identity (12.3).
* `lemma_12_1_b_CZ`: `D²Ĥ = 2 Ê + 2 z M Ê - 2 s`; in the mode `n` and the order `j ≥ 1` this is
  the second identity (12.3),
  `(n - s)² Ĥ^{[n]}_{(j)} = 2 Ê^{[n]}_{(j)} + Ê^{[n-2]}_{(j-1)} + Ê^{[n+2]}_{(j-1)}`,
  for `M = cos 2θ`.

The proof of the second identity is the following computation:
with `u = δ - 1 * Ŷ` (in Lean `1 - aZ M`), `D Ĥ · u = 2 D(1 * Ŷ)`, `Ê = s u⁻²` and the
integrated equation `D²Ŷ = z M e₀ + e₀ (2 DŶ + Q̂)`, `Q̂ = Ŷ D²Ŷ - (DŶ)²`, where `e₀` is the
function `1` on `(0, 1]`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

/-! ## Functions of `s` as constants in `CZ` -/

/-- A function on `(0, 1]` as a constant series in the mode `0`. -/
def ιZ (F : ConvFn) : CZ := C (AddMonoidAlgebra.single 0 (F : CU))

theorem ιZ_add (F G : ConvFn) : ιZ (F + G) = ιZ F + ιZ G := by
  rw [ιZ, ιZ, ιZ, Unitization.inr_add, AddMonoidAlgebra.single_add, map_add]

theorem ιZ_mul (F G : ConvFn) : ιZ (F * G) = ιZ F * ιZ G := by
  rw [ιZ, ιZ, ιZ, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, Unitization.inr_mul]

theorem ιZ_neg (F : ConvFn) : ιZ (-F) = -ιZ F := by
  rw [ιZ, ιZ, Unitization.inr_neg, AddMonoidAlgebra.single_neg, map_neg]

theorem e0Z_eq : e0Z = ιZ (powF 0) := rfl

/-- `s` on `(0, 1]`, as a constant series. -/
def e1Z : CZ := ιZ (powF 1)

/-- `s²` on `(0, 1]`, as a constant series. -/
def e2Z : CZ := ιZ (powF 2)

theorem coeff_DZ_C (c : CM) (j : ℕ) : coeff j (DZ (C c)) = coeff j (C (dM c)) := by
  rw [coeff_DZ, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact dM_zero

theorem DZ_C (c : CM) : DZ (C c) = C (dM c) := PowerSeries.ext fun j => coeff_DZ_C c j

theorem DZ_ιZ (F : ConvFn) : DZ (ιZ F) = ιZ (mulLin 0 F) := by
  rw [ιZ, ιZ, DZ_C, dM_single, dU_inr, Int.cast_zero]

theorem mulLin_zero_powF (k : ℕ) : mulLin 0 (powF k) = -powF (k + 1) := by
  rw [mulLin, zero_smul, zero_sub, smulS_powF]

theorem DZ_e0Z : DZ e0Z = -e1Z := by
  rw [e0Z_eq, DZ_ιZ, mulLin_zero_powF, ιZ_neg]
  rfl

theorem DZ_e1Z : DZ e1Z = -e2Z := by
  rw [e1Z, DZ_ιZ, mulLin_zero_powF, ιZ_neg]
  rfl

/-! ## The Beta integral for `1`, `s`, `s²` -/

theorem powF_zero_mul_powF_zero : powF 0 * powF 0 = powF 1 := by
  rw [powF_mul_powF]
  norm_num [Poly.beta]

theorem powF_zero_mul_powF_one : powF 0 * powF 1 + powF 0 * powF 1 = powF 2 := by
  rw [powF_mul_powF, ← add_smul]
  norm_num [Poly.beta]

theorem powF_zero_mul_powF_two : powF 0 * powF 2 = powF 1 * powF 1 + powF 1 * powF 1 := by
  rw [powF_mul_powF, powF_mul_powF, ← add_smul]
  norm_num [Poly.beta]

theorem e0Z_mul_e0Z : e0Z * e0Z = e1Z := by
  rw [e0Z_eq, e1Z, ← ιZ_mul, powF_zero_mul_powF_zero]

theorem two_mul_e0Z_mul_e1Z : 2 * (e0Z * e1Z) = e2Z := by
  rw [two_mul, e0Z_eq, e1Z, e2Z, ← ιZ_mul, ← ιZ_add, powF_zero_mul_powF_one]

theorem e0Z_mul_e2Z : e0Z * e2Z = 2 * (e1Z * e1Z) := by
  rw [two_mul, e0Z_eq, e1Z, e2Z, ← ιZ_mul, ← ιZ_mul, ← ιZ_add, powF_zero_mul_powF_two]

theorem constantCoeff_e0Z_mul (F : CZ) (hF : constantCoeff F = 0) :
    constantCoeff (e0Z * F) = 0 := by
  rw [map_mul, hF, mul_zero]

/-! ## The series `Ĥ` and `Ê` -/

/-- `1 * Ŷ`: the convolution of the series `Ŷ` with the constant `1`. -/
def aZ (M : TrigPoly) : CZ := e0Z * YZ M

theorem constantCoeff_aZ (M : TrigPoly) : constantCoeff (aZ M) = 0 :=
  constantCoeff_e0Z_mul _ (constantCoeff_YZ M)

/-- `Ĥ = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^ℓ / ℓ`, the first formula (12.2). -/
def HZ (M : TrigPoly) : CZ := hH.subst (aZ M)

/-- `Ê = s * Σ_{r ≥ 0} (r + 1) (1 * Ŷ)^r`. Since `s * 1^{*r} = s^{r+1}/(r+1)!`, this is the series
`Σ_r (s^{r+1}/r!) * Ŷ^{*r}` of (1.11). -/
def EZ (M : TrigPoly) : CZ := e1Z * hE.subst (aZ M)

/-- **Lemma 12.1, first identity (12.3)**, in `CZ`: `Ê = s * exp_*(Ĥ)`. -/
theorem lemma_12_1_a_CZ (M : TrigPoly) : EZ M = e1Z * (exp ℝ).subst (HZ M) := by
  rw [EZ, HZ, exp_hH_subst (constantCoeff_aZ M)]

theorem QZ_eq (M : TrigPoly) :
    QZ M = YZ M * DZ (DZ (YZ M)) - DZ (YZ M) * DZ (YZ M) := by
  rw [QZ, mul_comm (DZ (DZ (YZ M))) (YZ M)]
  set A := YZ M * DZ (DZ (YZ M))
  set B := DZ (YZ M) * DZ (YZ M)
  rw [show A - (2 : ℝ) • B + A = (2 : ℝ) • (A - B) by rw [smul_sub, two_smul, two_smul]; abel,
    smul_smul]
  norm_num

/-- **Lemma 12.1, second identity (12.3)**, in `CZ`: `D²Ĥ = 2 Ê + 2 z M Ê - 2 s`. -/
theorem lemma_12_1_b_CZ (M : TrigPoly) (hM0 : M.MeanZero) (hMπ : M.PeriodPi) :
    DZ (DZ (HZ M)) = 2 * EZ M + 2 * (X * C (MZ M) * EZ M) - 2 * e1Z := by
  have ha : constantCoeff (aZ M) = 0 := constantCoeff_aZ M
  have hE2 : hE.subst (aZ M) * (1 - aZ M) ^ 2 = 1 := hE_subst_mul ha
  have hK : DZ (HZ M) * (1 - aZ M) = 2 * DZ (aZ M) := derivPS_hH_subst ha
  -- the derivatives of `a = 1 * Ŷ`
  have hDa : DZ (aZ M) = -(e1Z * YZ M) + e0Z * DZ (YZ M) := by
    rw [aZ, Derivation.leibniz, DZ_e0Z, smul_eq_mul, smul_eq_mul]
    ring
  have hDDa : DZ (DZ (aZ M))
      = e2Z * YZ M - 2 * (e1Z * DZ (YZ M)) + e0Z * DZ (DZ (YZ M)) := by
    rw [hDa, map_add, map_neg, Derivation.leibniz, Derivation.leibniz, DZ_e1Z, DZ_e0Z,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  -- the equation for `Ŷ`
  have hN : DZ (DZ (YZ M)) = X * C (MZ M) * e0Z + e0Z * (2 * DZ (YZ M) + QZ M) := by
    rw [newton_CZ M hM0 hMπ, two_smul, two_mul]
  have hQ := QZ_eq M
  -- the identity `D²a · u + (Da)² = (1 + z M) s - s u²`
  have hstar : DZ (DZ (aZ M)) * (1 - aZ M) + DZ (aZ M) ^ 2
      = (1 + X * C (MZ M)) * e1Z - e1Z * (1 - aZ M) ^ 2 := by
    rw [hDDa, hDa, aZ]
    linear_combination (YZ M ^ 2 * e1Z + X * C (MZ M) + 2 * DZ (YZ M)) * e0Z_mul_e0Z
      - YZ M * two_mul_e0Z_mul_e1Z - YZ M ^ 2 * e0Z_mul_e2Z + e0Z * hN + e0Z * e0Z * hQ
  -- the derivative of `D Ĥ · u = 2 D a`
  have hDK : DZ (DZ (HZ M)) * (1 - aZ M) ^ 2
      = 2 * (DZ (DZ (aZ M)) * (1 - aZ M) + DZ (aZ M) ^ 2) := by
    have h1 := congrArg DZ hK
    have hDu : DZ (1 - aZ M) = -DZ (aZ M) := by
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDu, two_mul, map_add] at h1
    linear_combination (1 - aZ M) * h1 + DZ (aZ M) * hK
  calc DZ (DZ (HZ M))
      = DZ (DZ (HZ M)) * (hE.subst (aZ M) * (1 - aZ M) ^ 2) := by rw [hE2, mul_one]
    _ = (DZ (DZ (HZ M)) * (1 - aZ M) ^ 2) * hE.subst (aZ M) := by ring
    _ = 2 * ((1 + X * C (MZ M)) * e1Z - e1Z * (1 - aZ M) ^ 2) * hE.subst (aZ M) := by
        rw [hDK, hstar]
    _ = 2 * ((1 + X * C (MZ M)) * (e1Z * hE.subst (aZ M)))
        - 2 * e1Z * (hE.subst (aZ M) * (1 - aZ M) ^ 2) := by ring
    _ = 2 * EZ M + 2 * (X * C (MZ M) * EZ M) - 2 * e1Z := by
        rw [hE2, EZ]
        ring

end Separatrix.Borel
