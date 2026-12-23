module

public import Separatrix.Laplace.SeriesE
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The formal solution of equation (1.13), first part: formal series and the Borel transform

The rings in which equation (1.13) of the paper is considered:

* `PS = ℂ⟦w⟧`, `w = 1/ξ`: the formal power series in `1/ξ`; `LS`: the formal Laurent series, the
  field of fractions of `PS`; `xiL = w⁻¹` is the variable `ξ`.
* `TP A`: the finite sums `Σ_n a_n e^{inθ}`, `a_n ∈ A`; `ZS A`: the formal series in `z` with
  coefficients in `TP A`; `cf j n F` is the coefficient of `z^j e^{inθ}`.
* `dPS = -w² d/dw`, `dLS`: the derivation `∂_ξ` on `PS` and on `LS` (`dLS_xiL`: `∂_ξ ξ = 1`; the
  extension to the field of fractions by the quotient rule is `fracD`).
* `sD d = d - i∂_θ`: the operator `𝖣`; on the mode `e^{inθ}` it is `∂_ξ + n` (`cf_sD`).

The formal inverse Borel transform `bInv f = Σ_k f^{(k)}(0) ξ^{-k-1}` of functions analytic at zero:

* `bInv_sub_mul`: multiplication by `a - s` corresponds to `∂_ξ + a`;
* `bInv_eq_X_mul`: multiplication by `ξ` corresponds to `d/ds` and the value at zero;
* `bInv_convA`: the convolution corresponds to the product (from `hasDerivAt_convA`,
  `(f * g)' = f(0) g + f' * g`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.FormalNewton

open Complex Filter Topology Set PowerSeries Separatrix.Borel Separatrix.Laplace Separatrix.Formal
open scoped Real

/-! ## The rings of formal series and the operator `𝖣` -/

/-- The formal power series in `w = 1/ξ`. -/
abbrev PS := PowerSeries ℂ

/-- The finite sums `Σ_n a_n e^{inθ}` with coefficients `a_n` in `A`. -/
abbrev TP (A : Type*) [CommRing A] := AddMonoidAlgebra A ℤ

/-- The formal series in `z` whose coefficients are finite sums `Σ_n a_n e^{inθ}`, `a_n ∈ A`. -/
abbrev ZS (A : Type*) [CommRing A] := PowerSeries (TP A)

section Rings

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The linear maps `φ n` applied to the coefficients `a_n` of `Σ_n a_n e^{inθ}`. -/
def modeMap (φ : ℤ → A →ₗ[ℂ] A) : TP A →ₗ[ℂ] TP A where
  toFun P := P.coeff.sum fun n a => AddMonoidAlgebra.single n (φ n a)
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro n
      rw [map_zero, AddMonoidAlgebra.single_zero]
    · intro n a b
      rw [map_add, AddMonoidAlgebra.single_add]
  map_smul' c P := by
    rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · simp only [map_smul, AddMonoidAlgebra.smul_single]
    · intro n
      rw [map_zero, AddMonoidAlgebra.single_zero]

theorem modeMap_single (φ : ℤ → A →ₗ[ℂ] A) (n : ℤ) (a : A) :
    modeMap φ (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n (φ n a) := by
  change (Finsupp.single n a).sum (fun n a => AddMonoidAlgebra.single n (φ n a)) = _
  rw [Finsupp.sum_single_index (by rw [map_zero, AddMonoidAlgebra.single_zero])]

theorem coeff_modeMap (φ : ℤ → A →ₗ[ℂ] A) (P : TP A) (n : ℤ) :
    (modeMap φ P).coeff n = φ n (P.coeff n) := by
  classical
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add]
  | single m a =>
    rw [modeMap_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [map_zero]

theorem modeMap_mul (φ : ℤ → A →ₗ[ℂ] A)
    (hφ : ∀ m n a b, φ (m + n) (a * b) = a * φ n b + b * φ m a) (P Q : TP A) :
    modeMap φ (P * Q) = P * modeMap φ Q + Q * modeMap φ P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add]
    ring
  | single m a =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Q₁ Q₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂, map_add]
      ring
    | single n b =>
      rw [AddMonoidAlgebra.single_mul_single, modeMap_single, modeMap_single, modeMap_single, hφ,
        AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_comm n m]

/-- `∂_ξ` on the finite sums `Σ_n a_n(ξ) e^{inθ}`: the derivation `d` applied to the
coefficients. -/
def dXi (d : Derivation ℂ A A) : Derivation ℂ (TP A) (TP A) :=
  Derivation.mk' (A := TP A) (M := TP A) (modeMap fun _ => d.toLinearMap) fun P Q => by
    rw [smul_eq_mul, smul_eq_mul]
    exact modeMap_mul _ (fun m n a b => by
      change d (a * b) = a * d b + b * d a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) P Q

variable (A) in
/-- `∂_θ` on the finite sums: `e^{inθ} ↦ in e^{inθ}`. -/
def dTheta : Derivation ℂ (TP A) (TP A) :=
  Derivation.mk' (A := TP A) (M := TP A)
    (modeMap fun n => (I * n : ℂ) • LinearMap.id) fun P Q => by
    rw [smul_eq_mul, smul_eq_mul]
    exact modeMap_mul _ (fun m n a b => by
      change (I * ((m + n : ℤ) : ℂ)) • (a * b) = a * ((I * (n : ℂ)) • b) + b * ((I * (m : ℂ)) • a)
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Int.cast_add, mul_add, map_add]
      ring) P Q

/-- **The operator `𝖣 = ∂_ξ - i∂_θ`** of (1.13) on the formal series in `z`. -/
def sD (d : Derivation ℂ A A) (F : ZS A) : ZS A := calD (dXi d) (dTheta A) F

/-- The coefficient of `z^j e^{inθ}`. -/
def cf (j : ℕ) (n : ℤ) (F : ZS A) : A := (coeff j F).coeff n

omit [Algebra ℂ A] in
theorem cf_ext {F G : ZS A} (h : ∀ j n, cf j n F = cf j n G) : F = G :=
  PowerSeries.ext fun j => AddMonoidAlgebra.ext (Finsupp.ext fun n => h j n)

omit [Algebra ℂ A] in
theorem cf_add (j : ℕ) (n : ℤ) (F G : ZS A) : cf j n (F + G) = cf j n F + cf j n G := by
  unfold cf
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [Algebra ℂ A] in
theorem cf_sub (j : ℕ) (n : ℤ) (F G : ZS A) : cf j n (F - G) = cf j n F - cf j n G := by
  unfold cf
  rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

omit [Algebra ℂ A] in
theorem cf_C_single_mul (a : A) (j : ℕ) (n : ℤ) (F : ZS A) :
    cf j n (C (AddMonoidAlgebra.single 0 a) * F) = a * cf j n F := by
  unfold cf
  rw [coeff_C_mul, AddMonoidAlgebra.coeff_single_zero_mul]

/-- **On the mode `e^{inθ}` the operator `𝖣` is `∂_ξ + n`.** -/
theorem cf_sD (d : Derivation ℂ A A) (F : ZS A) (j : ℕ) (n : ℤ) :
    cf j n (sD d F) = d (cf j n F) + (n : ℂ) • cf j n F := by
  unfold sD calD
  rw [cf_sub]
  have h1 : cf j n (liftD (dXi d) F) = d (cf j n F) := by
    unfold cf
    rw [coeff_liftD]
    exact coeff_modeMap (fun _ => d.toLinearMap) _ n
  have h2 : cf j n (C (algebraMap ℂ (TP A) I) * liftD (dTheta A) F)
      = (I * (I * n : ℂ)) • cf j n F := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, cf_C_single_mul]
    unfold cf
    rw [coeff_liftD]
    have h3 : (dTheta A (coeff j F)).coeff n = (I * n : ℂ) • (coeff j F).coeff n :=
      coeff_modeMap (fun n => (I * n : ℂ) • LinearMap.id) _ n
    rw [h3, ← smul_eq_mul (a := algebraMap ℂ A I), algebraMap_smul, smul_smul]
  rw [h1, h2, ← mul_assoc, I_mul_I, neg_one_mul, neg_smul, sub_neg_eq_add]

/-- The background `M(θ) = Σ_n M̂_n e^{inθ}`. -/
def mT (A : Type*) [CommRing A] [Algebra ℂ A] (M : TrigPoly) : TP A :=
  ∑ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg,
    AddMonoidAlgebra.single n (algebraMap ℂ A (M.coeff n : ℂ))

theorem coeff_mT (M : TrigPoly) (n : ℤ) : (mT A M).coeff n = algebraMap ℂ A (M.coeff n : ℂ) := by
  classical
  unfold mT
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h' : (M.deg : ℤ) < |n| := by
      rw [Finset.mem_Icc] at h
      rcases le_or_gt 0 n with hn | hn
      · rw [abs_of_nonneg hn]
        omega
      · rw [abs_of_neg hn]
        omega
    rw [M.coeff_eq_zero n h', ofReal_zero, map_zero]

end Rings

/-! ## The derivation `∂_ξ` on the series in `1/ξ` and on the Laurent series -/

/-- **`∂_ξ = -w² d/dw`** on the power series in `w = 1/ξ`: `∂_ξ ξ^{-k} = -k ξ^{-k-1}`. -/
def dPS : Derivation ℂ PS PS := (-(X : PS) ^ 2) • derivative

theorem dPS_apply (a : PS) : dPS a = -(X ^ 2 * derivative a) := by
  unfold dPS
  rw [smul_apply, smul_eq_mul, neg_mul]

theorem dPS_X : dPS (X : PS) = -X ^ 2 := by
  rw [dPS_apply, derivative_X, mul_one]

/-- `[ξ^{-k-1}] ∂_ξ a = -k [ξ^{-k}] a`. -/
theorem coeff_succ_dPS (a : PS) (k : ℕ) : coeff (k + 1) (dPS a) = -(k : ℂ) * coeff k a := by
  rw [dPS_apply, map_neg]
  rcases k with _ | k
  · rw [zero_add, coeff_X_pow_mul']
    simp
  · rw [show k + 1 + 1 = k + 2 by ring, coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

theorem coeff_zero_dPS (a : PS) : coeff 0 (dPS a) = 0 := by
  rw [dPS_apply, map_neg, coeff_X_pow_mul']
  simp

section Frac

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]

/-- The quotient rule: the value at `n/d` of the extension of a derivation to the field of
fractions. -/
def quotD (D : Derivation ℂ R R) (n d : R) : FractionRing R :=
  (algebraMap R (FractionRing R) (D n) * algebraMap R (FractionRing R) d
    - algebraMap R (FractionRing R) n * algebraMap R (FractionRing R) (D d))
      / algebraMap R (FractionRing R) d ^ 2

omit [IsDomain R] [Algebra ℂ R] in
theorem algebraMap_ne {d : R} (hd : d ≠ 0) : algebraMap R (FractionRing R) d ≠ 0 := by
  intro h
  exact hd (IsFractionRing.injective R (FractionRing R) (by rw [h, map_zero]))

/-- The quotient rule does not depend on the representation of the fraction. -/
theorem quotD_congr (D : Derivation ℂ R R) {n d n' d' : R} (hd : d ≠ 0) (hd' : d' ≠ 0)
    (h : algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d
      = algebraMap R (FractionRing R) n' / algebraMap R (FractionRing R) d') :
    quotD D n d = quotD D n' d' := by
  have h1 := algebraMap_ne hd
  have h2 := algebraMap_ne hd'
  rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul] at h
  have h3 : n * d' = n' * d := IsFractionRing.injective R (FractionRing R) h
  have h4 := congrArg (fun r => algebraMap R (FractionRing R) (D r)) h3
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at h4
  have h5 := congrArg (algebraMap R (FractionRing R)) h3
  rw [map_mul, map_mul] at h5
  unfold quotD
  rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)]
  linear_combination (algebraMap R (FractionRing R) d * algebraMap R (FractionRing R) d') * h4
    - (algebraMap R (FractionRing R) (D d) * algebraMap R (FractionRing R) d'
      + algebraMap R (FractionRing R) d * algebraMap R (FractionRing R) (D d')) * h5

omit [Algebra ℂ R] in
theorem exists_frac (a : FractionRing R) : ∃ p : R × R, p.2 ≠ 0 ∧
    a = algebraMap R (FractionRing R) p.1 / algebraMap R (FractionRing R) p.2 := by
  obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective (A := R) a
  exact ⟨(n, d), nonZeroDivisors.ne_zero hd, h.symm⟩

/-- The extension of a derivation to the field of fractions, as a function. -/
def fracDfun (D : Derivation ℂ R R) (a : FractionRing R) : FractionRing R :=
  quotD D (exists_frac a).choose.1 (exists_frac a).choose.2

theorem fracDfun_div (D : Derivation ℂ R R) (n : R) {d : R} (hd : d ≠ 0) :
    fracDfun D (algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d)
      = quotD D n d := by
  obtain ⟨h1, h2⟩ := (exists_frac
    (algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d)).choose_spec
  exact quotD_congr D h1 hd h2.symm

/-- **The extension of a derivation of a domain to its field of fractions** by the quotient rule. -/
def fracD (D : Derivation ℂ R R) : Derivation ℂ (FractionRing R) (FractionRing R) :=
  Derivation.mk' (A := FractionRing R) (M := FractionRing R)
    { toFun := fracDfun D
      map_add' := fun a b => by
        obtain ⟨⟨n, d⟩, hd, rfl⟩ := exists_frac a
        obtain ⟨⟨m, e⟩, he, rfl⟩ := exists_frac b
        simp only at hd he ⊢
        have h1 := algebraMap_ne hd
        have h2 := algebraMap_ne he
        have h3 : algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d
            + algebraMap R (FractionRing R) m / algebraMap R (FractionRing R) e
            = algebraMap R (FractionRing R) (n * e + m * d)
              / algebraMap R (FractionRing R) (d * e) := by
          rw [map_add, map_mul, map_mul, map_mul]
          field_simp
        rw [h3, fracDfun_div D _ (mul_ne_zero hd he), fracDfun_div D _ hd, fracDfun_div D _ he]
        unfold quotD
        simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
        field_simp
        ring
      map_smul' := fun c a => by
        obtain ⟨⟨n, d⟩, hd, rfl⟩ := exists_frac a
        simp only [RingHom.id_apply] at hd ⊢
        have h3 : c • (algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d)
            = algebraMap R (FractionRing R) (c • n) / algebraMap R (FractionRing R) d := by
          rw [← algebraMap_smul R c (algebraMap R (FractionRing R) n
            / algebraMap R (FractionRing R) d), Algebra.smul_def, Algebra.smul_def, map_mul,
            mul_div_assoc]
        have h4 : D (c • n) = algebraMap ℂ R c * D n := by
          rw [Derivation.map_smul, Algebra.smul_def]
        rw [h3, fracDfun_div D _ hd, fracDfun_div D _ hd]
        unfold quotD
        rw [h4, Algebra.smul_def c n, map_mul, map_mul, ← algebraMap_smul R c
          ((algebraMap R (FractionRing R) (D n) * algebraMap R (FractionRing R) d
            - algebraMap R (FractionRing R) n * algebraMap R (FractionRing R) (D d))
              / algebraMap R (FractionRing R) d ^ 2), Algebra.smul_def]
        ring }
    fun a b => by
      obtain ⟨⟨n, d⟩, hd, rfl⟩ := exists_frac a
      obtain ⟨⟨m, e⟩, he, rfl⟩ := exists_frac b
      simp only at hd he
      have h1 := algebraMap_ne hd
      have h2 := algebraMap_ne he
      change fracDfun D _ = _ • fracDfun D _ + _ • fracDfun D _
      have h3 : algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d
          * (algebraMap R (FractionRing R) m / algebraMap R (FractionRing R) e)
          = algebraMap R (FractionRing R) (n * m) / algebraMap R (FractionRing R) (d * e) := by
        rw [map_mul, map_mul]
        field_simp
      simp only
      rw [h3, fracDfun_div D _ (mul_ne_zero hd he), fracDfun_div D _ hd, fracDfun_div D _ he]
      unfold quotD
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      field_simp
      ring

theorem fracD_div (D : Derivation ℂ R R) (n : R) {d : R} (hd : d ≠ 0) :
    fracD D (algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d) = quotD D n d :=
  fracDfun_div D n hd

theorem fracD_algebraMap (D : Derivation ℂ R R) (r : R) :
    fracD D (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (D r) := by
  have h := fracD_div D r one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  unfold quotD
  rw [Derivation.map_one_eq_zero, map_zero, map_one]
  ring

end Frac

/-- **The formal Laurent series** `ℂ((w))` in `w = 1/ξ`: the field of fractions of the ring of
the power series in `w`. -/
abbrev LS := FractionRing PS

/-- The variable `ξ = w⁻¹`. -/
def xiL : LS := (algebraMap PS LS X)⁻¹

/-- `∂_ξ` on the Laurent series: the extension of `-w² d/dw`. -/
def dLS : Derivation ℂ LS LS := fracD dPS

theorem X_ne : algebraMap PS LS X ≠ 0 := algebraMap_ne X_ne_zero

theorem xiL_mul_X : xiL * algebraMap PS LS X = 1 := inv_mul_cancel₀ X_ne

theorem dLS_algebraMap (a : PS) : dLS (algebraMap PS LS a) = algebraMap PS LS (dPS a) :=
  fracD_algebraMap dPS a

/-- `∂_ξ ξ = 1`. -/
theorem dLS_xiL : dLS xiL = 1 := by
  have h1 := congrArg dLS xiL_mul_X
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, dLS_algebraMap, dPS_X, map_neg, map_pow,
    smul_eq_mul, smul_eq_mul] at h1
  have h2 := X_ne
  have h3 := xiL_mul_X
  have h4 : algebraMap PS LS X * dLS xiL = algebraMap PS LS X := by
    linear_combination h1 + algebraMap PS LS X * h3
  exact mul_left_cancel₀ h2 (by rw [h4, mul_one])

/-! ## The formal inverse Borel transform -/

/-- **The formal inverse Borel transform** `Σ_k f^{(k)}(0) ξ^{-k-1}` of a function `f` analytic at
zero, a series in `w = 1/ξ`: `s^k/k!` becomes `ξ^{-k-1}`. -/
def bInv (f : ℂ → ℂ) : PS := X * PowerSeries.mk fun k => iteratedDeriv k f 0

theorem coeff_zero_bInv (f : ℂ → ℂ) : coeff 0 (bInv f) = 0 := coeff_zero_X_mul _

theorem coeff_succ_bInv (f : ℂ → ℂ) (k : ℕ) : coeff (k + 1) (bInv f) = iteratedDeriv k f 0 := by
  rw [bInv, coeff_succ_X_mul, coeff_mk]

theorem bInv_eq_of {f : ℂ → ℂ} {a : PS} (h0 : coeff 0 a = 0)
    (h : ∀ k, coeff (k + 1) a = iteratedDeriv k f 0) : bInv f = a := by
  ext k
  rcases k with _ | k
  · rw [coeff_zero_bInv, h0]
  · rw [coeff_succ_bInv, h]

theorem bInv_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : bInv f = bInv g :=
  bInv_eq_of (coeff_zero_bInv g) fun k => by rw [coeff_succ_bInv, h.iteratedDeriv_eq k]

theorem bInv_zero : bInv (fun _ => 0) = 0 :=
  bInv_eq_of (map_zero _) fun k => by rw [iteratedDeriv_fun_const_zero, map_zero]

theorem bInv_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    bInv (fun s => f s + g s) = bInv f + bInv g :=
  bInv_eq_of (by rw [map_add, coeff_zero_bInv, coeff_zero_bInv, add_zero]) fun k => by
    rw [map_add, coeff_succ_bInv, coeff_succ_bInv]
    exact (iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt).symm

theorem bInv_const_mul (c : ℂ) (f : ℂ → ℂ) : bInv (fun s => c * f s) = c • bInv f :=
  bInv_eq_of (by rw [map_smul, coeff_zero_bInv, smul_zero]) fun k => by
    rw [map_smul, coeff_succ_bInv, smul_eq_mul]
    exact (iteratedDeriv_const_mul_field c f).symm

theorem bInv_sum {ι : Type*} (S : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ S, AnalyticAt ℂ (F i) 0) :
    bInv (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, bInv (F i) :=
  bInv_eq_of (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => coeff_zero_bInv _) fun k => by
    rw [map_sum, iteratedDeriv_fun_sum fun i hi => (hF i hi).contDiffAt]
    exact Finset.sum_congr rfl fun i _ => coeff_succ_bInv _ _

/-- `bInv g = w (g(0) + bInv g')`: multiplication by `ξ` corresponds to the derivative in `s` and
the value at zero. -/
theorem bInv_eq_X_mul (g : ℂ → ℂ) : bInv g = X * (C (g 0) + bInv (deriv g)) :=
  bInv_eq_of (coeff_zero_X_mul _) fun k => by
    rw [coeff_succ_X_mul, map_add]
    rcases k with _ | k
    · rw [coeff_zero_C, coeff_zero_bInv, add_zero, iteratedDeriv_zero]
    · rw [coeff_C, coeff_succ_bInv, iteratedDeriv_succ', ite_eq_right (Nat.succ_ne_zero k),
        zero_add]

/-! ### Multiplication by `s` -/

theorem iteratedDeriv_id_mul (k : ℕ) : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f 0 →
    iteratedDeriv k (fun s => s * f s) 0 = k * iteratedDeriv (k - 1) f 0 := by
  induction k with
  | zero =>
    intro f _
    rw [iteratedDeriv_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ k ih =>
    intro f hf
    have h1 : deriv (fun s => s * f s) =ᶠ[𝓝 0] fun s => f s + s * deriv f s := by
      filter_upwards [hf.eventually_analyticAt] with s hs
      have h2 := (hasDerivAt_id s).mul hs.differentiableAt.hasDerivAt
      rw [one_mul] at h2
      exact h2.deriv
    have h3 : AnalyticAt ℂ (fun s => s * deriv f s) 0 := analyticAt_id.mul hf.deriv
    rw [iteratedDeriv_succ', h1.iteratedDeriv_eq k,
      iteratedDeriv_fun_add hf.contDiffAt h3.contDiffAt, ih hf.deriv, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, ← iteratedDeriv_succ']
      push_cast
      ring

/-- Multiplication of `f` by `-s` corresponds to `∂_ξ`. -/
theorem bInv_id_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    bInv (fun s => s * f s) = -dPS (bInv f) :=
  bInv_eq_of (by rw [map_neg, coeff_zero_dPS, neg_zero]) fun k => by
    rw [map_neg, coeff_succ_dPS, iteratedDeriv_id_mul k hf, neg_mul, neg_neg]
    rcases k with _ | k
    · simp
    · rw [coeff_succ_bInv, Nat.add_sub_cancel]

/-- The operator `∂_ξ + a`: on the mode `e^{inθ}` the operator `𝖣` is `∂_ξ + n`. -/
def Dn (a : ℂ) (y : PS) : PS := dPS y + a • y

/-- **Multiplication by `a - s` corresponds to `∂_ξ + a`.** -/
theorem bInv_sub_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) :
    bInv (fun s => (a - s) * f s) = Dn a (bInv f) := by
  have h1 : (fun s => (a - s) * f s) = fun s => a * f s + (-1) * (s * f s) := by
    funext s
    ring
  have c1 : AnalyticAt ℂ (fun s => a * f s) 0 := analyticAt_const.mul hf
  have c2 : AnalyticAt ℂ (fun s => (-1 : ℂ) * (s * f s)) 0 :=
    analyticAt_const.mul (analyticAt_id.mul hf)
  rw [h1, bInv_add c1 c2, bInv_const_mul, bInv_const_mul, bInv_id_mul hf]
  unfold Dn
  rw [neg_one_smul, neg_neg, add_comm]

theorem analyticAt_sub_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) :
    AnalyticAt ℂ (fun s => (a - s) * f s) 0 := (analyticAt_const.sub analyticAt_id).mul hf

/-! ### The convolution -/

theorem exists_ball_differentiableOn {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  exact ⟨r, hr, fun s hs => (h s hs).differentiableAt.differentiableWithinAt⟩

theorem mul_mem_ball {r : ℝ} {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (τ : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hw ⊢
  exact (norm_ofReal_mul_le hτ w).trans_lt hw

theorem hasDerivAt_dilation {r : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun w => f ((τ : ℂ) * w)) (deriv f ((τ : ℂ) * w) * τ) w := by
  have h1 : HasDerivAt (fun w : ℂ => (τ : ℂ) * w) (τ : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (τ : ℂ)
  have h2 : HasDerivAt f (deriv f (τ * w)) (τ * w) :=
    (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (mul_mem_ball hw hτ))).hasDerivAt
  exact h2.comp w h1

/-- `∫₀¹ ∂_τ[(τ - 1) f(τs) g((1 - τ)s)] dτ = f(0) g(s)`. -/
theorem integral_deriv_product {r : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) r) :
    ∫ τ in (0 : ℝ)..1, (f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
        + s * ((τ : ℂ) * deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
          + ((1 - τ : ℝ) : ℂ) * f ((τ : ℂ) * s) * deriv g (((1 - τ : ℝ) : ℂ) * s))
        - s * (deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s))) = f 0 * g s := by
  have hU : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hcf := hf.continuousOn
  have hcg := hg.continuousOn
  have hdf := (hf.deriv hU).continuousOn
  have hdg := (hg.deriv hU).continuousOn
  have hm1 : MapsTo (fun τ : ℝ => (τ : ℂ) * s) (Icc 0 1) (Metric.ball 0 r) :=
    fun τ hτ => mul_mem_ball hs hτ
  have hm2 : MapsTo (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * s) (Icc 0 1) (Metric.ball 0 r) :=
    fun τ hτ => mul_mem_ball hs (one_sub_mem_Icc hτ)
  have hc1 : Continuous fun τ : ℝ => (τ : ℂ) * s := continuous_ofReal.mul continuous_const
  have hc2 : Continuous fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * s :=
    (continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
  have hc3 : Continuous fun τ : ℝ => ((1 - τ : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.sub continuous_id)
  have a1 := hcf.comp hc1.continuousOn hm1
  have a2 := hcg.comp hc2.continuousOn hm2
  have a3 := hdf.comp hc1.continuousOn hm1
  have a4 := hdg.comp hc2.continuousOn hm2
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun τ : ℝ => ((τ : ℂ) - 1) * (f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)))
      (f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
        + s * ((τ : ℂ) * deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
          + ((1 - τ : ℝ) : ℂ) * f ((τ : ℂ) * s) * deriv g (((1 - τ : ℝ) : ℂ) * s))
        - s * (deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s))) τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hofr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 τ := by
      have h := (hasDerivAt_id τ).ofReal_comp
      rwa [ofReal_one] at h
    have b1 : HasDerivAt (fun y : ℝ => (y : ℂ) * s) s τ := by
      have h := hofr.mul_const s
      rwa [one_mul] at h
    have b2 : HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ) * s) (-s) τ := by
      have h1 : HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ)) (-1) τ := by
        have h := hofr.const_sub (1 : ℂ)
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        push_cast
        rfl
      have h := h1.mul_const s
      rwa [neg_one_mul] at h
    have b3 : HasDerivAt (fun y : ℝ => f ((y : ℂ) * s)) (deriv f ((τ : ℂ) * s) * s) τ :=
      HasDerivAt.comp τ ((hf.differentiableAt (hU.mem_nhds (hm1 hτ))).hasDerivAt) b1
    have b4 : HasDerivAt (fun y : ℝ => g (((1 - y : ℝ) : ℂ) * s))
        (deriv g (((1 - τ : ℝ) : ℂ) * s) * (-s)) τ :=
      HasDerivAt.comp τ ((hg.differentiableAt (hU.mem_nhds (hm2 hτ))).hasDerivAt) b2
    refine ((hofr.sub_const 1).mul (b3.mul b4)).congr_deriv ?_
    simp only [Pi.mul_apply]
    push_cast
    ring
  have hint : ContinuousOn (fun τ : ℝ => f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
        + s * ((τ : ℂ) * deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
          + ((1 - τ : ℝ) : ℂ) * f ((τ : ℂ) * s) * deriv g (((1 - τ : ℝ) : ℂ) * s))
        - s * (deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s))) (Icc 0 1) :=
    ((a1.mul a2).add (continuousOn_const.mul (((continuous_ofReal.continuousOn.mul a3).mul a2).add
      ((hc3.continuousOn.mul a1).mul a4)))).sub (continuousOn_const.mul (a3.mul a2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint.intervalIntegrable_of_Icc zero_le_one)]
  simp

/-- **The derivative of the convolution** `(f * g)(s) = ∫₀ˢ f(t) g(s - t) dt`:
`(f * g)' = f(0) g + f' * g`. -/
theorem hasDerivAt_convA {r : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) r) :
    HasDerivAt (convA f g) (f 0 * g s + convA (deriv f) g s) s := by
  have hU : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hcf := hf.continuousOn
  have hcg := hg.continuousOn
  have hdf := (hf.deriv hU).continuousOn
  have hdg := (hg.deriv hU).continuousOn
  have hm1 : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (Metric.ball 0 r ×ˢ Icc 0 1)
      (Metric.ball 0 r) := fun p hp => mul_mem_ball hp.1 hp.2
  have hm2 : MapsTo (fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) * p.1) (Metric.ball 0 r ×ˢ Icc 0 1)
      (Metric.ball 0 r) := fun p hp => mul_mem_ball hp.1 (one_sub_mem_Icc hp.2)
  have hτc : Continuous fun p : ℂ × ℝ => (p.2 : ℂ) := continuous_ofReal.comp continuous_snd
  have hτc' : Continuous fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.sub continuous_snd)
  have c1 := hcf.comp continuous_ofReal_mul.continuousOn hm1
  have c2 := hcg.comp continuous_one_sub_mul.continuousOn hm2
  have c3 := hdf.comp continuous_ofReal_mul.continuousOn hm1
  have c4 := hdg.comp continuous_one_sub_mul.continuousOn hm2
  have hJ := hasDerivAt_integral_param hU
    (Φ := fun w τ => f ((τ : ℂ) * w) * g (((1 - τ : ℝ) : ℂ) * w))
    (Φ' := fun w τ => (τ : ℂ) * deriv f ((τ : ℂ) * w) * g (((1 - τ : ℝ) : ℂ) * w)
      + ((1 - τ : ℝ) : ℂ) * f ((τ : ℂ) * w) * deriv g (((1 - τ : ℝ) : ℂ) * w))
    (fun w hw τ hτ => ((hasDerivAt_dilation hf hw hτ).mul
      (hasDerivAt_dilation hg hw (one_sub_mem_Icc hτ))).congr_deriv (by ring))
    (c1.mul c2) (((hτc.continuousOn.mul c3).mul c2).add ((hτc'.continuousOn.mul c1).mul c4)) hs
  have hslice : ∀ {G : ℂ × ℝ → ℂ}, ContinuousOn G (Metric.ball 0 r ×ˢ Icc 0 1) →
      IntervalIntegrable (fun τ => G (s, τ)) MeasureTheory.volume 0 1 := fun {G} hG =>
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ => ⟨hs, hτ⟩).intervalIntegrable_of_Icc zero_le_one
  have i1 : IntervalIntegrable (fun τ : ℝ => f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s))
      MeasureTheory.volume 0 1 := hslice (c1.mul c2)
  have i2 : IntervalIntegrable (fun τ : ℝ =>
      (τ : ℂ) * deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
        + ((1 - τ : ℝ) : ℂ) * f ((τ : ℂ) * s) * deriv g (((1 - τ : ℝ) : ℂ) * s))
      MeasureTheory.volume 0 1 :=
    hslice (((hτc.continuousOn.mul c3).mul c2).add ((hτc'.continuousOn.mul c1).mul c4))
  have i3 : IntervalIntegrable (fun τ : ℝ => deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s))
      MeasureTheory.volume 0 1 := hslice (c3.mul c2)
  have hprod := (hasDerivAt_id s).mul hJ
  have hval := integral_deriv_product hf hg hs
  rw [intervalIntegral.integral_sub (i1.add (i2.const_mul s)) (i3.const_mul s),
    intervalIntegral.integral_add i1 (i2.const_mul s), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hval
  refine hprod.congr_deriv ?_
  unfold convA
  rw [← hval, one_mul]
  simp only [id_eq]
  ring

theorem convA_at_zero (f g : ℂ → ℂ) : convA f g 0 = 0 := by
  unfold convA
  rw [zero_mul]

theorem deriv_convA_eventually {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℂ (convA f g) s) ∧
      deriv (convA f g) =ᶠ[𝓝 0] fun s => f 0 * g s + convA (deriv f) g s := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_ball_differentiableOn hf
  obtain ⟨r₂, hr₂, h2⟩ := exists_ball_differentiableOn hg
  have h3 := h1.mono (Metric.ball_subset_ball (min_le_left r₁ r₂))
  have h4 := h2.mono (Metric.ball_subset_ball (min_le_right r₁ r₂))
  have h5 : Metric.ball (0 : ℂ) (min r₁ r₂) ∈ 𝓝 0 := Metric.ball_mem_nhds 0 (lt_min hr₁ hr₂)
  exact ⟨by filter_upwards [h5] with s hs using (hasDerivAt_convA h3 h4 hs).differentiableAt,
    by filter_upwards [h5] with s hs using (hasDerivAt_convA h3 h4 hs).deriv⟩

theorem analyticAt_convA {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (convA f g) 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (deriv_convA_eventually hf hg).1
  exact DifferentiableOn.analyticAt (s := Metric.ball 0 r)
    (fun s hs => (h s hs).differentiableWithinAt) (Metric.ball_mem_nhds 0 hr)

/-- **The convolution corresponds to the product.** -/
theorem bInv_convA {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    bInv (convA f g) = bInv f * bInv g := by
  have key : ∀ (k : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
      coeff k (bInv (convA f g)) = coeff k (bInv f * bInv g) := by
    intro k
    induction k with
    | zero =>
      intro f _
      rw [coeff_zero_bInv, coeff_zero_eq_constantCoeff_apply, map_mul,
        ← coeff_zero_eq_constantCoeff_apply (bInv f), coeff_zero_bInv, zero_mul]
    | succ k ih =>
      intro f hf
      have h1 := bInv_congr (deriv_convA_eventually hf hg).2
      have h2 : AnalyticAt ℂ (fun s => f 0 * g s) 0 := analyticAt_const.mul hg
      rw [bInv_eq_X_mul (convA f g), convA_at_zero, map_zero, zero_add, h1,
        bInv_add h2 (analyticAt_convA hf.deriv hg), bInv_const_mul,
        coeff_succ_X_mul, map_add, ih _ hf.deriv, bInv_eq_X_mul f, mul_assoc, coeff_succ_X_mul,
        add_mul, map_add, smul_eq_C_mul]
  exact PowerSeries.ext fun k => key k f hf

end Separatrix.FormalNewton
