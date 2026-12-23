module

public import Separatrix.Laplace.FormalShift
public import Separatrix.Laplace.Eq1110
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Trigonometric polynomials with holomorphic coefficients (Section 11.3)

The ring in which the formal series of Section 11.3 live.

* `holSub Ω`: the functions on an open set `Ω ⊆ ℂ` that are holomorphic (extended by zero to
  `ℂ`, `extO`), and `Hol Ω` the same functions as a type with one commutative ring structure.
  The derivative `dHol` is a derivation of `Hol Ω`, and the coordinate `holCoord` has
  `dHol holCoord = 1`.
* `TR Ω = (Hol Ω)[ℤ]`: the finite sums `Σ_n a_n(x) e^{inθ}`. The derivative of the
  coefficients `DxR` and `DθR : e^{inθ} ↦ in e^{inθ}` are commuting derivations (`DθR_DxR`);
  `coordR` is the coordinate (`DxR coordR = 1`), and `trigR` a trigonometric polynomial in `θ`
  (`DxR trigR = 0`).
* `ev : TR Ω →+* (Ω → ℝ → ℂ)` evaluates the sum at `(x, θ)`, and `evC` extends it by zero to
  `ℂ × ℝ`. `DxR`, `DθR` are the partial derivatives (`hasDerivAt_evC_x`, `hasDerivAt_evC_θ`), and
  `evC P` has the regularity `Reg` of Lemma 11.3 on every subset of `Ω` (`reg_evC`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra
open scoped Real

/-! ## Holomorphic functions on `Ω` -/

section Hol

variable {Ω : Set ℂ}

open Classical in
/-- A function on `Ω`, extended by zero to `ℂ`. -/
def extO (f : Ω → ℂ) (x : ℂ) : ℂ := if h : x ∈ Ω then f ⟨x, h⟩ else 0

theorem extO_of_mem (f : Ω → ℂ) {x : ℂ} (hx : x ∈ Ω) : extO f x = f ⟨x, hx⟩ := by
  unfold extO
  exact dite_eq_left hx

theorem extO_of_not_mem (f : Ω → ℂ) {x : ℂ} (hx : x ∉ Ω) : extO f x = 0 := by
  unfold extO
  exact dite_eq_right hx

@[simp] theorem extO_coe (f : Ω → ℂ) (x : Ω) : extO f x = f x := extO_of_mem f x.property

theorem extO_add (f g : Ω → ℂ) : extO (f + g) = extO f + extO g := by
  funext x
  by_cases hx : x ∈ Ω
  · simp only [extO_of_mem _ hx, Pi.add_apply]
  · simp only [extO_of_not_mem _ hx, Pi.add_apply, add_zero]

theorem extO_mul (f g : Ω → ℂ) : extO (f * g) = extO f * extO g := by
  funext x
  by_cases hx : x ∈ Ω
  · simp only [extO_of_mem _ hx, Pi.mul_apply]
  · simp only [extO_of_not_mem _ hx, Pi.mul_apply, mul_zero]

theorem extO_smul (c : ℂ) (f : Ω → ℂ) : extO (c • f) = c • extO f := by
  funext x
  by_cases hx : x ∈ Ω
  · simp only [extO_of_mem _ hx, Pi.smul_apply]
  · simp only [extO_of_not_mem _ hx, Pi.smul_apply, smul_zero]

/-- **The holomorphic functions on `Ω`**, as a subalgebra of `Ω → ℂ`. -/
def holSub (Ω : Set ℂ) : Subalgebra ℂ (Ω → ℂ) where
  carrier := {f | DifferentiableOn ℂ (extO f) Ω}
  mul_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (extO (f * g)) Ω
    rw [extO_mul]
    exact DifferentiableOn.mul (hf : DifferentiableOn ℂ (extO f) Ω) hg
  add_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (extO (f + g)) Ω
    rw [extO_add]
    exact DifferentiableOn.add (hf : DifferentiableOn ℂ (extO f) Ω) hg
  algebraMap_mem' c := by
    change DifferentiableOn ℂ (extO (algebraMap ℂ (Ω → ℂ) c)) Ω
    exact (differentiableOn_const c).congr fun x hx => by
      rw [extO_of_mem _ hx]
      rfl

theorem mem_holSub {f : Ω → ℂ} : f ∈ holSub Ω ↔ DifferentiableOn ℂ (extO f) Ω := Iff.rfl

theorem continuousOn_extO {f : Ω → ℂ} (hf : f ∈ holSub Ω) : ContinuousOn (extO f) Ω :=
  (mem_holSub.mp hf).continuousOn

theorem hasDerivAt_extO (hΩ : IsOpen Ω) {f : Ω → ℂ} (hf : f ∈ holSub Ω) {x : ℂ} (hx : x ∈ Ω) :
    HasDerivAt (extO f) (deriv (extO f) x) x :=
  ((mem_holSub.mp hf x hx).differentiableAt (hΩ.mem_nhds hx)).hasDerivAt

/-- The derivative of a function on `Ω`. -/
def dHolFun (f : Ω → ℂ) : Ω → ℂ := fun x => deriv (extO f) x

theorem extO_dHolFun (f : Ω → ℂ) {x : ℂ} (hx : x ∈ Ω) :
    extO (dHolFun f) x = deriv (extO f) x :=
  extO_of_mem _ hx

theorem dHolFun_mem (hΩ : IsOpen Ω) {f : Ω → ℂ} (hf : f ∈ holSub Ω) : dHolFun f ∈ holSub Ω :=
  ((mem_holSub.mp hf).deriv hΩ).congr fun _ hx => extO_dHolFun f hx

/-- **The holomorphic functions on `Ω`** as a type. It carries the single commutative ring
structure of `holSub Ω`, and all the derived instances come from it. (For the coerced subalgebra
itself the instances through `Subsemiring` and through `Subring` differ syntactically, which
breaks rewriting in `(holSub Ω)[ℤ]`.) -/
def Hol (Ω : Set ℂ) : Type := ↥(holSub Ω)

instance instCommRingHol (Ω : Set ℂ) : CommRing (Hol Ω) :=
  inferInstanceAs (CommRing ↥(holSub Ω))

instance instAlgebraHol (Ω : Set ℂ) : Algebra ℂ (Hol Ω) :=
  inferInstanceAs (Algebra ℂ ↥(holSub Ω))

namespace Hol

/-- The function on `Ω`. -/
def fn (f : Hol Ω) : Ω → ℂ := (show ↥(holSub Ω) from f).val

theorem fn_mem (f : Hol Ω) : f.fn ∈ holSub Ω := (show ↥(holSub Ω) from f).property

/-- A holomorphic function on `Ω` as an element of `Hol Ω`. -/
def mk (g : Ω → ℂ) (hg : g ∈ holSub Ω) : Hol Ω := (⟨g, hg⟩ : ↥(holSub Ω))

@[simp] theorem fn_mk (g : Ω → ℂ) (hg : g ∈ holSub Ω) : (mk g hg).fn = g := rfl

theorem ext {f g : Hol Ω} (h : ∀ x, f.fn x = g.fn x) : f = g :=
  Subtype.ext (funext h)

@[simp] theorem fn_zero : (0 : Hol Ω).fn = 0 := rfl

@[simp] theorem fn_one : (1 : Hol Ω).fn = 1 := rfl

@[simp] theorem fn_add (f g : Hol Ω) : (f + g).fn = f.fn + g.fn := rfl

@[simp] theorem fn_mul (f g : Hol Ω) : (f * g).fn = f.fn * g.fn := rfl

@[simp] theorem fn_neg (f : Hol Ω) : (-f).fn = -f.fn := rfl

@[simp] theorem fn_sub (f g : Hol Ω) : (f - g).fn = f.fn - g.fn := rfl

@[simp] theorem fn_smul (c : ℂ) (f : Hol Ω) : (c • f).fn = c • f.fn := rfl

@[simp] theorem fn_algebraMap (c : ℂ) : (algebraMap ℂ (Hol Ω) c).fn = fun _ => c := rfl

/-- `fn` as an additive homomorphism. -/
def fnHom : Hol Ω →+ (Ω → ℂ) where
  toFun := fn
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fn_sum {ι : Type*} (s : Finset ι) (f : ι → Hol Ω) :
    (∑ i ∈ s, f i).fn = ∑ i ∈ s, (f i).fn :=
  map_sum (fnHom (Ω := Ω)) f s

end Hol

/-- The derivative as a linear map. -/
def dHolL (hΩ : IsOpen Ω) : Hol Ω →ₗ[ℂ] Hol Ω where
  toFun f := Hol.mk (dHolFun f.fn) (dHolFun_mem hΩ f.fn_mem)
  map_add' f g := by
    apply Hol.ext
    intro x
    change deriv (extO (f.fn + g.fn)) x = deriv (extO f.fn) x + deriv (extO g.fn) x
    rw [extO_add]
    exact ((hasDerivAt_extO hΩ f.fn_mem x.property).add
      (hasDerivAt_extO hΩ g.fn_mem x.property)).deriv
  map_smul' c f := by
    apply Hol.ext
    intro x
    change deriv (extO (c • f.fn)) x = c • deriv (extO f.fn) x
    rw [extO_smul]
    exact ((hasDerivAt_extO hΩ f.fn_mem x.property).const_smul c).deriv

/-- **The derivative**, a derivation of the holomorphic functions on `Ω`. -/
def dHol (hΩ : IsOpen Ω) : Derivation ℂ (Hol Ω) (Hol Ω) :=
  Derivation.mk' (A := Hol Ω) (M := Hol Ω) (dHolL hΩ) fun f g => by
    apply Hol.ext
    intro x
    change deriv (extO (f.fn * g.fn)) x
      = f.fn x * deriv (extO g.fn) x + g.fn x * deriv (extO f.fn) x
    rw [extO_mul, ((hasDerivAt_extO hΩ f.fn_mem x.property).mul
      (hasDerivAt_extO hΩ g.fn_mem x.property)).deriv, extO_coe, extO_coe]
    ring

theorem dHol_apply (hΩ : IsOpen Ω) (f : Hol Ω) (x : Ω) :
    (dHol hΩ f).fn x = deriv (extO f.fn) x := rfl

theorem extO_dHol (hΩ : IsOpen Ω) (f : Hol Ω) {x : ℂ} (hx : x ∈ Ω) :
    extO (dHol hΩ f).fn x = deriv (extO f.fn) x :=
  extO_of_mem _ hx

theorem hasDerivAt_extO_dHol (hΩ : IsOpen Ω) (f : Hol Ω) {x : ℂ} (hx : x ∈ Ω) :
    HasDerivAt (extO f.fn) (extO (dHol hΩ f).fn x) x := by
  rw [extO_dHol hΩ f hx]
  exact hasDerivAt_extO hΩ f.fn_mem hx

/-- The coordinate `x` on `Ω`. -/
def holCoord (Ω : Set ℂ) : Hol Ω :=
  Hol.mk (fun x => (x : ℂ)) (differentiableOn_id.congr fun _ hx => extO_of_mem _ hx)

theorem dHol_holCoord (hΩ : IsOpen Ω) : dHol hΩ (holCoord Ω) = 1 := by
  apply Hol.ext
  intro x
  change deriv (extO fun y : Ω => (y : ℂ)) x = 1
  have h : extO (fun y : Ω => (y : ℂ)) =ᶠ[𝓝 (x : ℂ)] id :=
    eventually_of_mem (hΩ.mem_nhds x.property) fun y hy => extO_of_mem _ hy
  rw [h.deriv_eq, deriv_id]

end Hol

/-! ## Trigonometric polynomials with holomorphic coefficients -/

section Trig

variable {Ω : Set ℂ}

/-- **The ring `TR Ω`** of finite sums `Σ_n a_n(x) e^{inθ}` with `a_n` holomorphic on `Ω`. -/
abbrev TR (Ω : Set ℂ) := AddMonoidAlgebra (Hol Ω) ℤ

/-- Applying the linear maps `φ n` to the coefficients `a_n`. -/
def coeffMapL (φ : ℤ → Hol Ω →ₗ[ℂ] Hol Ω) : TR Ω →ₗ[ℂ] TR Ω where
  toFun P := P.coeff.sum fun n a => single n (φ n a)
  map_add' P Q := by
    rw [coeff_add, Finsupp.sum_add_index']
    · intro n
      rw [map_zero, single_zero]
    · intro n a b
      rw [map_add, single_add]
  map_smul' c P := by
    rw [RingHom.id_apply, coeff_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · simp only [map_smul, smul_single]
    · intro n
      rw [map_zero, single_zero]

theorem coeffMapL_single (φ : ℤ → Hol Ω →ₗ[ℂ] Hol Ω) (n : ℤ) (a : Hol Ω) :
    coeffMapL φ (single n a) = single n (φ n a) := by
  change (Finsupp.single n a).sum (fun n a => single n (φ n a)) = _
  rw [Finsupp.sum_single_index (by rw [map_zero, single_zero])]

theorem coeffMapL_mul (φ : ℤ → Hol Ω →ₗ[ℂ] Hol Ω)
    (hφ : ∀ m n a b, φ (m + n) (a * b) = a * φ n b + b * φ m a) (P Q : TR Ω) :
    coeffMapL φ (P * Q) = P * coeffMapL φ Q + Q * coeffMapL φ P := by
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
      rw [single_mul_single, coeffMapL_single, coeffMapL_single, coeffMapL_single, hφ,
        single_add, single_mul_single, single_mul_single, add_comm n m]

/-- **`∂ₓ`** on `TR Ω`: the derivative of the coefficients. -/
def DxR (hΩ : IsOpen Ω) : Derivation ℂ (TR Ω) (TR Ω) :=
  Derivation.mk' (A := TR Ω) (M := TR Ω)
    (coeffMapL (Ω := Ω) fun _ => (dHol hΩ).toLinearMap) fun P Q => by
    rw [smul_eq_mul, smul_eq_mul]
    exact coeffMapL_mul _ (fun m n a b => by
      change dHol hΩ (a * b) = a * dHol hΩ b + b * dHol hΩ a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) P Q

/-- **`∂_θ`** on `TR Ω`: `e^{inθ} ↦ in e^{inθ}`. -/
def DθR : Derivation ℂ (TR Ω) (TR Ω) :=
  Derivation.mk' (A := TR Ω) (M := TR Ω)
    (coeffMapL (Ω := Ω) fun n => (I * n : ℂ) • LinearMap.id) fun P Q => by
    rw [smul_eq_mul, smul_eq_mul]
    exact coeffMapL_mul _ (fun m n a b => by
      change (I * ((m + n : ℤ) : ℂ)) • (a * b) = a * ((I * (n : ℂ)) • b) + b * ((I * (m : ℂ)) • a)
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Int.cast_add, mul_add, map_add]
      ring) P Q

theorem DxR_single (hΩ : IsOpen Ω) (n : ℤ) (a : Hol Ω) :
    DxR hΩ (single n a) = single n (dHol hΩ a) := by
  change coeffMapL (fun _ => (dHol hΩ).toLinearMap) (single n a) = _
  rw [coeffMapL_single]
  rfl

theorem DθR_single (n : ℤ) (a : Hol Ω) :
    DθR (single n a) = single n ((I * n : ℂ) • a) := by
  change coeffMapL (fun n => (I * n : ℂ) • LinearMap.id) (single n a) = _
  rw [coeffMapL_single]
  rfl

/-- **`∂_θ` and `∂ₓ` commute.** -/
theorem DθR_DxR (hΩ : IsOpen Ω) (P : TR Ω) : DθR (DxR hΩ P) = DxR hΩ (DθR P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | single n a => rw [DxR_single, DθR_single, DθR_single, DxR_single, Derivation.map_smul]

/-- The coordinate `x` in `TR Ω`. -/
def coordR (Ω : Set ℂ) : TR Ω := single 0 (holCoord Ω)

theorem DxR_coordR (hΩ : IsOpen Ω) : DxR hΩ (coordR Ω) = 1 := by
  rw [coordR, DxR_single, dHol_holCoord, one_def]

/-- A trigonometric polynomial `Σ_{n ∈ s} c_n e^{inθ}`, constant in `x`. -/
def trigR (Ω : Set ℂ) (s : Finset ℤ) (c : ℤ → ℂ) : TR Ω :=
  ∑ n ∈ s, single n (algebraMap ℂ (Hol Ω) (c n))

theorem DxR_trigR (hΩ : IsOpen Ω) (s : Finset ℤ) (c : ℤ → ℂ) : DxR hΩ (trigR Ω s c) = 0 := by
  simp only [trigR, map_sum, DxR_single, Derivation.map_algebraMap, single_zero,
    Finset.sum_const_zero]

/-! ## Evaluation -/

/-- Evaluation of the coefficients. -/
def evH : Hol Ω →+* (Ω → ℝ → ℂ) where
  toFun a := fun x _ => a.fn x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The characters `e^{inθ}`. -/
def evChar : Multiplicative ℤ →* (Ω → ℝ → ℂ) where
  toFun n := fun _ θ => cexp (((Multiplicative.toAdd n : ℤ) : ℂ) * θ * I)
  map_one' := by
    funext x θ
    simp
  map_mul' m n := by
    funext x θ
    simp only [toAdd_mul, Int.cast_add, Pi.mul_apply]
    rw [← Complex.exp_add]
    congr 1
    ring

/-- **Evaluation** `Σ_n a_n e^{inθ} ↦ ((x, θ) ↦ Σ_n a_n(x) e^{inθ})`, a ring homomorphism. -/
def ev : TR Ω →+* (Ω → ℝ → ℂ) := liftNCRingHom evH evChar fun _ _ => Commute.all _ _

theorem ev_single (n : ℤ) (a : Hol Ω) (x : Ω) (θ : ℝ) :
    ev (single n a) x θ = a.fn x * cexp ((n : ℂ) * θ * I) := by
  rw [ev, liftNCRingHom_single, Pi.mul_apply, Pi.mul_apply]
  rfl

/-- `ev P` extended by zero outside `Ω`. -/
def evC (P : TR Ω) (x : ℂ) (θ : ℝ) : ℂ := extO (fun y => ev P y θ) x

theorem evC_of_mem (P : TR Ω) {x : ℂ} (hx : x ∈ Ω) (θ : ℝ) : evC P x θ = ev P ⟨x, hx⟩ θ :=
  extO_of_mem _ hx

theorem evC_zero (x : ℂ) (θ : ℝ) : evC (0 : TR Ω) x θ = 0 := by
  by_cases hx : x ∈ Ω
  · simp only [evC, extO_of_mem _ hx, map_zero, Pi.zero_apply]
  · simp only [evC, extO_of_not_mem _ hx]

theorem evC_add (P Q : TR Ω) (x : ℂ) (θ : ℝ) : evC (P + Q) x θ = evC P x θ + evC Q x θ := by
  by_cases hx : x ∈ Ω
  · simp only [evC, extO_of_mem _ hx, map_add, Pi.add_apply]
  · simp only [evC, extO_of_not_mem _ hx, add_zero]

theorem evC_single (n : ℤ) (a : Hol Ω) (x : ℂ) (θ : ℝ) :
    evC (single n a) x θ = extO a.fn x * cexp ((n : ℂ) * θ * I) := by
  by_cases hx : x ∈ Ω
  · simp only [evC, extO_of_mem _ hx, ev_single]
  · simp only [evC, extO_of_not_mem _ hx, zero_mul]

/-- **`DxR` is `∂ₓ`.** -/
theorem hasDerivAt_evC_x (hΩ : IsOpen Ω) (P : TR Ω) {x : ℂ} (hx : x ∈ Ω) (θ : ℝ) :
    HasDerivAt (fun y => evC P y θ) (evC (DxR hΩ P) x θ) x := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp only [evC_zero, map_zero]
    exact hasDerivAt_const x 0
  | add P Q hP hQ =>
    simp only [evC_add, map_add]
    exact hP.add hQ
  | single n a =>
    simp only [evC_single, DxR_single]
    exact (hasDerivAt_extO_dHol hΩ a hx).mul_const _

/-- **`DθR` is `∂_θ`.** -/
theorem hasDerivAt_evC_θ (P : TR Ω) (x : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ' => evC P x θ') (evC (DθR P) x θ) θ := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp only [evC_zero, map_zero]
    exact hasDerivAt_const θ 0
  | add P Q hP hQ =>
    simp only [evC_add, map_add]
    exact hP.add hQ
  | single n a =>
    simp only [evC_single, DθR_single]
    have h := (hasDerivAt_cexp_int n θ).const_mul (extO a.fn x)
    convert h using 1
    rw [Hol.fn_smul, extO_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem evC_periodic (P : TR Ω) (x : ℂ) (θ : ℝ) : evC P x (θ + 2 * π) = evC P x θ := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [evC_zero, evC_zero]
  | add P Q hP hQ => rw [evC_add, evC_add, hP, hQ]
  | single n a =>
    rw [evC_single, evC_single]
    congr 1
    have e : (n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = n * θ * I + n * (2 * π * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem continuousOn_evC (P : TR Ω) : ContinuousOn (Function.uncurry (evC P)) (Ω ×ˢ univ) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero =>
    have e : Function.uncurry (evC (0 : TR Ω)) = fun _ => 0 := by
      funext p
      exact evC_zero p.1 p.2
    rw [e]
    exact continuousOn_const
  | add P Q hP hQ =>
    have e : Function.uncurry (evC (P + Q))
        = fun p => Function.uncurry (evC P) p + Function.uncurry (evC Q) p := by
      funext p
      exact evC_add P Q p.1 p.2
    rw [e]
    exact hP.add hQ
  | single n a =>
    have e : Function.uncurry (evC (single n a))
        = fun p => extO a.fn p.1 * cexp ((n : ℂ) * p.2 * I) := by
      funext p
      exact evC_single n a p.1 p.2
    rw [e]
    refine ContinuousOn.mul
      ((continuousOn_extO a.fn_mem).comp continuousOn_fst fun p hp => hp.1) ?_
    exact Continuous.continuousOn (by fun_prop)

/-- **`evC P` has the regularity of Lemma 11.3** on every subset of `Ω`. -/
theorem reg_evC (hΩ : IsOpen Ω) (P : TR Ω) {S : Set ℂ} (hS : S ⊆ Ω) : Reg S (evC P) where
  diff_x _ hx θ := (hasDerivAt_evC_x hΩ P (hS hx) θ).differentiableAt
  diff_θ x _ θ := (hasDerivAt_evC_θ P x θ).differentiableAt
  per x _ θ := evC_periodic P x θ
  cont := (continuousOn_evC P).mono (prod_mono hS subset_rfl)
  cont_x := ((continuousOn_evC (DxR hΩ P)).mono (prod_mono hS subset_rfl)).congr fun p hp =>
    (hasDerivAt_evC_x hΩ P (hS hp.1) p.2).deriv

theorem deriv_evC_x (hΩ : IsOpen Ω) (P : TR Ω) {x : ℂ} (hx : x ∈ Ω) (θ : ℝ) :
    deriv (fun y => evC P y θ) x = evC (DxR hΩ P) x θ :=
  (hasDerivAt_evC_x hΩ P hx θ).deriv

theorem deriv_evC_θ (P : TR Ω) (x : ℂ) (θ : ℝ) :
    deriv (fun θ' => evC P x θ') θ = evC (DθR P) x θ :=
  (hasDerivAt_evC_θ P x θ).deriv

theorem evC_mul (P Q : TR Ω) (x : ℂ) (θ : ℝ) : evC (P * Q) x θ = evC P x θ * evC Q x θ := by
  by_cases hx : x ∈ Ω
  · simp only [evC, extO_of_mem _ hx, map_mul, Pi.mul_apply]
  · simp only [evC, extO_of_not_mem _ hx, mul_zero]

theorem evC_sub (P Q : TR Ω) (x : ℂ) (θ : ℝ) : evC (P - Q) x θ = evC P x θ - evC Q x θ := by
  by_cases hx : x ∈ Ω
  · simp only [evC, extO_of_mem _ hx, map_sub, Pi.sub_apply]
  · simp only [evC, extO_of_not_mem _ hx, sub_zero]

theorem evC_sum {ι : Type*} (s : Finset ι) (P : ι → TR Ω) (x : ℂ) (θ : ℝ) :
    evC (∑ i ∈ s, P i) x θ = ∑ i ∈ s, evC (P i) x θ := by
  by_cases hx : x ∈ Ω
  · simp only [evC, extO_of_mem _ hx, map_sum, Finset.sum_apply]
  · simp only [evC, extO_of_not_mem _ hx, Finset.sum_const_zero]

theorem evC_coordR {x : ℂ} (hx : x ∈ Ω) (θ : ℝ) : evC (coordR Ω) x θ = x := by
  rw [coordR, evC_single, extO_of_mem _ hx]
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  rfl

theorem evC_algebraMap {x : ℂ} (hx : x ∈ Ω) (θ : ℝ) (c : ℂ) :
    evC (algebraMap ℂ (TR Ω) c) x θ = c := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, evC_single, extO_of_mem _ hx]
  simp

theorem evC_trigR {x : ℂ} (hx : x ∈ Ω) (θ : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    evC (trigR Ω s c) x θ = ∑ n ∈ s, c n * cexp ((n : ℂ) * θ * I) := by
  rw [trigR, evC_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [evC_single, extO_of_mem _ hx]
  rfl

end Trig

end Separatrix.Laplace
