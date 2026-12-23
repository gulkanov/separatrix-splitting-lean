module

public import Separatrix.Dynamics.Polydisc
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Hessian at a critical point (Lemma 7.3, item 2)

Item 2 of Lemma 7.3: `𝒟(0, α) = X(0, 𝔟₀(α))` and `∂_β X(0, β₀) = 0`
give `F = det ∂²_α 𝒟(0, 0) = (det ∂_α 𝔟₀(0))² det ∂²_β X(0, β₀)`.

* `fderiv_fderiv_comp_critical`: at a critical point of `X` the second derivative of `X ∘ b`
  is `D²X(b x)[Db u, Db v]` (the term with `D²b` drops out).
* `hessM`, `jacM`: the Hessian and Jacobian matrices in the basis `(1, 0)`, `(0, 1)` of `ℂ²`;
  `hessM_comp_critical`: `H_{X ∘ b} = Jᵀ H_X J`; **`det_hessM_comp_critical`**:
  `det H_{X ∘ b} = (det J)² det H_X`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Filter Topology

/-- **The second derivative of a composition at a critical point**:
`D²(X ∘ b)(x)[u, v] = D²X(b x)[Db(x) u, Db(x) v]` if `DX(b x) = 0`. -/
theorem fderiv_fderiv_comp_critical {X : ℂ × ℂ → ℂ} {b : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ}
    (hX : ContDiffAt ℂ 2 X (b x)) (hb : ContDiffAt ℂ 2 b x) (hcrit : fderiv ℂ X (b x) = 0)
    (u v : ℂ × ℂ) :
    fderiv ℂ (fderiv ℂ (X ∘ b)) x u v
      = fderiv ℂ (fderiv ℂ X) (b x) (fderiv ℂ b x u) (fderiv ℂ b x v) := by
  have hbc : ContinuousAt b x := hb.continuousAt
  have hXev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ X (b y) := by
    have h := (hX.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    exact hbc.eventually h
  have hbev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ b y :=
    (hb.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have heq : fderiv ℂ (X ∘ b) =ᶠ[𝓝 x] fun y => (fderiv ℂ X (b y)).comp (fderiv ℂ b y) := by
    filter_upwards [hXev, hbev] with y h1 h2
    exact fderiv_comp y h1 h2
  rw [heq.fderiv_eq]
  have hdX : DifferentiableAt ℂ (fderiv ℂ X) (b x) :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y => fderiv ℂ X (b y))
      ((fderiv ℂ (fderiv ℂ X) (b x)).comp (fderiv ℂ b x)) x :=
    hdX.hasFDerivAt.comp x (hb.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℂ b) (fderiv ℂ (fderiv ℂ b) x) x :=
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [(h1.clm_comp h2).fderiv]
  simp [hcrit]

/-- The basis `(1, 0)`, `(0, 1)` of `ℂ²`. -/
def e2 : Fin 2 → ℂ × ℂ := ![(1, 0), (0, 1)]

theorem vec_eq_e2 (w : ℂ × ℂ) : w = w.1 • e2 0 + w.2 • e2 1 := by
  ext <;> simp [e2]

/-- The Hessian matrix `(∂_i ∂_j f)(x)`. -/
def hessM (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => fderiv ℂ (fderiv ℂ f) x (e2 i) (e2 j)

/-- The Jacobian matrix `(∂_j b_i)(x)`. -/
def jacM (b : ℂ × ℂ → ℂ × ℂ) (x : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 then (fderiv ℂ b x (e2 j)).1 else (fderiv ℂ b x (e2 j)).2

/-- `H_{X ∘ b}(x) = Jᵀ H_X(b x) J` at a critical point of `X`. -/
theorem hessM_comp_critical {X : ℂ × ℂ → ℂ} {b : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ}
    (hX : ContDiffAt ℂ 2 X (b x)) (hb : ContDiffAt ℂ 2 b x) (hcrit : fderiv ℂ X (b x) = 0) :
    hessM (X ∘ b) x = (jacM b x).transpose * hessM X (b x) * jacM b x := by
  ext i j
  rw [hessM, fderiv_fderiv_comp_critical hX hb hcrit, vec_eq_e2 (fderiv ℂ b x (e2 i)),
    vec_eq_e2 (fderiv ℂ b x (e2 j))]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, jacM, hessM,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- **Lemma 7.3, item 2**: `det H_{X ∘ b}(x) = (det J)² det H_X(b x)` at a critical point of `X`,
that is, `F = (det ∂_α 𝔟₀)² det ∂²_β X(0, β₀)`. -/
theorem det_hessM_comp_critical {X : ℂ × ℂ → ℂ} {b : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ}
    (hX : ContDiffAt ℂ 2 X (b x)) (hb : ContDiffAt ℂ 2 b x) (hcrit : fderiv ℂ X (b x) = 0) :
    (hessM (X ∘ b) x).det = (jacM b x).det ^ 2 * (hessM X (b x)).det := by
  rw [hessM_comp_critical hX hb hcrit, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

end Separatrix.Dynamics
