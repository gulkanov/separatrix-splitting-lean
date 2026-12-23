module

public import Separatrix.Dynamics.Theorem1
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimensionless problem (Section 2.1) and the splitting determinant

The splitting `Δ` of (1.4) is the determinant of the Jacobian
matrix of `A^u - A^s` at `α = 0`, where the actions `A^u`, `A^s` are the integrals (1.3) along the
trajectories of the unstable and stable manifolds with `φ(0) = π` and angles `α` at `t = 0`. The
existence and uniqueness of these trajectories are Lemmas 5.2–5.3; here the trajectories enter as
families `φ^u(α, t)`, `φ^s(α, t)`.

* `omegaH`: the frequencies `ω = (√η ω̄₁, ω̄₂/√η)` of (1.1); `Vpert`: the perturbation
  `V(α) = ε f(α) + ε' m(2α₂)`; for the dimensionless amplitudes `(τ, μ)` the same expression is
  `K - 1 = μ M(θ) + τ f(α)` with `M(θ) = m(2θ)` (formula (2.2)).
* `actU`, `actS`: the actions (1.3) (and (2.4) in the dimensionless variables) along given
  trajectories; `splitDet`: `det ∂_α(A^u - A^s)|_{α=0}` (formulas (1.4), (2.5)).
* `pendulum_rescale`: if `φ` solves the pendulum equation (1.2), then `q(s) = φ(s/g)` solves the
  dimensionless equation (2.2) with the parameters (2.1).
* `actU_rescale`, `actS_rescale`, `splitDet_rescale`: **formula (2.6)**: for the trajectories
  `φ(t) = q(gt)` the actions satisfy `A = Jg Ã`, and `Δ = (Jg)² F`.
* `splitDet_reflect`: **the reduction to `ω̄₂ > 0`** (Section 2.1): under the change
  `(α₂, A₂) ↦ (-α₂, -A₂)`, which replaces `ω̄₂` by `-ω̄₂` and `f(α₁, α₂)` by `f(α₁, -α₂)`, the
  determinant does not change (for even `m`).
* `theorem_1_splitDet`: **Theorem 1 for the splitting determinant (1.4)** of the trajectories
  `φ(t) = q(gt)`, if the determinant of the dimensionless trajectories `q` satisfies
  Proposition 2.1 (for real `τ` the function `F` of Proposition 2.1 is the determinant (2.5)).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory
open scoped Real

/-- The frequencies `ω = (√η ω̄₁, ω̄₂/√η)` of (1.1). -/
def omegaH (ω₁ ω₂ η : ℝ) : ℝ × ℝ := (√η * ω₁, ω₂ / √η)

/-- The perturbation `V(α) = ε f(α) + ε' m(2α₂)` of (1.1); with `(τ, μ)` in place of `(ε, ε')`
it is `K - 1 = τ f + μ M` of (2.2), `M(θ) = m(2θ)`. -/
def Vpert (ε ε' : ℝ) (f : ℝ × ℝ → ℝ) (m : ℝ → ℝ) (α : ℝ × ℝ) : ℝ :=
  ε * f α + ε' * m (2 * α.2)

/-- The actions (1.3) along a trajectory `φ` of the unstable branch with angles `α` at `t = 0`:
`A^u_i(α) = ∫_{-∞}^0 ∂_{α_i} V(α + ωt) (1 - cos φ(t)) dt`. -/
def actU (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ : ℝ → ℝ) : ℝ × ℝ :=
  (∫ t in Iic (0 : ℝ), fderiv ℝ V (α + t • ω) (1, 0) * (1 - Real.cos (φ t)),
    ∫ t in Iic (0 : ℝ), fderiv ℝ V (α + t • ω) (0, 1) * (1 - Real.cos (φ t)))

/-- The actions along a trajectory `φ` of the stable branch:
`A^s_i(α) = -∫_0^∞ ∂_{α_i} V(α + ωt) (1 - cos φ(t)) dt`. -/
def actS (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ : ℝ → ℝ) : ℝ × ℝ :=
  (-∫ t in Ioi (0 : ℝ), fderiv ℝ V (α + t • ω) (1, 0) * (1 - Real.cos (φ t)),
    -∫ t in Ioi (0 : ℝ), fderiv ℝ V (α + t • ω) (0, 1) * (1 - Real.cos (φ t)))

/-- **The splitting determinant** `det ∂_α(A^u - A^s)|_{α=0}` (formulas (1.4), (2.5)) of the
families of trajectories `φu α`, `φs α`. -/
def splitDet (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (φu φs : ℝ × ℝ → ℝ → ℝ) : ℝ :=
  LinearMap.det
    ((fderiv ℝ (fun α => actU V ω α (φu α) - actS V ω α (φs α)) 0 :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))

/-! ## The rescaling of time -/

/-- **The pendulum equation in dimensionless form**: if `J φ'' = [Jg² + V(α + ωt)] sin φ`
(equation (1.2)), then `q(s) = φ(s/g)` satisfies
`q'' = [1 + V(α + ωs/g)/(Jg²)] sin q` (equation (2.2) with the parameters (2.1)). -/
theorem pendulum_rescale {φ φ' φ'' : ℝ → ℝ} {J g : ℝ} {V : ℝ × ℝ → ℝ} {α ω : ℝ × ℝ}
    (hJ : 0 < J) (hg : 0 < g)
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t)
    (heq : ∀ t, J * φ'' t = (J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) (s : ℝ) :
    HasDerivAt (fun s => φ (s / g)) (φ' (s / g) / g) s ∧
      HasDerivAt (fun s => φ' (s / g) / g) (φ'' (s / g) / g ^ 2) s ∧
      φ'' (s / g) / g ^ 2
        = (1 + V (α + s • (g⁻¹ • ω)) / (J * g ^ 2)) * Real.sin (φ (s / g)) := by
  have hd : HasDerivAt (fun s : ℝ => s / g) (1 / g) s := (hasDerivAt_id s).div_const g
  refine ⟨?_, ?_, ?_⟩
  · exact ((h1 (s / g)).comp s hd).congr_deriv (by ring)
  · exact (((h2 (s / g)).comp s hd).div_const g).congr_deriv (by ring)
  · have e : s • (g⁻¹ • ω) = (s / g) • ω := by
      rw [smul_smul, div_eq_mul_inv]
    rw [e]
    have := heq (s / g)
    field_simp
    linarith

/-- `∫_{-∞}^0 H(bx) dx = b⁻¹ ∫_{-∞}^0 H` for `b > 0`. -/
theorem integral_comp_mul_left_Iic_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E) {b : ℝ} (hb : 0 < b) :
    ∫ x in Iic (0 : ℝ), H (b * x) = b⁻¹ • ∫ x in Iic (0 : ℝ), H x := by
  have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x => H (b * x))
  have h2 := integral_comp_mul_left_Ioi (fun u => H (-u)) (0 : ℝ) hb
  have h3 := integral_comp_neg_Ioi (0 : ℝ) H
  simp only [neg_zero, mul_zero] at h1 h2 h3
  rw [← h1, ← h3, ← h2]
  congr 1
  funext x
  ring_nf

/-- The rescaling of one component of the unstable action. -/
theorem actU_comp_rescale {V Vt : ℝ × ℝ → ℝ} {ω ωt α : ℝ × ℝ} {φ q : ℝ → ℝ} {c g : ℝ}
    (hg : 0 < g) (hV : V = c • Vt) (hω : ω = g • ωt) (hφ : ∀ t, φ t = q (g * t)) (v : ℝ × ℝ) :
    ∫ t in Iic (0 : ℝ), fderiv ℝ V (α + t • ω) v * (1 - Real.cos (φ t))
      = (c / g) * ∫ s in Iic (0 : ℝ), fderiv ℝ Vt (α + s • ωt) v * (1 - Real.cos (q s)) := by
  have hfd : fderiv ℝ V = c • fderiv ℝ Vt := by rw [hV, fderiv_const_smul_field]
  have e : ∀ t : ℝ, fderiv ℝ V (α + t • ω) v * (1 - Real.cos (φ t))
      = c * (fun s => fderiv ℝ Vt (α + s • ωt) v * (1 - Real.cos (q s))) (g * t) := by
    intro t
    simp only [hfd, hω, hφ, smul_smul, Pi.smul_apply, smul_apply,
      smul_eq_mul]
    ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Iic_zero
    (fun s => fderiv ℝ Vt (α + s • ωt) v * (1 - Real.cos (q s))) hg, smul_eq_mul]
  ring

/-- The rescaling of one component of the stable action. -/
theorem actS_comp_rescale {V Vt : ℝ × ℝ → ℝ} {ω ωt α : ℝ × ℝ} {φ q : ℝ → ℝ} {c g : ℝ}
    (hg : 0 < g) (hV : V = c • Vt) (hω : ω = g • ωt) (hφ : ∀ t, φ t = q (g * t)) (v : ℝ × ℝ) :
    ∫ t in Ioi (0 : ℝ), fderiv ℝ V (α + t • ω) v * (1 - Real.cos (φ t))
      = (c / g) * ∫ s in Ioi (0 : ℝ), fderiv ℝ Vt (α + s • ωt) v * (1 - Real.cos (q s)) := by
  have hfd : fderiv ℝ V = c • fderiv ℝ Vt := by rw [hV, fderiv_const_smul_field]
  have e : ∀ t : ℝ, fderiv ℝ V (α + t • ω) v * (1 - Real.cos (φ t))
      = c * (fun s => fderiv ℝ Vt (α + s • ωt) v * (1 - Real.cos (q s))) (g * t) := by
    intro t
    simp only [hfd, hω, hφ, smul_smul, Pi.smul_apply, smul_apply,
      smul_eq_mul]
    ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi
    (fun s => fderiv ℝ Vt (α + s • ωt) v * (1 - Real.cos (q s))) 0 hg, smul_eq_mul, mul_zero]
  ring

/-- **Formula (2.6) for the actions**: for `V = c Ṽ`, `ω = g ω̃` and `φ(t) = q(gt)`,
`A^u = (c/g) Ã^u` and `A^s = (c/g) Ã^s` (with `c = Jg²`: `A = Jg Ã`). -/
theorem actU_rescale {V Vt : ℝ × ℝ → ℝ} {ω ωt α : ℝ × ℝ} {φ q : ℝ → ℝ} {c g : ℝ}
    (hg : 0 < g) (hV : V = c • Vt) (hω : ω = g • ωt) (hφ : ∀ t, φ t = q (g * t)) :
    actU V ω α φ = (c / g) • actU Vt ωt α q := by
  simp only [actU, Prod.smul_mk, smul_eq_mul]
  rw [actU_comp_rescale hg hV hω hφ, actU_comp_rescale hg hV hω hφ]

theorem actS_rescale {V Vt : ℝ × ℝ → ℝ} {ω ωt α : ℝ × ℝ} {φ q : ℝ → ℝ} {c g : ℝ}
    (hg : 0 < g) (hV : V = c • Vt) (hω : ω = g • ωt) (hφ : ∀ t, φ t = q (g * t)) :
    actS V ω α φ = (c / g) • actS Vt ωt α q := by
  simp only [actS, Prod.smul_mk, smul_eq_mul]
  rw [actS_comp_rescale hg hV hω hφ, actS_comp_rescale hg hV hω hφ, Prod.mk.injEq]
  constructor <;> ring

/-- `det (k L) = k² det L` on `ℝ²`. -/
theorem det_smul_prod (k : ℝ) (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det (k • L) = k ^ 2 * LinearMap.det L := by
  rw [LinearMap.det_smul, Module.finrank_prod, Module.finrank_self]

/-- **Formula (2.6)**: for `V = c Ṽ`, `ω = g ω̃` and trajectories `φ(α, t) = q(α, gt)`, the
splitting determinants satisfy `Δ = (c/g)² F` (with `c = Jg²`: `Δ = (Jg)² F`). -/
theorem splitDet_rescale {V Vt : ℝ × ℝ → ℝ} {ω ωt : ℝ × ℝ} {φu φs qu qs : ℝ × ℝ → ℝ → ℝ}
    {c g : ℝ} (hg : 0 < g) (hV : V = c • Vt) (hω : ω = g • ωt)
    (hu : ∀ α t, φu α t = qu α (g * t)) (hs : ∀ α t, φs α t = qs α (g * t)) :
    splitDet V ω φu φs = (c / g) ^ 2 * splitDet Vt ωt qu qs := by
  have hfun : (fun α => actU V ω α (φu α) - actS V ω α (φs α))
      = (c / g) • fun α => actU Vt ωt α (qu α) - actS Vt ωt α (qs α) := by
    funext α
    rw [actU_rescale hg hV hω (hu α), actS_rescale hg hV hω (hs α), Pi.smul_apply, smul_sub]
  simp only [splitDet]
  rw [hfun, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul,
    det_smul_prod]

/-- The perturbation in the original variables is `Jg²` times the dimensionless one:
`ε f + ε' m(2α₂) = Jg² (τ f + μ M)` with `τ = ε/(Jg²)`, `μ = ε'/(Jg²)`. -/
theorem Vpert_scale {J g ε ε' : ℝ} (hJ : 0 < J) (hg : 0 < g) (f : ℝ × ℝ → ℝ) (m : ℝ → ℝ) :
    Vpert ε ε' f m = (J * g ^ 2) • Vpert (ε / (J * g ^ 2)) (ε' / (J * g ^ 2)) f m := by
  funext α
  simp only [Vpert, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The frequencies: `ω = g (ν, 1/h)` with `ν = ω̄₁ √η/g`, `h = g √η/ω̄₂` (formula (2.1)). -/
theorem omegaH_scale {g ω₁ ω₂ η : ℝ} (hg : 0 < g) (hη : 0 < η) (hω₂ : ω₂ ≠ 0) :
    omegaH ω₁ ω₂ η = g • ((ω₁ * √η / g, 1 / (g * √η / ω₂)) : ℝ × ℝ) := by
  have hs : 0 < √η := Real.sqrt_pos.mpr hη
  simp only [omegaH, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> field_simp

/-! ## The reduction to `ω̄₂ > 0` -/

/-- The reflection `S(α₁, α₂) = (α₁, -α₂)`. -/
def reflS : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem reflS_apply (α : ℝ × ℝ) : reflS α = (α.1, -α.2) := rfl

theorem reflS_reflS (α : ℝ × ℝ) : reflS (reflS α) = α := by simp

/-- The reflection `S` as a continuous linear equivalence (an involution). -/
def reflE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap reflS reflS
    (ContinuousLinearMap.ext fun α => reflS_reflS α)
    (ContinuousLinearMap.ext fun α => reflS_reflS α)

@[simp] theorem reflE_apply (α : ℝ × ℝ) : reflE α = (α.1, -α.2) := rfl

theorem reflE_one_zero : reflE ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by simp

theorem reflE_zero_one : reflE ((0 : ℝ), (1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

theorem reflE_add_smul (α ω : ℝ × ℝ) (t : ℝ) : reflE (α + t • reflE ω) = reflE α + t • ω := by
  ext
  · simp
  · simp
    ring

/-- The unstable action under the reflection: `A'^u(α) = S A^u(Sα)`. -/
theorem actU_reflect (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ : ℝ → ℝ) :
    actU (V ∘ reflE) (reflE ω) α φ = reflE (actU V ω (reflE α) φ) := by
  have hfd : ∀ β, fderiv ℝ (V ∘ reflE) β
      = (fderiv ℝ V (reflE β)).comp (reflE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    fun β => reflE.comp_right_fderiv
  simp only [actU, hfd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, reflE_add_smul, reflE_one_zero, reflE_zero_one, map_neg,
    neg_mul, integral_neg]
  rfl

/-- The stable action under the reflection: `A'^s(α) = S A^s(Sα)`. -/
theorem actS_reflect (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ : ℝ → ℝ) :
    actS (V ∘ reflE) (reflE ω) α φ = reflE (actS V ω (reflE α) φ) := by
  have hfd : ∀ β, fderiv ℝ (V ∘ reflE) β
      = (fderiv ℝ V (reflE β)).comp (reflE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    fun β => reflE.comp_right_fderiv
  simp only [actS, hfd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, reflE_add_smul, reflE_one_zero, reflE_zero_one, map_neg,
    neg_mul, integral_neg]
  rfl

/-- **The reduction to `ω̄₂ > 0`** (Section 2.1): under the change `(α₂, A₂) ↦ (-α₂, -A₂)` the
perturbation becomes `V ∘ S`, the frequency `S ω` and the trajectories `φ(Sα, t)`; the Jacobian
matrix is multiplied by `S` on both sides, and the splitting determinant does not change. -/
theorem splitDet_reflect (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (φu φs : ℝ × ℝ → ℝ → ℝ) :
    splitDet (V ∘ reflE) (reflE ω) (fun α => φu (reflE α)) (fun α => φs (reflE α))
      = splitDet V ω φu φs := by
  set G : ℝ × ℝ → ℝ × ℝ := fun β => actU V ω β (φu β) - actS V ω β (φs β) with hG
  have hfun : (fun α => actU (V ∘ reflE) (reflE ω) α (φu (reflE α))
      - actS (V ∘ reflE) (reflE ω) α (φs (reflE α))) = reflE ∘ (G ∘ reflE) := by
    funext α
    simp only [Function.comp_apply, hG, actU_reflect, actS_reflect, map_sub]
  simp only [splitDet]
  rw [hfun, reflE.comp_fderiv, reflE.comp_right_fderiv, map_zero]
  have hconj : (((reflE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
      ((fderiv ℝ G 0).comp (reflE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      = (reflE.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∘ₗ
          ((fderiv ℝ G 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∘ₗ
            (reflE.toLinearEquiv.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    rfl
  rw [hconj, LinearMap.det_conj]

/-- The perturbation with `f(α₁, -α₂)` in place of `f` is `V ∘ S` if `m` is even. -/
theorem Vpert_reflect {ε ε' : ℝ} (f : ℝ × ℝ → ℝ) {m : ℝ → ℝ} (hm : ∀ θ, m (-θ) = m θ) :
    Vpert ε ε' (f ∘ reflE) m = Vpert ε ε' f m ∘ reflE := by
  funext α
  simp only [Vpert, Function.comp_apply, reflE_apply, mul_neg, hm]

/-- The frequencies with `-ω̄₂` in place of `ω̄₂` are `S ω`. -/
theorem omegaH_reflect (ω₁ ω₂ η : ℝ) : omegaH ω₁ (-ω₂) η = reflE (omegaH ω₁ ω₂ η) := by
  simp only [omegaH, reflE_apply, neg_div]

/-! ## Theorem 1 for the splitting determinant -/

/-- **Theorem 1 for the splitting determinant (1.4).** Let `q^u_{h,μ,ν,τ}`, `q^s_{h,μ,ν,τ}` be
families of trajectories of the dimensionless problem whose determinant (2.5) is, for real `τ`,
the value of the function `F` of Proposition 2.1, and let `φ(α, t) = q(α, gt)` be the
trajectories in the original time with the parameters (2.1). If `F` satisfies the conclusion of
Proposition 2.1, then the splitting `Δ(η^c, ε', η)` of (1.4) satisfies formula (1.7):
`Δ = [-(8ω̄₂/g³) A G(μ) + o(1)] η^{2c-1/2} exp[-πω̄₂/(2g√η)]`, uniformly in `|ε'| ≤ K`. -/
theorem theorem_1_splitDet {F : ℝ → ℝ → ℝ → ℂ → ℂ} {A : ℝ} {G : ℝ → ℂ} {P : ℕ}
    (hF : Prop21Concl F A G P) {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : ((3 * P + 2 : ℕ) : ℝ) / 2 < c) {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε)
    (f : ℝ × ℝ → ℝ) (m : ℝ → ℝ) (qu qs : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ → ℝ → ℝ)
    (hdet : ∀ h μ ν τ : ℝ,
      (splitDet (Vpert τ μ f m) (ν, 1 / h) (qu h μ ν τ) (qs h μ ν τ) : ℂ) = F h μ ν τ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      ‖(splitDet (Vpert (η ^ c) ε' f m) (omegaH ω₁ ω₂ η)
          (fun α t => qu (g * √η / ω₂) (ε' / (J * g ^ 2)) (ω₁ * √η / g)
            (η ^ c / (J * g ^ 2)) α (g * t))
          (fun α t => qs (g * √η / ω₂) (ε' / (J * g ^ 2)) (ω₁ * √η / g)
            (η ^ c / (J * g ^ 2)) α (g * t)) : ℂ)
        - (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) *
            ((η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η))) : ℝ) : ℂ)‖
        ≤ ε * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
  filter_upwards [theorem_1_of_prop_2_1 (ω₁ := ω₁) hF hJ hg hω₂ hc hK hε, self_mem_nhdsWithin]
    with η h1 hη
  intro ε' hε'
  have hη0 : 0 < η := hη
  rw [splitDet_rescale (c := J * g ^ 2) hg (Vpert_scale hJ hg f m) (omegaH_scale hg hη0 hω₂.ne')
    (fun α t => rfl) (fun α t => rfl)]
  have hk : (J * g ^ 2 / g) ^ 2 = (J * g) ^ 2 := by
    field_simp
  rw [hk]
  convert h1 ε' hε' using 3
  push_cast
  rw [hdet]
  push_cast
  rfl

end Separatrix.Dynamics
