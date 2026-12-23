module

public import Separatrix.Dynamics.TwoAction
public import Separatrix.Dynamics.Theorems23

/-!
# Gallavotti's Hamiltonian and the trajectories of the invariant manifolds

Section 1.1 of the paper. The objects of Theorem 1 in the original variables, without
any reference to the constructions of the proof.

* `trigR`, `trigR2`: the real functions `m(θ)`, `f(α)` of the even trigonometric polynomials
  (`TrigPoly`, `TrigPoly2`), `m(θ) = Σ m̂_n cos nθ`, `f(α) = Σ f̂_{j,ℓ} cos(jα₁ + ℓα₂)`.
* `Ham`: the Hamiltonian (1.1), `H = ω·A + I²/(2J) + [Jg² + V(α)](cos φ - 1)`,
  `V(α) = ε f(α) + ε' m(2α₂)` (`Vpert`); `Ham_equations`: its partial derivatives.
* `IsWuTraj`, `IsWsTraj`: **the trajectories of the unstable and stable manifolds** of the torus
  `{I = 0, φ = 0, A = 0}` with the first arrival at the section `φ = π` at `t = 0` with the
  angles `α` (backwards in time for the stable manifold), Section 1.1.
* `IsWuTraj.reflect`, `IsWsTraj.reflect`: reversibility.
* `actU_of_hamilton`: the actions at `t = 0` of the solution of Hamilton's equations with `A → 0`
  as `t → -∞` are the integrals (1.3) (`actU`).
* `IsWuTraj.dimless`, `IsUnstableTraj.toWu` and the versions for `W^s`: the passage to the
  dimensionless variables of Section 2.1, `q(s) = φ(s/g)`, `p = I/(Jg)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-! ## Real trigonometric polynomials -/

/-- `m(θ) = Σ_n m̂_n cos nθ`. -/
def trigR (m : TrigPoly) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(m.deg : ℤ)) m.deg, m.coeff n * Real.cos (n * θ)

/-- `f(α) = Σ_{j,ℓ} f̂_{j,ℓ} cos(jα₁ + ℓα₂)`. -/
def trigR2 (f : TrigPoly2) (α : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    f.coeff (j, ℓ) * Real.cos (j * α.1 + ℓ * α.2)

theorem trigR_neg (m : TrigPoly) (θ : ℝ) : trigR m (-θ) = trigR m θ := by
  unfold trigR
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_neg, Real.cos_neg]

theorem trigR2_neg (f : TrigPoly2) (α : ℝ × ℝ) : trigR2 f (-α) = trigR2 f α := by
  unfold trigR2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg, ← neg_add, Real.cos_neg]

theorem trigR_cast (m : TrigPoly) (θ : ℝ) : ((trigR m θ : ℝ) : ℂ) = m.evalC θ := by
  have h1 : m.evalC θ = (m.evalC θ + m.evalC (-θ)) / 2 := by
    rw [evalC_neg]
    ring
  rw [h1]
  unfold trigR Separatrix.Borel.TrigPoly.evalC
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.cos]
  have e1 : (n : ℂ) * -(θ : ℂ) * I = -((n : ℂ) * (θ : ℂ)) * I := by ring
  rw [e1]
  ring

theorem evalC2_neg (f : TrigPoly2) (α : ℂ × ℂ) : f.evalC (-α) = f.evalC α := by
  unfold Separatrix.Dynamics.TrigPoly2.evalC
  have hI : ∀ a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, -a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun j _ => ?_
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun ℓ _ => ?_
  have h2 : f.coeff (-j, -ℓ) = f.coeff (j, ℓ) := f.coeff_neg (j, ℓ)
  simp only [h2, Prod.fst_neg, Prod.snd_neg]
  congr 2
  push_cast
  ring

theorem trigR2_cast (f : TrigPoly2) (α : ℝ × ℝ) :
    ((trigR2 f α : ℝ) : ℂ) = f.evalC (Two.toC α) := by
  have h1 : f.evalC (Two.toC α) = (f.evalC (Two.toC α) + f.evalC (-Two.toC α)) / 2 := by
    rw [evalC2_neg]
    ring
  rw [h1]
  unfold trigR2 Separatrix.Dynamics.TrigPoly2.evalC Two.toC
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Complex.cos]
  have e1 : I * ((j : ℂ) * (α.1 : ℂ) + (ℓ : ℂ) * (α.2 : ℂ))
      = ((j : ℂ) * (α.1 : ℂ) + (ℓ : ℂ) * (α.2 : ℂ)) * I := by ring
  have e2 : I * ((j : ℂ) * (-((α.1 : ℂ), (α.2 : ℂ)) : ℂ × ℂ).1
      + (ℓ : ℂ) * (-((α.1 : ℂ), (α.2 : ℂ)) : ℂ × ℂ).2)
      = -((j : ℂ) * (α.1 : ℂ) + (ℓ : ℂ) * (α.2 : ℂ)) * I := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  rw [e1, e2]
  ring

/-- `M(θ) = m(2θ)` for `M = dilate2 m`. -/
theorem evalC_dilate2 (m : TrigPoly) (θ : ℂ) : (dilate2 m).evalC θ = m.evalC (2 * θ) := by
  unfold Separatrix.Borel.TrigPoly.evalC
  have hinj : Set.InjOn (fun k : ℤ => 2 * k)
      (Finset.Icc (-(m.deg : ℤ)) m.deg : Finset ℤ) := fun a _ b _ h => by
    have : 2 * a = 2 * b := h
    omega
  have h1 : ∑ k ∈ Finset.Icc (-(m.deg : ℤ)) m.deg, (m.coeff k : ℂ) * cexp (k * (2 * θ) * I)
      = ∑ n ∈ (Finset.Icc (-(m.deg : ℤ)) m.deg).image fun k : ℤ => 2 * k,
        ((dilate2 m).coeff n : ℂ) * cexp (n * θ * I) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (dilate2 m).coeff (2 * k) = m.coeff k := by
      change (if 2 * k % 2 = 0 then m.coeff (2 * k / 2) else 0) = m.coeff k
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    rw [h2]
    congr 2
    push_cast
    ring
  rw [h1]
  symm
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [Finset.mem_Icc] at hk ⊢
    change -((2 * m.deg : ℕ) : ℤ) ≤ 2 * k ∧ 2 * k ≤ ((2 * m.deg : ℕ) : ℤ)
    push_cast
    omega
  · have h3 : (dilate2 m).coeff n = 0 := by
      change (if n % 2 = 0 then m.coeff (n / 2) else 0) = 0
      split_ifs with h
      · refine m.coeff_eq_zero _ ?_
        by_contra h4
        rw [not_lt, abs_le] at h4
        refine hn' (Finset.mem_image.mpr ⟨n / 2, Finset.mem_Icc.mpr h4, ?_⟩)
        omega
      · rfl
    rw [h3]
    simp

/-! ## The Hamiltonian system -/

/-- **The Hamiltonian (1.1)**: `H = ω·A + I²/(2J) + [Jg² + V(α)](cos φ - 1)`. -/
def Ham (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω A α : ℝ × ℝ) (I φ : ℝ) : ℝ :=
  ω.1 * A.1 + ω.2 * A.2 + I ^ 2 / (2 * J) + (J * g ^ 2 + V α) * (Real.cos φ - 1)

/-- **Hamilton's equations**: `∂H/∂I = I/J`, `-∂H/∂φ = [Jg² + V(α)] sin φ`, `∂H/∂A = ω`,
`-∂H/∂α = ∂_α V(α) (1 - cos φ)`. -/
theorem Ham_equations {J g : ℝ} (hJ : 0 < J) {V : ℝ × ℝ → ℝ} {ω A α : ℝ × ℝ} {I φ : ℝ}
    (hV : DifferentiableAt ℝ V α) :
    HasDerivAt (fun I => Ham J g V ω A α I φ) (I / J) I ∧
      HasDerivAt (fun φ => Ham J g V ω A α I φ) (-((J * g ^ 2 + V α) * Real.sin φ)) φ ∧
      HasFDerivAt (fun A => Ham J g V ω A α I φ)
        (ω.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + ω.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) A ∧
      HasFDerivAt (fun α => Ham J g V ω A α I φ) (-((1 - Real.cos φ) • fderiv ℝ V α)) α := by
  unfold Ham
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (((hasDerivAt_id I).pow 2).div_const (2 * J)).const_add (ω.1 * A.1 + ω.2 * A.2)
    refine (h1.add_const _).congr_deriv ?_
    simp
    field_simp
  · have h1 := ((Real.hasDerivAt_cos φ).sub_const 1).const_mul (J * g ^ 2 + V α)
    refine (h1.const_add _).congr_deriv ?_
    ring
  · have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := A)).const_mul ω.1
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := A)).const_mul ω.2
    exact ((h1.add h2).add_const _).add_const _
  · have h1 := (hV.hasFDerivAt.const_add (J * g ^ 2)).mul_const (Real.cos φ - 1)
    refine (h1.const_add _).congr_fderiv ?_
    ext <;>
    · simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring

/-- **A trajectory of the unstable manifold `W^u`** of the torus `{I = 0, φ = 0, A = 0}` of the
Hamiltonian system (1.1), parametrized by the angles `α` at the moment `t = 0` of the first arrival
at the section `φ = π`: Hamilton's equations `φ' = I/J`, `I' = [Jg² + V(α + ωt)] sin φ` for
`t < 0`, continuity up to `t = 0`, `φ(0) = π`, `0 < φ(t) < π` for `t < 0` and `(φ, I) → (0, 0)` as
`t → -∞`. -/
structure IsWuTraj (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Iic 0)
  cont_I : ContinuousOn I (Iic 0)
  deriv_φ : ∀ t < 0, HasDerivAt φ (I t / J) t
  deriv_I : ∀ t < 0, HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = π
  first : ∀ t < 0, 0 < φ t ∧ φ t < π
  lim_φ : Tendsto φ atBot (𝓝 0)
  lim_I : Tendsto I atBot (𝓝 0)

/-- **A trajectory of the stable manifold `W^s`** with the angles `α` at the moment `t = 0` of the
last passage through `φ = π`: the same for `t ≥ 0`, `π < φ(t) < 2π` for `t > 0` and
`(φ, I) → (2π, 0)` as `t → +∞`. -/
structure IsWsTraj (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Ici 0)
  cont_I : ContinuousOn I (Ici 0)
  deriv_φ : ∀ t : ℝ, 0 < t → HasDerivAt φ (I t / J) t
  deriv_I : ∀ t : ℝ, 0 < t → HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = π
  last : ∀ t : ℝ, 0 < t → π < φ t ∧ φ t < 2 * π
  lim_φ : Tendsto φ atTop (𝓝 (2 * π))
  lim_I : Tendsto I atTop (𝓝 0)

/-- **Reversibility**: for an even `V` the involution `(φ, I, α) ↦ (2π - φ, I, -α)`, `t ↦ -t`, takes
a trajectory of `W^u` to a trajectory of `W^s`. -/
theorem IsWuTraj.reflect {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ I : ℝ → ℝ}
    (hV : ∀ β, V (-β) = V β) (h : IsWuTraj J g V ω α φ I) :
    IsWsTraj J g V ω (-α) (fun t => 2 * π - φ (-t)) fun t => I (-t) := by
  refine ⟨continuousOn_const.sub (continuousOn_comp_neg_Ici h.cont_φ),
    continuousOn_comp_neg_Ici h.cont_I, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (h.deriv_φ (-t) (by linarith)).comp t (hasDerivAt_neg t)
    exact (h1.const_sub (2 * π)).congr_deriv (by ring)
  · have h1 := (h.deriv_I (-t) (by linarith)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    have e : α + -t • ω = -(-α + t • ω) := by rw [neg_smul, neg_add, neg_neg]
    rw [Real.sin_two_pi_sub, e, hV]
    ring
  · simp only [neg_zero, h.arrival]
    ring
  · obtain ⟨h1, h2⟩ := h.first (-t) (by linarith)
    constructor <;> linarith
  · have h1 := (h.lim_φ.comp tendsto_neg_atTop_atBot).const_sub (2 * π)
    rw [sub_zero] at h1
    exact h1
  · exact h.lim_I.comp tendsto_neg_atTop_atBot

/-- Reversibility for a trajectory of `W^s`. -/
theorem IsWsTraj.reflect {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ I : ℝ → ℝ}
    (hV : ∀ β, V (-β) = V β) (h : IsWsTraj J g V ω α φ I) :
    IsWuTraj J g V ω (-α) (fun t => 2 * π - φ (-t)) fun t => I (-t) := by
  refine ⟨continuousOn_const.sub (continuousOn_comp_neg_Iic h.cont_φ),
    continuousOn_comp_neg_Iic h.cont_I, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (h.deriv_φ (-t) (by linarith)).comp t (hasDerivAt_neg t)
    exact (h1.const_sub (2 * π)).congr_deriv (by ring)
  · have h1 := (h.deriv_I (-t) (by linarith)).comp t (hasDerivAt_neg t)
    refine h1.congr_deriv ?_
    have e : α + -t • ω = -(-α + t • ω) := by rw [neg_smul, neg_add, neg_neg]
    rw [Real.sin_two_pi_sub, e, hV]
    ring
  · simp only [neg_zero, h.arrival]
    ring
  · obtain ⟨h1, h2⟩ := h.last (-t) (by linarith)
    constructor <;> linarith
  · have h1 := (h.lim_φ.comp tendsto_neg_atBot_atTop).const_sub (2 * π)
    rw [sub_self] at h1
    exact h1
  · exact h.lim_I.comp tendsto_neg_atBot_atTop

/-- **The integral (1.3)**: if `A_i` solves Hamilton's equation `A_i' = -∂H/∂α_i` along the
trajectory and `A_i → 0` as `t → -∞`, then `A_i(0) = ∫_{-∞}^0 ∂_{α_i} V(α + ωt)(1 - cos φ) dt`. -/
theorem actU_of_hamilton {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ : ℝ → ℝ} {A : ℝ → ℝ × ℝ}
    (h1i : IntegrableOn (fun t : ℝ => fderiv ℝ V (α + t • ω) (1, 0) * (1 - Real.cos (φ t)))
      (Iic 0))
    (h2i : IntegrableOn (fun t : ℝ => fderiv ℝ V (α + t • ω) (0, 1) * (1 - Real.cos (φ t)))
      (Iic 0))
    (hc : ContinuousOn A (Iic 0))
    (h1 : ∀ t < 0, HasDerivAt (fun s => (A s).1)
      (fderiv ℝ V (α + t • ω) (1, 0) * (1 - Real.cos (φ t))) t)
    (h2 : ∀ t < 0, HasDerivAt (fun s => (A s).2)
      (fderiv ℝ V (α + t • ω) (0, 1) * (1 - Real.cos (φ t))) t)
    (hlim : Tendsto A atBot (𝓝 0)) : A 0 = actU V ω α φ := by
  have hc0 := hc 0 self_mem_Iic
  have e1 := integral_Iic_of_hasDerivAt_of_tendsto (a := 0)
    (continuous_fst.continuousAt.comp_continuousWithinAt hc0) (fun t ht => h1 t ht) h1i
    ((continuous_fst.tendsto (0 : ℝ × ℝ)).comp hlim)
  have e2 := integral_Iic_of_hasDerivAt_of_tendsto (a := 0)
    (continuous_snd.continuousAt.comp_continuousWithinAt hc0) (fun t ht => h2 t ht) h2i
    ((continuous_snd.tendsto (0 : ℝ × ℝ)).comp hlim)
  unfold actU
  rw [e1, e2]
  ext <;> simp

/-! ## The passage to the dimensionless variables -/

/-- The change of time `s = gt` in a trajectory of the unstable manifold. -/
theorem IsUnstableTraj.rescale {k q p : ℝ → ℝ} {g : ℝ} (hg : 0 < g) (h : IsUnstableTraj k q p) :
    IsUnstableTraj (fun s => k (s / g) / g ^ 2) (fun s => q (s / g)) fun s => p (s / g) / g := by
  have hm : ∀ s : ℝ, s ≤ 0 → s / g ≤ 0 := fun s hs => div_nonpos_of_nonpos_of_nonneg hs hg.le
  have hm' : ∀ s : ℝ, s < 0 → s / g < 0 := fun s hs => div_neg_of_neg_of_pos hs hg
  have hcd : Continuous fun s : ℝ => s / g := continuous_id.div_const g
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s / g) (1 / g) s := fun s =>
    (hasDerivAt_id s).div_const g
  have hlim : Tendsto (fun s : ℝ => s / g) atBot atBot := tendsto_id.atBot_div_const hg
  refine ⟨h.cont_q.comp hcd.continuousOn fun s hs => hm s hs,
    (h.cont_p.comp hcd.continuousOn fun s hs => hm s hs).div_const g, fun s hs => ?_,
    fun s hs => ?_, by simp only [zero_div, h.at_zero], fun s hs => h.first _ (hm' s hs),
    h.lim_q.comp hlim, ?_⟩
  · exact ((h.deriv_q _ (hm' s hs)).comp s (hd s)).congr_deriv (by ring)
  · exact (((h.deriv_p _ (hm' s hs)).comp s (hd s)).div_const g).congr_deriv (by ring)
  · have := (h.lim_p.comp hlim).div_const g
    rwa [zero_div] at this

section

variable {J g : ℝ} {V Vt : ℝ × ℝ → ℝ} {ω ωt α : ℝ × ℝ} {φ I : ℝ → ℝ}

/-- **The dimensionless variables** `q(s) = φ(s/g)`, `p(s) = I(s/g)/(Jg)`, `V = Jg² Ṽ`,
`ω = g ω̃` for a trajectory of `W^u`. -/
theorem IsWuTraj.dimless (hJ : 0 < J) (hg : 0 < g) (hV : V = (J * g ^ 2) • Vt) (hω : ω = g • ωt)
    (h : IsWuTraj J g V ω α φ I) :
    IsUnstableTraj (fun s => 1 + Vt (α + s • ωt)) (fun s => φ (s / g))
      fun s => I (s / g) / (J * g) := by
  have h1 : IsUnstableTraj (fun t => (J * g ^ 2 + V (α + t • ω)) / J) φ fun t => I t / J := by
    refine ⟨h.cont_φ, h.cont_I.div_const J, h.deriv_φ, fun t ht => ?_, h.arrival, h.first,
      h.lim_φ, ?_⟩
    · exact ((h.deriv_I t ht).div_const J).congr_deriv (by ring)
    · have := h.lim_I.div_const J
      rwa [zero_div] at this
  have h2 := h1.rescale hg
  have e1 : (fun s : ℝ => (J * g ^ 2 + V (α + (s / g) • ω)) / J / g ^ 2)
      = fun s => 1 + Vt (α + s • ωt) := by
    funext s
    have e : (s / g) • ω = s • ωt := by
      rw [hω, smul_smul, div_mul_cancel₀ _ hg.ne']
    rw [e, hV, Pi.smul_apply, smul_eq_mul]
    field_simp
  have e2 : (fun s : ℝ => I (s / g) / J / g) = fun s => I (s / g) / (J * g) := by
    funext s
    rw [div_div]
  rw [e1, e2] at h2
  exact h2

/-- The converse: a dimensionless trajectory gives a trajectory of `W^u`. -/
theorem IsUnstableTraj.toWu (hJ : 0 < J) (hg : 0 < g) (hV : V = (J * g ^ 2) • Vt)
    (hω : ω = g • ωt) {q p : ℝ → ℝ} (h : IsUnstableTraj (fun s => 1 + Vt (α + s • ωt)) q p) :
    IsWuTraj J g V ω α (fun t => q (g * t)) fun t => J * g * p (g * t) := by
  have h1 := h.rescale (inv_pos.mpr hg)
  have hq : (fun s : ℝ => q (s / g⁻¹)) = fun t => q (g * t) := by
    funext s
    rw [div_inv_eq_mul, mul_comm]
  have hp : (fun s : ℝ => p (s / g⁻¹) / g⁻¹) = fun t => g * p (g * t) := by
    funext s
    rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm s g, mul_comm]
  rw [hq, hp] at h1
  refine ⟨h1.cont_q, ?_, fun t ht => ?_, fun t ht => ?_, h1.at_zero, h1.first, h1.lim_q, ?_⟩
  · have := h1.cont_p.const_smul J
    refine this.congr fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine (h1.deriv_q t ht).congr_deriv ?_
    field_simp
  · have h2 := (h1.deriv_p t ht).const_mul J
    have e : (fun t => J * (g * p (g * t))) = fun t => J * g * p (g * t) := by
      funext s
      ring
    rw [e] at h2
    refine h2.congr_deriv ?_
    have e3 : t / g⁻¹ = g * t := by rw [div_inv_eq_mul, mul_comm]
    have e4 : (g * t) • ωt = t • ω := by rw [hω, smul_smul, mul_comm]
    simp only [e3, e4]
    rw [hV, Pi.smul_apply, smul_eq_mul]
    field_simp
  · have h2 := h1.lim_p.const_mul J
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    ring

/-- The change to the dimensionless variables for a trajectory of `W^s`. -/
theorem IsWsTraj.dimless (hJ : 0 < J) (hg : 0 < g) (hV : V = (J * g ^ 2) • Vt) (hω : ω = g • ωt)
    (h : IsWsTraj J g V ω α φ I) :
    IsStableTraj (fun s => 1 + Vt (α + s • ωt)) (fun s => φ (s / g))
      fun s => I (s / g) / (J * g) := by
  have h1 : IsStableTraj (fun t => (J * g ^ 2 + V (α + t • ω)) / J) φ fun t => I t / J := by
    refine ⟨h.cont_φ, h.cont_I.div_const J, h.deriv_φ, fun t ht => ?_, h.arrival, h.last,
      h.lim_φ, ?_⟩
    · exact ((h.deriv_I t ht).div_const J).congr_deriv (by ring)
    · have := h.lim_I.div_const J
      rwa [zero_div] at this
  have h2 := (h1.reflect.rescale hg).reflect
  have e1 : (fun s : ℝ => (J * g ^ 2 + V (α + -(-s / g) • ω)) / J / g ^ 2)
      = fun s => 1 + Vt (α + s • ωt) := by
    funext s
    have e : -(-s / g) • ω = s • ωt := by
      rw [hω, smul_smul]
      congr 1
      field_simp
    rw [e, hV, Pi.smul_apply, smul_eq_mul]
    field_simp
  have e2 : (fun s : ℝ => I (-(-s / g)) / J / g) = fun s => I (s / g) / (J * g) := by
    funext s
    rw [div_div, neg_div, neg_neg]
  have e3 : (fun s : ℝ => 2 * π - (2 * π - φ (-(-s / g)))) = fun s => φ (s / g) := by
    funext s
    rw [neg_div, neg_neg]
    ring
  rw [e1, e2, e3] at h2
  exact h2

/-- The converse for `W^s`. -/
theorem IsStableTraj.toWs (hJ : 0 < J) (hg : 0 < g) (hV : V = (J * g ^ 2) • Vt)
    (hω : ω = g • ωt) {q p : ℝ → ℝ} (h : IsStableTraj (fun s => 1 + Vt (α + s • ωt)) q p) :
    IsWsTraj J g V ω α (fun t => q (g * t)) fun t => J * g * p (g * t) := by
  have h1 := (h.reflect.rescale (inv_pos.mpr hg)).reflect
  have e0 : ∀ s : ℝ, -(-s / g⁻¹) = g * s := by
    intro s
    rw [div_inv_eq_mul]
    ring
  have hq : (fun s : ℝ => 2 * π - (2 * π - q (-(-s / g⁻¹)))) = fun t => q (g * t) := by
    funext s
    rw [e0]
    ring
  have hp : (fun s : ℝ => p (-(-s / g⁻¹)) / g⁻¹) = fun t => g * p (g * t) := by
    funext s
    rw [e0, div_inv_eq_mul, mul_comm]
  rw [hq, hp] at h1
  refine ⟨h1.cont_q, ?_, fun t ht => ?_, fun t ht => ?_, h1.at_zero, h1.last, h1.lim_q, ?_⟩
  · have := h1.cont_p.const_smul J
    refine this.congr fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine (h1.deriv_q t ht).congr_deriv ?_
    field_simp
  · have h2 := (h1.deriv_p t ht).const_mul J
    have e : (fun t => J * (g * p (g * t))) = fun t => J * g * p (g * t) := by
      funext s
      ring
    rw [e] at h2
    refine h2.congr_deriv ?_
    have e4 : (g * t) • ωt = t • ω := by rw [hω, smul_smul, mul_comm]
    simp only [e0, e4]
    rw [hV, Pi.smul_apply, smul_eq_mul]
    field_simp
  · have h2 := h1.lim_p.const_mul J
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    ring

end

end Separatrix.Dynamics
