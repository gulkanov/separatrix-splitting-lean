module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Osgood's lemma in any number of variables

A function on an open subset of a finite-dimensional complex space that is continuous and
holomorphic along every complex line is analytic (`osgood_lines`); in particular a complex
differentiable function of several variables is analytic (`analyticOnNhd_of_differentiableOn`).
Mathlib has this only for one variable.

The proof is by induction on the dimension. Let `f(x, w)` be a function on `ℂ × E`. On a small
circle `K` around `x₀` the map `Φ(w) = f(·, w)|_K` takes values in the Banach space `C(K, F)`, is
continuous and holomorphic along lines, hence analytic by the induction hypothesis, which is
stated for all Banach spaces of values. By Cauchy's formula `f(x, w)` is a bounded bilinear
function of `Φ(w)` and of the function `(ξ - x)⁻¹ ∈ C(K, ℂ)`, which is analytic in `x`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

section

variable {F : Type*} [NormedAddCommGroup F] {K : Type*} [UniformSpace K]

/-- The slice `ξ ↦ g(p, ξ)` as an element of `C(K, F)` (zero if it is not continuous). -/
def sliceC {P : Type*} (g : P → K → F) (p : P) : C(K, F) :=
  open scoped Classical in if h : Continuous (g p) then ⟨g p, h⟩ else 0

theorem sliceC_apply {P : Type*} {g : P → K → F} {p : P} (h : Continuous (g p)) (ξ : K) :
    sliceC g p ξ = g p ξ := by
  unfold sliceC
  rw [dite_eq_left h]
  rfl

theorem continuous_slice {P : Type*} [TopologicalSpace P] {U : Set P} {g : P → K → F}
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ univ)) {p : P} (hp : p ∈ U) :
    Continuous (g p) := by
  have h1 : Continuous fun ξ : K => ((p, ξ) : P × K) := by fun_prop
  exact continuousOn_univ.mp (hg.comp h1.continuousOn fun ξ _ => ⟨hp, mem_univ _⟩)

variable [CompactSpace K]

theorem continuousOn_sliceC {P : Type*} [UniformSpace P] [LocallyCompactSpace P] {U : Set P}
    (hU : IsOpen U) {g : P → K → F} (hg : ContinuousOn (Function.uncurry g) (U ×ˢ univ)) :
    ContinuousOn (sliceC g) U := by
  have hs : ∀ p ∈ U, Continuous (g p) := fun p hp => continuous_slice hg hp
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ∀ ε > 0, ∀ᶠ q in 𝓝 p, ∀ ξ, dist (g p ξ) (g q ξ) < ε := by
    have h2 := ContinuousOn.tendstoUniformly (f := g) (hU.mem_nhds hp) hg
    exact Metric.tendstoUniformly_iff.mp h2
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h1 (ε / 2) (by positivity), hU.mem_nhds hp] with q hq hqU
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).mpr fun ξ => ?_) (half_lt_self hε)
  rw [sliceC_apply (hs p hp), sliceC_apply (hs q hqU), dist_comm]
  exact (hq ξ).le

variable [NormedSpace ℂ F] [CompleteSpace F]

/-- A function of one complex variable with values in `C(K, F)` that is jointly continuous and
pointwise holomorphic is holomorphic. -/
theorem analyticAt_sliceC {U : Set ℂ} (hU : IsOpen U) {g : ℂ → K → F}
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hd : ∀ ξ, DifferentiableOn ℂ (fun ζ => g ζ ξ) U) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ U) :
    AnalyticAt ℂ (sliceC g) ζ₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hζ₀)
  have hs : ∀ p ∈ U, Continuous (g p) := fun p hp => continuous_slice hg hp
  have hc := continuousOn_sliceC hU hg
  have hsph : sphere ζ₀ r ⊆ U := sphere_subset_closedBall.trans hrU
  have hci : CircleIntegrable (sliceC g) ζ₀ r := (hc.mono hsph).circleIntegrable hr.le
  have hP := hasFPowerSeriesOn_cauchy_integral (f := sliceC g) (c := ζ₀) (R := ⟨r, hr.le⟩) hci hr
  refine (hP.analyticAt).congr ?_
  filter_upwards [ball_mem_nhds ζ₀ hr] with ζ hζ
  ext ξ
  have hζU : ζ ∈ U := hrU (ball_subset_closedBall hζ)
  have hdc : DiffContOnCl ℂ (fun ζ => g ζ ξ) (ball ζ₀ r) :=
    ((hd ξ).mono hrU).diffContOnCl_ball subset_rfl
  have h1 := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hζ
  rw [sliceC_apply (hs ζ hζU), ← h1]
  have hne : ∀ z ∈ sphere ζ₀ r, z - ζ ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    rw [h] at hz
    exact absurd (mem_sphere.mp hz) (ne_of_lt (mem_ball.mp hζ))
  have hcs : ContinuousOn (fun z => (z - ζ)⁻¹ • sliceC g z) (sphere ζ₀ r) :=
    ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) hne) (hc.mono hsph)
  have h2 : ((∮ z in C(ζ₀, r), (z - ζ)⁻¹ • sliceC g z) : C(K, F)) ξ
      = ∮ z in C(ζ₀, r), (z - ζ)⁻¹ • g z ξ := by
    have hci2 := (hcs.circleIntegrable hr.le).out
    have h3 := (ContinuousMap.evalCLM ℂ ξ : C(K, F) →L[ℂ] F).intervalIntegral_comp_comm hci2
    have h5 : ((∮ z in C(ζ₀, r), (z - ζ)⁻¹ • sliceC g z) : C(K, F)) ξ
        = (ContinuousMap.evalCLM ℂ ξ : C(K, F) →L[ℂ] F)
          (∮ z in C(ζ₀, r), (z - ζ)⁻¹ • sliceC g z) := rfl
    rw [h5]
    unfold circleIntegral
    rw [← h3]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h4 : circleMap ζ₀ r θ ∈ U := hsph (circleMap_mem_sphere _ hr.le _)
    simp only [ContinuousMap.evalCLM_apply, smul_apply, sliceC_apply (hs _ h4)]
  change ((2 * π * I : ℂ)⁻¹ • (∮ z in C(ζ₀, r), (z - ζ)⁻¹ • sliceC g z) : C(K, F)) ξ = _
  rw [smul_apply, h2]

end

/-! ## The induction step -/

/-- The property of Osgood's lemma for the space `E` (all complete spaces of values in the
universe `v`). -/
def OsgoodProp.{v} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Set E)
    (f : E → F), IsOpen U → ContinuousOn f U →
      (∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun ζ : ℂ => f (x + ζ • v)) 0) →
        AnalyticOnNhd ℂ f U

/-- The point of the circle with the angle `θ`. -/
def circPt (x₀ : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) : sphere x₀ r :=
  ⟨circleMap x₀ r θ, circleMap_mem_sphere x₀ hr.le θ⟩

theorem continuous_circPt (x₀ : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (circPt x₀ hr) :=
  Continuous.subtype_mk (continuous_circleMap x₀ r) _

/-- The bilinear form `(k, Φ) ↦ ∮ k(ξ) Φ(ξ) dξ` on `C(K, ℂ) × C(K, F)`. -/
def circBil (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (x₀ : ℂ) {r : ℝ}
    (hr : 0 < r) : C(sphere x₀ r, ℂ) →L[ℂ] C(sphere x₀ r, F) →L[ℂ] F :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ
    (fun (k : C(sphere x₀ r, ℂ)) (Φ : C(sphere x₀ r, F)) => ∫ θ in (0 : ℝ)..2 * π,
      deriv (circleMap x₀ r) θ • (k (circPt x₀ hr θ) • Φ (circPt x₀ hr θ)))
    (fun k k' Φ => by
      have hc := continuous_circPt x₀ hr
      have hd : Continuous (deriv (circleMap x₀ r)) := by
        rw [show deriv (circleMap x₀ r) = fun θ => circleMap 0 r θ * I from
          funext fun θ => deriv_circleMap x₀ r θ]
        exact (continuous_circleMap 0 r).mul continuous_const
      rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [add_apply, add_smul, smul_add])
    (fun c k Φ => by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [smul_apply, smul_eq_mul, mul_smul]
      rw [smul_comm (deriv (circleMap x₀ r) θ) c])
    (fun k Φ Φ' => by
      have hc := continuous_circPt x₀ hr
      have hd : Continuous (deriv (circleMap x₀ r)) := by
        rw [show deriv (circleMap x₀ r) = fun θ => circleMap 0 r θ * I from
          funext fun θ => deriv_circleMap x₀ r θ]
        exact (continuous_circleMap 0 r).mul continuous_const
      rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [add_apply, smul_add])
    (fun c k Φ => by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [smul_apply]
      rw [smul_comm (k (circPt x₀ hr θ)) c, smul_comm (deriv (circleMap x₀ r) θ) c]))
    (2 * π * r) (fun k Φ => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := r * (‖k‖ * ‖Φ‖)) fun θ _ => ?_).trans (le_of_eq ?_)
    · rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
        abs_of_pos hr]
      gcongr
      · exact k.norm_coe_le_norm _
      · exact Φ.norm_coe_le_norm _
    · rw [sub_zero, abs_of_pos (by positivity)]
      ring)

theorem circBil_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (x₀ : ℂ) {r : ℝ}
    (hr : 0 < r) (k : C(sphere x₀ r, ℂ)) (Φ : C(sphere x₀ r, F)) :
    circBil F x₀ hr k Φ = ∫ θ in (0 : ℝ)..2 * π,
      deriv (circleMap x₀ r) θ • (k (circPt x₀ hr θ) • Φ (circPt x₀ hr θ)) := rfl

/-- **Cauchy's formula as an analytic family of operators** `L_x : C(K, F) → F`: `L_x Φ = φ(x)` if
`Φ` is the restriction to the circle `K` of a function `φ` holomorphic in the disc. -/
theorem cauchy_kernel_analytic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (x₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℂ → (C(sphere x₀ r, F) →L[ℂ] F), AnalyticOnNhd ℂ L (ball x₀ r) ∧
      ∀ φ : ℂ → F, DiffContOnCl ℂ φ (ball x₀ r) → ∀ Φ : C(sphere x₀ r, F),
        (∀ ξ : sphere x₀ r, Φ ξ = φ ξ) → ∀ x ∈ ball x₀ r, L x Φ = φ x := by
  have hne : ∀ x ∈ ball x₀ r, ∀ ξ : sphere x₀ r, (ξ : ℂ) - x ≠ 0 := fun x hx ξ h => by
    rw [sub_eq_zero] at h
    have h1 := ξ.property
    rw [h] at h1
    exact absurd (mem_sphere.mp h1) (ne_of_lt (mem_ball.mp hx))
  have hk : ContinuousOn (Function.uncurry fun (x : ℂ) (ξ : sphere x₀ r) => ((ξ : ℂ) - x)⁻¹)
      (ball x₀ r ×ˢ univ) := by
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    exact hne p.1 hp.1 p.2
  have hka : AnalyticOnNhd ℂ (sliceC fun (x : ℂ) (ξ : sphere x₀ r) => ((ξ : ℂ) - x)⁻¹)
      (ball x₀ r) := fun x hx =>
    analyticAt_sliceC isOpen_ball hk (fun ξ y hy =>
      (((differentiableAt_const _).sub differentiableAt_id).inv
        (hne y hy ξ)).differentiableWithinAt) hx
  refine ⟨fun x => ((2 * π * I : ℂ)⁻¹) • circBil F x₀ hr
    (sliceC (fun (x : ℂ) (ξ : sphere x₀ r) => ((ξ : ℂ) - x)⁻¹) x), fun x hx => ?_,
    fun φ hφ Φ hΦ x hx => ?_⟩
  · have h1 := AnalyticAt.comp (g := fun k => circBil F x₀ hr k) ((circBil F x₀ hr).analyticAt _)
      (hka x hx)
    exact AnalyticAt.const_smul (c := ((2 * π * I : ℂ)⁻¹)) h1
  · rw [← hφ.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hx, smul_apply, circBil_apply]
    congr 1
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h2 := sliceC_apply (g := fun (x : ℂ) (ξ : sphere x₀ r) => ((ξ : ℂ) - x)⁻¹) (p := x)
      (continuous_slice hk hx) (circPt x₀ hr θ)
    simp only [h2, hΦ]
    rfl

theorem OsgoodProp.prod.{v} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hE : OsgoodProp.{v} E) : OsgoodProp.{v} (ℂ × E) := by
  intro F _ _ _ U f hU hc hd
  rintro ⟨x₀, w₀⟩ hp
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  -- a product neighborhood
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hsub : closedBall x₀ r ×ˢ ball w₀ r ⊆ U := by
    refine subset_trans ?_ hrU
    rw [← closedBall_prod_same]
    exact prod_mono subset_rfl ball_subset_closedBall
  obtain ⟨L, hL, hLc⟩ := cauchy_kernel_analytic (F := F) x₀ hr
  -- the function with values in `C(K, F)`
  have hg : ContinuousOn (Function.uncurry fun (w : E) (ξ : sphere x₀ r) => f ((ξ : ℂ), w))
      (ball w₀ r ×ˢ univ) := by
    have h1 : Continuous fun p : E × sphere x₀ r => ((((p.2 : sphere x₀ r) : ℂ), p.1) : ℂ × E) := by
      fun_prop
    exact hc.comp h1.continuousOn fun p hp' =>
      hsub ⟨sphere_subset_closedBall p.2.property, hp'.1⟩
  have hline : ∀ (p : ℂ × E) (v : ℂ × E) (ζ : ℂ), p + ζ • v ∈ U →
      DifferentiableAt ℂ (fun ζ : ℂ => f (p + ζ • v)) ζ := by
    intro p v ζ hζ
    have h1 := hd _ hζ v
    have h2 : (fun ζ' : ℂ => f (p + ζ' • v)) = fun ζ' : ℂ => (fun η : ℂ => f (p + ζ • v + η • v))
        (ζ' - ζ) := by
      funext ζ'
      simp only
      congr 1
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [h2]
    refine DifferentiableAt.comp (g := fun η : ℂ => f (p + ζ • v + η • v)) ζ ?_ (by fun_prop)
    rw [sub_self]
    exact h1
  have hΦ : AnalyticOnNhd ℂ (sliceC fun (w : E) (ξ : sphere x₀ r) => f ((ξ : ℂ), w))
      (ball w₀ r) := by
    refine hE _ _ _ isOpen_ball (continuousOn_sliceC isOpen_ball hg) fun w hw v => ?_
    -- holomorphic along the line `w + ζ v`
    have hO : IsOpen {ζ : ℂ | w + ζ • v ∈ ball w₀ r} :=
      isOpen_ball.preimage (by fun_prop : Continuous fun ζ : ℂ => w + ζ • v)
    have h0 : (0 : ℂ) ∈ {ζ : ℂ | w + ζ • v ∈ ball w₀ r} := by simpa using hw
    have h1 := analyticAt_sliceC (K := sphere x₀ r) (F := F) hO
      (g := fun (ζ : ℂ) (ξ : sphere x₀ r) => f ((ξ : ℂ), w + ζ • v)) ?_ ?_ h0
    · exact h1.differentiableAt
    · have h2 : Continuous fun p : ℂ × sphere x₀ r => ((w + p.1 • v, p.2) : E × sphere x₀ r) := by
        fun_prop
      exact hg.comp h2.continuousOn fun p hp' => ⟨hp'.1, mem_univ _⟩
    · intro ξ ζ hζ
      have h2 : (((ξ : ℂ), w) : ℂ × E) + ζ • ((0 : ℂ), v) ∈ U := by
        have : (((ξ : ℂ), w) : ℂ × E) + ζ • ((0 : ℂ), v) = ((ξ : ℂ), w + ζ • v) := by simp
        rw [this]
        exact hsub ⟨sphere_subset_closedBall ξ.property, hζ⟩
      have h3 := hline _ _ ζ h2
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun ζ' => ?_)).differentiableWithinAt
      simp
  -- Cauchy's formula in the first variable
  have heq : ∀ p ∈ ball x₀ r ×ˢ ball w₀ r,
      f p = L p.1 (sliceC (fun (w : E) (ξ : sphere x₀ r) => f ((ξ : ℂ), w)) p.2) := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    refine (hLc (fun x => f (x, w)) ?_ _ (fun ξ => ?_) x hx).symm
    · refine DifferentiableOn.diffContOnCl_ball (U := {x | (x, w) ∈ U}) (fun x hx => ?_)
        fun x hx => hsub ⟨hx, hw⟩
      have h2 : ((0 : ℂ), w) + x • ((1 : ℂ), (0 : E)) ∈ U := by simpa using hx
      have h3 := hline _ _ x h2
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun ζ' => ?_)).differentiableWithinAt
      simp
    · exact sliceC_apply (continuous_slice hg hw) ξ
  have hp0 : ((x₀, w₀) : ℂ × E) ∈ ball x₀ r ×ˢ ball w₀ r :=
    ⟨mem_ball_self hr, mem_ball_self hr⟩
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => L p.1) (x₀, w₀) :=
    (hL x₀ hp0.1).comp (analyticAt_fst (p := (x₀, w₀)))
  have h2 : AnalyticAt ℂ (fun p : ℂ × E =>
      sliceC (fun (w : E) (ξ : sphere x₀ r) => f ((ξ : ℂ), w)) p.2) (x₀, w₀) :=
    (hΦ w₀ hp0.2).comp (analyticAt_snd (p := (x₀, w₀)))
  have h3 := AnalyticAt.comp
    (g := fun q : (C(sphere x₀ r, F) →L[ℂ] F) × C(sphere x₀ r, F) => q.1 q.2)
    (f := fun p : ℂ × E => (L p.1,
      sliceC (fun (w : E) (ξ : sphere x₀ r) => f ((ξ : ℂ), w)) p.2)) (x := (x₀, w₀))
    ((ContinuousLinearMap.id ℂ (C(sphere x₀ r, F) →L[ℂ] F)).analyticAt_bilinear _) (h1.prod h2)
  refine h3.congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp0] with p hp'
  exact (heq p hp').symm

/-! ## The theorem -/

theorem OsgoodProp.of_equiv.{v} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (e : E ≃L[ℂ] E') (hE : OsgoodProp.{v} E) :
    OsgoodProp.{v} E' := by
  intro F _ _ _ U f hU hc hd
  have h1 : AnalyticOnNhd ℂ (f ∘ e) (e ⁻¹' U) := by
    refine hE F _ _ (hU.preimage e.continuous) (hc.comp e.continuous.continuousOn fun x hx => hx)
      fun x hx v => ?_
    refine (hd (e x) hx (e v)).congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
    simp
  intro y hy
  have h2 := AnalyticAt.comp (g := f ∘ e) (f := e.symm) (x := y)
    (h1 (e.symm y) (by simpa using hy)) (e.symm.analyticAt y)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp

theorem osgoodProp_pi.{v} : ∀ n : ℕ, OsgoodProp.{v} (Fin n → ℂ)
  | 0 => by
    intro F _ _ _ U f _ _ _ x _
    have h : f = fun _ => f x := by
      funext y
      rw [Subsingleton.elim y x]
    rw [h]
    exact analyticAt_const
  | n + 1 => (OsgoodProp.prod (osgoodProp_pi n)).of_equiv
      (Fin.consEquivL ℂ fun _ : Fin (n + 1) => ℂ)

/-- **Osgood's lemma in several variables**: a continuous function on an open subset of a
finite-dimensional complex space that is holomorphic along every complex line is analytic. -/
theorem osgood_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E} {f : E → F}
    (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun ζ : ℂ => f (x + ζ • v)) 0) :
    AnalyticOnNhd ℂ f U := by
  have e : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (osgoodProp_pi _).of_equiv e F U f hU hc hd

/-- A complex differentiable function of several variables is analytic. -/
theorem analyticOnNhd_of_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  refine osgood_lines hU hf.continuousOn fun x hx v => ?_
  refine DifferentiableAt.comp (g := f) (0 : ℂ) ?_ (by fun_prop)
  rw [zero_smul, add_zero]
  exact hf.differentiableAt (hU.mem_nhds hx)

/-- The same for a locally bounded function: the continuity follows from Schwarz's lemma. -/
theorem osgood_lines_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hb : ∀ x ∈ U, ∃ B, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B)
    (hd : ∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun ζ : ℂ => f (x + ζ • v)) 0) :
    AnalyticOnNhd ℂ f U := by
  refine osgood_lines hU (fun x hx => ContinuousAt.continuousWithinAt ?_) hd
  obtain ⟨B, hB⟩ := hb x hx
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hB)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hrU (mem_ball_self hr)).2
  -- `|f(y) - f(x)| ≤ (2B + 1)|y - x|/r`
  have hlip : ∀ y ∈ ball x r, dist (f y) (f x) ≤ (2 * B + 1) / r * dist y x := by
    intro y hy
    rcases eq_or_ne y x with rfl | hne
    · simp
    have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨v, hv⟩ : ∃ v : E, v = (((‖y - x‖ : ℝ) : ℂ)⁻¹) • (y - x) := ⟨_, rfl⟩
    have hv1 : ‖v‖ = 1 := by
      rw [hv, norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ hn.ne']
    have hmem : ∀ ζ ∈ ball (0 : ℂ) r, x + ζ • v ∈ ball x r := fun ζ hζ => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv1, mul_one]
      exact mem_ball_zero_iff.mp hζ
    have hdiff : DifferentiableOn ℂ (fun ζ : ℂ => f (x + ζ • v)) (ball 0 r) := by
      intro ζ hζ
      have h1 := hd _ (hrU (hmem ζ hζ)).1 v
      have h2 : (fun ζ' : ℂ => f (x + ζ' • v))
          = fun ζ' : ℂ => (fun η : ℂ => f (x + ζ • v + η • v)) (ζ' - ζ) := by
        funext ζ'
        simp only
        congr 1
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [h2]
      refine (DifferentiableAt.comp (g := fun η : ℂ => f (x + ζ • v + η • v)) ζ ?_
        (by fun_prop)).differentiableWithinAt
      rw [sub_self]
      exact h1
    have hmaps : MapsTo (fun ζ : ℂ => f (x + ζ • v)) (ball 0 r)
        (ball (f (x + (0 : ℂ) • v)) (2 * B + 1)) := by
      intro ζ hζ
      rw [zero_smul, add_zero, mem_ball, dist_eq_norm]
      have h1 := (hrU (hmem ζ hζ)).2
      have h2 := (hrU (mem_ball_self hr)).2
      calc ‖f (x + ζ • v) - f x‖ ≤ ‖f (x + ζ • v)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add h1 h2
        _ < 2 * B + 1 := by linarith
    have hζ : ((‖y - x‖ : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_real, norm_norm, ← dist_eq_norm]
      exact hy
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff
      (hmaps.mono_right ball_subset_closedBall) hζ
    have h4 : x + ((‖y - x‖ : ℝ) : ℂ) • v = y := by
      rw [hv, smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hn.ne'), one_smul]
      abel
    simp only [h4, zero_smul, add_zero] at h3
    rwa [dist_zero_right, norm_real, norm_norm, ← dist_eq_norm] at h3
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h5 : Tendsto (fun y => (2 * B + 1) / r * dist y x) (𝓝 x) (𝓝 0) := by
    have h6 : Continuous fun y => (2 * B + 1) / r * dist y x := by fun_prop
    have h7 := h6.tendsto x
    simpa using h7
  refine squeeze_zero' (Eventually.of_forall fun y => dist_nonneg) ?_ h5
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact hlip y hy

end Separatrix.Dynamics
