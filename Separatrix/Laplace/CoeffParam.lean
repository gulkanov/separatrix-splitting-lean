module

public import Separatrix.Laplace.TaylorZ
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Taylor coefficients in `z` depending on parameters (Section 11.1)

* `hasDerivAt_coeffZ`, `continuousOn_coeffZ`: the Taylor coefficient `coeffZ r j (F y)` of a family
  of functions is differentiable, resp. continuous, in the parameter `y` (differentiation under the
  integral sign on the circle `|z| = r`).
* `Analytic3 D σ R Φ`: `Φ(x, θ, z)` is analytic on `D × 𝕋_σ × {|z| < R}`. The partial derivatives
  `Analytic3.dx`, `Analytic3.dθ` are again analytic there (`Analytic3.dx_analytic`,
  `Analytic3.dθ_analytic`).
* `coeffFn r Φ j x θ = [z^j] Φ(x, θ, z)` for real `θ`. For `Φ` as above its derivatives in `x` and
  in `θ` are the coefficients of `∂ₓΦ`, `∂_θΦ` (`hasDerivAt_coeffFn_x`, `hasDerivAt_coeffFn_θ`),
  and it is continuous on `D × ℝ` (`continuousOn_coeffFn`).
* `Reg S d`: the regularity of `d(x, θ)` that Lemma 11.3 uses; `lemma_11_3_reg` is Lemma 11.3 in
  these terms. `Reg` is closed under linear combinations, and the coefficients `coeffFn r Φ j` of a
  `2π`-periodic `Φ` satisfy it (`reg_coeffFn`).
* `coeffFn_eq`: if `Φ` satisfies the equation `x [(1 - Φ) Φₓ - i Φ_θ] = 2Φ - Φ² + z g` of (11.6),
  its coefficients satisfy (11.7).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric Finset
open scoped Real Interval

/-! ## Coefficients depending on a parameter -/

theorem coeffZ_eq_integral (r : ℝ) (j : ℕ) (f : ℂ → ℂ) :
    coeffZ r j f = (2 * π * I)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      circleMap 0 r θ * I * ((circleMap 0 r θ ^ (j + 1))⁻¹ * f (circleMap 0 r θ)) := by
  simp only [coeffZ, circleIntegral, deriv_circleMap, smul_eq_mul]

theorem continuous_coeffZ_integrand {r : ℝ} (hr : 0 < r) (j : ℕ) {G : ℂ → ℂ}
    (hG : ContinuousOn G (sphere (0 : ℂ) r)) :
    Continuous fun θ : ℝ =>
      circleMap 0 r θ * I * ((circleMap 0 r θ ^ (j + 1))⁻¹ * G (circleMap 0 r θ)) :=
  ((continuous_circleMap 0 r).mul continuous_const).mul
    ((continuous_inv_circleMap_pow hr (j + 1)).mul
      (hG.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere 0 hr.le)))

theorem coeffZ_congr {r : ℝ} (hr : 0 < r) (j : ℕ) {f h : ℂ → ℂ}
    (hfh : EqOn f h (sphere (0 : ℂ) r)) : coeffZ r j f = coeffZ r j h := by
  have e : EqOn (fun z => (z ^ (j + 1))⁻¹ * f z) (fun z => (z ^ (j + 1))⁻¹ * h z)
      (sphere (0 : ℂ) r) := fun z hz => by simp only [hfh hz]
  rw [coeffZ, coeffZ, circleIntegral.integral_congr hr.le e]

/-- **Differentiation of a Taylor coefficient in a parameter** `y ∈ 𝕜`, `𝕜 = ℝ` or `ℂ`. -/
theorem hasDerivAt_coeffZ {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] {r : ℝ} (hr : 0 < r)
    (j : ℕ) {F F' : 𝕜 → ℂ → ℂ} {y₀ : 𝕜} {V : Set 𝕜} (hV : V ∈ 𝓝 y₀) {K : ℝ}
    (hd : ∀ y ∈ V, ∀ z ∈ sphere (0 : ℂ) r, HasDerivAt (fun y => F y z) (F' y z) y)
    (hb : ∀ y ∈ V, ∀ z ∈ sphere (0 : ℂ) r, ‖F' y z‖ ≤ K)
    (hc : ∀ y ∈ V, ContinuousOn (F y) (sphere (0 : ℂ) r))
    (hc' : ContinuousOn (F' y₀) (sphere (0 : ℂ) r)) :
    HasDerivAt (fun y => coeffZ r j (F y)) (coeffZ r j (F' y₀)) y₀ := by
  simp only [coeffZ_eq_integral]
  have hsph : ∀ θ : ℝ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π)
    (F := fun y θ => circleMap 0 r θ * I * ((circleMap 0 r θ ^ (j + 1))⁻¹ * F y (circleMap 0 r θ)))
    (F' := fun y θ =>
      circleMap 0 r θ * I * ((circleMap 0 r θ ^ (j + 1))⁻¹ * F' y (circleMap 0 r θ)))
    (x₀ := y₀) (bound := fun _ => r * (r ^ (j + 1))⁻¹ * K) hV
    (Filter.eventually_of_mem hV fun y hy =>
      (continuous_coeffZ_integrand hr j (hc y hy)).aestronglyMeasurable)
    ((continuous_coeffZ_integrand hr j (hc y₀ (mem_of_mem_nhds hV))).intervalIntegrable _ _)
    (continuous_coeffZ_integrand hr j hc').aestronglyMeasurable
    (Eventually.of_forall fun θ _ y hy => by
      have h1 : ‖circleMap 0 r θ * I * ((circleMap 0 r θ ^ (j + 1))⁻¹ * F' y (circleMap 0 r θ))‖
          = r * (r ^ (j + 1))⁻¹ * ‖F' y (circleMap 0 r θ)‖ := by
        simp only [norm_mul, norm_inv, norm_pow, norm_circleMap_zero, norm_I, abs_of_pos hr,
          mul_one]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hb y hy _ (hsph θ)) (by positivity))
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ y hy =>
      ((hd y hy _ (hsph θ)).const_mul ((circleMap 0 r θ ^ (j + 1))⁻¹)).const_mul
        (circleMap 0 r θ * I))
  exact key.2.const_mul _

/-- **Continuity of a Taylor coefficient in a parameter.** -/
theorem continuousOn_coeffZ {X : Type*} [TopologicalSpace X] {r : ℝ} (hr : 0 < r) (j : ℕ)
    {F : X → ℂ → ℂ} {V : Set X}
    (hF : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (V ×ˢ sphere (0 : ℂ) r)) :
    ContinuousOn (fun y => coeffZ r j (F y)) V := by
  simp only [coeffZ_eq_integral]
  refine continuousOn_const.mul ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hsph : ∀ θ : ℝ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le
  have hG : Continuous fun q : V × ℝ => F q.1 (circleMap 0 r q.2) :=
    hF.comp_continuous (f := fun q : V × ℝ => ((q.1 : X), circleMap 0 r q.2))
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        ((continuous_circleMap 0 r).comp continuous_snd))
      fun q => ⟨q.1.property, hsph q.2⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (y : V) (θ : ℝ) =>
      circleMap 0 r θ * I * ((circleMap 0 r θ ^ (j + 1))⁻¹ * F y (circleMap 0 r θ)))
    ((((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const).mul
      (((continuous_inv_circleMap_pow hr (j + 1)).comp continuous_snd).mul hG)) 0 (2 * π)

/-- `[z⁰] f = f(0)`. -/
theorem coeffZ_zero {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) : coeffZ r 0 f = f 0 := by
  have h := hasSum_coeffZ hr hrR hf (w := 0) (by rw [norm_zero]; exact hr)
  have h0 : HasSum (fun j => coeffZ r j f * (0 : ℂ) ^ j) (coeffZ r 0 f) := by
    convert hasSum_ite_eq 0 (coeffZ r 0 f) using 1
    funext j
    split_ifs with hj
    · rw [hj, pow_zero, mul_one]
    · rw [zero_pow hj, mul_zero]
  exact h0.unique h

/-! ## Functions analytic in `(x, θ, z)` -/

theorem isOpen_strip (σ : ℝ) : IsOpen (strip σ) :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

theorem ofReal_mem_strip {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) : (θ : ℂ) ∈ strip σ := by
  change |(θ : ℂ).im| < σ
  rw [ofReal_im, abs_zero]
  exact hσ

/-- `Φ(x, θ, z)` is analytic on `D × 𝕋_σ × {|z| < R}`. -/
def Analytic3 (D : Set ℂ) (σ R : ℝ) (Φ : ℂ → ℂ → ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => Φ p.1 p.2.1 p.2.2) (D ×ˢ strip σ ×ˢ ball (0 : ℂ) R)

namespace Analytic3

variable {D : Set ℂ} {σ R : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ}

/-- The partial derivative `∂ₓΦ`. -/
def dx (Φ : ℂ → ℂ → ℂ → ℂ) : ℂ → ℂ → ℂ → ℂ := fun x θ z => deriv (fun y => Φ y θ z) x

/-- The partial derivative `∂_θΦ`. -/
def dθ (Φ : ℂ → ℂ → ℂ → ℂ) : ℂ → ℂ → ℂ → ℂ := fun x θ z => deriv (fun θ' => Φ x θ' z) θ

theorem isOpen_dom (hD : IsOpen D) : IsOpen (D ×ˢ strip σ ×ˢ ball (0 : ℂ) R) :=
  hD.prod ((isOpen_strip σ).prod isOpen_ball)

theorem continuousOn (h : Analytic3 D σ R Φ) :
    ContinuousOn (fun p : ℂ × ℂ × ℂ => Φ p.1 p.2.1 p.2.2) (D ×ˢ strip σ ×ˢ ball (0 : ℂ) R) :=
  AnalyticOnNhd.continuousOn h

theorem analyticAt_x (h : Analytic3 D σ R Φ) {x θ z : ℂ} (hx : x ∈ D) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R) : AnalyticAt ℂ (fun y => Φ y θ z) x := by
  have hm : AnalyticAt ℂ (fun y : ℂ => (y, (θ, z))) x := analyticAt_id.prod analyticAt_const
  exact (h (x, θ, z) ⟨hx, hθ, hz⟩).comp_of_eq hm rfl

theorem analyticAt_θ (h : Analytic3 D σ R Φ) {x θ z : ℂ} (hx : x ∈ D) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R) : AnalyticAt ℂ (fun θ' => Φ x θ' z) θ := by
  have hm : AnalyticAt ℂ (fun θ' : ℂ => (x, (θ', z))) θ :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  exact (h (x, θ, z) ⟨hx, hθ, hz⟩).comp_of_eq hm rfl

theorem analyticAt_z (h : Analytic3 D σ R Φ) {x θ z : ℂ} (hx : x ∈ D) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R) : AnalyticAt ℂ (Φ x θ) z := by
  have hm : AnalyticAt ℂ (fun z' : ℂ => (x, (θ, z'))) z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (h (x, θ, z) ⟨hx, hθ, hz⟩).comp_of_eq hm rfl

theorem differentiableOn_z (h : Analytic3 D σ R Φ) {x θ : ℂ} (hx : x ∈ D) (hθ : θ ∈ strip σ) :
    DifferentiableOn ℂ (Φ x θ) (ball (0 : ℂ) R) := fun _ hz =>
  (h.analyticAt_z hx hθ hz).differentiableAt.differentiableWithinAt

theorem hasDerivAt_x (h : Analytic3 D σ R Φ) {x θ z : ℂ} (hx : x ∈ D) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R) : HasDerivAt (fun y => Φ y θ z) (dx Φ x θ z) x :=
  (h.analyticAt_x hx hθ hz).differentiableAt.hasDerivAt

theorem hasDerivAt_θ (h : Analytic3 D σ R Φ) {x θ z : ℂ} (hx : x ∈ D) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R) : HasDerivAt (fun θ' => Φ x θ' z) (dθ Φ x θ z) θ :=
  (h.analyticAt_θ hx hθ hz).differentiableAt.hasDerivAt

/-- The derivative in a real `θ` is the complex one. -/
theorem hasDerivAt_θ_real (h : Analytic3 D σ R Φ) (hσ : 0 < σ) {x z : ℂ} (hx : x ∈ D)
    (hz : z ∈ ball (0 : ℂ) R) (θ : ℝ) :
    HasDerivAt (fun θ' : ℝ => Φ x θ' z) (dθ Φ x θ z) θ :=
  (h.hasDerivAt_θ hx (ofReal_mem_strip hσ θ) hz).comp_ofReal

theorem dx_eq_fderiv (h : Analytic3 D σ R Φ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ D ×ˢ strip σ ×ˢ ball (0 : ℂ) R) :
    dx Φ p.1 p.2.1 p.2.2
      = fderiv ℂ (fun q : ℂ × ℂ × ℂ => Φ q.1 q.2.1 q.2.2) p ((1 : ℂ), (0 : ℂ × ℂ)) := by
  have hF := (h p hp).differentiableAt.hasFDerivAt
  have hι : HasDerivAt (fun y : ℂ => (y, p.2)) ((1 : ℂ), (0 : ℂ × ℂ)) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  exact (HasFDerivAt.comp_hasDerivAt (x := p.1) (f := fun y : ℂ => (y, p.2)) hF hι).deriv

theorem dθ_eq_fderiv (h : Analytic3 D σ R Φ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ D ×ˢ strip σ ×ˢ ball (0 : ℂ) R) :
    dθ Φ p.1 p.2.1 p.2.2
      = fderiv ℂ (fun q : ℂ × ℂ × ℂ => Φ q.1 q.2.1 q.2.2) p ((0 : ℂ), ((1 : ℂ), (0 : ℂ))) := by
  have hF := (h p hp).differentiableAt.hasFDerivAt
  have hι : HasDerivAt (fun θ' : ℂ => (p.1, (θ', p.2.2))) ((0 : ℂ), ((1 : ℂ), (0 : ℂ))) p.2.1 :=
    HasDerivAt.prodMk (hasDerivAt_const p.2.1 p.1)
      (HasDerivAt.prodMk (hasDerivAt_id p.2.1) (hasDerivAt_const p.2.1 p.2.2))
  exact (HasFDerivAt.comp_hasDerivAt (x := p.2.1) (f := fun θ' : ℂ => (p.1, (θ', p.2.2))) hF
    hι).deriv

theorem analyticAt_fderiv_apply (h : Analytic3 D σ R Φ) (v : ℂ × ℂ × ℂ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ D ×ˢ strip σ ×ˢ ball (0 : ℂ) R) :
    AnalyticAt ℂ (fun q => fderiv ℂ (fun q : ℂ × ℂ × ℂ => Φ q.1 q.2.1 q.2.2) q v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (AnalyticOnNhd.fderiv h p hp)

/-- `∂ₓΦ` is analytic. -/
theorem dx_analytic (h : Analytic3 D σ R Φ) (hD : IsOpen D) : Analytic3 D σ R (dx Φ) := by
  intro p hp
  refine (h.analyticAt_fderiv_apply ((1 : ℂ), (0 : ℂ × ℂ)) hp).congr ?_
  filter_upwards [(isOpen_dom hD).mem_nhds hp] with q hq
  exact (h.dx_eq_fderiv hq).symm

/-- `∂_θΦ` is analytic. -/
theorem dθ_analytic (h : Analytic3 D σ R Φ) (hD : IsOpen D) : Analytic3 D σ R (dθ Φ) := by
  intro p hp
  refine (h.analyticAt_fderiv_apply ((0 : ℂ), ((1 : ℂ), (0 : ℂ))) hp).congr ?_
  filter_upwards [(isOpen_dom hD).mem_nhds hp] with q hq
  exact (h.dθ_eq_fderiv hq).symm

end Analytic3

/-! ## Taylor coefficients of an analytic `Φ(x, θ, z)` -/

/-- The Taylor coefficient `[z^j] Φ(x, θ, z)` for real `θ`, computed on the circle `|z| = r`. -/
def coeffFn (r : ℝ) (Φ : ℂ → ℂ → ℂ → ℂ) (j : ℕ) (x : ℂ) (θ : ℝ) : ℂ := coeffZ r j (Φ x θ)

section coeffFn

open Analytic3

variable {D : Set ℂ} {σ R r : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ}

theorem sphere_subset_ball (hrR : r < R) : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) R :=
  sphere_subset_closedBall.trans (closedBall_subset_ball hrR)

/-- **The derivative in `x` of a coefficient** is the coefficient of `∂ₓΦ`. -/
theorem hasDerivAt_coeffFn_x (h : Analytic3 D σ R Φ) (hD : IsOpen D) (hσ : 0 < σ) (hr : 0 < r)
    (hrR : r < R) (j : ℕ) {x : ℂ} (hx : x ∈ D) (θ : ℝ) :
    HasDerivAt (fun y => coeffFn r Φ j y θ) (coeffFn r (dx Φ) j x θ) x := by
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp hD x hx
  have hθ := ofReal_mem_strip hσ θ
  have hcb : closedBall x (ε / 2) ⊆ D := (closedBall_subset_ball (by linarith)).trans hεD
  have hK : closedBall x (ε / 2) ×ˢ ({(θ : ℂ)} ×ˢ sphere (0 : ℂ) r)
      ⊆ D ×ˢ strip σ ×ˢ ball (0 : ℂ) R := fun q hq =>
    ⟨hcb hq.1, by rw [mem_singleton_iff.mp hq.2.1]; exact hθ, sphere_subset_ball hrR hq.2.2⟩
  obtain ⟨K, hKb⟩ := ((isCompact_closedBall x (ε / 2)).prod
    (isCompact_singleton.prod (isCompact_sphere 0 r))).exists_bound_of_continuousOn
    ((h.dx_analytic hD).continuousOn.mono hK)
  refine hasDerivAt_coeffZ hr j (V := ball x (ε / 2)) (ball_mem_nhds x (by linarith)) (K := K)
    (fun y hy z hz => h.hasDerivAt_x (hcb (ball_subset_closedBall hy)) hθ
      (sphere_subset_ball hrR hz))
    (fun y hy z hz => hKb (y, (θ : ℂ), z) ⟨ball_subset_closedBall hy, rfl, hz⟩)
    (fun y hy => (h.differentiableOn_z (hcb (ball_subset_closedBall hy)) hθ).continuousOn.mono
      (sphere_subset_ball hrR))
    (((h.dx_analytic hD).differentiableOn_z hx hθ).continuousOn.mono (sphere_subset_ball hrR))

/-- **The derivative in `θ` of a coefficient** is the coefficient of `∂_θΦ`. -/
theorem hasDerivAt_coeffFn_θ (h : Analytic3 D σ R Φ) (hD : IsOpen D) (hσ : 0 < σ) (hr : 0 < r)
    (hrR : r < R) (j : ℕ) {x : ℂ} (hx : x ∈ D) (θ : ℝ) :
    HasDerivAt (fun θ' : ℝ => coeffFn r Φ j x θ') (coeffFn r (dθ Φ) j x θ) θ := by
  have hK : ({x} : Set ℂ) ×ˢ (((fun t : ℝ => (t : ℂ)) '' closedBall θ 1) ×ˢ sphere (0 : ℂ) r)
      ⊆ D ×ˢ strip σ ×ˢ ball (0 : ℂ) R := by
    rintro q ⟨hq1, ⟨t, -, ht⟩, hq3⟩
    refine ⟨by rw [mem_singleton_iff.mp hq1]; exact hx, ?_, sphere_subset_ball hrR hq3⟩
    rw [← ht]
    exact ofReal_mem_strip hσ t
  obtain ⟨K, hKb⟩ := (isCompact_singleton.prod
    (((isCompact_closedBall θ 1).image continuous_ofReal).prod
      (isCompact_sphere 0 r))).exists_bound_of_continuousOn
    ((h.dθ_analytic hD).continuousOn.mono hK)
  refine hasDerivAt_coeffZ hr j (V := ball θ 1) (ball_mem_nhds θ one_pos) (K := K)
    (F := fun (t : ℝ) (z : ℂ) => Φ x t z) (F' := fun (t : ℝ) (z : ℂ) => dθ Φ x t z)
    (fun t _ z hz => h.hasDerivAt_θ_real hσ hx (sphere_subset_ball hrR hz) t)
    (fun t ht z hz => hKb (x, (t : ℂ), z)
      ⟨rfl, ⟨t, ball_subset_closedBall ht, rfl⟩, hz⟩)
    (fun t _ => (h.differentiableOn_z hx (ofReal_mem_strip hσ t)).continuousOn.mono
      (sphere_subset_ball hrR))
    (((h.dθ_analytic hD).differentiableOn_z hx (ofReal_mem_strip hσ θ)).continuousOn.mono
      (sphere_subset_ball hrR))

/-- **Continuity of a coefficient** in `(x, θ)`. -/
theorem continuousOn_coeffFn (h : Analytic3 D σ R Φ) (hσ : 0 < σ) (hr : 0 < r) (hrR : r < R)
    (j : ℕ) : ContinuousOn (Function.uncurry (coeffFn r Φ j)) (D ×ˢ univ) := by
  have hmap : ContinuousOn (fun p : (ℂ × ℝ) × ℂ => Φ p.1.1 p.1.2 p.2)
      ((D ×ˢ univ) ×ˢ sphere (0 : ℂ) r) := by
    refine h.continuousOn.comp (f := fun p : (ℂ × ℝ) × ℂ => (p.1.1, ((p.1.2 : ℂ), p.2)))
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_ofReal.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)).continuousOn ?_
    rintro p ⟨⟨hp1, -⟩, hp2⟩
    exact ⟨hp1, ofReal_mem_strip hσ _, sphere_subset_ball hrR hp2⟩
  exact continuousOn_coeffZ hr j (F := fun (p : ℂ × ℝ) => Φ p.1 p.2) hmap

theorem coeffFn_periodic (hr : 0 < r) (hrR : r < R) {x : ℂ}
    (hper : ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R, Φ x ((θ + 2 * π : ℝ) : ℂ) z = Φ x θ z) (j : ℕ)
    (θ : ℝ) : coeffFn r Φ j x (θ + 2 * π) = coeffFn r Φ j x θ :=
  coeffZ_congr hr j fun z hz => hper θ z (sphere_subset_ball hrR hz)

/-- **Cauchy's inequality** for a coefficient. -/
theorem norm_coeffFn_le (hr : 0 < r) {M : ℝ} {x : ℂ} {θ : ℝ}
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖Φ x θ z‖ ≤ M) (j : ℕ) : ‖coeffFn r Φ j x θ‖ ≤ M / r ^ j :=
  norm_coeffZ_le hr hb j

end coeffFn

/-! ## The regularity used in Lemma 11.3 -/

/-- The regularity of `d(x, θ)` used in Lemma 11.3: holomorphic in `x ∈ S`, differentiable and
`2π`-periodic in real `θ`, and `d`, `∂ₓd` continuous on `S × ℝ`. -/
structure Reg (S : Set ℂ) (d : ℂ → ℝ → ℂ) : Prop where
  diff_x : ∀ x ∈ S, ∀ θ : ℝ, DifferentiableAt ℂ (fun y => d y θ) x
  diff_θ : ∀ x ∈ S, ∀ θ : ℝ, DifferentiableAt ℝ (d x) θ
  per : ∀ x ∈ S, ∀ θ : ℝ, d x (θ + 2 * π) = d x θ
  cont : ContinuousOn (Function.uncurry d) (S ×ˢ univ)
  cont_x : ContinuousOn (Function.uncurry fun x θ => deriv (fun y => d y θ) x) (S ×ˢ univ)

/-- **Lemma 11.3** for functions with the regularity `Reg`. -/
theorem lemma_11_3_reg {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {x₀ : ℂ} (hray₀ : ∀ t : ℝ, 0 ≤ t → x₀ + t ∈ S)
    {x₁ : ℂ} {α : ℝ} (hα : Real.cos α < 0) (hray₁ : ∀ t : ℝ, 0 ≤ t → x₁ + t * cexp (α * I) ∈ S)
    {d : ℂ → ℝ → ℂ} (hd : Reg S d) {C : ℝ}
    (hb : ∀ x ∈ S, x ≠ 0 → ∀ θ : ℝ, ‖d x θ‖ ≤ C / ‖x‖)
    (heq : ∀ x ∈ S, ∀ θ : ℝ,
      x * (deriv (fun y => d y θ) x - I * deriv (d x) θ) - 2 * d x θ = 0) :
    ∀ x ∈ S, ∀ θ : ℝ, d x θ = 0 :=
  lemma_11_3 hSo hSc hray₀ hα hray₁ (fun x hx θ => (hd.diff_x x hx θ).hasDerivAt)
    (fun x hx θ => (hd.diff_θ x hx θ).hasDerivAt) hd.per hd.cont hd.cont_x hb heq

namespace Reg

variable {S T : Set ℂ} {d d₁ d₂ : ℂ → ℝ → ℂ}

theorem mono (h : Reg S d) (hT : T ⊆ S) : Reg T d where
  diff_x x hx := h.diff_x x (hT hx)
  diff_θ x hx := h.diff_θ x (hT hx)
  per x hx := h.per x (hT hx)
  cont := h.cont.mono (prod_mono hT le_rfl)
  cont_x := h.cont_x.mono (prod_mono hT le_rfl)

theorem zero : Reg S fun _ _ => 0 where
  diff_x _ _ _ := differentiableAt_const _
  diff_θ _ _ _ := differentiableAt_const _
  per _ _ _ := rfl
  cont := continuousOn_const
  cont_x := by
    simp only [deriv_const']
    exact continuousOn_const

theorem add (h₁ : Reg S d₁) (h₂ : Reg S d₂) : Reg S fun x θ => d₁ x θ + d₂ x θ where
  diff_x x hx θ := (h₁.diff_x x hx θ).add (h₂.diff_x x hx θ)
  diff_θ x hx θ := (h₁.diff_θ x hx θ).add (h₂.diff_θ x hx θ)
  per x hx θ := by rw [h₁.per x hx θ, h₂.per x hx θ]
  cont := h₁.cont.add h₂.cont
  cont_x := by
    refine (h₁.cont_x.add h₂.cont_x).congr fun p hp => ?_
    exact deriv_add (h₁.diff_x p.1 hp.1 p.2) (h₂.diff_x p.1 hp.1 p.2)

theorem const_mul (h : Reg S d) (c : ℂ) : Reg S fun x θ => c * d x θ where
  diff_x x hx θ := (h.diff_x x hx θ).const_mul c
  diff_θ x hx θ := (h.diff_θ x hx θ).const_mul c
  per x hx θ := by rw [h.per x hx θ]
  cont := continuousOn_const.mul h.cont
  cont_x := by
    refine ((continuousOn_const (c := c)).mul h.cont_x).congr fun p hp => ?_
    exact deriv_const_mul c (h.diff_x p.1 hp.1 p.2)

theorem neg (h : Reg S d) : Reg S fun x θ => -d x θ := by
  have h' := h.const_mul (-1)
  simp only [neg_one_mul] at h'
  exact h'

theorem sub (h₁ : Reg S d₁) (h₂ : Reg S d₂) : Reg S fun x θ => d₁ x θ - d₂ x θ := by
  have h := h₁.add h₂.neg
  simp only [← sub_eq_add_neg] at h
  exact h

theorem sum {ι : Type*} (s : Finset ι) {d : ι → ℂ → ℝ → ℂ} (h : ∀ i ∈ s, Reg S (d i)) :
    Reg S fun x θ => ∑ i ∈ s, d i x θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert a s ha ih =>
    have e : (fun x θ => ∑ i ∈ insert a s, d i x θ) = fun x θ => d a x θ + ∑ i ∈ s, d i x θ := by
      funext x θ
      rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Reg

/-- **The coefficients of an analytic periodic `Φ` are regular.** -/
theorem reg_coeffFn {D : Set ℂ} {σ R r : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ} (h : Analytic3 D σ R Φ)
    (hD : IsOpen D) (hσ : 0 < σ) (hr : 0 < r) (hrR : r < R)
    (hper : ∀ x ∈ D, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R, Φ x ((θ + 2 * π : ℝ) : ℂ) z = Φ x θ z)
    (j : ℕ) : Reg D (coeffFn r Φ j) where
  diff_x x hx θ := (hasDerivAt_coeffFn_x h hD hσ hr hrR j hx θ).differentiableAt
  diff_θ x hx θ := (hasDerivAt_coeffFn_θ h hD hσ hr hrR j hx θ).differentiableAt
  per x hx θ := coeffFn_periodic hr hrR (hper x hx) j θ
  cont := continuousOn_coeffFn h hσ hr hrR j
  cont_x := by
    refine (continuousOn_coeffFn (h.dx_analytic hD) hσ hr hrR j).congr fun p hp => ?_
    exact (hasDerivAt_coeffFn_x h hD hσ hr hrR j hp.1 p.2).deriv

/-! ## Equation (11.7) for the coefficients -/

/-- **Equation (11.7)**: if `Φ` satisfies `x [(1 - Φ) Φₓ - i Φ_θ] = 2Φ - Φ² + z g` of (11.6), its
Taylor coefficients `γ_j` satisfy
`x (∂ₓ - i∂_θ) γ_j - 2γ_j = x Σ_{a+b=j} γ_a ∂ₓγ_b - Σ_{a+b=j} γ_a γ_b + g δ_{j1}`. -/
theorem coeffFn_eq {D : Set ℂ} {σ R r : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ} (h : Analytic3 D σ R Φ)
    (hD : IsOpen D) (hσ : 0 < σ) (hr : 0 < r) (hrR : r < R) {g : ℂ → ℂ} {x : ℂ} (hx : x ∈ D)
    (θ : ℝ)
    (heq : ∀ z ∈ ball (0 : ℂ) R,
      x * ((1 - Φ x θ z) * Analytic3.dx Φ x θ z - I * Analytic3.dθ Φ x θ z)
        = 2 * Φ x θ z - Φ x θ z ^ 2 + z * g θ) (j : ℕ) :
    x * (deriv (fun y => coeffFn r Φ j y θ) x - I * deriv (fun θ' => coeffFn r Φ j x θ') θ)
        - 2 * coeffFn r Φ j x θ
      = x * ∑ kl ∈ antidiagonal j, coeffFn r Φ kl.1 x θ * deriv (fun y => coeffFn r Φ kl.2 y θ) x
        - ∑ kl ∈ antidiagonal j, coeffFn r Φ kl.1 x θ * coeffFn r Φ kl.2 x θ
        + if j = 1 then g θ else 0 := by
  have hθ := ofReal_mem_strip hσ θ
  have hdx : ∀ i, deriv (fun y => coeffFn r Φ i y θ) x = coeffFn r (Analytic3.dx Φ) i x θ :=
    fun i => (hasDerivAt_coeffFn_x h hD hσ hr hrR i hx θ).deriv
  have hdθ : deriv (fun θ' => coeffFn r Φ j x θ') θ = coeffFn r (Analytic3.dθ Φ) j x θ :=
    (hasDerivAt_coeffFn_θ h hD hσ hr hrR j hx θ).deriv
  simp only [hdx, hdθ]
  simp only [coeffFn]
  have d₁ : DifferentiableOn ℂ (Φ x θ) (ball (0 : ℂ) R) := h.differentiableOn_z hx hθ
  have d₂ : DifferentiableOn ℂ (Analytic3.dx Φ x θ) (ball (0 : ℂ) R) :=
    (h.dx_analytic hD).differentiableOn_z hx hθ
  have d₃ : DifferentiableOn ℂ (Analytic3.dθ Φ x θ) (ball (0 : ℂ) R) :=
    (h.dθ_analytic hD).differentiableOn_z hx hθ
  have d₄ : DifferentiableOn ℂ (fun z : ℂ => z * g θ) (ball (0 : ℂ) R) :=
    differentiableOn_id.mul_const _
  have dC : DifferentiableOn ℂ (fun z => Φ x θ z * Analytic3.dx Φ x θ z) (ball (0 : ℂ) R) :=
    d₁.mul d₂
  have dA : DifferentiableOn ℂ (fun z => Analytic3.dx Φ x θ z - Φ x θ z * Analytic3.dx Φ x θ z)
      (ball (0 : ℂ) R) := d₂.sub dC
  have dB : DifferentiableOn ℂ (fun z => I * Analytic3.dθ Φ x θ z) (ball (0 : ℂ) R) :=
    d₃.const_mul I
  have dF : DifferentiableOn ℂ (fun z => 2 * Φ x θ z) (ball (0 : ℂ) R) := d₁.const_mul 2
  have dG : DifferentiableOn ℂ (fun z => Φ x θ z * Φ x θ z) (ball (0 : ℂ) R) := d₁.mul d₁
  have dE : DifferentiableOn ℂ (fun z => 2 * Φ x θ z - Φ x θ z * Φ x θ z) (ball (0 : ℂ) R) :=
    dF.sub dG
  -- the coefficients of both sides of (11.6) agree
  have hc := coeffZ_congr hr j
    (f := fun z => x * ((1 - Φ x θ z) * Analytic3.dx Φ x θ z - I * Analytic3.dθ Φ x θ z))
    (h := fun z => 2 * Φ x θ z - Φ x θ z ^ 2 + z * g θ)
    fun z hz => heq z (sphere_subset_ball hrR hz)
  have eL : (fun z => x * ((1 - Φ x θ z) * Analytic3.dx Φ x θ z - I * Analytic3.dθ Φ x θ z))
      = fun z => x * ((Analytic3.dx Φ x θ z - Φ x θ z * Analytic3.dx Φ x θ z)
        - I * Analytic3.dθ Φ x θ z) := by
    funext z
    ring
  have eR : (fun z => 2 * Φ x θ z - Φ x θ z ^ 2 + z * g θ)
      = fun z => 2 * Φ x θ z - Φ x θ z * Φ x θ z + z * g θ := by
    funext z
    ring
  rw [eL, eR, coeffZ_const_mul, coeffZ_sub hr hrR dA dB, coeffZ_sub hr hrR d₂ dC,
    coeffZ_mul hr hrR d₁ d₂, coeffZ_const_mul, coeffZ_add hr hrR dE d₄, coeffZ_sub hr hrR dF dG,
    coeffZ_mul hr hrR d₁ d₁, coeffZ_const_mul, coeffZ_id_mul r hr] at hc
  linear_combination hc

end Separatrix.Laplace
