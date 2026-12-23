module

public import Separatrix.Dynamics.CylHarmonicsA
public import Separatrix.Dynamics.CylHarmonicsB

/-!
# S6, third part: `𝒟` on a cylinder

* `s6_wave`: **`P(y, θ) = 𝒟(iy + g(y, θ), b + iνy, θ)` satisfies `-i∂_yP + h^{-1}∂_θP = 0`** on a
  cylinder `g` (the chain rule, the equation of `g` and `DD_transport`).
* `s6_joint_dirD`, `s6_joint`: `𝒟` and `E` of a family of solutions are analytic in the parameter
  and the point jointly.
* `s6_field_param`, `s6_pull_param`: the field of the cylinder and `𝒟` on the cylinder depend
  holomorphically on a parameter, which enters through the solution and the slow phase.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `∂_v F` for `v = (a, b, c)` through the partial derivatives. -/
theorem s6_dirD_split (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) (a b c : ℂ) :
    dirD (a, b, c) F p = a * dirD (1, 0, 0) F p + b * dirD (0, 1, 0) F p
      + c * dirD (0, 0, 1) F p := by
  unfold dirD
  have e : ((a, b, c) : ℂ × ℂ × ℂ) = a • ((1, 0, 0) : ℂ × ℂ × ℂ) + b • ((0, 1, 0) : ℂ × ℂ × ℂ)
      + c • ((0, 0, 1) : ℂ × ℂ × ℂ) := by
    ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- **`𝒟` on a cylinder**: `P(y, θ) = 𝒟(iy + g(y, θ), b + iνy, θ)` satisfies
`-i∂_yP + h^{-1}∂_θP = 0`. -/
theorem s6_wave {κ h ν B B' r M : ℝ} {K : ℂ × ℂ → ℂ} {F : ℂ × ℂ × ℂ → ℂ} {b : ℂ} {g : ℝ → ℂ → ℂ}
    (hh : 0 < h) (hκ : 1 ≤ κ) (hK : ∀ α, K (-α) = K α)
    (hF : Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F)
    (hper : ∀ u x θ, F (u, x, θ + 2 * π) = F (u, x, θ))
    (hg : IsCyl r h (Yk κ h) (fieldOf F ν b) g) (hr : r < 3 * κ * h / 16)
    (hx : ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2), ((b + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1)
    (hDb : ∀ y : ℝ, |y| ≤ Yk κ h → ∀ u ∈ NR κ h, ∀ θ ∈ strip (1 / 2),
      ‖DD F (u, b + ν * y * I, θ)‖ ≤ M) :
    S6Wave h (Yk κ h) M fun y θ => DD F ((y : ℂ) * I + g y θ, b + ν * y * I, θ) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hIoo : ∀ y ∈ Ioo (-(Yk κ h)) (Yk κ h), |y| ≤ Yk κ h := fun y hy => (abs_lt.mpr hy).le
  have hmem : ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2),
      ‖g y θ‖ < dy y / 16 := fun y hy θ hθ => by
    have h1 : Yk κ h = aSing - 3 * κ * h := rfl
    have h2 : dy y = aSing - |y| := rfl
    refine lt_of_le_of_lt (hg.bound y hy θ hθ) (lt_of_lt_of_le hr ?_)
    rw [h2]
    linarith
  have hNR : ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2), ((y : ℂ) * I + g y θ) ∈ NR κ h :=
    fun y hy θ hθ => (s6_point_mem hh hκ hy (hmem y hy θ hθ)).1
  have hO := s6_isOpen_strip (1 / 2)
  -- the derivative in `θ`
  have hdθ : ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2),
      HasDerivAt (fun θ' => DD F ((y : ℂ) * I + g y θ', b + ν * y * I, θ'))
        (dirD (deriv (g y) θ, 0, 1) (DD F) ((y : ℂ) * I + g y θ, b + ν * y * I, θ)) θ := by
    intro y hy θ hθ
    have hD := (DD_transport hh hκ hK hF (p := ((y : ℂ) * I + g y θ, b + ν * y * I, θ))
      (hNR y hy θ hθ) (hx y hy θ hθ)).2.2.1
    have h1 : HasDerivAt (g y) (deriv (g y) θ) θ :=
      ((hg.holo y hy).differentiableAt (hO.mem_nhds hθ)).hasDerivAt
    exact HasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun θ' : ℂ => (((y : ℂ) * I + g y θ', b + ν * y * I, θ') : ℂ × ℂ × ℂ)) θ
      hD.differentiableAt.hasFDerivAt
      ((h1.const_add _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))) rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy θ hθ
    exact (hdθ y (hIoo y hy) θ hθ).differentiableAt.differentiableWithinAt
  · intro y hy θ hθ
    rw [hg.per y (hIoo y hy) θ hθ]
    exact s6_DD_add hper _ _ _
  · intro y hy θ hθ
    exact hDb y (hIoo y hy) _ (hNR y (hIoo y hy) θ hθ) θ hθ
  · intro y hy θ hθ
    have hy' := hIoo y hy
    obtain ⟨-, -, hD, -, heq⟩ := DD_transport hh hκ hK hF
      (p := ((y : ℂ) * I + g y θ, b + ν * y * I, θ)) (hNR y hy' θ hθ) (hx y hy' θ hθ)
    have h1 : HasDerivAt (fun y' : ℝ => g y' θ)
        (I * fieldOf F ν b y (g y θ) θ - I / h * deriv (g y) θ) y :=
      (hg.pde y hy' θ hθ).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have h2 : HasDerivAt (fun y' : ℝ => (y' : ℂ) * I + g y' θ)
        (I + (I * fieldOf F ν b y (g y θ) θ - I / h * deriv (g y) θ)) y := by
      have h3 : HasDerivAt (fun y' : ℝ => (y' : ℂ) * I) I y := by
        simpa using (hasDerivAt_id y).ofReal_comp.mul_const I
      exact h3.fun_add h1
    have h3 : HasDerivAt (fun y' : ℝ => b + (ν : ℂ) * y' * I) (ν * I) y := by
      simpa using (((hasDerivAt_id y).ofReal_comp.const_mul (ν : ℂ)).mul_const I).const_add b
    have h4 := HasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun y' : ℝ => (((y' : ℂ) * I + g y' θ, b + ν * y' * I, θ) : ℂ × ℂ × ℂ)) y
      (hD.differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (h2.prodMk (h3.prodMk (hasDerivAt_const y θ))) rfl
    refine h4.congr_deriv ?_
    rw [(hdθ y hy' θ hθ).deriv, ContinuousLinearMap.coe_restrictScalars']
    change dirD (_, _, _) (DD F) _ = _
    rw [s6_dirD_split, s6_dirD_split _ _ (deriv (g y) θ)]
    rw [s6_dirD_split _ _ 0] at heq
    have e : fieldOf F ν b y (g y θ) θ = Esym F ((y : ℂ) * I + g y θ, b + ν * y * I, θ) := rfl
    rw [e]
    push_cast at heq
    field_simp at heq ⊢
    linear_combination I * heq

/-! ## Families of solutions: joint analyticity in the parameter -/

/-- The derivative `∂_uF_z(p)` of a jointly analytic family is jointly analytic in `(z, p)`. -/
theorem s6_joint_dirD {Z : Set ℂ} {U : Set (ℂ × ℂ × ℂ)} (hZ : IsOpen Z) (hU : IsOpen U)
    {F : ℂ → ℂ × ℂ × ℂ → ℂ}
    (hj : AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ => F q.1 q.2) (Z ×ˢ U)) (v : ℂ × ℂ × ℂ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ => dirD v (F q.1) q.2) (Z ×ˢ U) := by
  intro q₀ hq₀
  have h1 : AnalyticAt ℂ (fun q => fderiv ℂ (fun q : ℂ × ℂ × ℂ × ℂ => F q.1 q.2) q (0, v)) q₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, v) : ℂ × ℂ × ℂ × ℂ)).analyticAt _).comp (hj q₀ hq₀).fderiv
  refine h1.congr ?_
  filter_upwards [(hZ.prod hU).mem_nhds hq₀] with q hq
  have h2 := (hj q hq).differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => ((q.1, p) : ℂ × ℂ × ℂ × ℂ))
      (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ × ℂ)) q.2 := hasFDerivAt_prodMk_right _ _
  have h4 := HasFDerivAt.comp q.2 (g := fun q : ℂ × ℂ × ℂ × ℂ => F q.1 q.2)
    (f := fun p : ℂ × ℂ × ℂ => ((q.1, p) : ℂ × ℂ × ℂ × ℂ)) h2 h3
  have h5 : fderiv ℂ (F q.1) q.2 = _ := h4.fderiv
  unfold dirD
  rw [h5]
  rfl

/-- **Joint analyticity in the parameter** of `𝒟` and `E` for a family of solutions. -/
theorem s6_joint {κ h : ℝ} {F : ℂ → ℂ × ℂ × ℂ → ℂ} (hh : 0 < h) (hκ : 1 ≤ κ)
    (hj : AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ => F q.1 q.2)
      (ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {p : ℂ × ℂ × ℂ} (hp : p.1 ∈ NR κ h)
    (hp' : p.2 ∈ polyStrip 1) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => DD (F q.1) q.2) (z, p) ∧
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Esym (F q.1) q.2) (z, p) := by
  obtain ⟨hu, hu'⟩ := s6_NR_mem hh hκ hp
  have hρ : 0 ≤ κ * h := by positivity
  have hm : ((z, p) : ℂ × ℂ × ℂ × ℂ) ∈ ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1) :=
    ⟨hz, hu, hp'⟩
  have hm' : ((z, -p) : ℂ × ℂ × ℂ × ℂ) ∈ ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1) :=
    ⟨hz, hu', Two.neg_mem_polyStrip hp'⟩
  have hneg : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => ((q.1, -q.2) : ℂ × ℂ × ℂ × ℂ)) (z, p) :=
    analyticAt_fst.prod analyticAt_snd.neg
  have hE : ∀ q₀ ∈ ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1),
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Two.Efun (F q.1) q.2) q₀ := by
    intro q₀ hq₀
    have h1 := s6_joint_dirD isOpen_ball ((Two.isOpen_Drho _).prod (isOpen_polyStrip 1)) hj
      (1, 0, 0) q₀ hq₀
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => psi0 q.2.1) q₀ :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => psi0 p.1) (f := fun q : ℂ × ℂ × ℂ × ℂ => q.2)
        (x := q₀) (Two.analyticAt_psi0_fst' hρ hq₀.2.1) analyticAt_snd
    exact (h1.div (h2.pow 2) (pow_ne_zero 2 (Two.psi0_ne_zero_Drho hρ hq₀.2.1))).sub
      analyticAt_const
  constructor
  · exact (hj _ hm).add (AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ × ℂ => F q.1 q.2)
      (f := fun q : ℂ × ℂ × ℂ × ℂ => ((q.1, -q.2) : ℂ × ℂ × ℂ × ℂ)) (x := (z, p)) (hj _ hm') hneg)
  · refine AnalyticAt.div ((hE _ hm).add ?_) analyticAt_const two_ne_zero
    exact AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ × ℂ => Two.Efun (F q.1) q.2)
      (f := fun q : ℂ × ℂ × ℂ × ℂ => ((q.1, -q.2) : ℂ × ℂ × ℂ × ℂ)) (x := (z, p)) (hE _ hm') hneg

/-- For a constant family the joint analyticity is the analyticity in the point. -/
theorem s6_joint_const {G : ℂ × ℂ × ℂ → ℂ} {w : ℂ} {p : ℂ × ℂ × ℂ} (hG : AnalyticAt ℂ G p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => G q.2) (w, p) :=
  AnalyticAt.comp (g := G) (f := fun q : ℂ × ℂ × ℂ × ℂ => q.2) (x := (w, p)) hG analyticAt_snd

section

variable {κ h ν : ℝ} {Z : Set ℂ} {F : ℂ → ℂ × ℂ × ℂ → ℂ} {β : ℂ → ℂ}

/-- The field of the cylinder is holomorphic in the parameter `w` jointly with `(ζ, θ)`; the
parameter enters through the solution `F w` and the slow phase `β w`. -/
theorem s6_field_param (hh : 0 < h) (hκ : 1 ≤ κ) (hβ : Differentiable ℂ β)
    (hx : ∀ w ∈ Z, ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2),
      ((β w + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1)
    (hE : ∀ w ∈ Z, ∀ p : ℂ × ℂ × ℂ, p.1 ∈ NR κ h → p.2 ∈ polyStrip 1 →
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Esym (F q.1) q.2) (w, p)) {y : ℝ}
    (hy : |y| ≤ Yk κ h) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => fieldOf (F p.1) ν (β p.1) y p.2.1 p.2.2)
      (Z ×ˢ (ball (0 : ℂ) (dy y / 16) ×ˢ strip (1 / 2))) := by
  intro p hp
  have h1 := (hE p.1 hp.1 ((y : ℂ) * I + p.2.1, β p.1 + ν * y * I, p.2.2)
    (s6_point_mem hh hκ hy (mem_ball_zero_iff.mp hp.2.1)).1 (hx p.1 hp.1 y hy _
      hp.2.2)).differentiableAt
  have h2 : Differentiable ℂ fun p : ℂ × ℂ × ℂ =>
      ((p.1, (y : ℂ) * I + p.2.1, β p.1 + ν * y * I, p.2.2) : ℂ × ℂ × ℂ × ℂ) := by fun_prop
  exact (DifferentiableAt.comp p (g := fun q : ℂ × ℂ × ℂ × ℂ => Esym (F q.1) q.2)
    (f := fun p : ℂ × ℂ × ℂ =>
      ((p.1, (y : ℂ) * I + p.2.1, β p.1 + ν * y * I, p.2.2) : ℂ × ℂ × ℂ × ℂ)) h1
        h2.differentiableAt).differentiableWithinAt

/-- **`𝒟` on the cylinder is holomorphic in the parameter `w`** jointly with `θ`. -/
theorem s6_pull_param (hh : 0 < h) (hκ : 1 ≤ κ) (hZ : IsOpen Z) (hβ : Differentiable ℂ β)
    (hx : ∀ w ∈ Z, ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2),
      ((β w + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1)
    (hD : ∀ w ∈ Z, ∀ p : ℂ × ℂ × ℂ, p.1 ∈ NR κ h → p.2 ∈ polyStrip 1 →
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => DD (F q.1) q.2) (w, p)) {y : ℝ} (hy : |y| ≤ Yk κ h)
    (hgb : ∀ w ∈ Z, ∀ θ ∈ strip (1 / 2), ‖gC (F w) κ h ν (β w) y θ‖ < dy y / 16)
    (hg : DifferentiableOn ℂ (fun p : ℂ × ℂ => gC (F p.1) κ h ν (β p.1) y p.2)
      (Z ×ˢ strip (1 / 2))) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => pull (F p.1) κ h ν (β p.1) y p.2)
      (Z ×ˢ strip (1 / 2)) := by
  intro p hp
  have h1 := (hD p.1 hp.1 ((y : ℂ) * I + gC (F p.1) κ h ν (β p.1) y p.2, β p.1 + ν * y * I, p.2)
    (s6_point_mem hh hκ hy (hgb p.1 hp.1 p.2 hp.2)).1 (hx p.1 hp.1 y hy _
      hp.2)).differentiableAt
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => gC (F p.1) κ h ν (β p.1) y p.2) p :=
    hg.differentiableAt ((hZ.prod (s6_isOpen_strip _)).mem_nhds hp)
  have h3 : DifferentiableAt ℂ (fun p : ℂ × ℂ => ((p.1, (y : ℂ) * I
      + gC (F p.1) κ h ν (β p.1) y p.2, β p.1 + ν * y * I, p.2) : ℂ × ℂ × ℂ × ℂ)) p := by
    refine differentiableAt_fst.prodMk ((h2.const_add _).prodMk (DifferentiableAt.prodMk ?_
      differentiableAt_snd))
    fun_prop
  exact (DifferentiableAt.comp p (g := fun q : ℂ × ℂ × ℂ × ℂ => DD (F q.1) q.2)
    (f := fun p : ℂ × ℂ => ((p.1, (y : ℂ) * I
      + gC (F p.1) κ h ν (β p.1) y p.2, β p.1 + ν * y * I, p.2) : ℂ × ℂ × ℂ × ℂ)) h1
        h3).differentiableWithinAt

end

end Separatrix.Dynamics.Cyl
