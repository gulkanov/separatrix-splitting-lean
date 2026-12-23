module

public import Separatrix.Dynamics.VarModes

/-!
# The homoclinic trajectory in complex time

An addition to the paper, used in `Dynamics/HalfFactor.lean`. For a solution `F` of the
Hamilton–Jacobi equation (6.4) that does not depend on the fast angle, the trajectory through the
homoclinic point `u = 0`, `α = 0` is continued along the segment `t = iy`. Its label `U(y)` stays
near `iy`, and along it the unstable and the stable solution have the same `∂_u F`.

* `Two.hj_deriv_u`: the equation for `∂_u F`.
* `Two.hom_exists`: the curve `U' = i (p(U, iyν) + p(-U, -iyν))/(2ψ₀(U)²)`, `p = ∂_u F`, by the
  Picard–Lindelöf theorem.
* `Two.hom_curve`: **the curve is a trajectory of both solutions**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric
open scoped NNReal

namespace Two

/-- **The Hamilton–Jacobi equation differentiated in `u`**, for a solution that does not depend on
the fast angle: with `p = ∂_u F`, `ν ∂_x p = -p ∂_u p/ψ₀² - p² tanh u/ψ₀² - K ψ₀² tanh u`. -/
theorem hj_deriv_u {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ}
    (hD : IsOpen D) (hF : IsSol K ω D 1 B B' F)
    (hind : ∀ p ∈ D ×ˢ polyStrip 1, dirD (0, 0, 1) F p = 0) {u : ℂ} {α : ℂ × ℂ} (hu : u ∈ D)
    (hα : α ∈ polyStrip 1) (hc : Complex.cosh u ≠ 0) :
    (ω.1 : ℂ) * dirD (0, 1, 0) (dirD (1, 0, 0) F) (u, α)
      = -(dirD (1, 0, 0) F (u, α) * dirD (1, 0, 0) (dirD (1, 0, 0) F) (u, α) / psi0 u ^ 2)
        - dirD (1, 0, 0) F (u, α) ^ 2 * Complex.tanh u / psi0 u ^ 2
        - K α * psi0 u ^ 2 * Complex.tanh u := by
  have hq : ((u, α) : ℂ × ℂ × ℂ) ∈ D ×ˢ polyStrip 1 := ⟨hu, hα⟩
  have han := hF.analytic _ hq
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hc
  obtain ⟨P, hP⟩ : ∃ P, P = dirD (1, 0, 0) F := ⟨_, rfl⟩
  have hPan : AnalyticAt ℂ P (u, α) := hP ▸ analyticAt_dirD han (1, 0, 0)
  -- `∂_θ p = 0`
  have h1 : dirD (0, 0, 1) P (u, α) = 0 := by
    rw [hP, dirD_comm han]
    have h2 := hasDerivAt_dirU (u := u) (θ := α.1) (z := α.2)
      (analyticAt_dirD han (0, 0, 1)).differentiableAt
    have h3 : (fun u' => dirD (0, 0, 1) F (u', α.1, α.2)) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hD.mem_nhds hu] with u' hu'
      exact hind (u', α) ⟨hu', hα⟩
    exact h2.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq h3)
  have h2 := hasDerivAt_dirU (u := u) (θ := α.1) (z := α.2)
    (analyticAt_dirD han (0, (ω.1 : ℂ), (ω.2 : ℂ))).differentiableAt
  have h3 := hasDerivAt_dirU (u := u) (θ := α.1) (z := α.2) hPan.differentiableAt
  have h4 := hasDerivAt_psi0_sq hc
  have h5 := (h2.add ((h3.pow 2).div (h4.const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hψ)))).sub ((h4.const_mul (K α)).div_const 2)
  have h6 : (fun u' => dirD (0, (ω.1 : ℂ), (ω.2 : ℂ)) F (u', α.1, α.2)
      + P (u', α.1, α.2) ^ 2 / (2 * psi0 u' ^ 2) - K α * psi0 u' ^ 2 / 2) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hD.mem_nhds hu] with u' hu'
    rw [hP]
    exact hF.hj (u', α) ⟨hu', hα⟩
  have h7 := h5.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq h6)
  have h8 : dirD (1, 0, 0) (dirD (0, (ω.1 : ℂ), (ω.2 : ℂ)) F) (u, α.1, α.2)
      = ω.1 * dirD (0, 1, 0) P (u, α) + ω.2 * dirD (0, 0, 1) P (u, α) := by
    rw [hP, ← dirD_angles, ← dirD_comm han]
  rw [h8, h1] at h7
  rw [← hP]
  have h9 : ((u, α.1, α.2) : ℂ × ℂ × ℂ) = (u, α) := rfl
  rw [h9] at h7
  refine sub_eq_zero.mp (Eq.trans ?_ h7)
  norm_num
  field_simp
  ring

/-- The tube of radius `9κh/16` around the segment `u = iy`, `-κh/8 ≤ y ≤ a - 15κh/8`, lies in
`D ∩ (-D)`. -/
theorem hom_tube_mem {κ h r y : ℝ} {v : ℂ} (hr : r = κ * h) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hy : -(r / 8) ≤ y) (hy' : y ≤ aSing - 2 * r + r / 8) (hv : ‖v‖ ≤ 9 / 16 * r) :
    (y : ℂ) * I + v ∈ Dloc 1 ∪ Dout 2 κ h ∧ -((y : ℂ) * I + v) ∈ Dloc 1 ∪ Dout 2 κ h := by
  have ha := three_half_lt_aSing
  have h1 : |v.re| + |v.im| ≤ 4 / 5 * r := by
    have h2 := Complex.sq_norm v
    rw [Complex.normSq_apply] at h2
    have h3 : (|v.re| + |v.im|) ^ 2 ≤ (4 / 5 * r) ^ 2 := by
      have h4 := sq_abs v.re
      have h5 := sq_abs v.im
      have h6 : ‖v‖ ^ 2 ≤ (9 / 16 * r) ^ 2 := by gcongr
      nlinarith [sq_nonneg (|v.re| - |v.im|)]
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
  have h2 := abs_nonneg v.re
  have h3 := abs_nonneg v.im
  have h4 := abs_le.mp (le_refl |v.re|)
  have h5 : |y + v.im| ≤ aSing - 2 * r + r / 8 + |v.im| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_le]
    exact ⟨by linarith, hy'⟩
  have e1 : ((y : ℂ) * I + v).re = v.re := by simp
  have e2 : ((y : ℂ) * I + v).im = y + v.im := by simp
  constructor
  · right
    change |((y : ℂ) * I + v).im| < aSing - κ * h - ((y : ℂ) * I + v).re
      ∧ -2 < ((y : ℂ) * I + v).re
    rw [e1, e2, ← hr]
    exact ⟨by linarith, by linarith⟩
  · right
    change |(-((y : ℂ) * I + v)).im| < aSing - κ * h - (-((y : ℂ) * I + v)).re
      ∧ -2 < (-((y : ℂ) * I + v)).re
    rw [Complex.neg_im, Complex.neg_re, abs_neg, e1, e2, ← hr]
    exact ⟨by linarith, by linarith⟩

/-- **The existence of the curve** near the segment `u = iy`, `0 ≤ y ≤ a - 2κh`. -/
theorem hom_exists {P : ℂ × ℂ × ℂ → ℂ} {κ h ν ε₀ : ℝ} (hκh : 0 < κ * h)
    (hκh1 : κ * h ≤ 1 / 2) (hP : AnalyticOnNhd ℂ P ((Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1))
    (hε₀ : 0 ≤ ε₀) (hεκ : 4 * ε₀ ≤ κ * h) (hν : |ν| ≤ 1 / 4)
    (hb : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ∀ x : ℂ, |x.im| < 1 → ‖P (u, x, 0) / psi0 u ^ 2 - 1‖ ≤ ε₀) :
    ∃ U : ℝ → ℂ, U 0 = 0 ∧ ∀ y ∈ Icc (0 : ℝ) (aSing - 2 * (κ * h)),
      U y ∈ Dloc 1 ∪ Dout 2 κ h ∧ -U y ∈ Dloc 1 ∪ Dout 2 κ h ∧
      HasDerivAt U (I * ((P (U y, y * I * ν, 0) + P (-U y, -(y * I * ν), 0))
        / (2 * psi0 (U y) ^ 2))) y := by
  have ha2 := aSing_lt_two
  have ha := three_half_lt_aSing
  obtain ⟨r, hr⟩ : ∃ r, r = κ * h := ⟨_, rfl⟩
  rw [← hr] at hκh hκh1 hεκ
  obtain ⟨Y, hY⟩ : ∃ Y, Y = aSing - 2 * r + r / 8 := ⟨_, rfl⟩
  have hmem : ∀ y ∈ Icc (-(r / 8)) Y, ∀ v : ℂ, ‖v‖ ≤ 9 / 16 * r →
      (y : ℂ) * I + v ∈ Dloc 1 ∪ Dout 2 κ h ∧ -((y : ℂ) * I + v) ∈ Dloc 1 ∪ Dout 2 κ h :=
    fun y hy v hv => hom_tube_mem hr hκh hκh1 hy.1 (hy.2.trans (le_of_eq hY)) hv
  have hx : ∀ y ∈ Icc (-(r / 8)) Y, |((y : ℂ) * I * ν).im| < 1 ∧
      |(-((y : ℂ) * I * ν)).im| < 1 := by
    intro y hy
    have e : ((y : ℂ) * I * ν).im = y * ν := by simp
    rw [Complex.neg_im, abs_neg, e, abs_mul]
    have h1 : |y| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : |y| * |ν| ≤ 2 * (1 / 4) := mul_le_mul h1 hν (abs_nonneg _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hψ : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, psi0 u ≠ 0 := fun u hu =>
    div_ne_zero two_ne_zero (cosh_ne_zero_of_D zero_le_one (hr ▸ hκh.le) hu)
  -- the right-hand side for `v = U - iy`
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ → ℂ, f = fun (y : ℝ) (v : ℂ) =>
    I * ((P ((y : ℂ) * I + v, y * I * ν, 0)
      / psi0 ((y : ℂ) * I + v) ^ 2 - 1) + (P (-((y : ℂ) * I + v), -(y * I * ν), 0)
        / psi0 (-((y : ℂ) * I + v)) ^ 2 - 1)) / 2 := ⟨_, rfl⟩
  have hfb : ∀ y ∈ Icc (-(r / 8)) Y, ∀ v : ℂ, ‖v‖ ≤ 9 / 16 * r → ‖f y v‖ ≤ ε₀ := by
    intro y hy v hv
    obtain ⟨m1, m2⟩ := hmem y hy v hv
    obtain ⟨x1, x2⟩ := hx y hy
    rw [hf]
    simp only
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    linarith [hb _ m1 _ x1, hb _ m2 _ x2]
  have hz : |(0 : ℂ).im| < 1 := by simp
  have hfd : ∀ y ∈ Icc (-(r / 8)) Y, ∀ v : ℂ, ‖v‖ ≤ 9 / 16 * r → DifferentiableAt ℂ (f y) v := by
    intro y hy v hv
    obtain ⟨m1, m2⟩ := hmem y hy v hv
    obtain ⟨x1, x2⟩ := hx y hy
    have d1 := (hP (_, (y : ℂ) * I * ν, 0) ⟨m1, x1, hz⟩).differentiableAt
    have d2 := (hP (_, -((y : ℂ) * I * ν), 0) ⟨m2, x2, hz⟩).differentiableAt
    have l1 : DifferentiableAt ℂ (fun v : ℂ => (y : ℂ) * I + v) v := by fun_prop
    have l2 : DifferentiableAt ℂ (fun v : ℂ => -((y : ℂ) * I + v)) v := by fun_prop
    have c1 : DifferentiableAt ℂ (fun v => P ((y : ℂ) * I + v, (y : ℂ) * I * ν, 0)) v :=
      DifferentiableAt.comp v (g := P) d1 (l1.prodMk (differentiableAt_const _))
    have c2 : DifferentiableAt ℂ (fun v => P (-((y : ℂ) * I + v), -((y : ℂ) * I * ν), 0)) v :=
      DifferentiableAt.comp v (g := P) d2 (l2.prodMk (differentiableAt_const _))
    have p1 : DifferentiableAt ℂ (fun v : ℂ => psi0 ((y : ℂ) * I + v) ^ 2) v :=
      DifferentiableAt.comp v (g := fun u => psi0 u ^ 2) (hasDerivAt_psi0_sq
        (cosh_ne_zero_of_D zero_le_one (hr ▸ hκh.le) m1)).differentiableAt l1
    have p2 : DifferentiableAt ℂ (fun v : ℂ => psi0 (-((y : ℂ) * I + v)) ^ 2) v :=
      DifferentiableAt.comp v (g := fun u => psi0 u ^ 2) (hasDerivAt_psi0_sq
        (cosh_ne_zero_of_D zero_le_one (hr ▸ hκh.le) m2)).differentiableAt l2
    rw [hf]
    exact ((((c1.div p1 (pow_ne_zero 2 (hψ _ m1))).sub_const 1).add
      ((c2.div p2 (pow_ne_zero 2 (hψ _ m2))).sub_const 1)).const_mul I).div_const 2
  have hfc : ∀ v : ℂ, ‖v‖ ≤ 9 / 16 * r → ContinuousOn (fun y => f y v) (Icc (-(r / 8)) Y) := by
    intro v hv y hy
    obtain ⟨m1, m2⟩ := hmem y hy v hv
    obtain ⟨x1, x2⟩ := hx y hy
    have d1 := (hP (_, (y : ℂ) * I * ν, 0) ⟨m1, x1, hz⟩).continuousAt
    have d2 := (hP (_, -((y : ℂ) * I * ν), 0) ⟨m2, x2, hz⟩).continuousAt
    have l1 : ContinuousAt (fun y : ℝ =>
        (((y : ℂ) * I + v, (y : ℂ) * I * ν, 0) : ℂ × ℂ × ℂ)) y := by fun_prop
    have l2 : ContinuousAt (fun y : ℝ =>
        ((-((y : ℂ) * I + v), -((y : ℂ) * I * ν), 0) : ℂ × ℂ × ℂ)) y := by fun_prop
    have c1 := ContinuousAt.comp (g := P) (f := fun y : ℝ =>
      (((y : ℂ) * I + v, (y : ℂ) * I * ν, 0) : ℂ × ℂ × ℂ)) (x := y) d1 l1
    have c2 := ContinuousAt.comp (g := P) (f := fun y : ℝ =>
      ((-((y : ℂ) * I + v), -((y : ℂ) * I * ν), 0) : ℂ × ℂ × ℂ)) (x := y) d2 l2
    have p1 : ContinuousAt (fun y : ℝ => psi0 ((y : ℂ) * I + v) ^ 2) y :=
      ContinuousAt.comp (g := fun u => psi0 u ^ 2) (f := fun y : ℝ => (y : ℂ) * I + v) (x := y)
        (hasDerivAt_psi0_sq (cosh_ne_zero_of_D zero_le_one (hr ▸ hκh.le) m1)).continuousAt
        (by fun_prop)
    have p2 : ContinuousAt (fun y : ℝ => psi0 (-((y : ℂ) * I + v)) ^ 2) y :=
      ContinuousAt.comp (g := fun u => psi0 u ^ 2) (f := fun y : ℝ => -((y : ℂ) * I + v)) (x := y)
        (hasDerivAt_psi0_sq (cosh_ne_zero_of_D zero_le_one (hr ▸ hκh.le) m2)).continuousAt
        (by fun_prop)
    have h1 : ContinuousAt (fun y : ℝ => f y v) y := by
      rw [hf]
      exact (((((c1.div p1 (pow_ne_zero 2 (hψ _ m1))).sub continuousAt_const).add
        ((c2.div p2 (pow_ne_zero 2 (hψ _ m2))).sub continuousAt_const)).const_mul I).div_const 2)
    exact h1.continuousWithinAt
  -- the Lipschitz condition
  have hlip : ∀ y ∈ Icc (-(r / 8)) Y,
      LipschitzOnWith (Real.toNNReal (32 * ε₀ / r)) (f y) (closedBall 0 (r / 2)) := by
    intro y hy
    refine LipschitzOnWith.of_dist_le_mul fun v₁ h1 v₂ h2 => ?_
    rw [mem_closedBall_zero_iff] at h1 h2
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    rcases lt_or_ge ‖v₁ - v₂‖ (r / 16) with h3 | h3
    · have hb1 : ∀ w ∈ ball v₂ (r / 16), ‖w‖ ≤ 9 / 16 * r := fun w hw => by
        rw [mem_ball_iff_norm] at hw
        have := norm_add_le (w - v₂) v₂
        rw [sub_add_cancel] at this
        linarith
      have h4 := norm_sub_le_of_bounded (f := f y) (c := v₂) (R := r / 16) (M := ε₀)
        (fun w hw => (hfd y hy w (hb1 w hw)).differentiableWithinAt)
        (fun w hw => hfb y hy w (hb1 w hw)) (mem_ball_iff_norm.mpr h3)
      refine h4.trans (le_of_eq ?_)
      field_simp
      ring
    · have h4 := norm_sub_le (f y v₁) (f y v₂)
      have h5 := hfb y hy v₁ (by linarith)
      have h6 := hfb y hy v₂ (by linarith)
      have h7 : 2 * ε₀ ≤ 32 * ε₀ / r * ‖v₁ - v₂‖ := by
        calc 2 * ε₀ = 32 * ε₀ / r * (r / 16) := by field_simp; ring
          _ ≤ _ := by gcongr
      linarith
  have hY0 : 0 ≤ Y := by linarith
  have ht₀ : (0 : ℝ) ∈ Icc (-(r / 8)) Y := ⟨by linarith, hY0⟩
  -- the cut-off field
  have hr2 : 0 < r / 2 := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ → ℂ, g = fun y v => f y (discRetr 0 (r / 2) v) := ⟨_, rfl⟩
  have hR : ∀ v : ℂ, ‖discRetr 0 (r / 2) v‖ ≤ r / 2 := fun v => by
    have := discRetr_mem (c := 0) hr2 v
    rwa [sub_zero] at this
  have hgb : ∀ y ∈ Icc (-(r / 8)) Y, ∀ v : ℂ, ‖g y v‖ ≤ ε₀ := fun y hy v => by
    rw [hg]
    exact hfb y hy _ ((hR v).trans (by linarith))
  have hPL : IsPicardLindelof g (⟨0, ht₀⟩ : Icc (-(r / 8)) Y) 0 (Real.toNNReal (r / 2)) 0
      (Real.toNNReal ε₀) (Real.toNNReal (32 * ε₀ / r) * 2) := by
    have e1 : ((Real.toNNReal (r / 2) : ℝ≥0) : ℝ) = r / 2 := Real.coe_toNNReal _ hr2.le
    have e2 : ((Real.toNNReal ε₀ : ℝ≥0) : ℝ) = ε₀ := Real.coe_toNNReal _ hε₀
    refine ⟨fun y hy => ?_, fun v hv => ?_, fun y hy v hv => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun v₁ _ v₂ _ => ?_
      have h1 := (hlip y hy).dist_le_mul _ (mem_closedBall_zero_iff.mpr (hR v₁)) _
        (mem_closedBall_zero_iff.mpr (hR v₂))
      have h2 := discRetr_lip (c := 0) hr2 v₁ v₂
      rw [hg]
      rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
      refine h1.trans ?_
      rw [NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
    · rw [hg]
      exact hfc _ ((hR v).trans (by linarith))
    · rw [e2]
      exact hgb y hy v
    · have h0 : ((⟨0, ht₀⟩ : Icc (-(r / 8)) Y) : ℝ) = 0 := rfl
      rw [e1, e2, h0, NNReal.coe_zero, sub_zero, sub_zero, zero_sub, neg_neg]
      have h1 : max Y (r / 8) ≤ 2 := max_le (by linarith) (by linarith)
      calc ε₀ * max Y (r / 8) ≤ ε₀ * 2 := by gcongr
        _ ≤ r / 2 := by linarith
  obtain ⟨V, hV0, hVd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hV0' : V 0 = 0 := hV0
  -- the solution stays in the tube
  have hVb : ∀ y ∈ Icc (0 : ℝ) Y, ‖V y‖ ≤ r / 2 := by
    intro y hy
    have hsub : Icc (0 : ℝ) y ⊆ Icc (-(r / 8)) Y := Icc_subset_Icc (by linarith) hy.2
    have h1 := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := V)
      (f' := fun t => g t (V t)) (C := ε₀) (fun t ht => (hVd t (hsub ht)).mono hsub)
      (fun t ht => hgb t (hsub ht) _) (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
    rw [hV0', sub_zero, sub_zero, Real.norm_of_nonneg hy.1] at h1
    have h2 : ε₀ * y ≤ ε₀ * 2 := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hε₀
    linarith
  refine ⟨fun y => (y : ℂ) * I + V y, by simp [hV0'], fun y hy => ?_⟩
  rw [← hr] at hy
  have hyY : y ∈ Icc (0 : ℝ) Y := ⟨hy.1, by linarith [hy.2]⟩
  have hyI : y ∈ Icc (-(r / 8)) Y := ⟨by linarith [hy.1], hyY.2⟩
  obtain ⟨m1, m2⟩ := hmem y hyI (V y) ((hVb y hyY).trans (by linarith))
  refine ⟨m1, m2, ?_⟩
  have h1 := (hVd y hyI).hasDerivAt (Icc_mem_nhds (by linarith [hy.1]) (by linarith [hy.2]))
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * I) (1 * I) y :=
    (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
  refine (h2.add h1).congr_deriv ?_
  have h3 : discRetr 0 (r / 2) (V y) = V y := discRetr_of_mem hr2 (by
    rw [sub_zero]
    exact hVb y hyY)
  have h4 := hψ _ m1
  rw [hg]
  simp only
  rw [h3, hf]
  simp only
  rw [psi0_neg]
  field_simp
  ring

/-- **The homoclinic trajectory in complex time.** For a solution `F` that does not depend on the
fast angle, with `|∂_u F/ψ₀² - 1| ≤ ε₀ ≤ κh/4`, there is a curve `U`, `U(0) = 0`, on
`0 ≤ y ≤ a - 2κh` with `U' = i ∂_u F(U, iyν)/ψ₀(U)²` and `∂_u F(-U, -iyν) = ∂_u F(U, iyν)`. -/
theorem hom_curve {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {κ h B B' ε₀ : ℝ} {F : ℂ × ℂ × ℂ → ℂ}
    (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1 / 2) (hF : IsSol K ω (Dloc 1 ∪ Dout 2 κ h) 1 B B' F)
    (hK : ∀ α, K (-α) = K α)
    (hind : ∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1, dirD (0, 0, 1) F p = 0) (hε₀ : 0 ≤ ε₀)
    (hεκ : 4 * ε₀ ≤ κ * h) (hν : |ω.1| ≤ 1 / 4)
    (hb : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ∀ x : ℂ, |x.im| < 1 →
      ‖dirD (1, 0, 0) F (u, x, 0) / psi0 u ^ 2 - 1‖ ≤ ε₀) :
    ∃ U : ℝ → ℂ, U 0 = 0 ∧ ∀ y ∈ Icc (0 : ℝ) (aSing - 2 * (κ * h)),
      U y ∈ Dloc 1 ∪ Dout 2 κ h ∧ -U y ∈ Dloc 1 ∪ Dout 2 κ h ∧
      HasDerivAt U (I * (dirD (1, 0, 0) F (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2)) y ∧
      dirD (1, 0, 0) F (-U y, -(y * I * ω.1), 0) = dirD (1, 0, 0) F (U y, y * I * ω.1, 0) := by
  have ha2 := aSing_lt_two
  have ha := three_half_lt_aSing
  obtain ⟨P, hP⟩ : ∃ P, P = dirD (1, 0, 0) F := ⟨_, rfl⟩
  have hPan : AnalyticOnNhd ℂ P ((Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1) := fun q hq =>
    hP ▸ analyticAt_dirD (hF.analytic q hq) (1, 0, 0)
  rw [← hP] at hb ⊢
  obtain ⟨U, hU0, hU⟩ := hom_exists hκh hκh1 hPan hε₀ hεκ hν hb
  refine ⟨U, hU0, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = aSing - 2 * (κ * h) := ⟨_, rfl⟩
  rw [← hY] at hU ⊢
  have hz : |(0 : ℂ).im| < 1 := by simp
  have hx : ∀ y ∈ Icc (0 : ℝ) Y, |((y : ℂ) * I * ω.1).im| < 1 ∧
      |(-((y : ℂ) * I * ω.1)).im| < 1 := by
    intro y hy
    have e : ((y : ℂ) * I * ω.1).im = y * ω.1 := by simp
    rw [Complex.neg_im, abs_neg, e, abs_mul, abs_of_nonneg hy.1]
    have h1 : y ≤ 2 := by linarith [hy.2]
    have h2 : y * |ω.1| ≤ 2 * (1 / 4) := mul_le_mul h1 hν (abs_nonneg _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcosh : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, Complex.cosh u ≠ 0 := fun u hu =>
    cosh_ne_zero_of_D zero_le_one hκh.le hu
  have hq1 : ∀ y ∈ Icc (0 : ℝ) Y, ((U y, (y : ℂ) * I * ω.1, 0) : ℂ × ℂ × ℂ)
      ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1 := fun y hy => ⟨(hU y hy).1, (hx y hy).1, hz⟩
  have hq2 : ∀ y ∈ Icc (0 : ℝ) Y, ((-U y, -((y : ℂ) * I * ω.1), 0) : ℂ × ℂ × ℂ)
      ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1 := fun y hy => ⟨(hU y hy).2.1, (hx y hy).2, hz⟩
  obtain ⟨Pu, hPu⟩ : ∃ Pu, Pu = dirD (1, 0, 0) P := ⟨_, rfl⟩
  have hPuan : AnalyticOnNhd ℂ Pu ((Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1) := fun q hq =>
    hPu ▸ analyticAt_dirD (hPan q hq) (1, 0, 0)
  -- the coefficient of the linear equation for the difference
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℂ, μ = fun y : ℝ => I * ((Pu (-U y, -((y : ℂ) * I * ω.1), 0)
      - Pu (U y, (y : ℂ) * I * ω.1, 0)) / (2 * psi0 (U y) ^ 2)
    - (P (U y, (y : ℂ) * I * ω.1, 0) + P (-U y, -((y : ℂ) * I * ω.1), 0))
      * Complex.tanh (U y) / psi0 (U y) ^ 2) := ⟨_, rfl⟩
  have hμc : ContinuousOn μ (Icc 0 Y) := by
    intro y hy
    obtain ⟨m1, m2, hd⟩ := hU y hy
    have c0 := hd.continuousAt
    have l1 : ContinuousAt (fun y : ℝ => ((U y, (y : ℂ) * I * ω.1, 0) : ℂ × ℂ × ℂ)) y :=
      c0.prodMk (by fun_prop)
    have l2 : ContinuousAt (fun y : ℝ => ((-U y, -((y : ℂ) * I * ω.1), 0) : ℂ × ℂ × ℂ)) y :=
      c0.neg.prodMk (by fun_prop)
    have p1 := ContinuousAt.comp (g := P) (f := fun y : ℝ =>
      ((U y, (y : ℂ) * I * ω.1, 0) : ℂ × ℂ × ℂ)) (x := y) (hPan _ (hq1 y hy)).continuousAt l1
    have p2 := ContinuousAt.comp (g := P) (f := fun y : ℝ =>
      ((-U y, -((y : ℂ) * I * ω.1), 0) : ℂ × ℂ × ℂ)) (x := y) (hPan _ (hq2 y hy)).continuousAt l2
    have p3 := ContinuousAt.comp (g := Pu) (f := fun y : ℝ =>
      ((U y, (y : ℂ) * I * ω.1, 0) : ℂ × ℂ × ℂ)) (x := y) (hPuan _ (hq1 y hy)).continuousAt l1
    have p4 := ContinuousAt.comp (g := Pu) (f := fun y : ℝ =>
      ((-U y, -((y : ℂ) * I * ω.1), 0) : ℂ × ℂ × ℂ)) (x := y) (hPuan _ (hq2 y hy)).continuousAt l2
    have p5 : ContinuousAt (fun y => psi0 (U y) ^ 2) y := ContinuousAt.comp
      (g := fun u => psi0 u ^ 2) (hasDerivAt_psi0_sq (hcosh _ m1)).continuousAt c0
    have p6 : ContinuousAt (fun y => Complex.tanh (U y)) y := by
      have h1 : ContinuousAt Complex.tanh (U y) := by
        have e : Complex.tanh = fun u => Complex.sinh u / Complex.cosh u :=
          funext Complex.tanh_eq_sinh_div_cosh
        rw [e]
        exact Complex.continuous_sinh.continuousAt.div Complex.continuous_cosh.continuousAt
          (hcosh _ m1)
      exact ContinuousAt.comp h1 c0
    have hne : psi0 (U y) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero two_ne_zero (hcosh _ m1))
    rw [hμ]
    exact (((p4.sub p3).div (p5.const_mul 2) (mul_ne_zero two_ne_zero hne)).sub
      (((p1.add p2).mul p6).div p5 hne)).const_mul I |>.continuousWithinAt
  obtain ⟨Mμ, hMμ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμc
  -- the equation for the difference
  have hdiff : ∀ y ∈ Icc (0 : ℝ) Y, HasDerivAt (fun y : ℝ => P (U y, (y : ℂ) * I * ω.1, 0)
      - P (-U y, -((y : ℂ) * I * ω.1), 0))
      (μ y * (P (U y, (y : ℂ) * I * ω.1, 0) - P (-U y, -((y : ℂ) * I * ω.1), 0))) y := by
    intro y hy
    obtain ⟨m1, m2, hd⟩ := hU y hy
    have hxd : HasDerivAt (fun y : ℝ => (y : ℂ) * I * ω.1) (1 * I * ω.1) y :=
      ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).mul_const _
    have d1 := ((hPan _ (hq1 y hy)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      y (hd.prodMk (hxd.prodMk (hasDerivAt_const y (0 : ℂ))))
    have d2 := ((hPan _ (hq2 y hy)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      y (hd.neg.prodMk (hxd.neg.prodMk (hasDerivAt_const y (0 : ℂ))))
    refine (d1.sub d2).congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars']
    have e : ∀ (q : ℂ × ℂ × ℂ) (a b : ℂ), fderiv ℂ P q (a, b, 0)
        = a * dirD (1, 0, 0) P q + b * dirD (0, 1, 0) P q := by
      intro q a b
      unfold dirD
      have e1 : ((a, b, 0) : ℂ × ℂ × ℂ)
          = a • ((1, 0, 0) : ℂ × ℂ × ℂ) + b • ((0, 1, 0) : ℂ × ℂ × ℂ) := by ext <;> simp
      rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [e, e]
    have h1 := hj_deriv_u isOpen_D hF hind m1 (⟨(hx y hy).1, hz⟩ :
      (((y : ℂ) * I * ω.1, 0) : ℂ × ℂ) ∈ polyStrip 1) (hcosh _ m1)
    have h2 := hj_deriv_u isOpen_D hF hind m2 (⟨(hx y hy).2, hz⟩ :
      ((-((y : ℂ) * I * ω.1), 0) : ℂ × ℂ) ∈ polyStrip 1) (hcosh _ m2)
    have h3 : K (-((y : ℂ) * I * ω.1), 0) = K ((y : ℂ) * I * ω.1, 0) := by
      rw [← hK]
      simp
    rw [h3, psi0_neg, Complex.tanh_neg, ← hP, ← hPu] at h2
    rw [← hP, ← hPu] at h1
    rw [← hPu, hμ]
    simp only
    have hne : psi0 (U y) ≠ 0 := div_ne_zero two_ne_zero (hcosh _ m1)
    have e2 : ∀ a : ℂ, 1 * I * (ω.1 : ℂ) * a = I * (ω.1 * a) := fun a => by ring
    have e3 : ∀ a : ℂ, -(1 * I * (ω.1 : ℂ)) * a = -(I * (ω.1 * a)) := fun a => by ring
    rw [e2, e3, h1, h2]
    field_simp
    ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := Mμ)
    (fun y hy => (hdiff y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hdiff y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (by simp [hU0]) (fun y hy => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMμ y (Ico_subset_Icc_self hy)) (norm_nonneg _))
  intro y hy
  obtain ⟨m1, m2, hd⟩ := hU y hy
  have h1 := sub_eq_zero.mp (hzero y hy)
  refine ⟨m1, m2, hd.congr_deriv ?_, h1.symm⟩
  rw [← h1]
  have hne : psi0 (U y) ≠ 0 := div_ne_zero two_ne_zero (hcosh _ m1)
  field_simp
  ring

end Two

end Separatrix.Dynamics
