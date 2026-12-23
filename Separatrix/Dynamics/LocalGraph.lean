module

public import Separatrix.Dynamics.LocalConverse
public import Separatrix.Dynamics.LabelFlow
public import Separatrix.Dynamics.GraphFlow
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Liouville

/-!
# Lemma 5.2, item 4: agreement of the local manifold with the graph from (E1)

For `ε = 0`, `Re u ≤ -ϱ₁'`, `θ ∈ 𝕋_σ` and small `h`:
`|q⁰(u)| ≤ q₁/4` and formula (5.7),
`ψ₀(u) (1 + E^u(u, θ)) = Γ(q⁰(u), θ; z, 0) + hz P_M(θ) sin q⁰(u)`.

The proof of the paper: the label `U' = 1 + E^u(U, θ + t/h)`, `U(0) = u`, stays in `D^loc` for
`t ≤ 0` with `Re U(t) ≤ Re u - 0.9|t|` (`exists_backward_label`); `q = q⁰(U)`, `p = ψ₀(U)(1 + E^u)`
solve equation (A) with `ε = 0` (`graph_motion`); they decay like `e^{Re U}`
(`norm_q0C_le`, `norm_psi0_le`), so the corresponding `w_±` lie in the uniqueness ball of item 1,
and `v(0) = Γ(q⁰(u))` (`pendulum_eq_Gamma`).

* `TrigPoly.primC`, `hasDerivAt_primC`: the periodic primitive with zero mean `P_g` of a
  trigonometric polynomial with zero mean, `P_g' = g`.
* `rho1'`: the threshold `ϱ₁' = max(ϱ₁ + 1, 2, log(144/r))`; it depends only on `ϱ₁` and `r = 2q₁`.
* `lemma_5_2_item4`: **Lemma 5.2, item 4** for a solution `T` with the properties of (E1)
  (`E1Sol`), under the smallness conditions `C_E R₀ h ≤ 1/10` and those of item 1 for
  `ϖ₀ = h R₀ sup_{𝕋_σ} |P_g|`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped NNReal

/-! ## The periodic primitive of a trigonometric polynomial -/

/-- **The periodic primitive with zero mean** of a trigonometric polynomial,
`P_g(θ) = Σ_{n ≠ 0} g_n e^{inθ}/(in)`. -/
def _root_.Separatrix.Borel.TrigPoly.primC (M : TrigPoly) (θ : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg,
    (if n = 0 then 0 else (M.coeff n : ℂ) / (n * I) * Complex.exp (n * θ * I))

/-- `P_g' = g` for a trigonometric polynomial with zero mean. -/
theorem hasDerivAt_primC (M : TrigPoly) (hM : M.MeanZero) (θ : ℂ) :
    HasDerivAt M.primC (M.evalC θ) θ := by
  have hterm : ∀ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg, HasDerivAt
      (fun θ : ℂ => if n = 0 then (0 : ℂ) else (M.coeff n : ℂ) / (n * I) * Complex.exp (n * θ * I))
      ((M.coeff n : ℂ) * Complex.exp (n * θ * I)) θ := by
    intro n _
    by_cases hn : n = 0
    · subst hn
      have h0 : (M.coeff 0 : ℂ) = 0 := by rw [hM, Complex.ofReal_zero]
      simp only [↓reduceIte, h0, zero_mul]
      exact hasDerivAt_const _ _
    · simp only [hn, ↓reduceIte]
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have h1 : HasDerivAt (fun θ : ℂ => (n : ℂ) * θ * I) ((n : ℂ) * I) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (n : ℂ)).mul_const I
      have h2 := (h1.cexp).const_mul ((M.coeff n : ℂ) / (n * I))
      convert h2 using 1
      field_simp
  exact HasDerivAt.fun_sum hterm

theorem continuous_primC (M : TrigPoly) (hM : M.MeanZero) : Continuous M.primC :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_primC M hM θ).continuousAt

/-! ## Item 4 -/

/-- The threshold `ϱ₁' = max(ϱ₁ + 1, 2, log(144/r))` of item 4 (`r = 2q₁`). -/
def rho1' (ϱ₁ r : ℝ) : ℝ := max (max (ϱ₁ + 1) 2) (Real.log (144 / r))

theorem exp_neg_rho1'_le {ϱ₁ r : ℝ} (hr : 0 < r) : Real.exp (-rho1' ϱ₁ r) ≤ r / 144 := by
  have h : Real.log (144 / r) ≤ rho1' ϱ₁ r := le_max_right _ _
  calc Real.exp (-rho1' ϱ₁ r) ≤ Real.exp (-Real.log (144 / r)) := Real.exp_le_exp.mpr (by linarith)
    _ = r / 144 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- `‖w‖ ≤ |q| + |v|` for `w_± = (q ± v)/2`. -/
theorem norm_wQP_le (q p ϖ : ℝ → ℂ) (s : ℝ) :
    ‖wQP q p ϖ s‖ ≤ ‖q s‖ + ‖p s - ϖ s * Complex.sin (q s)‖ := by
  rw [norm_C2]
  simp only [wQP, WithLp.toLp_fst, WithLp.toLp_snd, norm_div, Complex.norm_ofNat]
  have h1 := norm_add_le (q s) (p s - ϖ s * Complex.sin (q s))
  have h2 := norm_sub_le (q s) (p s - ϖ s * Complex.sin (q s))
  linarith

/-- **The solution of (E1) at a fixed amplitude** `z`, `G(u, θ) = T(u, θ, z)`, on
`Ω = D^loc × 𝕋_σ`: `Ω` is open, `G` is analytic there, equation (3.5) holds in terms of the partial
derivatives of `G`, and `E = ∂_uG/ψ₀² - 1` (formula (3.6)). -/
theorem e1Sol_slice {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) {z : ℂ} (hz : ‖z‖ ≤ R₀) :
    IsOpen (Dloc ϱ₁ ×ˢ strip σ) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × ℂ => T x.1 x.2 z) (Dloc ϱ₁ ×ˢ strip σ) ∧
      (∀ x ∈ Dloc ϱ₁ ×ˢ strip σ, 1 / (h : ℂ) * partTh (fun x : ℂ × ℂ => T x.1 x.2 z) x
        + partU (fun x : ℂ × ℂ => T x.1 x.2 z) x ^ 2 / (2 * psi0 x.1 ^ 2)
        - (1 + z * g.evalC x.2) * psi0 x.1 ^ 2 / 2 = 0) ∧
      ∀ x ∈ Dloc ϱ₁ ×ˢ strip σ,
        Eu T x.1 x.2 z = partU (fun x : ℂ × ℂ => T x.1 x.2 z) x / psi0 x.1 ^ 2 - 1 := by
  have hz1 : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hΩ : IsOpen (Dloc ϱ₁ ×ˢ strip σ) := by
    refine IsOpen.prod ?_ (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    exact isOpen_lt Complex.continuous_re continuous_const
  have hGan : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => T x.1 x.2 z) (Dloc ϱ₁ ×ˢ strip σ) := by
    have hmaps : MapsTo (fun x : ℂ × ℂ => ((x.1, x.2, z) : ℂ × ℂ × ℂ)) (Dloc ϱ₁ ×ˢ strip σ)
        ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) :=
      fun x hx => ⟨Or.inl hx.1, hx.2, hz1⟩
    have hf : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => ((x.1, x.2, z) : ℂ × ℂ × ℂ))
        (Dloc ϱ₁ ×ˢ strip σ) :=
      fun x _ => analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    exact hT.analytic.comp hf hmaps
  have hGd : ∀ x ∈ Dloc ϱ₁ ×ˢ strip σ, DifferentiableAt ℂ (fun x : ℂ × ℂ => T x.1 x.2 z) x :=
    fun x hx => (hGan x hx).differentiableAt
  have hTu : ∀ x ∈ Dloc ϱ₁ ×ˢ strip σ,
      deriv (fun u' => T u' x.2 z) x.1 = partU (fun x : ℂ × ℂ => T x.1 x.2 z) x := fun x hx =>
    (hasDerivAt_slice_fst (hGd x hx)).deriv
  have hTθ : ∀ x ∈ Dloc ϱ₁ ×ˢ strip σ,
      deriv (fun θ' => T x.1 θ' z) x.2 = partTh (fun x : ℂ × ℂ => T x.1 x.2 z) x :=
    fun x hx => (hasDerivAt_slice_snd (hGd x hx)).deriv
  refine ⟨hΩ, hGan, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hT.hj x.1 (Or.inl hx.1) x.2 hx.2 z hz1
    unfold HJ at h1
    rw [hTu x hx, hTθ x hx] at h1
    exact h1
  · rw [Eu, hTu x hx]

/-- A function holomorphic on `Re x < -ϱ₁` and bounded by `1/10` there is `1/5`-Lipschitz on
`Re x ≤ -ϱ₁ - 1` (Cauchy's estimate on discs of radius `1/2`). -/
theorem lipschitz_halfplane_of_bound {F : ℂ → ℂ} {ϱ₁ : ℝ} (hFd : DifferentiableOn ℂ F (Dloc ϱ₁))
    (hFb : ∀ x : ℂ, x.re < -ϱ₁ → ‖F x‖ ≤ 1 / 10) :
    LipschitzOnWith (1 / 5 : ℝ≥0) F {x | x.re ≤ -ϱ₁ - 1} := by
  have hball : ∀ x : ℂ, x.re ≤ -ϱ₁ - 1 → closedBall x (1 / 2) ⊆ Dloc ϱ₁ := by
    intro x hx w hw
    have hw' := Complex.abs_re_le_norm (w - x)
    rw [mem_closedBall, dist_eq_norm] at hw
    change w.re < -ϱ₁
    have : (w - x).re = w.re - x.re := Complex.sub_re _ _
    rw [this] at hw'
    have := (abs_le.mp (hw'.trans hw)).2
    linarith
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx => ?_) (fun x hx => ?_)
    (convex_halfSpace_re_le _)
  · have hx' : x.re < -ϱ₁ := by
      have : x.re ≤ -ϱ₁ - 1 := hx
      linarith
    exact hFd.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hx')
  · have hdc : DiffContOnCl ℂ F (ball x (1 / 2)) :=
      (hFd.mono (closure_ball_subset_closedBall.trans (hball x hx))).diffContOnCl
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 2) hdc
      fun w hw => hFb w (hball x hx (sphere_subset_closedBall hw))
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    push_cast
    calc ‖deriv F x‖ ≤ 1 / 10 / (1 / 2) := hcauchy
      _ = 1 / 5 := by norm_num

/-- The decay bound of the proof of item 4: if `|q(t)| ≤ 4.1 E`, `|p(t)| ≤ 4.1 · 1.1 E`,
`|ϖ(t)| ≤ 1/2` and `E ≤ (r/144) e^{t/2}`, then `‖w(t)‖ ≤ r e^{t/2}`. -/
theorem norm_wQP_le_of_decay {q p ϖ : ℝ → ℂ} {t r E : ℝ} (hr : r ≤ 1) (ht : t ≤ 0)
    (hq : ‖q t‖ ≤ 41 / 10 * E) (hp : ‖p t‖ ≤ 41 / 10 * E * (11 / 10)) (hϖ : ‖ϖ t‖ ≤ 1 / 2)
    (hE : E ≤ r / 144 * Real.exp (t / 2)) (hE0 : 0 < E) :
    ‖wQP q p ϖ t‖ ≤ r * Real.exp (t / 2) := by
  have he0 : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq1 : ‖q t‖ ≤ 1 := by nlinarith [Real.exp_pos (t / 2)]
  have hsin : ‖Complex.sin (q t)‖ ≤ 4 * ‖q t‖ := by
    have := norm_sin_le_of_small hq1 le_rfl
    linarith
  have hv : ‖p t - ϖ t * Complex.sin (q t)‖ ≤ ‖p t‖ + 2 * ‖q t‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have : ‖ϖ t‖ * ‖Complex.sin (q t)‖ ≤ 1 / 2 * (4 * ‖q t‖) :=
      mul_le_mul hϖ hsin (norm_nonneg _) (by norm_num)
    linarith
  calc ‖wQP q p ϖ t‖ ≤ ‖q t‖ + ‖p t - ϖ t * Complex.sin (q t)‖ := norm_wQP_le q p ϖ t
    _ ≤ 3 * ‖q t‖ + ‖p t‖ := by linarith
    _ ≤ 17 * E := by nlinarith
    _ ≤ 17 * (r / 144 * Real.exp (t / 2)) := by gcongr
    _ ≤ r * Real.exp (t / 2) := by nlinarith [Real.exp_pos (t / 2)]

/-- **Lemma 5.2, item 4 (agreement with the graph from (E1))**: let `T` be a solution of (3.5)
with the properties of (E1) for the profile `g` (`E1Sol`), and let `C_E R₀ h ≤ 1/10`. Let the
conditions of item 1 hold for `ϖ₀ = h R₀ P̄`, `P̄ ≥ sup_{𝕋_σ} |P_g|`, and `V = 0`:
`ϖ₀ ≤ 1/2`, `2r² + 9ϖ₀ ≤ 1/20` (`r = 2q₁`). Then for `|z| ≤ R₀`, `θ ∈ 𝕋_σ` and
`Re u ≤ -ϱ₁'` (`ϱ₁' = rho1' ϱ₁ r`, depending only on `ϱ₁` and `q₁`) one has `|q⁰(u)| ≤ q₁/4` and
formula (5.7): `ψ₀(u)(1 + E^u(u, θ)) = Γ(q⁰(u), θ; z, 0) + hz P_g(θ) sin q⁰(u)`, where `Γ` is
`v(0)` for system (5.6) with `ϖ(t) = hz P_g(θ + t/h)`, `V = 0`. -/
theorem lemma_5_2_item4 {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ} (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hh : 0 < h)
    (hCE : 0 ≤ C_E)
    (hhE : C_E * R₀ * h ≤ 1 / 10) {r PB : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hPb : ∀ θ ∈ strip σ, ‖g.primC θ‖ ≤ PB) (hϖ₀ : h * R₀ * PB ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 9 * (h * R₀ * PB) ≤ 1 / 20) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {θ : ℂ} (hθ : θ ∈ strip σ) {u : ℂ} (hu : u.re ≤ -rho1' ϱ₁ r) :
    ‖q0C u‖ ≤ r / 8 ∧
      psi0 u * (1 + Eu T u θ z)
        = GammaLoc (Nconc (fun s : ℝ => (h : ℂ) * z * g.primC (θ + s / h)) fun _ => 0) (q0C u)
          + (h : ℂ) * z * g.primC θ * Complex.sin (q0C u) := by
  -- constants
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
  have hPB : 0 ≤ PB := (norm_nonneg _).trans (hPb θ hθ)
  have hρ1 : ϱ₁ + 1 ≤ rho1' ϱ₁ r := (le_max_left _ _).trans (le_max_left _ _)
  have hρ2 : 2 ≤ rho1' ϱ₁ r := (le_max_right _ _).trans (le_max_left _ _)
  have hexp := exp_neg_rho1'_le (ϱ₁ := ϱ₁) hr0
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  -- the function `T(·, ·, z)` and its domain
  obtain ⟨hΩ, hGan, hHJ, hEu⟩ := e1Sol_slice hT hz
  set G : ℂ × ℂ → ℂ := fun x => T x.1 x.2 z with hGdef
  set Ω : Set (ℂ × ℂ) := Dloc ϱ₁ ×ˢ strip σ with hΩdef
  -- the label field
  have hstrip : ∀ t : ℝ, θ + (t : ℂ) / h ∈ strip σ := by
    intro t
    have him : (θ + (t : ℂ) / h).im = θ.im := by
      simp [Complex.div_ofReal_im]
    change |(θ + (t : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  have hmemΩ : ∀ (t : ℝ) (x : ℂ), x.re < -ϱ₁ → ((x, θ + (t : ℂ) / h) : ℂ × ℂ) ∈ Ω :=
    fun t x hx => ⟨hx, hstrip t⟩
  set F : ℝ → ℂ → ℂ := fun t x => partU G (x, θ + (t : ℂ) / h) / psi0 x ^ 2 - 1 with hFdef
  have hFE : ∀ (t : ℝ) (x : ℂ), x.re < -ϱ₁ → F t x = Eu T x (θ + (t : ℂ) / h) z :=
    fun t x hx => (hEu _ (hmemΩ t x hx)).symm
  have hFb' : ∀ (t : ℝ) (x : ℂ), x.re < -ϱ₁ → ‖F t x‖ ≤ 1 / 10 := by
    intro t x hx
    rw [hFE t x hx]
    have hb := hT.bound_loc x hx _ (hstrip t) z hz
    calc ‖Eu T x (θ + (t : ℂ) / h) z‖ ≤ C_E * ‖z‖ * h := hb
      _ ≤ C_E * R₀ * h := by gcongr
      _ ≤ 1 / 10 := hhE
  -- holomorphy of the field in the label
  have hcosh : ∀ x : ℂ, x.re < -ϱ₁ → Complex.cosh x ≠ 0 := by
    intro x hx
    exact cosh_ne_zero_of_re_ne (by linarith)
  have hFd : ∀ t : ℝ, DifferentiableOn ℂ (F t) (Dloc ϱ₁) := by
    intro t x hx
    have hx' : x.re < -ϱ₁ := hx
    have h1 : DifferentiableAt ℂ (fun x' => partU G (x', θ + (t : ℂ) / h)) x := by
      have hslice : HasDerivAt (fun u' : ℂ => ((u', θ + (t : ℂ) / h) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ))
          x := (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
      exact (hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', θ + (t : ℂ) / h) : ℂ × ℂ)) hGan
        (hmemΩ t x hx') hslice _).differentiableAt
    have h2 : DifferentiableAt ℂ psi0 x := (hasDerivAt_psi0 (hcosh x hx')).differentiableAt
    have hP0 : psi0 x ≠ 0 := div_ne_zero two_ne_zero (hcosh x hx')
    exact ((h1.div (h2.pow 2) (pow_ne_zero 2 hP0)).sub (differentiableAt_const _)
      ).differentiableWithinAt
  -- the Lipschitz bound on the half-plane `Re x ≤ -ϱ₁ - 1` (Cauchy's estimate)
  have hFlip : ∀ t : ℝ, LipschitzOnWith (1 / 5 : ℝ≥0) (F t) {x | x.re ≤ -ϱ₁ - 1} :=
    fun t => lipschitz_halfplane_of_bound (hFd t) (hFb' t)
  -- continuity of the field in time
  have hFc : ∀ x : ℂ, x.re ≤ -ϱ₁ - 1 → Continuous fun t => F t x := by
    intro x hx
    have hx' : x.re < -ϱ₁ := by linarith
    have hDG : ContinuousOn (fun y => partU G y) Ω :=
      fun y hy => ((hGan.fderiv y hy).continuousAt.continuousWithinAt).clm_apply
        continuousWithinAt_const
    have hcurve : Continuous fun t : ℝ => ((x, θ + (t : ℂ) / h) : ℂ × ℂ) :=
      continuous_const.prodMk (continuous_const.add (Complex.continuous_ofReal.div_const _))
    exact ((hDG.comp_continuous hcurve fun t => hmemΩ t x hx').div_const _).sub
      continuous_const
  have hFb : ∀ t (x : ℂ), x.re ≤ -ϱ₁ - 1 → ‖F t x‖ ≤ 1 / 10 := fun t x hx =>
    hFb' t x (by linarith)
  -- the backward label trajectory
  have hu' : u.re ≤ -ϱ₁ - 1 := by linarith
  obtain ⟨U, hU0, hUc, hUd, hUre⟩ := exists_backward_label hFc hFlip hFb hu'
  have hUre' : ∀ t ≤ 0, (U t).re ≤ -rho1' ϱ₁ r + 9 / 10 * t := fun t ht => by
    linarith [hUre t ht]
  have hUloc : ∀ t ≤ 0, (U t).re < -ϱ₁ := fun t ht => by
    linarith [hUre' t ht]
  have hUneg : ∀ t ≤ 0, (U t).re ≤ -2 := fun t ht => by
    linarith [hUre' t ht]
  -- `q`, `p`, `ϖ`
  set q : ℝ → ℂ := fun s => q0C (U s) with hq
  set p : ℝ → ℂ := fun s => partU G (U s, θ + (s : ℂ) / h) / psi0 (U s) with hp
  set ϖ : ℝ → ℂ := fun s => (h : ℂ) * z * g.primC (θ + s / h) with hϖ
  set m : ℝ → ℂ := fun s => z * g.evalC (θ + s / h) with hm
  have hΘ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => θ + (s : ℂ) / h) (1 / (h : ℂ)) s := fun s => by
    have := ((hasDerivAt_id s).ofReal_comp.div_const (h : ℂ)).const_add θ
    simpa using this
  have hϖd : ∀ s : ℝ, HasDerivAt ϖ (m s) s := by
    intro s
    have h1 := ((hasDerivAt_primC g hg (θ + (s : ℂ) / h)).comp s (hΘ s)).const_mul
      ((h : ℂ) * z)
    convert h1 using 1
    · rfl
    · change z * g.evalC (θ + (s : ℂ) / h) = _
      field_simp
  have hd : ∀ t < 0, HasDerivAt q (p t) t ∧
      HasDerivAt p ((1 + m t + (fun _ => (0 : ℂ)) t) * Complex.sin (q t)) t ∧
        HasDerivAt ϖ (m t) t := by
    intro t ht
    have hUt : HasDerivAt U (partU G (U t, θ + (t : ℂ) / h) / psi0 (U t) ^ 2) t := by
      have := hUd t ht
      rwa [show 1 + F t (U t) = partU G (U t, θ + (t : ℂ) / h) / psi0 (U t) ^ 2 by
        simp only [hFdef]; ring] at this
    obtain ⟨h1, h2⟩ := graph_motion (m := fun θ' => z * g.evalC θ') hΩ hGan hHJ
      (hmemΩ t (U t) (hUloc t ht.le)) (by linarith [hUneg t ht.le]) hUt
    refine ⟨h1, ?_, hϖd t⟩
    simpa only [add_zero] using h2
  -- continuity of `q`, `p`
  have hqc : ContinuousOn q (Iic 0) := by
    intro t ht
    exact ((hasDerivAt_q0C (by linarith [hUneg t ht])).continuousAt).comp_continuousWithinAt
      (hUc t ht)
  have hpc : ContinuousOn p (Iic 0) := by
    intro t ht
    have hΘc : Continuous fun s : ℝ => θ + (s : ℂ) / h :=
      continuous_const.add (Complex.continuous_ofReal.div_const _)
    have hcurve : ContinuousWithinAt (fun s : ℝ => ((U s, θ + (s : ℂ) / h) : ℂ × ℂ)) (Iic 0) t :=
      (hUc t ht).prodMk hΘc.continuousAt.continuousWithinAt
    have hDG : ContinuousAt (fun y => partU G y) ((U t, θ + (t : ℂ) / h)) :=
      ((hGan.fderiv _ (hmemΩ t (U t) (hUloc t ht))).continuousAt).clm_apply continuousAt_const
    have hψ : ContinuousAt psi0 (U t) :=
      (hasDerivAt_psi0 (hcosh _ (hUloc t ht))).continuousAt
    have hP0 : psi0 (U t) ≠ 0 := div_ne_zero two_ne_zero (hcosh _ (hUloc t ht))
    exact (ContinuousAt.comp_continuousWithinAt
      (f := fun s : ℝ => ((U s, θ + (s : ℂ) / h) : ℂ × ℂ)) hDG hcurve).div
      (ContinuousAt.comp_continuousWithinAt (f := U) hψ (hUc t ht)) hP0
  -- the decay bounds
  have hqb : ∀ t ≤ 0, ‖q t‖ ≤ 41 / 10 * Real.exp (U t).re := fun t ht => norm_q0C_le (hUneg t ht)
  have hpb : ∀ t ≤ 0, ‖p t‖ ≤ 41 / 10 * Real.exp (U t).re * (11 / 10) := by
    intro t ht
    have hP0 : psi0 (U t) ≠ 0 := div_ne_zero two_ne_zero (hcosh _ (hUloc t ht))
    have e : p t = psi0 (U t) * (1 + F t (U t)) := by
      simp only [hp, hFdef]
      field_simp
      ring
    rw [e, norm_mul]
    have h1 : ‖1 + F t (U t)‖ ≤ 11 / 10 := by
      have := hFb' t (U t) (hUloc t ht)
      calc ‖1 + F t (U t)‖ ≤ ‖(1 : ℂ)‖ + ‖F t (U t)‖ := norm_add_le _ _
        _ ≤ 11 / 10 := by rw [norm_one]; linarith
    exact mul_le_mul (norm_psi0_le (hUneg t ht)) h1 (norm_nonneg _) (by positivity)
  have hϖb : ∀ s : ℝ, ‖ϖ s‖ ≤ h * R₀ * PB := by
    intro s
    have h1 := hPb _ (hstrip s)
    have h2 : ‖ϖ s‖ = h * ‖z‖ * ‖g.primC (θ + (s : ℂ) / h)‖ := by
      simp only [hϖ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    rw [h2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hh.le) h1 (norm_nonneg _)
      (mul_nonneg hh.le hR₀)
  have hexpU : ∀ t ≤ 0, Real.exp (U t).re ≤ r / 144 * Real.exp (t / 2) := by
    intro t ht
    calc Real.exp (U t).re ≤ Real.exp (-rho1' ϱ₁ r + t / 2) :=
          Real.exp_le_exp.mpr (by linarith [hUre' t ht])
      _ = Real.exp (-rho1' ϱ₁ r) * Real.exp (t / 2) := Real.exp_add _ _
      _ ≤ r / 144 * Real.exp (t / 2) := by gcongr
  have hwb : ∀ t ≤ 0, ‖wQP q p ϖ t‖ ≤ r * Real.exp (t / 2) := fun t ht =>
    norm_wQP_le_of_decay hr ht (hqb t ht) (hpb t ht) ((hϖb t).trans hϖ₀) (hexpU t ht)
      (Real.exp_pos _)
  have hq0 : ‖q 0‖ ≤ r / 8 := by
    have h1 := hqb 0 le_rfl
    have h3 := hexpU 0 le_rfl
    simp only [zero_div, Real.exp_zero, mul_one] at h3
    linarith
  have hq0' : ‖q0C (U 0)‖ ≤ r / 8 := hq0
  rw [hU0] at hq0'
  refine ⟨hq0', ?_⟩
  -- the uniqueness of item 1
  have hϖc : Continuous ϖ := continuous_const.mul ((continuous_primC g hg).comp
    (continuous_const.add (Complex.continuous_ofReal.div_const _)))
  have hmain := pendulum_eq_Gamma (q := q) (p := p) (ϖ := ϖ) (m := m) (Vf := fun _ => (0 : ℂ))
    (ϖ₀ := h * R₀ * PB) (v₀ := 0) hr0 hr hϖc continuous_const hϖb (fun _ => by simp) hϖ₀
    (by linarith) hqc hpc hd hwb (by linarith)
  have hp0 : p 0 = psi0 u * (1 + Eu T u θ z) := by
    have hP0 : psi0 u ≠ 0 := div_ne_zero two_ne_zero (hcosh u (by linarith))
    have hx0 : ((u, θ) : ℂ × ℂ) ∈ Ω := ⟨show u.re < -ϱ₁ by linarith, hθ⟩
    rw [hEu _ hx0]
    simp only [hp, hU0, Complex.ofReal_zero, zero_div, add_zero]
    field_simp
    ring
  rw [← hp0]
  simp only [hq, hU0, hϖ, Complex.ofReal_zero, zero_div, add_zero] at hmain
  linear_combination hmain

end Separatrix.Dynamics
