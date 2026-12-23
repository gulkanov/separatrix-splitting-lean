module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Holomorphic dependence of solutions of ODEs on a complex parameter

The proof uses the Picard iterates: every iterate is analytic, and a uniform limit of analytic
functions is analytic. Mathlib has no theorem on the analytic dependence of solutions on
parameters. The paper uses it in Lemma 5.3, item 2
("These functions are analytic in `(u₀, α, z, ε)`"), and in
Lemma 6.1.

* `differentiableOn_integral_of_bound_E`: an integral, depending holomorphically on a parameter,
  of a function with values in a complex Banach space is holomorphic (the vector version of
  `differentiableOn_integral_of_bound` of `LocalAnalytic.lean`).
* `eq_add_integral_of_hasDerivWithinAt`: a solution of `x' = f` (right derivatives) with `f`
  continuous is `x(a) + ∫_a^t f`.
* `picardIt`, `picardIt_bound`: the Picard iterates of `x' = F(ζ, t, x)`, `x(a) = x₀(ζ)`, from a
  starting function `y₀` with `|y₀ - x| ≤ ρ₁`: as long as `ρ₁ e^{L(b-a)} ≤ ρ`, they stay in the
  tube of radius `ρ` around the solution `x` and `|y_n - x| ≤ ρ₁ (L(t - a))^n/n!`.
* `ode_holomorphic_param`: **the solution depends holomorphically on the parameter**: let
  `x(ζ, ·)` solve `x' = F(ζ, t, x)` on `(a, b)`, `x(a) = x₀(ζ)`, for every `ζ` in an open set `U`,
  with a tube of radius `ρ` around it in an open set `D`, where `F` is continuous, bounded,
  `L`-Lipschitz in `x`, holomorphic in `(ζ, x)` and continuous in `ζ` uniformly in `(t, x)`,
  and `x₀` holomorphic. Then `ζ ↦ x(ζ, t)` is holomorphic on `U` for every `t ∈ [a, b]`.
  Proof: near `ζ₀` the solutions are close to `x(ζ₀, ·)` by Gronwall's inequality (Mathlib's
  `dist_le_of_approx_trajectories_ODE_of_mem`); the Picard iterates started from `x(ζ₀, ·)` are
  holomorphic in `ζ` (the integral of a holomorphic integrand) and converge to `x(ζ, t)`
  uniformly near `ζ₀`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ## Holomorphic dependence of a vector integral on a parameter -/

omit [CompleteSpace E] in
/-- **An integral depending holomorphically on a parameter is holomorphic** (values in a complex
Banach space): if `F(ζ, a)` is holomorphic in `ζ` on an open set `U` for almost every `a`,
measurable in `a`, and bounded by an integrable function of `a` uniformly in `ζ ∈ U`, then
`ζ ↦ ∫ F(ζ, a) da` is holomorphic on `U`. -/
theorem differentiableOn_integral_of_bound_E {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → E} {g : α → ℝ}
    (hFm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ) (hg : Integrable g μ)
    (hFb : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖F z a‖ ≤ g a)
    (hFd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun z => F z a) U) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ρ := ε / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : ∀ z ∈ Metric.ball z₀ ρ, Metric.closedBall z ρ ⊆ U := by
    intro z hz w hw
    apply hball
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < ε := by linarith
  have hballU : Metric.ball z₀ ρ ⊆ U := fun z hz =>
    hsub z hz (Metric.mem_closedBall_self hρ0.le)
  -- the Cauchy estimate of the derivative
  have hderiv : ∀ᵐ a ∂μ, ∀ z ∈ Metric.ball z₀ ρ, ‖deriv (fun z => F z a) z‖ ≤ g a / ρ := by
    filter_upwards [hFb, hFd] with a hb hd
    intro z hz
    have hdc : DiffContOnCl ℂ (fun z => F z a) (Metric.ball z ρ) :=
      (hd.mono (Metric.closure_ball_subset_closedBall.trans (hsub z hz))).diffContOnCl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdc fun w hw =>
      hb w (hsub z hz (Metric.sphere_subset_closedBall hw))
  have hdiff : ∀ᵐ a ∂μ, ∀ z ∈ Metric.ball z₀ ρ,
      HasDerivAt (fun z => F z a) (deriv (fun z => F z a) z) z := by
    filter_upwards [hFd] with a hd
    intro z hz
    exact (hd.differentiableAt (hU.mem_nhds (hballU hz))).hasDerivAt
  -- the derivative at `z₀` is measurable: a limit of difference quotients
  have hmeas' : AEStronglyMeasurable (fun a => deriv (fun z => F z a) z₀) μ := by
    set h : ℕ → ℂ := fun n => ((ρ / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hh
    have hpos : ∀ n : ℕ, 0 < ρ / 2 * (1 / ((n : ℝ) + 1)) := fun n => by positivity
    have hlim : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ρ / 2)).ofReal
        rw [mul_zero, Complex.ofReal_zero] at h1
        exact h1
      · exact Complex.ofReal_ne_zero.mpr (hpos n).ne'
    have hin : ∀ n, z₀ + h n ∈ U := by
      intro n
      apply hballU
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hh, Complex.norm_real,
        Real.norm_of_nonneg (hpos n).le]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => (h n)⁻¹ • (F (z₀ + h n) a - F z₀ a)) (fun n => ?_) ?_
    · have h1 := hFm _ (hin n)
      have h2 := hFm _ hz₀
      fun_prop
    filter_upwards [hFd] with a hd
    have h1 := ((hd.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.tendsto_slope_zero).comp hlim
    simpa only [Function.comp_def] using h1
  have hint : Integrable (F z₀) μ := by
    refine hg.mono' (hFm z₀ hz₀) ?_
    filter_upwards [hFb] with a hb
    exact hb z₀ hz₀
  have hmeasU : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Filter.eventually_of_mem (hU.mem_nhds hz₀) hFm
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hρ0)
    hmeasU hint hmeas' hderiv (hg.div_const ρ) hdiff
  exact hres.2.differentiableAt.differentiableWithinAt

/-! ## The integral form of a solution -/

/-- A solution of `x' = f` (right derivatives on `[a, b)`) with `f` continuous on `[a, b]` is
`x(t) = x(a) + ∫_a^t f`. -/
theorem eq_add_integral_of_hasDerivWithinAt {x f : ℝ → E} {a b : ℝ}
    (hxc : ContinuousOn x (Icc a b)) (hfc : ContinuousOn f (Icc a b))
    (hxd : ∀ t ∈ Ico a b, HasDerivWithinAt x (f t) (Ici t) t) :
    ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hxc.mono hsub)
    (fun s hs => (hxd s ⟨hs.1.le, lt_of_lt_of_le hs.2 ht.2⟩).mono Ioi_subset_Ici_self)
    ((hfc.mono hsub).intervalIntegrable_of_Icc ht.1)
  rw [h]
  abel

/-! ## The Picard iterates -/

/-- The Picard iterates of `x' = F(ζ, t, x)`, `x(a) = x₀(ζ)`, starting from `y₀`. -/
def picardIt (F : ℂ → ℝ → E → E) (x₀ : ℂ → E) (a : ℝ) (y₀ : ℝ → E) : ℕ → ℂ → ℝ → E
  | 0 => fun _ t => y₀ t
  | n + 1 => fun ζ t => x₀ ζ + ∫ s in a..t, F ζ s (picardIt F x₀ a y₀ n ζ s)

/-- The antiderivative of the bound of the `n`-th iterate. -/
theorem hasDerivAt_picard_bound (ρ₁ L a : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s => ρ₁ * (L * (s - a)) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (L * (ρ₁ * (L * (s - a)) ^ n / (n.factorial : ℝ))) s := by
  have h1 : HasDerivAt (fun s => L * (s - a)) L s := by
    simpa using ((hasDerivAt_id s).sub_const a).const_mul L
  have h2 := ((h1.pow (n + 1)).const_mul ρ₁).div_const ((n + 1).factorial : ℝ)
  convert h2 using 1
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

omit [CompleteSpace E] in
/-- **The Picard iterates stay in the tube and converge**: if `x` solves the integral equation on
`[a, b]`, the closed ball of radius `ρ` around `x(t)` lies in `D` where `F` is continuous and
`L`-Lipschitz, and `|y₀ - x| ≤ ρ₁` with `ρ₁ e^{L(b-a)} ≤ ρ`, then the iterates are continuous
and `|y_n(t) - x(t)| ≤ ρ₁ (L(t - a))^n/n!`. -/
theorem picardIt_bound {F : ℂ → ℝ → E → E} {x₀ : ℂ → E} {a b L ρ ρ₁ : ℝ} {y₀ : ℝ → E}
    {D : Set E} {ζ : ℂ} {x : ℝ → E} (hab : a ≤ b) (hL : 0 ≤ L)
    (hρ₁ : ρ₁ * Real.exp (L * (b - a)) ≤ ρ)
    (hxc : ContinuousOn x (Icc a b))
    (hxint : ∀ t ∈ Icc a b, x t = x₀ ζ + ∫ s in a..t, F ζ s (x s))
    (htube : ∀ t ∈ Icc a b, closedBall (x t) ρ ⊆ D)
    (hFc : ContinuousOn (fun p : ℝ × E => F ζ p.1 p.2) (Icc a b ×ˢ D))
    (hFl : ∀ t ∈ Icc a b, ∀ y ∈ D, ∀ z ∈ D, ‖F ζ t y - F ζ t z‖ ≤ L * ‖y - z‖)
    (hy₀c : ContinuousOn y₀ (Icc a b)) (hy₀ : ∀ t ∈ Icc a b, ‖y₀ t - x t‖ ≤ ρ₁) :
    ∀ n : ℕ, ContinuousOn (picardIt F x₀ a y₀ n ζ) (Icc a b) ∧
      ∀ t ∈ Icc a b, ‖picardIt F x₀ a y₀ n ζ t - x t‖
        ≤ ρ₁ * (L * (t - a)) ^ n / (n.factorial : ℝ) := by
  have hρ₁0 : 0 ≤ ρ₁ := (norm_nonneg _).trans (hy₀ a ⟨le_rfl, hab⟩)
  have hρ0 : 0 ≤ ρ := (mul_nonneg hρ₁0 (Real.exp_pos _).le).trans hρ₁
  have hfac : ∀ n : ℕ, ∀ t ∈ Icc a b,
      (L * (t - a)) ^ n / (n.factorial : ℝ) ≤ Real.exp (L * (b - a)) := by
    intro n t ht
    have h0 : 0 ≤ L * (t - a) := mul_nonneg hL (by linarith [ht.1])
    calc (L * (t - a)) ^ n / (n.factorial : ℝ) ≤ Real.exp (L * (t - a)) :=
          Real.pow_div_factorial_le_exp _ h0 n
      _ ≤ Real.exp (L * (b - a)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL)
  have hxD : ∀ s ∈ Icc a b, x s ∈ D := fun s hs => htube s hs (mem_closedBall_self hρ0)
  have hxfc : ContinuousOn (fun s => F ζ s (x s)) (Icc a b) :=
    hFc.comp (continuousOn_id.prodMk hxc) fun s hs => ⟨hs, hxD s hs⟩
  intro n
  induction n with
  | zero =>
    refine ⟨hy₀c, fun t ht => ?_⟩
    simp only [picardIt, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact hy₀ t ht
  | succ n ih =>
    obtain ⟨hc, hb⟩ := ih
    have hmem : ∀ s ∈ Icc a b, picardIt F x₀ a y₀ n ζ s ∈ D := by
      intro s hs
      apply htube s hs
      rw [mem_closedBall, dist_eq_norm]
      calc _ ≤ ρ₁ * (L * (s - a)) ^ n / (n.factorial : ℝ) := hb s hs
        _ ≤ ρ₁ * Real.exp (L * (b - a)) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (hfac n s hs) hρ₁0
        _ ≤ ρ := hρ₁
    have hgc : ContinuousOn (fun s => F ζ s (picardIt F x₀ a y₀ n ζ s)) (Icc a b) :=
      hFc.comp (continuousOn_id.prodMk hc) fun s hs => ⟨hs, hmem s hs⟩
    refine ⟨?_, fun t ht => ?_⟩
    · -- the next iterate is continuous
      have h1 : ContinuousOn (fun t => ∫ s in a..t, F ζ s (picardIt F x₀ a y₀ n ζ s))
          (Icc a b) := by
        have := intervalIntegral.continuousOn_primitive_interval'
          (hgc.intervalIntegrable_of_Icc (μ := volume) hab) left_mem_uIcc
        rwa [uIcc_of_le hab] at this
      simp only [picardIt]
      exact continuousOn_const.add h1
    · -- the bound
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
      have int1 : IntervalIntegrable (fun s => F ζ s (picardIt F x₀ a y₀ n ζ s)) volume a t :=
        (hgc.mono hsub).intervalIntegrable_of_Icc ht.1
      have int2 : IntervalIntegrable (fun s => F ζ s (x s)) volume a t :=
        (hxfc.mono hsub).intervalIntegrable_of_Icc ht.1
      have hrepr : picardIt F x₀ a y₀ (n + 1) ζ t - x t
          = ∫ s in a..t, (F ζ s (picardIt F x₀ a y₀ n ζ s) - F ζ s (x s)) := by
        rw [hxint t ht, intervalIntegral.integral_sub int1 int2]
        simp only [picardIt]
        abel
      have hle : ∀ s ∈ Ioc a t, ‖F ζ s (picardIt F x₀ a y₀ n ζ s) - F ζ s (x s)‖
          ≤ L * (ρ₁ * (L * (s - a)) ^ n / (n.factorial : ℝ)) := by
        intro s hs
        have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (hFl s hs' _ (hmem s hs') _ (hxD s hs')).trans
          (mul_le_mul_of_nonneg_left (hb s hs') hL)
      have hgint : IntervalIntegrable
          (fun s => L * (ρ₁ * (L * (s - a)) ^ n / (n.factorial : ℝ))) volume a t := by
        apply Continuous.intervalIntegrable
        fun_prop
      have hI := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => hle s hs) hgint
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_picard_bound ρ₁ L a n s) hgint
      rw [hrepr]
      refine hI.trans (le_of_eq ?_)
      rw [hval]
      simp

omit [CompleteSpace E] in
/-- **The right derivative at the left end** from the equation inside: if `x' = g` on `(a, b)`,
with `x` and `g` continuous on `[a, b]`, then `x` has the right derivative `g(a)` at `a`. -/
theorem hasDerivWithinAt_Ici_of_ode {x g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hxc : ContinuousOn x (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (g t) t) : HasDerivWithinAt x (g a) (Ici a) a := by
  have hmem : Icc a b ∈ 𝓝[>] a := mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a b)
    (fun t ht => (hxd t ht).differentiableAt.differentiableWithinAt)
    ((hxc a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hab) ?_
  have h1 : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
    ((hgc a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin hmem).tendsto
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact (hxd t ht).deriv.symm

/-! ## The main theorem -/

/-- **The solution of an ODE depends holomorphically on a complex parameter.** Let `x(ζ, ·)`,
continuous on `[a, b]`, solve `x' = F(ζ, t, x)` on `(a, b)`, `x(a) = x₀(ζ)`, for every `ζ` in an
open set `U`, with the
closed ball of radius `ρ` around `x(ζ, t)` in an open set `D`. Let `F` be continuous in `(t, x)`
on `[a, b] × D`, bounded by `M` and `L`-Lipschitz in `x` there, holomorphic in `(ζ, x)` on
`U × D` for every `t`, and continuous in `ζ` uniformly in `(t, x)`; let `x₀` be holomorphic.
Then `ζ ↦ x(ζ, t)` is holomorphic on `U` for every `t ∈ [a, b]`. -/
theorem ode_holomorphic_param {F : ℂ → ℝ → E → E} {x : ℂ → ℝ → E} {x₀ : ℂ → E}
    {D : Set E} {U : Set ℂ} {a b L M ρ : ℝ}
    (hab : a ≤ b) (hU : IsOpen U) (hD : IsOpen D) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hx₀ : DifferentiableOn ℂ x₀ U)
    (hxa : ∀ ζ ∈ U, x ζ a = x₀ ζ)
    (hxc : ∀ ζ ∈ U, ContinuousOn (x ζ) (Icc a b))
    (hxd : ∀ ζ ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (x ζ) (F ζ t (x ζ t)) t)
    (htube : ∀ ζ ∈ U, ∀ t ∈ Icc a b, closedBall (x ζ t) ρ ⊆ D)
    (hFc : ∀ ζ ∈ U, ContinuousOn (fun p : ℝ × E => F ζ p.1 p.2) (Icc a b ×ˢ D))
    (hFl : ∀ ζ ∈ U, ∀ t ∈ Icc a b, ∀ y ∈ D, ∀ z ∈ D, ‖F ζ t y - F ζ t z‖ ≤ L * ‖y - z‖)
    (hFM : ∀ ζ ∈ U, ∀ t ∈ Icc a b, ∀ y ∈ D, ‖F ζ t y‖ ≤ M)
    (hFh : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun p : ℂ × E => F p.1 t p.2) (U ×ˢ D))
    (hFu : ∀ ζ₀ ∈ U, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀,
      ∀ t ∈ Icc a b, ∀ y ∈ D, ‖F ζ t y - F ζ₀ t y‖ ≤ ε) :
    ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun ζ => x ζ t) U := by
  intro t ht ζ₀ hζ₀
  -- the right derivatives on `[a, b)`
  have hFx : ∀ ζ ∈ U, ContinuousOn (fun s => F ζ s (x ζ s)) (Icc a b) := fun ζ hζ =>
    (hFc ζ hζ).comp (continuousOn_id.prodMk (hxc ζ hζ)) fun s hs =>
      ⟨hs, htube ζ hζ s hs (mem_closedBall_self hρ.le)⟩
  have hxd' : ∀ ζ ∈ U, ∀ s ∈ Ico a b, HasDerivWithinAt (x ζ) (F ζ s (x ζ s)) (Ici s) s := by
    intro ζ hζ s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      exact hasDerivWithinAt_Ici_of_ode hs.2 (hxc ζ hζ) (hFx ζ hζ) (hxd ζ hζ)
    · exact (hxd ζ hζ s ⟨h, hs.2⟩).hasDerivWithinAt
  -- the constants
  have hK0 : 0 < L + 1 := by linarith
  set ρ₁ : ℝ := ρ * Real.exp (-(L * (b - a))) with hρ₁def
  have hρ₁ : 0 < ρ₁ := by positivity
  have hρ₁e : ρ₁ * Real.exp (L * (b - a)) ≤ ρ := by
    rw [hρ₁def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set T : ℝ := Real.exp ((L + 1) * (b - a)) with hT
  have hT0 : 0 < T := Real.exp_pos _
  have hc0 : 0 < ρ₁ / (2 * T) := by positivity
  -- the solutions near `ζ₀` are close to `x(ζ₀, ·)` (Gronwall)
  have hδ : ∀ᶠ ζ in 𝓝 ζ₀, ‖x₀ ζ - x₀ ζ₀‖ ≤ ρ₁ / (2 * T) := by
    have hc : ContinuousAt x₀ ζ₀ := (hx₀.differentiableAt (hU.mem_nhds hζ₀)).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp hc (ρ₁ / (2 * T)) hc0] with ζ hζ
    rw [dist_eq_norm] at hζ
    exact hζ.le
  have hε := hFu ζ₀ hζ₀ ((L + 1) * (ρ₁ / (2 * T))) (by positivity)
  have hUev : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ U := hU.mem_nhds hζ₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hUev.and hδ).and hε)
  have hB : ball ζ₀ r ⊆ U := fun ζ hζ => (hball ζ hζ).1.1
  have hclose : ∀ ζ ∈ ball ζ₀ r, ∀ s ∈ Icc a b, ‖x ζ s - x ζ₀ s‖ ≤ ρ₁ := by
    intro ζ hζ s hs
    obtain ⟨⟨hζU, hδζ⟩, hεζ⟩ := hball ζ hζ
    set K : NNReal := ⟨L + 1, hK0.le⟩ with hKdef
    have hKc : (K : ℝ) = L + 1 := rfl
    have hlip : ∀ τ ∈ Ico a b, LipschitzOnWith K (F ζ₀ τ) D := by
      intro τ hτ
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      rw [dist_eq_norm, dist_eq_norm, hKc]
      exact (hFl ζ₀ hζ₀ τ (Ico_subset_Icc_self hτ) y hy z hz).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h := dist_le_of_approx_trajectories_ODE_of_mem (v := fun τ y => F ζ₀ τ y)
      (s := fun _ => D) (K := K) (εf := (L + 1) * (ρ₁ / (2 * T))) (εg := 0)
      (δ := ρ₁ / (2 * T)) hlip (hxc ζ hζU) (hxd' ζ hζU)
      (fun τ hτ => by
        rw [dist_eq_norm]
        exact hεζ τ (Ico_subset_Icc_self hτ) _
          (htube ζ hζU τ (Ico_subset_Icc_self hτ) (mem_closedBall_self hρ.le)))
      (fun τ hτ => htube ζ hζU τ (Ico_subset_Icc_self hτ) (mem_closedBall_self hρ.le))
      (hxc ζ₀ hζ₀) (hxd' ζ₀ hζ₀) (fun τ _ => by simp)
      (fun τ hτ => htube ζ₀ hζ₀ τ (Ico_subset_Icc_self hτ) (mem_closedBall_self hρ.le))
      (by rw [hxa ζ hζU, hxa ζ₀ hζ₀, dist_eq_norm]; exact hδζ) s hs
    rw [gronwallBound_of_K_ne_0 (by rw [hKc]; exact hK0.ne')] at h
    simp only [hKc, add_zero] at h
    rw [dist_eq_norm] at h
    have he : Real.exp ((L + 1) * (s - a)) ≤ T :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK0.le)
    have hεK : (L + 1) * (ρ₁ / (2 * T)) / (L + 1) = ρ₁ / (2 * T) :=
      mul_div_cancel_left₀ _ hK0.ne'
    rw [hεK] at h
    have h2 := mul_le_mul_of_nonneg_left he hc0.le
    calc ‖x ζ s - x ζ₀ s‖ ≤ ρ₁ / (2 * T) * Real.exp ((L + 1) * (s - a))
          + ρ₁ / (2 * T) * (Real.exp ((L + 1) * (s - a)) - 1) := h
      _ ≤ ρ₁ / (2 * T) * (2 * T) := by linarith
      _ = ρ₁ := div_mul_cancel₀ ρ₁ (by positivity)
  -- the integral form of the solutions
  have hxint : ∀ ζ ∈ U, ∀ s ∈ Icc a b, x ζ s = x₀ ζ + ∫ τ in a..s, F ζ τ (x ζ τ) := by
    intro ζ hζ s hs
    rw [← hxa ζ hζ]
    exact eq_add_integral_of_hasDerivWithinAt (hxc ζ hζ) (hFx ζ hζ) (hxd' ζ hζ) s hs
  -- the Picard iterates from `x(ζ₀, ·)`
  have hbnd : ∀ ζ ∈ ball ζ₀ r, ∀ n : ℕ,
      ContinuousOn (picardIt F x₀ a (x ζ₀) n ζ) (Icc a b) ∧
        ∀ s ∈ Icc a b, ‖picardIt F x₀ a (x ζ₀) n ζ s - x ζ s‖
          ≤ ρ₁ * (L * (s - a)) ^ n / (n.factorial : ℝ) := fun ζ hζ =>
    picardIt_bound hab hL hρ₁e (hxc ζ (hB hζ)) (hxint ζ (hB hζ)) (htube ζ (hB hζ))
      (hFc ζ (hB hζ)) (hFl ζ (hB hζ)) (hxc ζ₀ hζ₀) fun s hs => by
        rw [norm_sub_rev]
        exact hclose ζ hζ s hs
  have hmemD : ∀ n : ℕ, ∀ ζ ∈ ball ζ₀ r, ∀ s ∈ Icc a b, picardIt F x₀ a (x ζ₀) n ζ s ∈ D := by
    intro n ζ hζ s hs
    apply htube ζ (hB hζ) s hs
    rw [mem_closedBall, dist_eq_norm]
    have h0 : 0 ≤ L * (s - a) := mul_nonneg hL (by linarith [hs.1])
    calc _ ≤ ρ₁ * (L * (s - a)) ^ n / (n.factorial : ℝ) := (hbnd ζ hζ n).2 s hs
      _ ≤ ρ₁ * Real.exp (L * (b - a)) := by
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hρ₁.le
          exact (Real.pow_div_factorial_le_exp _ h0 n).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL))
      _ ≤ ρ := hρ₁e
  -- the iterates are holomorphic in `ζ`
  have hhol : ∀ n : ℕ, ∀ s ∈ Icc a b,
      DifferentiableOn ℂ (fun ζ => picardIt F x₀ a (x ζ₀) n ζ s) (ball ζ₀ r) := by
    intro n
    induction n with
    | zero =>
      intro s _
      simp only [picardIt]
      exact differentiableOn_const _
    | succ n ih =>
      intro s hs
      simp only [picardIt, intervalIntegral.integral_of_le hs.1]
      refine (hx₀.mono hB).add ?_
      refine differentiableOn_integral_of_bound_E isOpen_ball (g := fun _ => M)
        (fun ζ hζ => ?_) (integrable_const M) ?_ ?_
      · have hcont : ContinuousOn (fun τ => F ζ τ (picardIt F x₀ a (x ζ₀) n ζ τ)) (Icc a b) :=
          (hFc ζ (hB hζ)).comp (continuousOn_id.prodMk (hbnd ζ hζ n).1) fun τ hτ =>
            ⟨hτ, hmemD n ζ hζ τ hτ⟩
        have hsub : Ioc a s ⊆ Icc a b := fun τ hτ => ⟨hτ.1.le, hτ.2.trans hs.2⟩
        exact (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ ζ hζ
        have hτ' : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.trans hs.2⟩
        exact hFM ζ (hB hζ) τ hτ' _ (hmemD n ζ hζ τ hτ')
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        intro ζ hζ
        have hτ' : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.trans hs.2⟩
        have h1 : DifferentiableAt ℂ (fun p : ℂ × E => F p.1 τ p.2)
            (ζ, picardIt F x₀ a (x ζ₀) n ζ τ) :=
          (hFh τ hτ').differentiableAt
            ((hU.prod hD).mem_nhds ⟨hB hζ, hmemD n ζ hζ τ hτ'⟩)
        have h2 : DifferentiableAt ℂ (fun ζ => (ζ, picardIt F x₀ a (x ζ₀) n ζ τ)) ζ :=
          differentiableAt_id.prodMk ((ih τ hτ').differentiableAt (isOpen_ball.mem_nhds hζ))
        exact (h1.comp ζ h2).differentiableWithinAt
  -- the iterates converge uniformly near `ζ₀`
  have hconv : TendstoUniformlyOn (fun n ζ => picardIt F x₀ a (x ζ₀) n ζ t)
      (fun ζ => x ζ t) atTop (ball ζ₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => ρ₁ * ((L * (b - a)) ^ n / (n.factorial : ℝ))) atTop
        (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (L * (b - a))).const_mul ρ₁
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn ζ hζ
    rw [dist_eq_norm, norm_sub_rev]
    have hb := (hbnd ζ hζ n).2 t ht
    have h0 : 0 ≤ L * (t - a) := mul_nonneg hL (by linarith [ht.1])
    have hp : (L * (t - a)) ^ n ≤ (L * (b - a)) ^ n :=
      pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL) n
    calc _ ≤ ρ₁ * (L * (t - a)) ^ n / (n.factorial : ℝ) := hb
      _ ≤ ρ₁ * ((L * (b - a)) ^ n / (n.factorial : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by positivity))
            hρ₁.le
      _ < ε := hn
  have hdiffB : DifferentiableOn ℂ (fun ζ => x ζ t) (ball ζ₀ r) :=
    TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) hconv.tendstoLocallyUniformlyOn
      (Eventually.of_forall fun n => hhol n t ht) isOpen_ball
  exact (hdiffB.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

end Separatrix.Dynamics
