module

public import Separatrix.Dynamics.LocalManifold
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Lemma 5.2, item 2: analytic dependence of the local manifold on the parameters

The paper: "The iterates are analytic in `(q_*, α, z, ε)` and
converge uniformly, hence `Γ` is analytic", and the bound `|Γ(ε) - Γ(0)| ≤ C₂ |ε| |q_*|` with
`C₂ = (9/2) C_V`.

* `differentiableOn_integral_of_bound`: **an integral depending holomorphically on a complex
  parameter is holomorphic** if the integrand is dominated by an integrable function uniformly in
  the parameter (Cauchy estimate of the derivative and differentiation under the integral; Mathlib
  has no such statement).
* `picard`, `locSol`, `GammaLoc`: the Picard iterates `w⁰ = 0`, `wⁿ⁺¹ = Φ(wⁿ)` of the operator
  (5.8) (`rawOp`, without weight or cut-off), **the canonical solution** `locSol` (their limit)
  and `Γ = v(0)`. These definitions do not depend on proofs, so `Γ` is a function of the
  parameters.
* `picard_eq_wOf_iterate`, `norm_picard_sub_locFix_le`, `locSol_spec`: along the iterates the
  cut-off of item 1 is not active, the iterates are those of the contraction of item 1, and they
  converge geometrically: `|wⁿ(t) - w(t)| ≤ (3/2) |q_*| 3^{-n} e^{t/2}`; `locSol` is the solution of
  item 1. `picard_scale`, `locSol_scale`, `locSol_specR`: the same on the ball of radius `r`.
* `HolFamily`, `differentiableOn_picard`, `differentiableOn_locSol`, `differentiableOn_GammaLoc`:
  **holomorphic dependence on a complex parameter** (the iterates by induction, the limit by
  `TendstoLocallyUniformlyOn.differentiableOn`).
* `ContFamily`, `continuousOn_picard_param`, `continuousOn_locSol_param`, `continuousOn_GammaLoc`:
  **continuous dependence** on parameters in a first-countable space (dominated convergence).
* `NDiffLe`, `norm_locSol_sub_N_leR`: two nonlinearities differing by at most `δ |x|` give solutions
  differing by at most `(15/2) δ |q_*| e^{t/2}`.
* For system (5.6): `holFamily_Nconc`, `contFamily_Nconc`, `nDiffLe_Nconc`;
  `lemma_5_2_item1_canonical` (item 1 for `locSol`); `lemma_5_2_item2_holomorphic`,
  `lemma_5_2_item2_continuous`, `lemma_5_2_item2_eps` (`C₂ = (9/2) C_V`) and `lemma_5_2_item2`:
  **Lemma 5.2, item 2**; `lemma_5_2_item3_Gamma`: item 3 in the form `v(t) = Γ(q(t), α + ωt)`.

Analyticity in several variables is formalized as continuity together with holomorphy along every
complex line (Osgood's definition): Mathlib has no Osgood or Hartogs theorem. The one-parameter
statements apply to every holomorphic curve in the space of the arguments, which covers
compositions such as `Γ(q(t), α + ωt)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

/-! ## Holomorphic dependence of an integral on a parameter -/

/-- **An integral depending holomorphically on a parameter is holomorphic**: if `F(ζ, a)` is
holomorphic in `ζ` on an open set `U` for almost every `a`, measurable in `a`, and bounded by an
integrable function of `a` uniformly in `ζ ∈ U`, then `ζ ↦ ∫ F(ζ, a) da` is holomorphic on `U`.
(The derivative is bounded by the Cauchy estimate, and one differentiates under the integral.) -/
theorem differentiableOn_integral_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → ℂ} {g : α → ℝ}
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
      (f := fun n a => (h n)⁻¹ * (F (z₀ + h n) a - F z₀ a)) (fun n => ?_) ?_
    · have h1 := hFm _ (hin n)
      have h2 := hFm _ hz₀
      fun_prop
    filter_upwards [hFd] with a hd
    have h1 := ((hd.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.tendsto_slope_zero).comp hlim
    simpa only [Function.comp_def, smul_eq_mul] using h1
  have hint : Integrable (F z₀) μ := by
    refine hg.mono' (hFm z₀ hz₀) ?_
    filter_upwards [hFb] with a hb
    exact hb z₀ hz₀
  have hmeasU : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Filter.eventually_of_mem (hU.mem_nhds hz₀) hFm
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hρ0)
    hmeasU hint hmeas' hderiv (hg.div_const ρ) hdiff
  exact hres.2.differentiableAt.differentiableWithinAt

/-- A sequence converging at a geometric rate, uniformly on a set, converges uniformly. -/
theorem tendstoUniformlyOn_of_le_geom {X E : Type*} [SeminormedAddCommGroup E]
    {F : ℕ → X → E} {f : X → E} {S : Set X} {C : ℝ}
    (h : ∀ n, ∀ x ∈ S, ‖F n x - f x‖ ≤ C * (1 / 3) ^ n) : TendstoUniformlyOn F f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => C * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)).const_mul C
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn x hx
  rw [dist_eq_norm, norm_sub_rev]
  exact (h n x hx).trans_lt hn

/-! ## The Picard iterates of the operator (5.8) and the canonical solution -/

/-- The stable component of the operator (5.8) applied to a function `w` (no weight, no cut-off):
`∫_{-∞}^t e^{-(t-s)} N₋(s, w(s)) ds`. -/
def rawMinus (N : ℝ → C2 → C2) (w : ℝ → C2) (t : ℝ) : ℂ :=
  ∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) * (N s (w s)).snd

/-- The unstable component `e^t (q_* - w̃₋(0)) - ∫_t^0 e^{t-s} N₊(s, w(s)) ds`. -/
def rawPlus (N : ℝ → C2 → C2) (qst : ℂ) (w : ℝ → C2) (t : ℝ) : ℂ :=
  (Real.exp t : ℂ) * (qst - rawMinus N w 0)
    - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (N s (w s)).fst

/-- The operator (5.8) on functions. -/
def rawOp (N : ℝ → C2 → C2) (qst : ℂ) (w : ℝ → C2) (t : ℝ) : C2 :=
  WithLp.toLp 1 (rawPlus N qst w t, rawMinus N w t)

/-- The Picard iterates `w⁰ = 0`, `wⁿ⁺¹ = Φ(wⁿ)` of the operator (5.8). -/
def picard (N : ℝ → C2 → C2) (qst : ℂ) : ℕ → ℝ → C2
  | 0 => fun _ => 0
  | n + 1 => rawOp N qst (picard N qst n)

@[simp] theorem picard_zero (N : ℝ → C2 → C2) (qst : ℂ) (t : ℝ) : picard N qst 0 t = 0 := rfl

theorem picard_succ (N : ℝ → C2 → C2) (qst : ℂ) (n : ℕ) :
    picard N qst (n + 1) = rawOp N qst (picard N qst n) := rfl

theorem picard_succ_fst (N : ℝ → C2 → C2) (qst : ℂ) (n : ℕ) (t : ℝ) :
    (picard N qst (n + 1) t).fst = rawPlus N qst (picard N qst n) t := by
  rw [picard_succ, rawOp, WithLp.toLp_fst]

theorem picard_succ_snd (N : ℝ → C2 → C2) (qst : ℂ) (n : ℕ) (t : ℝ) :
    (picard N qst (n + 1) t).snd = rawMinus N (picard N qst n) t := by
  rw [picard_succ, rawOp, WithLp.toLp_snd]

/-- **The canonical solution of (5.8)**: the limit of the Picard iterates. Under the assumptions of
item 1 it is the solution of item 1 (`locSol_specR`). -/
def locSol (N : ℝ → C2 → C2) (qst : ℂ) (t : ℝ) : C2 :=
  limUnder atTop fun n => picard N qst n t

/-- **The function `Γ = v(0)`** of Lemma 5.2, item 2. -/
def GammaLoc (N : ℝ → C2 → C2) (qst : ℂ) : ℂ := vOf (locSol N qst 0)

/-- Equations (5.8) only involve the values of `w` on `(-∞, 0]`. -/
theorem localEq_congr {N : ℝ → C2 → C2} {qst : ℂ} {w w' : ℝ → C2} (h : ∀ s ≤ 0, w s = w' s)
    {t : ℝ} (ht : t ≤ 0) (hw : LocalEq N qst w t) : LocalEq N qst w' t := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_⟩
  · rw [← h t ht, h1]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
    rw [h s ((Set.mem_Iic.mp hs).trans ht)]
  · rw [← h t ht, h2, h 0 le_rfl]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [h s hs.2]

section UnitBall

variable {N : ℝ → C2 → C2} {L : ℝ} {qst : ℂ}

theorem contractingWith_PhiOp (qst : ℂ) (hN : LocalHyp N L) (hL : L ≤ 1 / 20) :
    ContractingWith ⟨20 / 3 * L, by have := hN.nonneg; positivity⟩ (PhiOp N qst hN) := by
  refine ⟨NNReal.coe_lt_coe.mp (by change 20 / 3 * L < ((1 : NNReal) : ℝ); norm_num; linarith),
    LipschitzWith.of_dist_le_mul fun W W' => ?_⟩
  exact dist_PhiOp_le qst hN W W'

/-- The fixed point of the operator (5.8) in the weighted variable. -/
def locFix (qst : ℂ) (hN : LocalHyp N L) (hL : L ≤ 1 / 20) : ℝ →ᵇ C2 :=
  ContractingWith.fixedPoint (PhiOp N qst hN) (contractingWith_PhiOp qst hN hL)

theorem locFix_isFixed (hN : LocalHyp N L) (hL : L ≤ 1 / 20) :
    PhiOp N qst hN (locFix qst hN hL) = locFix qst hN hL :=
  ContractingWith.fixedPoint_isFixedPt (f := PhiOp N qst hN) (contractingWith_PhiOp qst hN hL)

theorem norm_iterate_PhiOp_le (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (n : ℕ) :
    ‖(PhiOp N qst hN)^[n] 0‖ ≤ 3 / 2 * ‖qst‖ := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, norm_zero]
    positivity
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := norm_PhiOp_le qst hN ((PhiOp N qst hN)^[n] 0)
    have h2 : L * ‖(PhiOp N qst hN)^[n] 0‖ ≤ 1 / 20 * (3 / 2 * ‖qst‖) :=
      mul_le_mul hL ih (norm_nonneg _) (by norm_num)
    linarith [norm_nonneg qst]

theorem norm_locFix_le (hN : LocalHyp N L) (hL : L ≤ 1 / 20) :
    ‖locFix qst hN hL‖ ≤ 3 / 2 * ‖qst‖ := by
  have h1 := norm_PhiOp_le qst hN (locFix qst hN hL)
  rw [locFix_isFixed hN hL] at h1
  have hL0 := hN.nonneg
  have h2 : 10 / 3 * (L * ‖locFix qst hN hL‖) ≤ 1 / 6 * ‖locFix qst hN hL‖ := by
    have := norm_nonneg (locFix qst hN hL)
    nlinarith
  linarith [norm_nonneg qst]

/-- Along a function of weighted norm at most `1` the cut-off is not active. -/
theorem Nalong_eq_of_small {W : ℝ →ᵇ C2} (hW : ‖W‖ ≤ 1) {s : ℝ} (hs : s ≤ 0) :
    Nalong N W s = N s (wOf W s) := by
  rw [Nalong, retr1_of_norm_le]
  calc ‖wOf W s‖ ≤ Real.exp (s / 2) * ‖W‖ := norm_wOf W s
    _ ≤ 1 * 1 := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hW (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem localEq_locFix (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2) {t : ℝ}
    (ht : t ≤ 0) : LocalEq N qst (wOf (locFix qst hN hL)) t := by
  have hfix := locFix_isFixed (qst := qst) hN hL
  have hW1 : ‖locFix qst hN hL‖ ≤ 1 := (norm_locFix_le hN hL).trans (by linarith)
  have hcut : ∀ s ≤ 0, Nalong N (locFix qst hN hL) s = N s (wOf (locFix qst hN hL) s) :=
    fun s hs => Nalong_eq_of_small hW1 hs
  refine ⟨?_, ?_⟩
  · rw [wOf_fixed_snd hN hfix ht, wMinus]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
    rw [hcut s ((Set.mem_Iic.mp hs).trans ht)]
  · rw [wOf_fixed_fst hN hfix ht, wPlus, wOf_fixed_snd hN hfix le_rfl]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hcut s hs.2]

/-- **The Picard iterates are the iterates of the operator `Φ` of item 1** (the cut-off is not
active along them). -/
theorem picard_eq_wOf_iterate (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2)
    (n : ℕ) : ∀ t ≤ 0, picard N qst n t = wOf ((PhiOp N qst hN)^[n] 0) t := by
  induction n with
  | zero =>
    intro t _
    simp [wOf]
  | succ n ih =>
    intro t ht
    have hW1 : ‖(PhiOp N qst hN)^[n] 0‖ ≤ 1 :=
      (norm_iterate_PhiOp_le hN hL n).trans (by linarith)
    have hcut : ∀ s ≤ 0, Nalong N ((PhiOp N qst hN)^[n] 0) s = N s (picard N qst n s) :=
      fun s hs => by rw [Nalong_eq_of_small hW1 hs, ih s hs]
    have hM : ∀ t ≤ 0, wMinus N ((PhiOp N qst hN)^[n] 0) t = rawMinus N (picard N qst n) t := by
      intro t ht
      rw [wMinus, rawMinus]
      refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
      rw [hcut s ((Set.mem_Iic.mp hs).trans ht)]
    have hP : wPlus N qst ((PhiOp N qst hN)^[n] 0) t = rawPlus N qst (picard N qst n) t := by
      rw [wPlus, rawPlus, hM 0 le_rfl]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [hcut s hs.2]
    rw [Function.iterate_succ_apply']
    apply C2_ext
    · rw [picard_succ_fst, wOf, real_smul_C2_fst, PhiOp_apply, phiVal, min_eq_left ht,
        WithLp.toLp_fst, hP, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    · rw [picard_succ_snd, wOf, real_smul_C2_snd, PhiOp_apply, phiVal, min_eq_left ht,
        WithLp.toLp_snd, hM t ht, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem norm_picard_le (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2) (n : ℕ)
    {t : ℝ} (ht : t ≤ 0) : ‖picard N qst n t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by
  rw [picard_eq_wOf_iterate hN hL hq n t ht]
  calc ‖wOf ((PhiOp N qst hN)^[n] 0) t‖ ≤ Real.exp (t / 2) * ‖(PhiOp N qst hN)^[n] 0‖ :=
        norm_wOf _ t
    _ ≤ Real.exp (t / 2) * (3 / 2 * ‖qst‖) := by
        gcongr
        exact norm_iterate_PhiOp_le hN hL n
    _ = 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by ring

theorem continuousOn_picard (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2)
    (n : ℕ) : ContinuousOn (picard N qst n) (Iic 0) :=
  (continuous_wOf _).continuousOn.congr fun t ht => picard_eq_wOf_iterate hN hL hq n t ht

/-- **The geometric convergence of the Picard iterates**:
`|wⁿ(t) - w(t)| ≤ (3/2) |q_*| 3^{-n} e^{t/2}`. -/
theorem norm_picard_sub_locFix_le (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2)
    (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    ‖picard N qst n t - wOf (locFix qst hN hL) t‖
      ≤ 3 / 2 * ‖qst‖ * (1 / 3) ^ n * Real.exp (t / 2) := by
  have hC := contractingWith_PhiOp qst hN hL
  have hL0 := hN.nonneg
  have h1 : dist ((PhiOp N qst hN)^[n] 0) (locFix qst hN hL)
      ≤ dist (0 : ℝ →ᵇ C2) (PhiOp N qst hN 0) * (20 / 3 * L) ^ n / (1 - 20 / 3 * L) :=
    hC.apriori_dist_iterate_fixedPoint_le 0 n
  have h0 : dist (0 : ℝ →ᵇ C2) (PhiOp N qst hN 0) ≤ ‖qst‖ := by
    rw [dist_comm, dist_zero_right]
    have := norm_PhiOp_le qst hN 0
    simpa using this
  have hKn : (20 / 3 * L) ^ n ≤ (1 / 3) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have hdist : dist ((PhiOp N qst hN)^[n] 0) (locFix qst hN hL)
      ≤ 3 / 2 * ‖qst‖ * (1 / 3) ^ n := by
    refine h1.trans ?_
    have hK1 : 20 / 3 * L ≤ 1 / 3 := by linarith
    have hpos : 0 < 1 - 20 / 3 * L := by linarith
    rw [div_le_iff₀ hpos]
    have e1 : dist (0 : ℝ →ᵇ C2) (PhiOp N qst hN 0) * (20 / 3 * L) ^ n ≤ ‖qst‖ * (1 / 3) ^ n :=
      mul_le_mul h0 hKn (by positivity) (norm_nonneg _)
    have e2 : ‖qst‖ * (1 / 3) ^ n ≤ 3 / 2 * ‖qst‖ * (1 / 3) ^ n * (1 - 20 / 3 * L) := by
      have : 0 ≤ ‖qst‖ * (1 / 3 : ℝ) ^ n := by positivity
      nlinarith
    linarith
  rw [picard_eq_wOf_iterate hN hL hq n t ht, wOf, wOf, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpt : ‖((PhiOp N qst hN)^[n] 0) t - (locFix qst hN hL) t‖
      ≤ dist ((PhiOp N qst hN)^[n] 0) (locFix qst hN hL) := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist t
  calc Real.exp (t / 2) * ‖((PhiOp N qst hN)^[n] 0) t - (locFix qst hN hL) t‖
      ≤ Real.exp (t / 2) * (3 / 2 * ‖qst‖ * (1 / 3) ^ n) := by
        gcongr
        exact hpt.trans hdist
    _ = 3 / 2 * ‖qst‖ * (1 / 3) ^ n * Real.exp (t / 2) := by ring

theorem tendsto_picard (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2) {t : ℝ}
    (ht : t ≤ 0) : Tendsto (fun n => picard N qst n t) atTop (𝓝 (wOf (locFix qst hN hL) t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_picard_sub_locFix_le hN hL hq n ht) ?_
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)).const_mul (3 / 2 * ‖qst‖)).mul_const (Real.exp (t / 2))
  simpa using h

theorem locSol_eq_wOf (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2) {t : ℝ}
    (ht : t ≤ 0) : locSol N qst t = wOf (locFix qst hN hL) t :=
  (tendsto_picard hN hL hq ht).limUnder_eq

theorem norm_picard_sub_locSol_le (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2)
    (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    ‖picard N qst n t - locSol N qst t‖ ≤ 3 / 2 * ‖qst‖ * (1 / 3) ^ n * Real.exp (t / 2) := by
  rw [locSol_eq_wOf hN hL hq ht]
  exact norm_picard_sub_locFix_le hN hL hq n ht

/-- The canonical solution is the solution of item 1 (on the unit ball). -/
theorem locSol_spec (hN : LocalHyp N L) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ 1 / 2) :
    ContinuousOn (locSol N qst) (Iic 0) ∧
      (∀ t ≤ 0, ‖locSol N qst t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
      (∀ t ≤ 0, LocalEq N qst (locSol N qst) t) := by
  have he : ∀ s ≤ 0, wOf (locFix qst hN hL) s = locSol N qst s := fun s hs =>
    (locSol_eq_wOf hN hL hq hs).symm
  refine ⟨(continuous_wOf _).continuousOn.congr fun t ht => locSol_eq_wOf hN hL hq ht,
    fun t ht => ?_, fun t ht => localEq_congr he ht (localEq_locFix hN hL hq ht)⟩
  rw [locSol_eq_wOf hN hL hq ht]
  calc ‖wOf (locFix qst hN hL) t‖ ≤ Real.exp (t / 2) * ‖locFix qst hN hL‖ := norm_wOf _ t
    _ ≤ Real.exp (t / 2) * (3 / 2 * ‖qst‖) := by
        gcongr
        exact norm_locFix_le hN hL
    _ = 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by ring

end UnitBall

/-! ## The ball of radius `r`: scaling -/

theorem Nscale_smul_inv (N : ℝ → C2 → C2) {r : ℝ} (hr : r ≠ 0) (s : ℝ) (x : C2) :
    Nscale N r s (r⁻¹ • x) = r⁻¹ • N s x := by
  rw [Nscale, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- The Picard iterates commute with the scaling `w = r w̃`. -/
theorem picard_scale (N : ℝ → C2 → C2) {r : ℝ} (hr : r ≠ 0) (qst : ℂ) (n : ℕ) (t : ℝ) :
    picard (Nscale N r) ((r⁻¹ : ℝ) * qst) n t = r⁻¹ • picard N qst n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hM : ∀ t, rawMinus (Nscale N r) (picard (Nscale N r) ((r⁻¹ : ℝ) * qst) n) t
        = (r⁻¹ : ℝ) * rawMinus N (picard N qst n) t := by
      intro t
      rw [rawMinus, rawMinus, ← integral_const_mul]
      congr 1
      funext s
      rw [ih s, Nscale_smul_inv N hr, real_smul_C2_snd]
      ring
    have hI : ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
          (Nscale N r s (picard (Nscale N r) ((r⁻¹ : ℝ) * qst) n s)).fst
        = (r⁻¹ : ℝ) * ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (N s (picard N qst n s)).fst := by
      rw [← integral_const_mul]
      congr 1
      funext s
      rw [ih s, Nscale_smul_inv N hr, real_smul_C2_fst]
      ring
    apply C2_ext
    · rw [picard_succ_fst, real_smul_C2_fst, picard_succ_fst, rawPlus, rawPlus, hM 0, hI]
      ring
    · rw [picard_succ_snd, real_smul_C2_snd, picard_succ_snd, hM t]

theorem norm_ofReal_inv_mul {r : ℝ} (hr : 0 < r) (q : ℂ) :
    ‖((r⁻¹ : ℝ) : ℂ) * q‖ = r⁻¹ * ‖q‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]

theorem norm_scaled_qst_le {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : ‖q‖ ≤ r / 2) :
    ‖((r⁻¹ : ℝ) : ℂ) * q‖ ≤ 1 / 2 := by
  rw [norm_ofReal_inv_mul hr, inv_mul_le_iff₀ hr]
  linarith

section Radius

variable {N : ℝ → C2 → C2} {L r : ℝ} {qst : ℂ}

theorem locSol_scale (hr : 0 < r) (hN : LocalHypR N L r) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ r / 2)
    {t : ℝ} (ht : t ≤ 0) :
    locSol N qst t = r • locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t := by
  have hN' := localHyp_Nscale hr hN
  have hq' := norm_scaled_qst_le hr hq
  have h1 := tendsto_picard hN' hL hq' ht
  rw [← locSol_eq_wOf hN' hL hq' ht] at h1
  have h2 : Tendsto (fun n => picard N qst n t) atTop
      (𝓝 (r • locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t)) := by
    refine (h1.const_smul r).congr fun n => ?_
    rw [picard_scale N hr.ne' qst n t, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  exact h2.limUnder_eq

theorem norm_N_fst_leR (hr : 0 ≤ r) (hN : LocalHypR N L r) {x : C2} (s : ℝ) (hx : ‖x‖ ≤ r) :
    ‖(N s x).fst‖ ≤ L * ‖x‖ := by
  have h := hN.lip_fst s x 0 hx (by simpa using hr)
  rwa [hN.zero s, WithLp.zero_fst, sub_zero, sub_zero] at h

theorem norm_N_snd_leR (hr : 0 ≤ r) (hN : LocalHypR N L r) {x : C2} (s : ℝ) (hx : ‖x‖ ≤ r) :
    ‖(N s x).snd‖ ≤ L * ‖x‖ := by
  have h := hN.lip_snd s x 0 hx (by simpa using hr)
  rwa [hN.zero s, WithLp.zero_snd, sub_zero, sub_zero] at h

theorem norm_picard_leR (hr : 0 < r) (hN : LocalHypR N L r) (hL : L ≤ 1 / 20)
    (hq : ‖qst‖ ≤ r / 2) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    ‖picard N qst n t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by
  have h := norm_picard_le (localHyp_Nscale hr hN) hL (norm_scaled_qst_le hr hq) n ht
  rw [picard_scale N hr.ne' qst n t, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    norm_ofReal_inv_mul hr, inv_mul_le_iff₀ hr] at h
  calc ‖picard N qst n t‖ ≤ r * (3 / 2 * (r⁻¹ * ‖qst‖) * Real.exp (t / 2)) := h
    _ = 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by field_simp

/-- Along the Picard iterates the solution stays in the ball of radius `r`. -/
theorem norm_picard_le_radius (hr : 0 < r) (hN : LocalHypR N L r) (hL : L ≤ 1 / 20)
    (hq : ‖qst‖ ≤ r / 2) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    ‖picard N qst n t‖ ≤ r * Real.exp (t / 2) := by
  calc ‖picard N qst n t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2) :=
        norm_picard_leR hr hN hL hq n ht
    _ ≤ r * Real.exp (t / 2) := by
        gcongr
        linarith

theorem continuousOn_picardR (hr : 0 < r) (hN : LocalHypR N L r) (hL : L ≤ 1 / 20)
    (hq : ‖qst‖ ≤ r / 2) (n : ℕ) : ContinuousOn (picard N qst n) (Iic 0) := by
  have h := (continuousOn_picard (localHyp_Nscale hr hN) hL (norm_scaled_qst_le hr hq) n
    ).const_smul r
  refine h.congr fun t _ => ?_
  rw [Pi.smul_apply, picard_scale N hr.ne' qst n t, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem norm_picard_sub_locSol_leR (hr : 0 < r) (hN : LocalHypR N L r) (hL : L ≤ 1 / 20)
    (hq : ‖qst‖ ≤ r / 2) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    ‖picard N qst n t - locSol N qst t‖ ≤ 3 / 2 * ‖qst‖ * (1 / 3) ^ n * Real.exp (t / 2) := by
  have h := norm_picard_sub_locSol_le (localHyp_Nscale hr hN) hL (norm_scaled_qst_le hr hq) n ht
  have e : picard N qst n t - locSol N qst t = r • (picard (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) n t
      - locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t) := by
    rw [locSol_scale hr hN hL hq ht, picard_scale N hr.ne' qst n t, smul_sub, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg hr.le]
  rw [norm_ofReal_inv_mul hr] at h
  calc r * ‖picard (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) n t
        - locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t‖
      ≤ r * (3 / 2 * (r⁻¹ * ‖qst‖) * (1 / 3) ^ n * Real.exp (t / 2)) := by gcongr
    _ = 3 / 2 * ‖qst‖ * (1 / 3) ^ n * Real.exp (t / 2) := by field_simp

/-- **The canonical solution is the solution of item 1** on the ball of radius `r`: it is
continuous on `(-∞, 0]`, satisfies `‖w(t)‖ ≤ (3/2)|q_*| e^{t/2}` and the equations (5.8), and
every continuous solution with `‖w'(t)‖ ≤ r e^{t/2}` coincides with it. -/
theorem locSol_specR (hr : 0 < r) (hN : LocalHypR N L r) (hL : L ≤ 1 / 20)
    (hq : ‖qst‖ ≤ r / 2) :
    ContinuousOn (locSol N qst) (Iic 0) ∧
      (∀ t ≤ 0, ‖locSol N qst t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
      (∀ t ≤ 0, LocalEq N qst (locSol N qst) t) ∧
      ∀ w' : ℝ → C2, ContinuousOn w' (Iic 0) → (∀ t ≤ 0, ‖w' t‖ ≤ r * Real.exp (t / 2)) →
        (∀ t ≤ 0, LocalEq N qst w' t) → ∀ t ≤ 0, w' t = locSol N qst t := by
  have hN' := localHyp_Nscale hr hN
  have hq' := norm_scaled_qst_le hr hq
  obtain ⟨hc, hb, heq⟩ := locSol_spec hN' hL hq'
  have hsc : ∀ t ≤ 0, locSol N qst t = r • locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t :=
    fun t ht => locSol_scale hr hN hL hq ht
  have hc' : ContinuousOn (locSol N qst) (Iic 0) :=
    (hc.const_smul r).congr fun t ht => hsc t ht
  have hb' : ∀ t ≤ 0, ‖locSol N qst t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by
    intro t ht
    have h := hb t ht
    rw [norm_ofReal_inv_mul hr] at h
    rw [hsc t ht, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t‖
        ≤ r * (3 / 2 * (r⁻¹ * ‖qst‖) * Real.exp (t / 2)) := by gcongr
      _ = 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by field_simp
  have hNeq : (fun s x => r • Nscale N r s (r⁻¹ • x)) = N := by
    funext s x
    simp only [Nscale, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hqeq : ((r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * qst)) = qst := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  have heq' : ∀ t ≤ 0, LocalEq N qst (locSol N qst) t := by
    intro t ht
    have h := localEq_smul (c := r) hr.ne' (heq t ht)
    rw [hNeq, hqeq] at h
    exact localEq_congr (fun s hs => (hsc s hs).symm) ht h
  refine ⟨hc', hb', heq', ?_⟩
  obtain ⟨w, -, -, -, hwu⟩ := lemma_5_2_item1_radius hr hN hL hq
  have hball : ∀ t ≤ 0, ‖locSol N qst t‖ ≤ r * Real.exp (t / 2) := by
    intro t ht
    calc ‖locSol N qst t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2) := hb' t ht
      _ ≤ r * Real.exp (t / 2) := by
          gcongr
          linarith
  intro w' hw'c hw'b hw'eq t ht
  rw [hwu w' hw'c hw'b hw'eq t ht, hwu _ hc' hball heq' t ht]

end Radius

/-! ## Holomorphic dependence on a complex parameter -/

/-- **The nonlinearity depends holomorphically on a complex parameter `ζ ∈ U`**: along every
holomorphic curve `c` in the ball of radius `r`, the map `ζ ↦ N_ζ(s, c(ζ))` is holomorphic
(componentwise), for every `s ≤ 0`. -/
def HolFamily (U : Set ℂ) (N : ℂ → ℝ → C2 → C2) (r : ℝ) : Prop :=
  ∀ s ≤ 0, ∀ c : ℂ → C2, (∀ ζ ∈ U, ‖c ζ‖ ≤ r) → DifferentiableOn ℂ (fun ζ => (c ζ).fst) U →
    DifferentiableOn ℂ (fun ζ => (c ζ).snd) U →
    DifferentiableOn ℂ (fun ζ => (N ζ s (c ζ)).fst) U ∧
      DifferentiableOn ℂ (fun ζ => (N ζ s (c ζ)).snd) U

section Holomorphic

variable {U : Set ℂ} {N : ℂ → ℝ → C2 → C2} {qst : ℂ → ℂ} {L r : ℝ}

/-- The bounds of the nonlinearity along the Picard iterates. -/
theorem norm_N_picard_le (hr : 0 < r) {N : ℝ → C2 → C2} {qst : ℂ} (hN : LocalHypR N L r)
    (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ r / 2) (n : ℕ) {s : ℝ} (hs : s ≤ 0) :
    ‖(N s (picard N qst n s)).fst‖ ≤ r * Real.exp (s / 2) ∧
      ‖(N s (picard N qst n s)).snd‖ ≤ r * Real.exp (s / 2) := by
  have hpe := norm_picard_le_radius hr hN hL hq n hs
  have hpr : ‖picard N qst n s‖ ≤ r := hpe.trans (by
    have : Real.exp (s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith)
  have hL0 := hN.nonneg
  have h1 := norm_N_fst_leR hr.le hN s hpr
  have h2 := norm_N_snd_leR hr.le hN s hpr
  constructor
  · calc _ ≤ L * ‖picard N qst n s‖ := h1
      _ ≤ 1 * (r * Real.exp (s / 2)) := mul_le_mul (by linarith) hpe (norm_nonneg _) zero_le_one
      _ = r * Real.exp (s / 2) := one_mul _
  · calc _ ≤ L * ‖picard N qst n s‖ := h2
      _ ≤ 1 * (r * Real.exp (s / 2)) := mul_le_mul (by linarith) hpe (norm_nonneg _) zero_le_one
      _ = r * Real.exp (s / 2) := one_mul _

/-- The nonlinearity along the Picard iterates is continuous in time on `(-∞, 0]`. -/
theorem continuousOn_N_picard (hr : 0 < r) {N : ℝ → C2 → C2} {qst : ℂ} (hN : LocalHypR N L r)
    (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ r / 2) (n : ℕ) :
    ContinuousOn (fun s => N s (picard N qst n s)) (Iic 0) :=
  hN.cont.comp_continuousOn (continuousOn_id.prodMk (continuousOn_picardR hr hN hL hq n))

theorem integrableOn_kernel_plus (t : ℝ) :
    IntegrableOn (fun s => Real.exp (t - s) * Real.exp (s / 2)) (Ioc t 0) :=
  (by fun_prop : Continuous fun s : ℝ => Real.exp (t - s) * Real.exp (s / 2)
    ).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- **The Picard iterates depend holomorphically on the parameter.** -/
theorem differentiableOn_picard (hU : IsOpen U) (hr : 0 < r)
    (hN : ∀ ζ ∈ U, LocalHypR (N ζ) L r) (hL : L ≤ 1 / 20) (hq : ∀ ζ ∈ U, ‖qst ζ‖ ≤ r / 2)
    (hqd : DifferentiableOn ℂ qst U) (hNd : HolFamily U N r) (n : ℕ) : ∀ t ≤ 0,
    DifferentiableOn ℂ (fun ζ => (picard (N ζ) (qst ζ) n t).fst) U ∧
      DifferentiableOn ℂ (fun ζ => (picard (N ζ) (qst ζ) n t).snd) U := by
  induction n with
  | zero =>
    intro t _
    simp only [picard_zero, WithLp.zero_fst, WithLp.zero_snd]
    exact ⟨differentiableOn_const 0, differentiableOn_const 0⟩
  | succ n ih =>
    have hint : ∀ s ≤ 0,
        DifferentiableOn ℂ (fun ζ => (N ζ s (picard (N ζ) (qst ζ) n s)).fst) U ∧
          DifferentiableOn ℂ (fun ζ => (N ζ s (picard (N ζ) (qst ζ) n s)).snd) U := by
      intro s hs
      refine hNd s hs (fun ζ => picard (N ζ) (qst ζ) n s) (fun ζ hζ => ?_) (ih s hs).1
        (ih s hs).2
      have h := norm_picard_le_radius hr (hN ζ hζ) hL (hq ζ hζ) n hs
      have h2 : Real.exp (s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact h.trans (by nlinarith)
    have hM : ∀ t ≤ 0,
        DifferentiableOn ℂ (fun ζ => rawMinus (N ζ) (picard (N ζ) (qst ζ) n) t) U := by
      intro t ht
      unfold rawMinus
      refine differentiableOn_integral_of_bound hU
        (g := fun s => r * (Real.exp (-(t - s)) * Real.exp (s / 2))) (fun ζ hζ => ?_)
        ((integrableOn_kernel_minus t).const_mul r) ?_ ?_
      · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.sub continuous_id).neg)).continuousOn).mul
          ((WithLp.continuous_snd _ _ _).comp_continuousOn
            ((continuousOn_N_picard hr (hN ζ hζ) hL (hq ζ hζ) n).mono
              (Iic_subset_Iic.mpr ht)))).aestronglyMeasurable measurableSet_Iic
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs ζ hζ => ?_)
        have hs0 : s ≤ 0 := (Set.mem_Iic.mp hs).trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-(t - s)) * ‖(N ζ s (picard (N ζ) (qst ζ) n s)).snd‖
            ≤ Real.exp (-(t - s)) * (r * Real.exp (s / 2)) := by
              gcongr
              exact (norm_N_picard_le hr (hN ζ hζ) hL (hq ζ hζ) n hs0).2
          _ = r * (Real.exp (-(t - s)) * Real.exp (s / 2)) := by ring
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs => ?_)
        exact (differentiableOn_const _).mul (hint s ((Set.mem_Iic.mp hs).trans ht)).2
    have hP : ∀ t ≤ 0,
        DifferentiableOn ℂ (fun ζ => rawPlus (N ζ) (qst ζ) (picard (N ζ) (qst ζ) n) t) U := by
      intro t ht
      have hI : DifferentiableOn ℂ (fun ζ => ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
          (N ζ s (picard (N ζ) (qst ζ) n s)).fst) U := by
        refine differentiableOn_integral_of_bound hU
          (g := fun s => r * (Real.exp (t - s) * Real.exp (s / 2))) (fun ζ hζ => ?_)
          ((integrableOn_kernel_plus t).const_mul r) ?_ ?_
        · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.sub continuous_id))).continuousOn).mul
            ((WithLp.continuous_fst _ _ _).comp_continuousOn
              ((continuousOn_N_picard hr (hN ζ hζ) hL (hq ζ hζ) n).mono
                Ioc_subset_Iic_self))).aestronglyMeasurable measurableSet_Ioc
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun s hs ζ hζ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp (t - s) * ‖(N ζ s (picard (N ζ) (qst ζ) n s)).fst‖
              ≤ Real.exp (t - s) * (r * Real.exp (s / 2)) := by
                gcongr
                exact (norm_N_picard_le hr (hN ζ hζ) hL (hq ζ hζ) n hs.2).1
            _ = r * (Real.exp (t - s) * Real.exp (s / 2)) := by ring
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
          exact (differentiableOn_const _).mul (hint s hs.2).1
      unfold rawPlus
      exact ((differentiableOn_const _).mul (hqd.sub (hM 0 le_rfl))).sub hI
    intro t ht
    simp only [picard_succ_fst, picard_succ_snd]
    exact ⟨hP t ht, hM t ht⟩

/-- **The canonical solution depends holomorphically on the parameter** (for every `t ≤ 0`). -/
theorem differentiableOn_locSol (hU : IsOpen U) (hr : 0 < r)
    (hN : ∀ ζ ∈ U, LocalHypR (N ζ) L r) (hL : L ≤ 1 / 20) (hq : ∀ ζ ∈ U, ‖qst ζ‖ ≤ r / 2)
    (hqd : DifferentiableOn ℂ qst U) (hNd : HolFamily U N r) {t : ℝ} (ht : t ≤ 0) :
    DifferentiableOn ℂ (fun ζ => (locSol (N ζ) (qst ζ) t).fst) U ∧
      DifferentiableOn ℂ (fun ζ => (locSol (N ζ) (qst ζ) t).snd) U := by
  have hconv : ∀ n, ∀ ζ ∈ U, ‖picard (N ζ) (qst ζ) n t - locSol (N ζ) (qst ζ) t‖
      ≤ 3 / 4 * r * (1 / 3) ^ n := by
    intro n ζ hζ
    have h := norm_picard_sub_locSol_leR hr (hN ζ hζ) hL (hq ζ hζ) n ht
    have h2 : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hqζ := hq ζ hζ
    calc _ ≤ 3 / 2 * ‖qst ζ‖ * (1 / 3) ^ n * Real.exp (t / 2) := h
      _ ≤ 3 / 2 * (r / 2) * (1 / 3) ^ n * 1 := by gcongr
      _ = 3 / 4 * r * (1 / 3) ^ n := by ring
  have hd := differentiableOn_picard hU hr hN hL hq hqd hNd
  constructor
  · refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) ?_
      (Eventually.of_forall fun n => (hd n t ht).1) hU
    refine (tendstoUniformlyOn_of_le_geom (C := 3 / 4 * r) fun n ζ hζ => ?_
      ).tendstoLocallyUniformlyOn
    rw [← WithLp.sub_fst]
    exact (norm_fst_le_C2 _).trans (hconv n ζ hζ)
  · refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) ?_
      (Eventually.of_forall fun n => (hd n t ht).2) hU
    refine (tendstoUniformlyOn_of_le_geom (C := 3 / 4 * r) fun n ζ hζ => ?_
      ).tendstoLocallyUniformlyOn
    rw [← WithLp.sub_snd]
    exact (norm_snd_le_C2 _).trans (hconv n ζ hζ)

/-- **`Γ` depends holomorphically on the parameter.** -/
theorem differentiableOn_GammaLoc (hU : IsOpen U) (hr : 0 < r)
    (hN : ∀ ζ ∈ U, LocalHypR (N ζ) L r) (hL : L ≤ 1 / 20) (hq : ∀ ζ ∈ U, ‖qst ζ‖ ≤ r / 2)
    (hqd : DifferentiableOn ℂ qst U) (hNd : HolFamily U N r) :
    DifferentiableOn ℂ (fun ζ => GammaLoc (N ζ) (qst ζ)) U := by
  obtain ⟨h1, h2⟩ := differentiableOn_locSol hU hr hN hL hq hqd hNd le_rfl
  exact h1.sub h2

end Holomorphic

/-! ## Continuous dependence on the parameters -/

/-- **The nonlinearity depends continuously on a parameter `p ∈ D`**: along every continuous map
`c` into the ball of radius `r`, the map `p ↦ N_p(s, c(p))` is continuous on `D`, for every
`s ≤ 0`. -/
def ContFamily {P : Type*} [TopologicalSpace P] (D : Set P) (N : P → ℝ → C2 → C2) (r : ℝ) :
    Prop :=
  ∀ s ≤ 0, ∀ c : P → C2, (∀ p ∈ D, ‖c p‖ ≤ r) → ContinuousOn c D →
    ContinuousOn (fun p => N p s (c p)) D

section Continuity

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] {D : Set P}
  {N : P → ℝ → C2 → C2} {qst : P → ℂ} {L r : ℝ}

/-- **The Picard iterates depend continuously on the parameters.** -/
theorem continuousOn_picard_param (hr : 0 < r) (hN : ∀ p ∈ D, LocalHypR (N p) L r)
    (hL : L ≤ 1 / 20) (hq : ∀ p ∈ D, ‖qst p‖ ≤ r / 2) (hqc : ContinuousOn qst D)
    (hNc : ContFamily D N r) (n : ℕ) :
    ∀ t ≤ 0, ContinuousOn (fun p => picard (N p) (qst p) n t) D := by
  induction n with
  | zero =>
    intro t _
    simp only [picard_zero]
    exact continuousOn_const
  | succ n ih =>
    have hint : ∀ s ≤ 0, ContinuousOn (fun p => N p s (picard (N p) (qst p) n s)) D := by
      intro s hs
      refine hNc s hs (fun p => picard (N p) (qst p) n s) (fun p hp => ?_) (ih s hs)
      have h := norm_picard_le_radius hr (hN p hp) hL (hq p hp) n hs
      have h2 : Real.exp (s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact h.trans (by nlinarith)
    have hM : ∀ t ≤ 0, ContinuousOn (fun p => rawMinus (N p) (picard (N p) (qst p) n) t) D := by
      intro t ht
      unfold rawMinus
      refine continuousOn_of_dominated
        (bound := fun s => r * (Real.exp (-(t - s)) * Real.exp (s / 2))) (fun p hp => ?_)
        (fun p hp => ?_) ((integrableOn_kernel_minus t).const_mul r) ?_
      · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.sub continuous_id).neg)).continuousOn).mul
          ((WithLp.continuous_snd _ _ _).comp_continuousOn
            ((continuousOn_N_picard hr (hN p hp) hL (hq p hp) n).mono
              (Iic_subset_Iic.mpr ht)))).aestronglyMeasurable measurableSet_Iic
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs => ?_)
        have hs0 : s ≤ 0 := (Set.mem_Iic.mp hs).trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-(t - s)) * ‖(N p s (picard (N p) (qst p) n s)).snd‖
            ≤ Real.exp (-(t - s)) * (r * Real.exp (s / 2)) := by
              gcongr
              exact (norm_N_picard_le hr (hN p hp) hL (hq p hp) n hs0).2
          _ = r * (Real.exp (-(t - s)) * Real.exp (s / 2)) := by ring
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs => ?_)
        exact continuousOn_const.mul ((WithLp.continuous_snd _ _ _).comp_continuousOn
          (hint s ((Set.mem_Iic.mp hs).trans ht)))
    have hP : ∀ t ≤ 0,
        ContinuousOn (fun p => rawPlus (N p) (qst p) (picard (N p) (qst p) n) t) D := by
      intro t ht
      have hI : ContinuousOn (fun p => ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
          (N p s (picard (N p) (qst p) n s)).fst) D := by
        refine continuousOn_of_dominated
          (bound := fun s => r * (Real.exp (t - s) * Real.exp (s / 2))) (fun p hp => ?_)
          (fun p hp => ?_) ((integrableOn_kernel_plus t).const_mul r) ?_
        · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.sub continuous_id))).continuousOn).mul
            ((WithLp.continuous_fst _ _ _).comp_continuousOn
              ((continuousOn_N_picard hr (hN p hp) hL (hq p hp) n).mono
                Ioc_subset_Iic_self))).aestronglyMeasurable measurableSet_Ioc
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp (t - s) * ‖(N p s (picard (N p) (qst p) n s)).fst‖
              ≤ Real.exp (t - s) * (r * Real.exp (s / 2)) := by
                gcongr
                exact (norm_N_picard_le hr (hN p hp) hL (hq p hp) n hs.2).1
            _ = r * (Real.exp (t - s) * Real.exp (s / 2)) := by ring
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
          exact continuousOn_const.mul ((WithLp.continuous_fst _ _ _).comp_continuousOn
            (hint s hs.2))
      unfold rawPlus
      exact (continuousOn_const.mul (hqc.sub (hM 0 le_rfl))).sub hI
    intro t ht
    have e : (fun p => picard (N p) (qst p) (n + 1) t) = fun p =>
        WithLp.toLp 1 (rawPlus (N p) (qst p) (picard (N p) (qst p) n) t,
          rawMinus (N p) (picard (N p) (qst p) n) t) := by
      funext p
      rw [picard_succ, rawOp]
    rw [e]
    exact (WithLp.prod_continuous_toLp _ _ _).comp_continuousOn ((hP t ht).prodMk (hM t ht))

/-- **The canonical solution depends continuously on the parameters** (for every `t ≤ 0`). -/
theorem continuousOn_locSol_param (hr : 0 < r) (hN : ∀ p ∈ D, LocalHypR (N p) L r)
    (hL : L ≤ 1 / 20) (hq : ∀ p ∈ D, ‖qst p‖ ≤ r / 2) (hqc : ContinuousOn qst D)
    (hNc : ContFamily D N r) {t : ℝ} (ht : t ≤ 0) :
    ContinuousOn (fun p => locSol (N p) (qst p) t) D := by
  refine (tendstoUniformlyOn_of_le_geom (C := 3 / 4 * r) fun n p hp => ?_).continuousOn
    (Eventually.of_forall fun n => continuousOn_picard_param hr hN hL hq hqc hNc n t ht).frequently
  have h := norm_picard_sub_locSol_leR hr (hN p hp) hL (hq p hp) n ht
  have h2 : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hqp := hq p hp
  calc _ ≤ 3 / 2 * ‖qst p‖ * (1 / 3) ^ n * Real.exp (t / 2) := h
    _ ≤ 3 / 2 * (r / 2) * (1 / 3) ^ n * 1 := by gcongr
    _ = 3 / 4 * r * (1 / 3) ^ n := by ring

/-- **`Γ` depends continuously on the parameters.** -/
theorem continuousOn_GammaLoc (hr : 0 < r) (hN : ∀ p ∈ D, LocalHypR (N p) L r)
    (hL : L ≤ 1 / 20) (hq : ∀ p ∈ D, ‖qst p‖ ≤ r / 2) (hqc : ContinuousOn qst D)
    (hNc : ContFamily D N r) :
    ContinuousOn (fun p => GammaLoc (N p) (qst p)) D :=
  continuous_vOf.comp_continuousOn (continuousOn_locSol_param hr hN hL hq hqc hNc le_rfl)

end Continuity

/-! ## Two nonlinearities: the bound of the difference of the solutions -/

section Difference

variable {N N' : ℝ → C2 → C2} {L δ : ℝ} {qst : ℂ}

/-- The assumption that two nonlinearities differ by at most `δ |x|` on the ball of radius `r`. -/
def NDiffLe (N N' : ℝ → C2 → C2) (δ r : ℝ) : Prop :=
  ∀ s ≤ 0, ∀ x : C2, ‖x‖ ≤ r →
    ‖(N s x).fst - (N' s x).fst‖ ≤ δ * ‖x‖ ∧ ‖(N s x).snd - (N' s x).snd‖ ≤ δ * ‖x‖

theorem norm_Nalong_sub_N_fst (hd : NDiffLe N N' δ 1) (hδ : 0 ≤ δ) (W : ℝ →ᵇ C2) {s : ℝ}
    (hs : s ≤ 0) :
    ‖(Nalong N W s).fst - (Nalong N' W s).fst‖ ≤ δ * ‖W‖ * Real.exp (s / 2) := by
  rw [Nalong, Nalong]
  calc ‖(N s (retr1 (wOf W s))).fst - (N' s (retr1 (wOf W s))).fst‖
      ≤ δ * ‖retr1 (wOf W s)‖ := (hd s hs _ (norm_retr1_le_one _)).1
    _ ≤ δ * (Real.exp (s / 2) * ‖W‖) := by
        gcongr
        exact (norm_retr1_le _).trans (norm_wOf W s)
    _ = δ * ‖W‖ * Real.exp (s / 2) := by ring

theorem norm_Nalong_sub_N_snd (hd : NDiffLe N N' δ 1) (hδ : 0 ≤ δ) (W : ℝ →ᵇ C2) {s : ℝ}
    (hs : s ≤ 0) :
    ‖(Nalong N W s).snd - (Nalong N' W s).snd‖ ≤ δ * ‖W‖ * Real.exp (s / 2) := by
  rw [Nalong, Nalong]
  calc ‖(N s (retr1 (wOf W s))).snd - (N' s (retr1 (wOf W s))).snd‖
      ≤ δ * ‖retr1 (wOf W s)‖ := (hd s hs _ (norm_retr1_le_one _)).2
    _ ≤ δ * (Real.exp (s / 2) * ‖W‖) := by
        gcongr
        exact (norm_retr1_le _).trans (norm_wOf W s)
    _ = δ * ‖W‖ * Real.exp (s / 2) := by ring

theorem norm_wMinus_sub_N_le (hN : LocalHyp N L) (hN' : LocalHyp N' L) (hδ : 0 ≤ δ)
    (hd : NDiffLe N N' δ 1) (W : ℝ →ᵇ C2) {t : ℝ} (ht : t ≤ 0) :
    ‖wMinus N W t - wMinus N' W t‖ ≤ 2 / 3 * (δ * ‖W‖) * Real.exp (t / 2) := by
  have e : wMinus N W t - wMinus N' W t = ∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) *
      ((Nalong N W s).snd - (Nalong N' W s).snd) := by
    rw [wMinus, wMinus, ← integral_sub (integrableOn_wMinus_integrand hN W t)
      (integrableOn_wMinus_integrand hN' W t)]
    congr 1
    funext s
    ring
  rw [e]
  exact kernel_minus_bound fun s hs => norm_Nalong_sub_N_snd hd hδ W (hs.trans ht)

theorem norm_wPlus_sub_N_le (hN : LocalHyp N L) (hN' : LocalHyp N' L) (hδ : 0 ≤ δ)
    (hd : NDiffLe N N' δ 1) (W : ℝ →ᵇ C2) {t : ℝ} (ht : t ≤ 0) :
    ‖wPlus N qst W t - wPlus N' qst W t‖ ≤ 8 / 3 * (δ * ‖W‖) * Real.exp (t / 2) := by
  have hK : 0 ≤ δ * ‖W‖ := mul_nonneg hδ (norm_nonneg _)
  have e : wPlus N qst W t - wPlus N' qst W t
      = -((Real.exp t : ℂ) * (wMinus N W 0 - wMinus N' W 0))
        - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
          ((Nalong N W s).fst - (Nalong N' W s).fst) := by
    rw [wPlus, wPlus]
    have hi := integral_sub (integrableOn_wPlus_integrand hN W t)
      (integrableOn_wPlus_integrand hN' W t)
    have e2 : ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
        ((Nalong N W s).fst - (Nalong N' W s).fst)
        = ∫ s in Ioc t 0, ((Real.exp (t - s) : ℂ) * (Nalong N W s).fst
          - (Real.exp (t - s) : ℂ) * (Nalong N' W s).fst) := by
      congr 1
      funext s
      ring
    rw [e2, hi]
    ring
  have h0 := norm_wMinus_sub_N_le hN hN' hδ hd W le_rfl
  have he0 : Real.exp ((0 : ℝ) / 2) = 1 := by simp
  rw [he0, mul_one] at h0
  have h1 : ‖∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
      ((Nalong N W s).fst - (Nalong N' W s).fst)‖ ≤ 2 * (δ * ‖W‖) * Real.exp (t / 2) :=
    kernel_plus_bound ht hK fun s hs => norm_Nalong_sub_N_fst hd hδ W hs.2
  have het : Real.exp t ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
  rw [e]
  calc ‖-((Real.exp t : ℂ) * (wMinus N W 0 - wMinus N' W 0))
        - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * ((Nalong N W s).fst - (Nalong N' W s).fst)‖
      ≤ Real.exp t * (2 / 3 * (δ * ‖W‖)) + 2 * (δ * ‖W‖) * Real.exp (t / 2) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ h1)
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
    _ ≤ Real.exp (t / 2) * (2 / 3 * (δ * ‖W‖)) + 2 * (δ * ‖W‖) * Real.exp (t / 2) := by gcongr
    _ = 8 / 3 * (δ * ‖W‖) * Real.exp (t / 2) := by ring

/-- The operators (5.8) of two nonlinearities differ at the same `W` by at most
`(10/3) δ ‖W‖`. -/
theorem dist_PhiOp_sub_N_le (hN : LocalHyp N L) (hN' : LocalHyp N' L) (hδ : 0 ≤ δ)
    (hd : NDiffLe N N' δ 1) (W : ℝ →ᵇ C2) :
    dist (PhiOp N qst hN W) (PhiOp N' qst hN' W) ≤ 10 / 3 * (δ * ‖W‖) := by
  have hK : 0 ≤ 10 / 3 * (δ * ‖W‖) := by positivity
  refine (BoundedContinuousFunction.dist_le hK).mpr fun t => ?_
  set t' := min t 0 with ht'
  have ht0 : t' ≤ 0 := min_le_right t 0
  have hp := norm_wPlus_sub_N_le (qst := qst) hN hN' hδ hd W ht0
  have hm := norm_wMinus_sub_N_le hN hN' hδ hd W ht0
  have he : Real.exp (-t' / 2) * Real.exp (t' / 2) = 1 := by
    rw [← Real.exp_add, show -t' / 2 + t' / 2 = 0 by ring, Real.exp_zero]
  have he0 : 0 ≤ Real.exp (-t' / 2) := (Real.exp_pos _).le
  rw [dist_eq_norm, PhiOp_apply, PhiOp_apply, phiVal, phiVal, ← ht', norm_C2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg he0]
  calc Real.exp (-t' / 2) * ‖wPlus N qst W t' - wPlus N' qst W t'‖
        + Real.exp (-t' / 2) * ‖wMinus N W t' - wMinus N' W t'‖
      ≤ Real.exp (-t' / 2) * (8 / 3 * (δ * ‖W‖) * Real.exp (t' / 2))
        + Real.exp (-t' / 2) * (2 / 3 * (δ * ‖W‖) * Real.exp (t' / 2)) := by gcongr
    _ = 10 / 3 * (δ * ‖W‖) * (Real.exp (-t' / 2) * Real.exp (t' / 2)) := by ring
    _ = 10 / 3 * (δ * ‖W‖) := by rw [he, mul_one]

theorem dist_locFix_le (hN : LocalHyp N L) (hN' : LocalHyp N' L) (hL : L ≤ 1 / 20)
    (hδ : 0 ≤ δ) (hd : NDiffLe N N' δ 1) :
    dist (locFix qst hN hL) (locFix qst hN' hL) ≤ 15 / 2 * δ * ‖qst‖ := by
  have hfix : PhiOp N qst hN (locFix qst hN hL) = locFix qst hN hL := locFix_isFixed hN hL
  have hfix' : PhiOp N' qst hN' (locFix qst hN' hL) = locFix qst hN' hL := locFix_isFixed hN' hL
  have hL0 := hN.nonneg
  have h1 : dist (locFix qst hN hL) (locFix qst hN' hL)
      ≤ dist (PhiOp N qst hN (locFix qst hN hL)) (PhiOp N' qst hN' (locFix qst hN hL))
        + 20 / 3 * L * dist (locFix qst hN hL) (locFix qst hN' hL) := by
    calc dist (locFix qst hN hL) (locFix qst hN' hL)
        = dist (PhiOp N qst hN (locFix qst hN hL)) (PhiOp N' qst hN' (locFix qst hN' hL)) := by
          rw [hfix, hfix']
      _ ≤ dist (PhiOp N qst hN (locFix qst hN hL)) (PhiOp N' qst hN' (locFix qst hN hL))
          + dist (PhiOp N' qst hN' (locFix qst hN hL)) (PhiOp N' qst hN' (locFix qst hN' hL)) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add le_rfl (dist_PhiOp_le qst hN' _ _)
  have h2 := dist_PhiOp_sub_N_le (qst := qst) hN hN' hδ hd (locFix qst hN hL)
  have h3 := norm_locFix_le (qst := qst) hN hL
  have h4 : 20 / 3 * L * dist (locFix qst hN hL) (locFix qst hN' hL)
      ≤ 1 / 3 * dist (locFix qst hN hL) (locFix qst hN' hL) := by
    have := dist_nonneg (x := locFix qst hN hL) (y := locFix qst hN' hL)
    nlinarith
  have h5 : δ * ‖locFix qst hN hL‖ ≤ δ * (3 / 2 * ‖qst‖) := mul_le_mul_of_nonneg_left h3 hδ
  linarith

/-- **The solutions for two nonlinearities differ by at most `(15/2) δ |q_*| e^{t/2}`** (unit
ball). -/
theorem norm_locSol_sub_N_le (hN : LocalHyp N L) (hN' : LocalHyp N' L) (hL : L ≤ 1 / 20)
    (hq : ‖qst‖ ≤ 1 / 2) (hδ : 0 ≤ δ) (hd : NDiffLe N N' δ 1) {t : ℝ} (ht : t ≤ 0) :
    ‖locSol N qst t - locSol N' qst t‖ ≤ 15 / 2 * δ * ‖qst‖ * Real.exp (t / 2) := by
  rw [locSol_eq_wOf hN hL hq ht, locSol_eq_wOf hN' hL hq ht, wOf, wOf, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpt : ‖(locFix qst hN hL) t - (locFix qst hN' hL) t‖
      ≤ dist (locFix qst hN hL) (locFix qst hN' hL) := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist t
  calc Real.exp (t / 2) * ‖(locFix qst hN hL) t - (locFix qst hN' hL) t‖
      ≤ Real.exp (t / 2) * (15 / 2 * δ * ‖qst‖) := by
        gcongr
        exact hpt.trans (dist_locFix_le hN hN' hL hδ hd)
    _ = 15 / 2 * δ * ‖qst‖ * Real.exp (t / 2) := by ring

/-- **The solutions for two nonlinearities differ by at most `(15/2) δ |q_*| e^{t/2}`** (ball of
radius `r`). -/
theorem norm_locSol_sub_N_leR {r : ℝ} (hr : 0 < r) (hN : LocalHypR N L r)
    (hN' : LocalHypR N' L r) (hL : L ≤ 1 / 20) (hq : ‖qst‖ ≤ r / 2) (hδ : 0 ≤ δ)
    (hd : NDiffLe N N' δ r) {t : ℝ} (ht : t ≤ 0) :
    ‖locSol N qst t - locSol N' qst t‖ ≤ 15 / 2 * δ * ‖qst‖ * Real.exp (t / 2) := by
  have hds : NDiffLe (Nscale N r) (Nscale N' r) δ 1 := by
    intro s hs x hx
    have hrx : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg x]
    obtain ⟨h1, h2⟩ := hd s hs (r • x) hrx
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h1 h2
    have hr0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    constructor
    · rw [Nscale, Nscale, WithLp.smul_fst, WithLp.smul_fst, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hr0]
      calc r⁻¹ * ‖(N s (r • x)).fst - (N' s (r • x)).fst‖ ≤ r⁻¹ * (δ * (r * ‖x‖)) := by gcongr
        _ = δ * ‖x‖ := by field_simp
    · rw [Nscale, Nscale, WithLp.smul_snd, WithLp.smul_snd, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hr0]
      calc r⁻¹ * ‖(N s (r • x)).snd - (N' s (r • x)).snd‖ ≤ r⁻¹ * (δ * (r * ‖x‖)) := by gcongr
        _ = δ * ‖x‖ := by field_simp
  have h := norm_locSol_sub_N_le (localHyp_Nscale hr hN) (localHyp_Nscale hr hN') hL
    (norm_scaled_qst_le hr hq) hδ hds ht
  have e : locSol N qst t - locSol N' qst t = r • (locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t
      - locSol (Nscale N' r) (((r⁻¹ : ℝ) : ℂ) * qst) t) := by
    rw [locSol_scale hr hN hL hq ht, locSol_scale hr hN' hL hq ht, smul_sub]
  rw [e, norm_smul, Real.norm_of_nonneg hr.le]
  rw [norm_ofReal_inv_mul hr] at h
  calc r * ‖locSol (Nscale N r) (((r⁻¹ : ℝ) : ℂ) * qst) t
        - locSol (Nscale N' r) (((r⁻¹ : ℝ) : ℂ) * qst) t‖
      ≤ r * (15 / 2 * δ * (r⁻¹ * ‖qst‖) * Real.exp (t / 2)) := by gcongr
    _ = 15 / 2 * δ * ‖qst‖ * Real.exp (t / 2) := by field_simp

end Difference

/-! ## System (5.6): Lemma 5.2, items 1–3 with the canonical solution -/

/-- The nonlinearity of system (5.6) depends holomorphically on a parameter if `ϖ` and `V` do. -/
theorem holFamily_Nconc {U : Set ℂ} {ϖ Vf : ℂ → ℝ → ℂ} {r : ℝ}
    (hϖd : ∀ s ≤ 0, DifferentiableOn ℂ (fun ζ => ϖ ζ s) U)
    (hVd : ∀ s ≤ 0, DifferentiableOn ℂ (fun ζ => Vf ζ s) U) :
    HolFamily U (fun ζ => Nconc (ϖ ζ) (Vf ζ)) r := by
  intro s hs c _ hc1 hc2
  have hq : DifferentiableOn ℂ (fun ζ => qOf (c ζ)) U := hc1.add hc2
  have hv : DifferentiableOn ℂ (fun ζ => vOf (c ζ)) U := hc1.sub hc2
  have hsin : DifferentiableOn ℂ (fun ζ => Complex.sin (qOf (c ζ))) U := hq.csin
  have hcos : DifferentiableOn ℂ (fun ζ => Complex.cos (qOf (c ζ))) U := hq.ccos
  have hNq : DifferentiableOn ℂ (fun ζ => NqC (ϖ ζ) s (c ζ)) U := (hϖd s hs).mul hsin
  have hNv : DifferentiableOn ℂ (fun ζ => NvC (ϖ ζ) (Vf ζ) s (c ζ)) U :=
    ((hsin.sub hq).add ((hVd s hs).mul hsin)).sub
      (((hϖd s hs).mul hcos).mul (hv.add ((hϖd s hs).mul hsin)))
  refine ⟨((hNq.add hNv).div_const 2).congr fun ζ _ => ?_,
    ((hNq.sub hNv).div_const 2).congr fun ζ _ => ?_⟩
  · simp only [Nconc, WithLp.toLp_fst, Pi.add_apply]
  · simp only [Nconc, WithLp.toLp_snd, Pi.sub_apply]

/-- The nonlinearity of system (5.6) depends continuously on parameters if `ϖ` and `V` do. -/
theorem contFamily_Nconc {P : Type*} [TopologicalSpace P] {D : Set P} {ϖ Vf : P → ℝ → ℂ} {r : ℝ}
    (hϖc : ∀ s ≤ 0, ContinuousOn (fun p => ϖ p s) D)
    (hVc : ∀ s ≤ 0, ContinuousOn (fun p => Vf p s) D) :
    ContFamily D (fun p => Nconc (ϖ p) (Vf p)) r := by
  intro s hs c _ hc
  have hq : ContinuousOn (fun p => qOf (c p)) D := continuous_qOf.comp_continuousOn hc
  have hv : ContinuousOn (fun p => vOf (c p)) D := continuous_vOf.comp_continuousOn hc
  have hsin : ContinuousOn (fun p => Complex.sin (qOf (c p))) D :=
    Complex.continuous_sin.comp_continuousOn hq
  have hcos : ContinuousOn (fun p => Complex.cos (qOf (c p))) D :=
    Complex.continuous_cos.comp_continuousOn hq
  have hNq : ContinuousOn (fun p => NqC (ϖ p) s (c p)) D := (hϖc s hs).mul hsin
  have hNv : ContinuousOn (fun p => NvC (ϖ p) (Vf p) s (c p)) D :=
    ((hsin.sub hq).add ((hVc s hs).mul hsin)).sub
      (((hϖc s hs).mul hcos).mul (hv.add ((hϖc s hs).mul hsin)))
  exact (WithLp.prod_continuous_toLp _ _ _).comp_continuousOn
    (((hNq.add hNv).div_const 2).prodMk ((hNq.sub hNv).div_const 2))

/-- `|sin q| ≤ (1 + 3r²)|q|` for `|q| ≤ r ≤ 1`. -/
theorem norm_sin_le_of_small {q : ℂ} {r : ℝ} (hq : ‖q‖ ≤ r) (hr : r ≤ 1) :
    ‖Complex.sin q‖ ≤ (1 + 3 * r ^ 2) * ‖q‖ := by
  have h0 : ‖(0 : ℂ)‖ ≤ r := by simpa using (norm_nonneg q).trans hq
  have h := norm_sin_sub_id_sub_le hq h0
  simp only [Complex.sin_zero, sub_zero] at h
  have he : Real.exp r ≤ 3 := exp_le_three hr
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq0 := norm_nonneg q
  have h2 : ‖Complex.sin q - q‖ ≤ 3 * r ^ 2 * ‖q‖ := h.trans (by
    calc r ^ 2 * Real.exp r * ‖q‖ ≤ r ^ 2 * 3 * ‖q‖ := by gcongr
      _ = 3 * r ^ 2 * ‖q‖ := by ring)
  calc ‖Complex.sin q‖ = ‖(Complex.sin q - q) + q‖ := by rw [sub_add_cancel]
    _ ≤ ‖Complex.sin q - q‖ + ‖q‖ := norm_add_le _ _
    _ ≤ 3 * r ^ 2 * ‖q‖ + ‖q‖ := by linarith
    _ = (1 + 3 * r ^ 2) * ‖q‖ := by ring

/-- Only the term `V sin q` of system (5.6) depends on `V`: for `|V - V'| ≤ d_V` the two
nonlinearities differ by at most `(3/5) d_V |x|` on the ball of radius `r` (the paper:
`|V sin q| ≤ 1.2 C_V |ε| |q|`, halved by `N_± = (N_q ± N_v)/2`). -/
theorem nDiffLe_Nconc {ϖ Vf Vf' : ℝ → ℂ} {r dv : ℝ} (hr : r ≤ 1) (hr2 : r ^ 2 ≤ 1 / 15)
    (hdv : ∀ s ≤ 0, ‖Vf s - Vf' s‖ ≤ dv) :
    NDiffLe (Nconc ϖ Vf) (Nconc ϖ Vf') (3 / 5 * dv) r := by
  intro s hs x hx
  have hdv0 : 0 ≤ dv := (norm_nonneg _).trans (hdv s hs)
  have hsin : ‖Complex.sin (qOf x)‖ ≤ 6 / 5 * ‖x‖ := by
    have h := norm_sin_le_of_small ((norm_qOf_le x).trans hx) hr
    calc ‖Complex.sin (qOf x)‖ ≤ (1 + 3 * r ^ 2) * ‖qOf x‖ := h
      _ ≤ 6 / 5 * ‖x‖ := mul_le_mul (by linarith) (norm_qOf_le x) (norm_nonneg _) (by norm_num)
  have hb : ‖(Vf s - Vf' s) * Complex.sin (qOf x) / 2‖ ≤ 3 / 5 * dv * ‖x‖ := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have h3 : ‖Vf s - Vf' s‖ * ‖Complex.sin (qOf x)‖ ≤ dv * (6 / 5 * ‖x‖) :=
      mul_le_mul (hdv s hs) hsin (norm_nonneg _) hdv0
    linarith
  have e1 : (Nconc ϖ Vf s x).fst - (Nconc ϖ Vf' s x).fst
      = (Vf s - Vf' s) * Complex.sin (qOf x) / 2 := by
    simp only [Nconc, WithLp.toLp_fst, NqC, NvC]
    ring
  have e2 : (Nconc ϖ Vf s x).snd - (Nconc ϖ Vf' s x).snd
      = -((Vf s - Vf' s) * Complex.sin (qOf x) / 2) := by
    simp only [Nconc, WithLp.toLp_snd, NqC, NvC]
    ring
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact hb
  · rw [e2, norm_neg]
    exact hb

/-- **Lemma 5.2, item 1, with the canonical solution** `locSol` (the limit of the Picard iterates)
for system (5.6): under the assumptions of `lemma_5_2_item1_system` it is continuous on `(-∞, 0]`,
satisfies `‖w(t)‖ ≤ (3/2)|q_*| e^{t/2}` and equations (5.8), and is the only continuous solution
with `‖w(t)‖ ≤ r e^{t/2}`. -/
theorem lemma_5_2_item1_canonical {ϖ Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : Continuous ϖ) (hVc : Continuous Vf) (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀)
    (hϖ₀ : ϖ₀ ≤ 1 / 2) (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) {qst : ℂ}
    (hq : ‖qst‖ ≤ r / 2) :
    ContinuousOn (locSol (Nconc ϖ Vf) qst) (Iic 0) ∧
      (∀ t ≤ 0, ‖locSol (Nconc ϖ Vf) qst t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
      (∀ t ≤ 0, LocalEq (Nconc ϖ Vf) qst (locSol (Nconc ϖ Vf) qst) t) ∧
      ∀ w' : ℝ → C2, ContinuousOn w' (Iic 0) → (∀ t ≤ 0, ‖w' t‖ ≤ r * Real.exp (t / 2)) →
        (∀ t ≤ 0, LocalEq (Nconc ϖ Vf) qst w' t) → ∀ t ≤ 0, w' t = locSol (Nconc ϖ Vf) qst t :=
  locSol_specR hr0 (localHypR_Nconc hϖc hVc hϖ hV hr hϖ₀) hsmall hq

/-- **Lemma 5.2, item 2: holomorphy.** Let `ϖ_ζ`, `V_ζ`, `q_*(ζ)` depend holomorphically on a
complex parameter `ζ` in an open set `U` (for every time `s ≤ 0`), with the bounds of item 1. Then
`Γ = v(0)` depends holomorphically on `ζ`. Applied to the coordinates `q_*`, `α`, `z`, `ε` (or to
any holomorphic curve in the space of these arguments), this is the holomorphy of
`Γ(q_*, α; z, ε)` in each argument. -/
theorem lemma_5_2_item2_holomorphic {U : Set ℂ} (hU : IsOpen U) {ϖ Vf : ℂ → ℝ → ℂ}
    {qst : ℂ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : ∀ ζ ∈ U, Continuous (ϖ ζ)) (hVc : ∀ ζ ∈ U, Continuous (Vf ζ))
    (hϖ : ∀ ζ ∈ U, ∀ s, ‖ϖ ζ s‖ ≤ ϖ₀) (hV : ∀ ζ ∈ U, ∀ s, ‖Vf ζ s‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) (hq : ∀ ζ ∈ U, ‖qst ζ‖ ≤ r / 2)
    (hϖd : ∀ s ≤ 0, DifferentiableOn ℂ (fun ζ => ϖ ζ s) U)
    (hVd : ∀ s ≤ 0, DifferentiableOn ℂ (fun ζ => Vf ζ s) U) (hqd : DifferentiableOn ℂ qst U) :
    DifferentiableOn ℂ (fun ζ => GammaLoc (Nconc (ϖ ζ) (Vf ζ)) (qst ζ)) U :=
  differentiableOn_GammaLoc (N := fun ζ => Nconc (ϖ ζ) (Vf ζ)) hU hr0
    (fun ζ hζ => localHypR_Nconc (hϖc ζ hζ) (hVc ζ hζ) (hϖ ζ hζ) (hV ζ hζ) hr hϖ₀) hsmall hq hqd
    (holFamily_Nconc hϖd hVd)

/-- **Lemma 5.2, item 2: joint continuity** in all parameters. -/
theorem lemma_5_2_item2_continuous {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {D : Set P} {ϖ Vf : P → ℝ → ℂ} {qst : P → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : ∀ p ∈ D, Continuous (ϖ p)) (hVc : ∀ p ∈ D, Continuous (Vf p))
    (hϖ : ∀ p ∈ D, ∀ s, ‖ϖ p s‖ ≤ ϖ₀) (hV : ∀ p ∈ D, ∀ s, ‖Vf p s‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) (hq : ∀ p ∈ D, ‖qst p‖ ≤ r / 2)
    (hϖp : ∀ s ≤ 0, ContinuousOn (fun p => ϖ p s) D)
    (hVp : ∀ s ≤ 0, ContinuousOn (fun p => Vf p s) D) (hqc : ContinuousOn qst D) :
    ContinuousOn (fun p => GammaLoc (Nconc (ϖ p) (Vf p)) (qst p)) D :=
  continuousOn_GammaLoc (N := fun p => Nconc (ϖ p) (Vf p)) hr0
    (fun p hp => localHypR_Nconc (hϖc p hp) (hVc p hp) (hϖ p hp) (hV p hp) hr hϖ₀) hsmall hq hqc
    (contFamily_Nconc hϖp hVp)

/-- **Lemma 5.2, item 2: the bound in `ε`.** If the weak perturbations along the trajectory differ
by at most `d_V` (for `V = Σ εᵢ fᵢ` and `V' = 0`, `d_V = C_V |ε|`), then
`|Γ - Γ'| ≤ (9/2) d_V |q_*|`; this is `|Γ(q_*, α; z, ε) - Γ(q_*, α; z, 0)| ≤ C₂ |ε| |q_*|`
with the paper's constant `C₂ = (9/2) C_V`. -/
theorem lemma_5_2_item2_eps {ϖ Vf Vf' : ℝ → ℂ} {ϖ₀ v₀ r dv : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : Continuous ϖ) (hVc : Continuous Vf) (hVc' : Continuous Vf') (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀)
    (hV : ∀ s, ‖Vf s‖ ≤ v₀) (hV' : ∀ s, ‖Vf' s‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) {qst : ℂ} (hq : ‖qst‖ ≤ r / 2)
    (hdv : ∀ s ≤ 0, ‖Vf s - Vf' s‖ ≤ dv) :
    ‖GammaLoc (Nconc ϖ Vf) qst - GammaLoc (Nconc ϖ Vf') qst‖ ≤ 9 / 2 * dv * ‖qst‖ := by
  have hdv0 : 0 ≤ dv := (norm_nonneg _).trans (hdv 0 le_rfl)
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ 0)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV 0)
  have hr2 : r ^ 2 ≤ 1 / 15 := by linarith
  have h := norm_locSol_sub_N_leR hr0 (localHypR_Nconc hϖc hVc hϖ hV hr hϖ₀)
    (localHypR_Nconc hϖc hVc' hϖ hV' hr hϖ₀) hsmall hq (by positivity)
    (nDiffLe_Nconc hr hr2 hdv) le_rfl
  rw [GammaLoc, GammaLoc]
  calc ‖vOf (locSol (Nconc ϖ Vf) qst 0) - vOf (locSol (Nconc ϖ Vf') qst 0)‖
      ≤ ‖locSol (Nconc ϖ Vf) qst 0 - locSol (Nconc ϖ Vf') qst 0‖ := norm_vOf_sub_le _ _
    _ ≤ 15 / 2 * (3 / 5 * dv) * ‖qst‖ * Real.exp (0 / 2) := h
    _ = 9 / 2 * dv * ‖qst‖ := by
        rw [zero_div, Real.exp_zero]
        ring

/-- **Lemma 5.2, item 2** (analyticity in all arguments, in the sense of Osgood): let the
arguments `p` (for the paper, `p = (q_*, α, z, ε)`) range over an open set `D` of a complex normed
space, and let `ϖ_p(s)`, `V_p(s)`, `q_*(p)` be holomorphic in `p` for every `s ≤ 0`, with the
bounds of item 1. Then `Γ(p)` is continuous on `D` and holomorphic on every complex line
`ζ ↦ p₀ + ζ v`, in particular in each argument separately. (Mathlib has no Osgood or Hartogs
theorem, so the joint analyticity is not derived from these two properties.) -/
theorem lemma_5_2_item2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E}
    (hD : IsOpen D) {ϖ Vf : E → ℝ → ℂ} {qst : E → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : ∀ p ∈ D, Continuous (ϖ p)) (hVc : ∀ p ∈ D, Continuous (Vf p))
    (hϖ : ∀ p ∈ D, ∀ s, ‖ϖ p s‖ ≤ ϖ₀) (hV : ∀ p ∈ D, ∀ s, ‖Vf p s‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) (hq : ∀ p ∈ D, ‖qst p‖ ≤ r / 2)
    (hϖd : ∀ s ≤ 0, DifferentiableOn ℂ (fun p => ϖ p s) D)
    (hVd : ∀ s ≤ 0, DifferentiableOn ℂ (fun p => Vf p s) D) (hqd : DifferentiableOn ℂ qst D) :
    ContinuousOn (fun p => GammaLoc (Nconc (ϖ p) (Vf p)) (qst p)) D ∧
      ∀ p₀ v : E, DifferentiableOn ℂ
        (fun ζ : ℂ => GammaLoc (Nconc (ϖ (p₀ + ζ • v)) (Vf (p₀ + ζ • v))) (qst (p₀ + ζ • v)))
        {ζ : ℂ | p₀ + ζ • v ∈ D} := by
  refine ⟨lemma_5_2_item2_continuous hr0 hr hϖc hVc hϖ hV hϖ₀ hsmall hq
    (fun s hs => (hϖd s hs).continuousOn) (fun s hs => (hVd s hs).continuousOn)
    hqd.continuousOn, fun p₀ v => ?_⟩
  have hℓ : Differentiable ℂ fun ζ : ℂ => p₀ + ζ • v :=
    (differentiable_const p₀).add (differentiable_id.smul_const v)
  have hU : IsOpen {ζ : ℂ | p₀ + ζ • v ∈ D} := hD.preimage hℓ.continuous
  have hmaps : MapsTo (fun ζ : ℂ => p₀ + ζ • v) {ζ : ℂ | p₀ + ζ • v ∈ D} D := fun ζ hζ => hζ
  exact lemma_5_2_item2_holomorphic hU hr0 hr (fun ζ hζ => hϖc _ hζ) (fun ζ hζ => hVc _ hζ)
    (fun ζ hζ => hϖ _ hζ) (fun ζ hζ => hV _ hζ) hϖ₀ hsmall (fun ζ hζ => hq _ hζ)
    (fun s hs => (hϖd s hs).comp hℓ.differentiableOn hmaps)
    (fun s hs => (hVd s hs).comp hℓ.differentiableOn hmaps) (hqd.comp hℓ.differentiableOn hmaps)

/-- **Lemma 5.2, item 3, in terms of `Γ`**: under the assumptions of `lemma_5_2_item3`, for
`|q_*| ≤ r/4` (the paper's `|q_*| ≤ q₁/2`) the canonical solution satisfies
`v(t) = Γ(q(t), α + ωt)` for all `t ≤ 0` (the shift of time is the shift of the phases `τ`). -/
theorem lemma_5_2_item3_Gamma {A : Type*} {N : A → ℝ → C2 → C2} {L r : ℝ} (hr : 0 < r)
    (hN : ∀ α, LocalHypR (N α) L r) (hL : L ≤ 1 / 20) {τ : ℝ → A → A}
    (hτ : ∀ α t₀ s x, N α (t₀ + s) x = N (τ t₀ α) s x) {α : A} {qst : ℂ} (hq : ‖qst‖ ≤ r / 4)
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    vOf (locSol (N α) qst t₀) = GammaLoc (N (τ t₀ α)) (qOf (locSol (N α) qst t₀)) := by
  have hq2 : ‖qst‖ ≤ r / 2 := by linarith [norm_nonneg qst]
  obtain ⟨hc, hb, heq, -⟩ := locSol_specR hr (hN α) hL hq2
  set w : ℝ → C2 := fun t => locSol (N α) qst (min t 0) with hw
  have hwc : Continuous w :=
    hc.comp_continuous (continuous_id.min continuous_const) fun t => min_le_right t 0
  have hweq : ∀ t ≤ 0, w t = locSol (N α) qst t := fun t ht => by
    simp only [hw, min_eq_left ht]
  have hwb : ∀ t ≤ 0, ‖w t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2) := fun t ht => by
    rw [hweq t ht]
    exact hb t ht
  have hwl : ∀ t ≤ 0, LocalEq (N α) qst w t := fun t ht =>
    localEq_congr (fun s hs => (hweq s hs).symm) ht (heq t ht)
  have hq0 : ‖qOf (w t₀)‖ ≤ r / 2 := by
    have h1 := (norm_qOf_le (w t₀)).trans (hwb t₀ ht₀)
    have h2 : Real.exp (t₀ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 3 / 2 * ‖qst‖ ≤ 3 / 8 * r := by linarith
    nlinarith [norm_nonneg qst, Real.exp_pos (t₀ / 2)]
  obtain ⟨hc', hb', heq', -⟩ := locSol_specR hr (hN (τ t₀ α)) hL hq0
  have hb'' : ∀ s ≤ 0, ‖locSol (N (τ t₀ α)) (qOf (w t₀)) s‖ ≤ r * Real.exp (s / 2) := by
    intro s hs
    calc _ ≤ 3 / 2 * ‖qOf (w t₀)‖ * Real.exp (s / 2) := hb' s hs
      _ ≤ r * Real.exp (s / 2) := by
          gcongr
          linarith [norm_nonneg (qOf (w t₀))]
  have h := lemma_5_2_item3 hr hN hL hτ hq hwc hwb hwl ht₀ _ hc' hb'' heq' 0 le_rfl
  rw [add_zero] at h
  rw [← hweq t₀ ht₀, GammaLoc, h]

end Separatrix.Dynamics
