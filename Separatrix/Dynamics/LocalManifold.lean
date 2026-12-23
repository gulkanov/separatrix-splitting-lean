module

public import Separatrix.Dynamics.Periodic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 5.2: the local manifolds (items 1 and 3)

In the variables `w_± = (q ± v)/2` system (5.6) reads
`w_±' = ±w_± + N_±`, and a solution on `(-∞, 0]` with `q(0) = q_*` and finite weighted norm
`‖w‖_* = sup_{t ≤ 0} e^{-t/2} (|w_+(t)| + |w_-(t)|)` is a fixed point of the operator (5.8)
`w̃_-(t) = ∫_{-∞}^t e^{-(t-s)} N_-(s) ds`,
`w̃_+(t) = e^t (q_* - w̃_-(0)) - ∫_t^0 e^{t-s} N_+(s) ds`.

* `kernel_minus_bound`, `kernel_plus_bound`: **the bounds of the kernels** used in the proof:
  if `|N(s)| ≤ N̄ e^{s/2}`, then `|∫_{-∞}^t e^{-(t-s)} N| ≤ (2/3) N̄ e^{t/2}` and
  `|∫_t^0 e^{t-s} N| ≤ 2 N̄ e^{t/2}` for `t ≤ 0`.
* `retr1`, `retr1_lip`: the radial retraction onto the closed unit ball of a normed space; it is
  `2`-Lipschitz. It is used to cut off the nonlinearity outside the unit ball, where the
  Lipschitz bound of the paper is not available; inside the ball nothing changes.
* `LocalHyp N L`: the assumptions on the nonlinearity (continuity, `N(s, 0) = 0`, the Lipschitz
  bound with constant `L` with respect to `|w₊| + |w₋|` on the unit ball, for each component).
* `PhiOp`: the operator (5.8) in the weighted variable `W = e^{-t/2} w` on bounded continuous
  functions; `norm_PhiOp_le`: `‖Φ(W)‖ ≤ |q_*| + (10/3) L ‖W‖`; `dist_PhiOp_le`: the contraction
  `‖Φ(W) - Φ(W')‖ ≤ (20/3) L ‖W - W'‖` (the cut-off doubles the paper's constant `(10/3) L`).
* `lemma_5_2_item1`: **Lemma 5.2, item 1**: for `L ≤ 1/20` and `|q_*| ≤ 1/2` the equations (5.8)
  have a continuous solution with `|w₊(t)| + |w₋(t)| ≤ (3/2)|q_*| e^{t/2}`, unique among the
  continuous solutions with `|w₊(t)| + |w₋(t)| ≤ e^{t/2}` (the ball `‖w‖_* ≤ 2q₁`, `q₁ ≤ 1/2`).
* `localEq_hasDerivAt`, `localEq_q0`: **the equations (5.8) give system (5.6)**: a solution is
  differentiable with `w₋' = -w₋ + N₋`, `w₊' = w₊ + N₊`, and `w₊(0) + w₋(0) = q_*`.
* `localEq_shift`: **the shift of item 3**: `s ↦ w(t₀ + s)` solves (5.8) with the nonlinearity
  `N(t₀ + s, ·)` and the initial value `q(t₀)`.
* `norm_cos_le_exp`, `norm_sin_le_exp`, `norm_cos_sub_one_le`, `norm_sin_sub_sin_le`,
  `norm_cos_sub_cos_le`, `norm_sin_sub_id_sub_le`: bounds of the complex sine and cosine on a disc.
* `LocalHypR`, `localHyp_Nscale`, `localEq_smul`, `lemma_5_2_item1_radius`: item 1 on the ball of
  radius `r` (the paper's `2q₁`), by the scaling `w = r w̃`.
* `Nconc`, `NqC`, `NvC`: **the nonlinearity of system (5.6)**, `N_q = ϖ sin q`,
  `N_v = (sin q - q) + V sin q - ϖ cos q (v + ϖ sin q)`, `N_± = (N_q ± N_v)/2`;
  `localHypR_Nconc`: its Lipschitz constant on the ball of radius `r ≤ 1` is `2r² + 2v₀ + 9ϖ₀`;
  `lemma_5_2_item1_system`: **item 1 for system (5.6)**.
* `lemma_5_2_item3`: **item 3 (backward invariance)** for a family of nonlinearities in which the
  shift of time is the shift of the phases: the shifted solution is the solution for the phases
  `α + ωt₀` and the initial value `q(t₀)`.
Item 2 (analyticity in all arguments) is in `LocalAnalytic.lean`; item 4 (agreement with the graph
of (E1)) is the next step.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

/-- `∫_{-∞}^t e^{-(t-s)} e^{s/2} ds = (2/3) e^{t/2}`. -/
theorem integral_kernel_minus (t : ℝ) :
    ∫ s in Iic t, Real.exp (-(t - s)) * Real.exp (s / 2) = 2 / 3 * Real.exp (t / 2) := by
  have e : ∀ s : ℝ, Real.exp (-(t - s)) * Real.exp (s / 2)
      = Real.exp (-t) * Real.exp (3 / 2 * s) := fun s => by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_Iic (by norm_num), ← mul_div_assoc,
    ← Real.exp_add]
  rw [show -t + 3 / 2 * t = t / 2 by ring]
  ring

theorem integrableOn_kernel_minus (t : ℝ) :
    IntegrableOn (fun s => Real.exp (-(t - s)) * Real.exp (s / 2)) (Iic t) := by
  have e : (fun s : ℝ => Real.exp (-(t - s)) * Real.exp (s / 2))
      = fun s => Real.exp (-t) * Real.exp (3 / 2 * s) := by
    funext s
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e]
  exact (integrableOn_exp_mul_Iic (by norm_num) t).const_mul _

/-- **The bound of the stable kernel**: if `|N(s)| ≤ N̄ e^{s/2}` for `s ≤ t`, then
`|∫_{-∞}^t e^{-(t-s)} N(s) ds| ≤ (2/3) N̄ e^{t/2}`. -/
theorem kernel_minus_bound {g : ℝ → ℂ} {t Nb : ℝ}
    (hg : ∀ s ≤ t, ‖g s‖ ≤ Nb * Real.exp (s / 2)) :
    ‖∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) * g s‖ ≤ 2 / 3 * Nb * Real.exp (t / 2) := by
  have hb : IntegrableOn (fun s => Nb * (Real.exp (-(t - s)) * Real.exp (s / 2))) (Iic t) :=
    (integrableOn_kernel_minus t).const_mul Nb
  refine (norm_integral_le_of_norm_le hb ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(t - s)) * ‖g s‖ ≤ Real.exp (-(t - s)) * (Nb * Real.exp (s / 2)) := by
          gcongr
          exact hg s hs
      _ = Nb * (Real.exp (-(t - s)) * Real.exp (s / 2)) := by ring
  · rw [integral_const_mul, integral_kernel_minus]
    ring

/-- `∫_t^0 e^{t-s} e^{s/2} ds = 2 (e^{t/2} - e^t)` for `t ≤ 0`. -/
theorem integral_kernel_plus {t : ℝ} (ht : t ≤ 0) :
    ∫ s in Ioc t 0, Real.exp (t - s) * Real.exp (s / 2) = 2 * (Real.exp (t / 2) - Real.exp t) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hderiv : ∀ s ∈ uIcc t 0, HasDerivAt (fun s => -2 * Real.exp (t - s / 2))
      (Real.exp (t - s) * Real.exp (s / 2)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => t - s / 2) (-(1 / 2)) s := by
      simpa using ((hasDerivAt_id s).div_const 2).const_sub t
    have h2 := (h1.exp).const_mul (-2)
    convert h2 using 1
    rw [← Real.exp_add]
    ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · rw [show t - (0 : ℝ) / 2 = t by ring, show t - t / 2 = t / 2 by ring]
    ring
  · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (t - s) * Real.exp (s / 2)
      ).intervalIntegrable _ _

/-- **The bound of the unstable kernel**: if `|N(s)| ≤ N̄ e^{s/2}` for `t < s ≤ 0`, then
`|∫_t^0 e^{t-s} N(s) ds| ≤ 2 N̄ e^{t/2}`. -/
theorem kernel_plus_bound {g : ℝ → ℂ} {t Nb : ℝ} (ht : t ≤ 0) (hNb : 0 ≤ Nb)
    (hg : ∀ s ∈ Ioc t 0, ‖g s‖ ≤ Nb * Real.exp (s / 2)) :
    ‖∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * g s‖ ≤ 2 * Nb * Real.exp (t / 2) := by
  have hb : IntegrableOn (fun s => Nb * (Real.exp (t - s) * Real.exp (s / 2))) (Ioc t 0) :=
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (t - s) * Real.exp (s / 2)
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul Nb
  refine (norm_integral_le_of_norm_le hb ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (t - s) * ‖g s‖ ≤ Real.exp (t - s) * (Nb * Real.exp (s / 2)) := by
          gcongr
          exact hg s hs
      _ = Nb * (Real.exp (t - s) * Real.exp (s / 2)) := by ring
  · rw [integral_const_mul, integral_kernel_plus ht]
    have := Real.exp_pos t
    nlinarith

/-! ## The radial retraction onto the unit ball -/

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto the closed unit ball: `R(x) = x / max(1, |x|)`. -/
def retr1 (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem retr1_of_norm_le {x : E} (hx : ‖x‖ ≤ 1) : retr1 x = x := by
  simp [retr1, max_eq_left hx]

theorem norm_retr1_le_one (x : E) : ‖retr1 x‖ ≤ 1 := by
  have hm : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
  rw [retr1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

theorem norm_retr1_le (x : E) : ‖retr1 x‖ ≤ ‖x‖ := by
  have hm : 1 ≤ max 1 ‖x‖ := le_max_left _ _
  rw [retr1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  calc (max 1 ‖x‖)⁻¹ * ‖x‖ ≤ 1 * ‖x‖ := by
        gcongr
        exact inv_le_one_of_one_le₀ hm
    _ = ‖x‖ := one_mul _

@[simp] theorem retr1_zero : retr1 (0 : E) = 0 := by simp [retr1]

/-- The radial retraction onto the unit ball is `2`-Lipschitz. -/
theorem retr1_lip (x y : E) : ‖retr1 x - retr1 y‖ ≤ 2 * ‖x - y‖ := by
  set mx := max 1 ‖x‖ with hmx
  set my := max 1 ‖y‖ with hmy
  have hmx0 : 0 < mx := lt_max_of_lt_left one_pos
  have hmy0 : 0 < my := lt_max_of_lt_left one_pos
  have hsx : mx⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have heq : retr1 x - retr1 y = mx⁻¹ • (x - y) + (mx⁻¹ - my⁻¹) • y := by
    simp only [retr1, ← hmx, ← hmy, smul_sub, sub_smul]
    abel
  rw [heq]
  have h1 : ‖mx⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmx0.le)]
    calc mx⁻¹ * ‖x - y‖ ≤ 1 * ‖x - y‖ := by gcongr
      _ = ‖x - y‖ := one_mul _
  have h2 : ‖(mx⁻¹ - my⁻¹) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hy : ‖y‖ ≤ my := le_max_right _ _
    have hdiff : mx⁻¹ - my⁻¹ = (my - mx) / (mx * my) := by
      field_simp
    have hmm : |my - mx| ≤ |‖y‖ - ‖x‖| := by
      have := abs_max_sub_max_le_abs ‖y‖ ‖x‖ 1
      rwa [max_comm ‖y‖, max_comm ‖x‖] at this
    have hn : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le x y
    rw [hdiff, abs_div, abs_of_pos (mul_pos hmx0 hmy0)]
    calc |my - mx| / (mx * my) * ‖y‖ ≤ |my - mx| / (mx * my) * my := by gcongr
      _ = |my - mx| / mx := by field_simp
      _ ≤ |my - mx| / 1 := by
          gcongr
          exact le_max_left _ _
      _ ≤ ‖x - y‖ := by rw [div_one]; linarith
  calc ‖mx⁻¹ • (x - y) + (mx⁻¹ - my⁻¹) • y‖
      ≤ ‖mx⁻¹ • (x - y)‖ + ‖(mx⁻¹ - my⁻¹) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
    _ = 2 * ‖x - y‖ := by ring

theorem continuous_retr1 : Continuous (retr1 : E → E) := by
  have h : Continuous fun x : E => max 1 ‖x‖ := continuous_const.max continuous_norm
  exact (h.inv₀ fun x => (lt_max_of_lt_left one_pos).ne').smul continuous_id

end Retraction

/-! ## The operator (5.8) -/

/-- `ℂ²` with the norm `|w₊| + |w₋|`. -/
abbrev C2 := WithLp 1 (ℂ × ℂ)

theorem norm_C2 (x : C2) : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ := WithLp.prod_norm_eq_of_L1 x

theorem norm_fst_le_C2 (x : C2) : ‖x.fst‖ ≤ ‖x‖ := by
  rw [norm_C2]
  linarith [norm_nonneg x.snd]

theorem norm_snd_le_C2 (x : C2) : ‖x.snd‖ ≤ ‖x‖ := by
  rw [norm_C2]
  linarith [norm_nonneg x.fst]

/-- **The assumptions on the nonlinearity** `N = (N₊, N₋)` of system (5.6) in the proof of
Lemma 5.2: continuity, `N(s, 0) = 0`, and the Lipschitz bound with constant `L` with respect to
`|w₊| + |w₋|` on the unit ball, for each component. -/
structure LocalHyp (N : ℝ → C2 → C2) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  cont : Continuous (Function.uncurry N)
  zero : ∀ s, N s 0 = 0
  lip_fst : ∀ s (x y : C2), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(N s x).fst - (N s y).fst‖ ≤ L * ‖x - y‖
  lip_snd : ∀ s (x y : C2), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(N s x).snd - (N s y).snd‖ ≤ L * ‖x - y‖

section Operator

variable (N : ℝ → C2 → C2) (qst : ℂ)

/-- The weighted function `w(s) = e^{s/2} W(s)`. -/
def wOf (W : ℝ →ᵇ C2) (s : ℝ) : C2 := Real.exp (s / 2) • W s

/-- The cut-off nonlinearity along `w`: `N(s, R(w(s)))`. -/
def Nalong (W : ℝ →ᵇ C2) (s : ℝ) : C2 := N s (retr1 (wOf W s))

/-- `w̃₋(t) = ∫_{-∞}^t e^{-(t-s)} N₋(s) ds`. -/
def wMinus (W : ℝ →ᵇ C2) (t : ℝ) : ℂ :=
  ∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) * (Nalong N W s).snd

/-- `w̃₊(t) = e^t (q_* - w̃₋(0)) - ∫_t^0 e^{t-s} N₊(s) ds`. -/
def wPlus (W : ℝ →ᵇ C2) (t : ℝ) : ℂ :=
  (Real.exp t : ℂ) * (qst - wMinus N W 0)
    - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (Nalong N W s).fst

variable {N} {L : ℝ}

theorem norm_wOf (W : ℝ →ᵇ C2) (s : ℝ) : ‖wOf W s‖ ≤ Real.exp (s / 2) * ‖W‖ := by
  rw [wOf, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  exact W.norm_coe_le_norm s

theorem continuous_wOf (W : ℝ →ᵇ C2) : Continuous (wOf W) :=
  (Real.continuous_exp.comp (continuous_id.div_const 2)).smul W.continuous

theorem continuous_Nalong (hN : LocalHyp N L) (W : ℝ →ᵇ C2) : Continuous (Nalong N W) :=
  hN.cont.comp (continuous_id.prodMk (continuous_retr1.comp (continuous_wOf W)))

theorem norm_Nalong_fst (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (s : ℝ) :
    ‖(Nalong N W s).fst‖ ≤ L * ‖W‖ * Real.exp (s / 2) := by
  have h := hN.lip_fst s (retr1 (wOf W s)) 0 (norm_retr1_le_one _) (by simp)
  rw [hN.zero s] at h
  simp only [WithLp.zero_fst, sub_zero] at h
  calc ‖(Nalong N W s).fst‖ ≤ L * ‖retr1 (wOf W s)‖ := h
    _ ≤ L * (Real.exp (s / 2) * ‖W‖) :=
        mul_le_mul_of_nonneg_left ((norm_retr1_le _).trans (norm_wOf W s)) hN.nonneg
    _ = L * ‖W‖ * Real.exp (s / 2) := by ring

theorem norm_Nalong_snd (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (s : ℝ) :
    ‖(Nalong N W s).snd‖ ≤ L * ‖W‖ * Real.exp (s / 2) := by
  have h := hN.lip_snd s (retr1 (wOf W s)) 0 (norm_retr1_le_one _) (by simp)
  rw [hN.zero s] at h
  simp only [WithLp.zero_snd, sub_zero] at h
  calc ‖(Nalong N W s).snd‖ ≤ L * ‖retr1 (wOf W s)‖ := h
    _ ≤ L * (Real.exp (s / 2) * ‖W‖) :=
        mul_le_mul_of_nonneg_left ((norm_retr1_le _).trans (norm_wOf W s)) hN.nonneg
    _ = L * ‖W‖ * Real.exp (s / 2) := by ring

/-- The difference of the cut-off nonlinearities along two functions. -/
theorem norm_Nalong_sub_fst (hN : LocalHyp N L) (W W' : ℝ →ᵇ C2) (s : ℝ) :
    ‖(Nalong N W s).fst - (Nalong N W' s).fst‖ ≤ 2 * L * ‖W - W'‖ * Real.exp (s / 2) := by
  have h := hN.lip_fst s (retr1 (wOf W s)) (retr1 (wOf W' s)) (norm_retr1_le_one _)
    (norm_retr1_le_one _)
  have h2 : ‖wOf W s - wOf W' s‖ ≤ Real.exp (s / 2) * ‖W - W'‖ := by
    rw [wOf, wOf, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (W - W').norm_coe_le_norm s
  calc ‖(Nalong N W s).fst - (Nalong N W' s).fst‖
      ≤ L * ‖retr1 (wOf W s) - retr1 (wOf W' s)‖ := h
    _ ≤ L * (2 * (Real.exp (s / 2) * ‖W - W'‖)) :=
        mul_le_mul_of_nonneg_left ((retr1_lip _ _).trans (by linarith)) hN.nonneg
    _ = 2 * L * ‖W - W'‖ * Real.exp (s / 2) := by ring

theorem norm_Nalong_sub_snd (hN : LocalHyp N L) (W W' : ℝ →ᵇ C2) (s : ℝ) :
    ‖(Nalong N W s).snd - (Nalong N W' s).snd‖ ≤ 2 * L * ‖W - W'‖ * Real.exp (s / 2) := by
  have h := hN.lip_snd s (retr1 (wOf W s)) (retr1 (wOf W' s)) (norm_retr1_le_one _)
    (norm_retr1_le_one _)
  have h2 : ‖wOf W s - wOf W' s‖ ≤ Real.exp (s / 2) * ‖W - W'‖ := by
    rw [wOf, wOf, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (W - W').norm_coe_le_norm s
  calc ‖(Nalong N W s).snd - (Nalong N W' s).snd‖
      ≤ L * ‖retr1 (wOf W s) - retr1 (wOf W' s)‖ := h
    _ ≤ L * (2 * (Real.exp (s / 2) * ‖W - W'‖)) :=
        mul_le_mul_of_nonneg_left ((retr1_lip _ _).trans (by linarith)) hN.nonneg
    _ = 2 * L * ‖W - W'‖ * Real.exp (s / 2) := by ring

/-- The integrand of `w̃₋` is integrable on `(-∞, t]`. -/
theorem integrableOn_wMinus_integrand (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (t : ℝ) :
    IntegrableOn (fun s => (Real.exp (-(t - s)) : ℂ) * (Nalong N W s).snd) (Iic t) := by
  have hb : IntegrableOn (fun s => L * ‖W‖ * (Real.exp (-(t - s)) * Real.exp (s / 2))) (Iic t) :=
    (integrableOn_kernel_minus t).const_mul _
  refine hb.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.sub continuous_id).neg)).mul
      ((WithLp.continuous_snd _ _ _).comp (continuous_Nalong hN W))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(t - s)) * ‖(Nalong N W s).snd‖
        ≤ Real.exp (-(t - s)) * (L * ‖W‖ * Real.exp (s / 2)) := by
          gcongr
          exact norm_Nalong_snd hN W s
      _ = L * ‖W‖ * (Real.exp (-(t - s)) * Real.exp (s / 2)) := by ring

/-- The bound `|w̃₋(t)| ≤ (2/3) L ‖W‖ e^{t/2}`. -/
theorem norm_wMinus_le (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (t : ℝ) :
    ‖wMinus N W t‖ ≤ 2 / 3 * (L * ‖W‖) * Real.exp (t / 2) :=
  kernel_minus_bound fun s _ => norm_Nalong_snd hN W s

/-- The bound `|∫_t^0 e^{t-s} N₊(s) ds| ≤ 2 L ‖W‖ e^{t/2}`. -/
theorem norm_wPlus_integral_le (hN : LocalHyp N L) (W : ℝ →ᵇ C2) {t : ℝ} (ht : t ≤ 0) :
    ‖∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (Nalong N W s).fst‖
      ≤ 2 * (L * ‖W‖) * Real.exp (t / 2) :=
  kernel_plus_bound ht (mul_nonneg hN.nonneg (norm_nonneg _)) fun s _ => norm_Nalong_fst hN W s

/-- The bound `|w̃₊(t)| ≤ (|q_*| + (8/3) L ‖W‖) e^{t/2}` for `t ≤ 0`. -/
theorem norm_wPlus_le (hN : LocalHyp N L) (W : ℝ →ᵇ C2) {t : ℝ} (ht : t ≤ 0) :
    ‖wPlus N qst W t‖ ≤ (‖qst‖ + 8 / 3 * (L * ‖W‖)) * Real.exp (t / 2) := by
  have h0 := norm_wMinus_le hN W 0
  have h1 := norm_wPlus_integral_le hN W ht
  have hLW : 0 ≤ L * ‖W‖ := mul_nonneg hN.nonneg (norm_nonneg _)
  have het : Real.exp t ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
  have he0 : Real.exp ((0 : ℝ) / 2) = 1 := by simp
  rw [he0, mul_one] at h0
  calc ‖wPlus N qst W t‖
      ≤ ‖(Real.exp t : ℂ) * (qst - wMinus N W 0)‖
        + ‖∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (Nalong N W s).fst‖ := norm_sub_le _ _
    _ ≤ Real.exp t * (‖qst‖ + 2 / 3 * (L * ‖W‖)) + 2 * (L * ‖W‖) * Real.exp (t / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        exact (norm_sub_le _ _).trans (by linarith)
    _ ≤ Real.exp (t / 2) * (‖qst‖ + 2 / 3 * (L * ‖W‖)) + 2 * (L * ‖W‖) * Real.exp (t / 2) := by
        gcongr
    _ = (‖qst‖ + 8 / 3 * (L * ‖W‖)) * Real.exp (t / 2) := by ring

/-- The weighted integrand `e^s N₋(s)` is integrable on every half-line `(-∞, c]`. -/
theorem integrableOn_exp_Nalong_snd (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (c : ℝ) :
    IntegrableOn (fun s => (Real.exp s : ℂ) * (Nalong N W s).snd) (Iic c) := by
  have hb : IntegrableOn (fun s => L * ‖W‖ * Real.exp (3 / 2 * s)) (Iic c) :=
    (integrableOn_exp_mul_Iic (by norm_num) c).const_mul _
  refine hb.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp Real.continuous_exp).mul
      ((WithLp.continuous_snd _ _ _).comp (continuous_Nalong hN W))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp s * ‖(Nalong N W s).snd‖ ≤ Real.exp s * (L * ‖W‖ * Real.exp (s / 2)) := by
          gcongr
          exact norm_Nalong_snd hN W s
      _ = L * ‖W‖ * Real.exp (3 / 2 * s) := by
          rw [show 3 / 2 * s = s + s / 2 by ring, Real.exp_add]
          ring

/-- `w̃₋(t) = e^{-t} (∫_{-∞}^0 e^s N₋ + ∫_0^t e^s N₋)`. -/
theorem wMinus_eq (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (t : ℝ) :
    wMinus N W t = (Real.exp (-t) : ℂ) *
      ((∫ s in Iic (0 : ℝ), (Real.exp s : ℂ) * (Nalong N W s).snd)
        + ∫ s in (0 : ℝ)..t, (Real.exp s : ℂ) * (Nalong N W s).snd) := by
  have h1 : wMinus N W t
      = (Real.exp (-t) : ℂ) * ∫ s in Iic t, (Real.exp s : ℂ) * (Nalong N W s).snd := by
    rw [wMinus, ← integral_const_mul]
    congr 1
    funext s
    rw [show -(t - s) = -t + s by ring, Real.exp_add]
    push_cast
    ring
  have h2 := intervalIntegral.integral_Iic_sub_Iic (integrableOn_exp_Nalong_snd hN W 0)
    (integrableOn_exp_Nalong_snd hN W t)
  rw [h1, ← h2]
  ring

theorem continuous_wMinus (hN : LocalHyp N L) (W : ℝ →ᵇ C2) : Continuous (wMinus N W) := by
  have hc : Continuous fun s : ℝ => (Real.exp s : ℂ) * (Nalong N W s).snd :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).mul
      ((WithLp.continuous_snd _ _ _).comp (continuous_Nalong hN W))
  have hp := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hc.intervalIntegrable a b) 0
  have e : wMinus N W = fun t => (Real.exp (-t) : ℂ) *
      ((∫ s in Iic (0 : ℝ), (Real.exp s : ℂ) * (Nalong N W s).snd)
        + ∫ s in (0 : ℝ)..t, (Real.exp s : ℂ) * (Nalong N W s).snd) :=
    funext (wMinus_eq hN W)
  rw [e]
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul
    (continuous_const.add hp)

/-- For `t ≤ 0`: `∫_t^0 e^{t-s} N₊(s) ds = e^t ∫_t^0 e^{-s} N₊(s) ds`. -/
theorem wPlus_integral_eq (W : ℝ →ᵇ C2) {t : ℝ} (ht : t ≤ 0) :
    ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (Nalong N W s).fst
      = (Real.exp t : ℂ) * ∫ s in t..0, (Real.exp (-s) : ℂ) * (Nalong N W s).fst := by
  rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
  congr 1
  funext s
  rw [show t - s = t + -s by ring, Real.exp_add]
  push_cast
  ring

theorem continuous_wPlus_clamp (hN : LocalHyp N L) (W : ℝ →ᵇ C2) :
    Continuous fun t : ℝ => wPlus N qst W (min t 0) := by
  have hc : Continuous fun s : ℝ => (Real.exp (-s) : ℂ) * (Nalong N W s).fst :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul
      ((WithLp.continuous_fst _ _ _).comp (continuous_Nalong hN W))
  have hp := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hc.intervalIntegrable a b) 0
  have hmin : Continuous fun t : ℝ => min t 0 := continuous_id.min continuous_const
  have e : (fun t : ℝ => wPlus N qst W (min t 0)) = fun t =>
      (Real.exp (min t 0) : ℂ) * (qst - wMinus N W 0)
        - (Real.exp (min t 0) : ℂ) *
          -∫ s in (0 : ℝ)..(min t 0), (Real.exp (-s) : ℂ) * (Nalong N W s).fst := by
    funext t
    rw [wPlus, wPlus_integral_eq W (min_le_right t 0), intervalIntegral.integral_symm]
  rw [e]
  have hE : Continuous fun t : ℝ => (Real.exp (min t 0) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hmin)
  exact (hE.mul continuous_const).sub (hE.mul (hp.comp hmin).neg)

variable (N) in
/-- The pointwise value of the operator (5.8) in the weighted variable. -/
def phiVal (W : ℝ →ᵇ C2) (t : ℝ) : C2 :=
  WithLp.toLp 1 ((Real.exp (-(min t 0) / 2) : ℂ) * wPlus N qst W (min t 0),
    (Real.exp (-(min t 0) / 2) : ℂ) * wMinus N W (min t 0))

theorem continuous_phiVal (hN : LocalHyp N L) (W : ℝ →ᵇ C2) : Continuous (phiVal N qst W) := by
  have hmin : Continuous fun t : ℝ => min t 0 := continuous_id.min continuous_const
  have hE : Continuous fun t : ℝ => (Real.exp (-(min t 0) / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hmin.neg.div_const 2))
  exact (WithLp.prod_continuous_toLp _ _ _).comp
    ((hE.mul (continuous_wPlus_clamp qst hN W)).prodMk
      (hE.mul ((continuous_wMinus hN W).comp hmin)))

theorem norm_phiVal_le (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (t : ℝ) :
    ‖phiVal N qst W t‖ ≤ ‖qst‖ + 10 / 3 * (L * ‖W‖) := by
  set t' := min t 0 with ht'
  have ht0 : t' ≤ 0 := min_le_right t 0
  have hp := norm_wPlus_le qst hN W ht0
  have hm := norm_wMinus_le hN W t'
  have he : Real.exp (-t' / 2) * Real.exp (t' / 2) = 1 := by
    rw [← Real.exp_add, show -t' / 2 + t' / 2 = 0 by ring, Real.exp_zero]
  have he0 : 0 ≤ Real.exp (-t' / 2) := (Real.exp_pos _).le
  rw [phiVal, norm_C2, ← ht']
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg he0]
  calc Real.exp (-t' / 2) * ‖wPlus N qst W t'‖ + Real.exp (-t' / 2) * ‖wMinus N W t'‖
      ≤ Real.exp (-t' / 2) * ((‖qst‖ + 8 / 3 * (L * ‖W‖)) * Real.exp (t' / 2))
        + Real.exp (-t' / 2) * (2 / 3 * (L * ‖W‖) * Real.exp (t' / 2)) := by
        gcongr
    _ = (‖qst‖ + 8 / 3 * (L * ‖W‖)) * (Real.exp (-t' / 2) * Real.exp (t' / 2))
        + 2 / 3 * (L * ‖W‖) * (Real.exp (-t' / 2) * Real.exp (t' / 2)) := by ring
    _ = ‖qst‖ + 10 / 3 * (L * ‖W‖) := by rw [he]; ring

variable (N) in
/-- **The operator (5.8)** in the weighted variable `W(t) = e^{-t/2} w(t)`, as a map of the space
of bounded continuous functions (the value at `t > 0` is the value at `0`). -/
def PhiOp (hN : LocalHyp N L) (W : ℝ →ᵇ C2) : ℝ →ᵇ C2 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (phiVal N qst W) (continuous_phiVal qst hN W)
    (‖qst‖ + 10 / 3 * (L * ‖W‖)) (norm_phiVal_le qst hN W)

@[simp] theorem PhiOp_apply (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (t : ℝ) :
    PhiOp N qst hN W t = phiVal N qst W t := rfl

theorem norm_PhiOp_le (hN : LocalHyp N L) (W : ℝ →ᵇ C2) :
    ‖PhiOp N qst hN W‖ ≤ ‖qst‖ + 10 / 3 * (L * ‖W‖) :=
  (BoundedContinuousFunction.norm_le (by
    have := mul_nonneg hN.nonneg (norm_nonneg W)
    positivity)).mpr fun t => norm_phiVal_le qst hN W t

/-- The difference `w̃₋(W) - w̃₋(W')` is bounded by `(2/3) 2L ‖W - W'‖ e^{t/2}`. -/
theorem norm_wMinus_sub_le (hN : LocalHyp N L) (W W' : ℝ →ᵇ C2) (t : ℝ) :
    ‖wMinus N W t - wMinus N W' t‖ ≤ 2 / 3 * (2 * L * ‖W - W'‖) * Real.exp (t / 2) := by
  have e : wMinus N W t - wMinus N W' t = ∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) *
      ((Nalong N W s).snd - (Nalong N W' s).snd) := by
    rw [wMinus, wMinus, ← integral_sub (integrableOn_wMinus_integrand hN W t)
      (integrableOn_wMinus_integrand hN W' t)]
    congr 1
    funext s
    ring
  rw [e]
  exact kernel_minus_bound fun s _ => norm_Nalong_sub_snd hN W W' s

theorem integrableOn_wPlus_integrand (hN : LocalHyp N L) (W : ℝ →ᵇ C2) (t : ℝ) :
    IntegrableOn (fun s => (Real.exp (t - s) : ℂ) * (Nalong N W s).fst) (Ioc t 0) := by
  have hc : Continuous fun s : ℝ => (Real.exp (t - s) : ℂ) * (Nalong N W s).fst :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.sub
      continuous_id))).mul ((WithLp.continuous_fst _ _ _).comp (continuous_Nalong hN W))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The difference `w̃₊(W) - w̃₊(W')` is bounded by `(8/3) 2L ‖W - W'‖ e^{t/2}` for `t ≤ 0`. -/
theorem norm_wPlus_sub_le (hN : LocalHyp N L) (W W' : ℝ →ᵇ C2) {t : ℝ} (ht : t ≤ 0) :
    ‖wPlus N qst W t - wPlus N qst W' t‖
      ≤ 8 / 3 * (2 * L * ‖W - W'‖) * Real.exp (t / 2) := by
  have hK : 0 ≤ 2 * L * ‖W - W'‖ := by
    have := hN.nonneg
    positivity
  have e : wPlus N qst W t - wPlus N qst W' t
      = -((Real.exp t : ℂ) * (wMinus N W 0 - wMinus N W' 0))
        - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
          ((Nalong N W s).fst - (Nalong N W' s).fst) := by
    rw [wPlus, wPlus]
    have hi := integral_sub (integrableOn_wPlus_integrand hN W t)
      (integrableOn_wPlus_integrand hN W' t)
    have e2 : ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
        ((Nalong N W s).fst - (Nalong N W' s).fst)
        = ∫ s in Ioc t 0, ((Real.exp (t - s) : ℂ) * (Nalong N W s).fst
          - (Real.exp (t - s) : ℂ) * (Nalong N W' s).fst) := by
      congr 1
      funext s
      ring
    rw [e2, hi]
    ring
  have h0 := norm_wMinus_sub_le hN W W' 0
  have he0 : Real.exp ((0 : ℝ) / 2) = 1 := by simp
  rw [he0, mul_one] at h0
  have h1 : ‖∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) *
      ((Nalong N W s).fst - (Nalong N W' s).fst)‖ ≤ 2 * (2 * L * ‖W - W'‖) * Real.exp (t / 2) :=
    kernel_plus_bound ht hK fun s _ => norm_Nalong_sub_fst hN W W' s
  have het : Real.exp t ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
  rw [e]
  calc ‖-((Real.exp t : ℂ) * (wMinus N W 0 - wMinus N W' 0))
        - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * ((Nalong N W s).fst - (Nalong N W' s).fst)‖
      ≤ Real.exp t * (2 / 3 * (2 * L * ‖W - W'‖)) + 2 * (2 * L * ‖W - W'‖) * Real.exp (t / 2) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ h1)
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
    _ ≤ Real.exp (t / 2) * (2 / 3 * (2 * L * ‖W - W'‖))
        + 2 * (2 * L * ‖W - W'‖) * Real.exp (t / 2) := by gcongr
    _ = 8 / 3 * (2 * L * ‖W - W'‖) * Real.exp (t / 2) := by ring

/-- **The contraction**: `‖Φ(W) - Φ(W')‖ ≤ (20/3) L ‖W - W'‖`. -/
theorem dist_PhiOp_le (hN : LocalHyp N L) (W W' : ℝ →ᵇ C2) :
    dist (PhiOp N qst hN W) (PhiOp N qst hN W') ≤ 20 / 3 * L * dist W W' := by
  have hK : 0 ≤ 20 / 3 * L * dist W W' := by
    have := hN.nonneg
    positivity
  refine (BoundedContinuousFunction.dist_le hK).mpr fun t => ?_
  set t' := min t 0 with ht'
  have ht0 : t' ≤ 0 := min_le_right t 0
  have hp := norm_wPlus_sub_le qst hN W W' ht0
  have hm := norm_wMinus_sub_le hN W W' t'
  have he : Real.exp (-t' / 2) * Real.exp (t' / 2) = 1 := by
    rw [← Real.exp_add, show -t' / 2 + t' / 2 = 0 by ring, Real.exp_zero]
  have he0 : 0 ≤ Real.exp (-t' / 2) := (Real.exp_pos _).le
  rw [dist_eq_norm, PhiOp_apply, PhiOp_apply, phiVal, phiVal, ← ht', norm_C2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg he0]
  rw [dist_eq_norm]
  calc Real.exp (-t' / 2) * ‖wPlus N qst W t' - wPlus N qst W' t'‖
        + Real.exp (-t' / 2) * ‖wMinus N W t' - wMinus N W' t'‖
      ≤ Real.exp (-t' / 2) * (8 / 3 * (2 * L * ‖W - W'‖) * Real.exp (t' / 2))
        + Real.exp (-t' / 2) * (2 / 3 * (2 * L * ‖W - W'‖) * Real.exp (t' / 2)) := by
        gcongr
    _ = 20 / 3 * L * ‖W - W'‖ * (Real.exp (-t' / 2) * Real.exp (t' / 2)) := by ring
    _ = 20 / 3 * L * ‖W - W'‖ := by rw [he, mul_one]

end Operator

theorem C2_ext {x y : C2} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  simp only [WithLp.fst, WithLp.snd] at h1 h2
  congr 1
  exact Prod.ext h1 h2

/-- The integral equations (5.8) for a function `w` on `(-∞, 0]`, at the time `t`. -/
def LocalEq (N : ℝ → C2 → C2) (qst : ℂ) (w : ℝ → C2) (t : ℝ) : Prop :=
  (w t).snd = ∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) * (N s (w s)).snd ∧
    (w t).fst = (Real.exp t : ℂ) * (qst - (w 0).snd)
      - ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (N s (w s)).fst

theorem real_smul_C2_fst (r : ℝ) (x : C2) : (r • x).fst = (r : ℂ) * x.fst := by
  rw [WithLp.smul_fst, Complex.real_smul]

theorem real_smul_C2_snd (r : ℝ) (x : C2) : (r • x).snd = (r : ℂ) * x.snd := by
  rw [WithLp.smul_snd, Complex.real_smul]

/-- The fixed-point identity of `Φ` read off at `t ≤ 0` in the original variable `w = e^{t/2} W`. -/
theorem wOf_fixed_fst {N : ℝ → C2 → C2} {L : ℝ} {qst : ℂ} (hN : LocalHyp N L)
    {W : ℝ →ᵇ C2} (hfix : PhiOp N qst hN W = W) {t : ℝ} (ht : t ≤ 0) :
    (wOf W t).fst = wPlus N qst W t := by
  have h := congrArg (fun F : ℝ →ᵇ C2 => F t) hfix
  simp only [PhiOp_apply, phiVal, min_eq_left ht] at h
  rw [wOf, real_smul_C2_fst, ← h, WithLp.toLp_fst, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem wOf_fixed_snd {N : ℝ → C2 → C2} {L : ℝ} {qst : ℂ} (hN : LocalHyp N L)
    {W : ℝ →ᵇ C2} (hfix : PhiOp N qst hN W = W) {t : ℝ} (ht : t ≤ 0) :
    (wOf W t).snd = wMinus N W t := by
  have h := congrArg (fun F : ℝ →ᵇ C2 => F t) hfix
  simp only [PhiOp_apply, phiVal, min_eq_left ht] at h
  rw [wOf, real_smul_C2_snd, ← h, WithLp.toLp_snd, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **Lemma 5.2, item 1** (the contraction): let the nonlinearity `N = (N₊, N₋)` satisfy the
assumptions `LocalHyp N L` with `L ≤ 1/20`, and let `|q_*| ≤ 1/2`. Then the integral equations
(5.8), `w₋(t) = ∫_{-∞}^t e^{-(t-s)} N₋(s, w(s)) ds`,
`w₊(t) = e^t (q_* - w₋(0)) - ∫_t^0 e^{t-s} N₊(s, w(s)) ds` for `t ≤ 0`, have a continuous solution
with `|w₊(t)| + |w₋(t)| ≤ (3/2) |q_*| e^{t/2}`, and it is the only continuous solution with
`|w₊(t)| + |w₋(t)| ≤ e^{t/2}` (the ball `‖w‖_* ≤ 2q₁` for `q₁ ≤ 1/2`). -/
theorem lemma_5_2_item1 {N : ℝ → C2 → C2} {L : ℝ} (hN : LocalHyp N L) (hL : L ≤ 1 / 20)
    {qst : ℂ} (hq : ‖qst‖ ≤ 1 / 2) :
    ∃ w : ℝ → C2, Continuous w ∧
      (∀ t ≤ 0, ‖w t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
      (∀ t ≤ 0, LocalEq N qst w t) ∧
      ∀ w' : ℝ → C2, ContinuousOn w' (Iic 0) → (∀ t ≤ 0, ‖w' t‖ ≤ Real.exp (t / 2)) →
        (∀ t ≤ 0, LocalEq N qst w' t) → ∀ t ≤ 0, w' t = w t := by
  have hL0 := hN.nonneg
  set T := PhiOp N qst hN with hT
  have hK0 : 0 ≤ 20 / 3 * L := by positivity
  have hC : ContractingWith ⟨20 / 3 * L, hK0⟩ T := by
    refine ⟨NNReal.coe_lt_coe.mp (by change 20 / 3 * L < ((1 : NNReal) : ℝ); norm_num; linarith),
      LipschitzWith.of_dist_le_mul fun W W' => ?_⟩
    exact dist_PhiOp_le qst hN W W'
  set W₀ := ContractingWith.fixedPoint T hC with hW₀
  have hfix : T W₀ = W₀ := ContractingWith.fixedPoint_isFixedPt (f := T) hC
  -- the norm of the fixed point
  have hnorm : ‖W₀‖ ≤ 3 / 2 * ‖qst‖ := by
    have h1 := norm_PhiOp_le qst hN W₀
    rw [← hT, hfix] at h1
    have h2 : 10 / 3 * (L * ‖W₀‖) ≤ 1 / 6 * ‖W₀‖ := by
      have := norm_nonneg W₀
      nlinarith
    linarith [norm_nonneg qst]
  -- the cut-off is not active along the fixed point
  have hsmall : ∀ s ≤ 0, ‖wOf W₀ s‖ ≤ 1 := by
    intro s hs
    have h1 := norm_wOf W₀ s
    have h2 : Real.exp (s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 3 / 2 * ‖qst‖ ≤ 3 / 4 := by linarith
    calc ‖wOf W₀ s‖ ≤ Real.exp (s / 2) * ‖W₀‖ := h1
      _ ≤ 1 * (3 / 4) := mul_le_mul h2 (by linarith) (norm_nonneg _) zero_le_one
      _ ≤ 1 := by norm_num
  have hcut : ∀ s ≤ 0, Nalong N W₀ s = N s (wOf W₀ s) := fun s hs => by
    rw [Nalong, retr1_of_norm_le (hsmall s hs)]
  refine ⟨wOf W₀, continuous_wOf W₀, fun t ht => ?_, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · calc ‖wOf W₀ t‖ ≤ Real.exp (t / 2) * ‖W₀‖ := norm_wOf W₀ t
      _ ≤ Real.exp (t / 2) * (3 / 2 * ‖qst‖) := by gcongr
      _ = 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by ring
  · rw [wOf_fixed_snd hN hfix ht, wMinus]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
    rw [hcut s ((Set.mem_Iic.mp hs).trans ht)]
  · rw [wOf_fixed_fst hN hfix ht, wPlus, wOf_fixed_snd hN hfix le_rfl]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hcut s hs.2]
  · -- uniqueness in the ball
    intro w' hw'c hw'b hw'eq
    have hmin : Continuous fun t : ℝ => min t 0 := continuous_id.min continuous_const
    have hmem : ∀ t : ℝ, min t 0 ∈ Iic (0 : ℝ) := fun t => min_le_right t 0
    have hc' : Continuous fun t : ℝ => Real.exp (-(min t 0) / 2) • w' (min t 0) :=
      (Real.continuous_exp.comp (hmin.neg.div_const 2)).smul (hw'c.comp_continuous hmin hmem)
    have hb' : ∀ t : ℝ, ‖Real.exp (-(min t 0) / 2) • w' (min t 0)‖ ≤ 1 := by
      intro t
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-(min t 0) / 2) * ‖w' (min t 0)‖
          ≤ Real.exp (-(min t 0) / 2) * Real.exp (min t 0 / 2) := by
            gcongr
            exact hw'b _ (hmem t)
        _ = 1 := by rw [← Real.exp_add, show -(min t 0) / 2 + min t 0 / 2 = 0 by ring,
            Real.exp_zero]
    set W' : ℝ →ᵇ C2 := BoundedContinuousFunction.ofNormedAddCommGroup _ hc' 1 hb' with hW'
    have hwOf : ∀ s ≤ 0, wOf W' s = w' s := by
      intro s hs
      rw [wOf, hW', BoundedContinuousFunction.coe_ofNormedAddCommGroup, min_eq_left hs,
        smul_smul, ← Real.exp_add, show s / 2 + -s / 2 = 0 by ring, Real.exp_zero, one_smul]
    have hcut' : ∀ s ≤ 0, Nalong N W' s = N s (w' s) := fun s hs => by
      rw [Nalong, hwOf s hs, retr1_of_norm_le ((hw'b s hs).trans
        (Real.exp_le_one_iff.mpr (by linarith)))]
    have hM : ∀ t ≤ 0, wMinus N W' t = (w' t).snd := by
      intro t ht
      rw [(hw'eq t ht).1, wMinus]
      refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
      rw [hcut' s ((Set.mem_Iic.mp hs).trans ht)]
    have hP : ∀ t ≤ 0, wPlus N qst W' t = (w' t).fst := by
      intro t ht
      rw [(hw'eq t ht).2, wPlus, hM 0 le_rfl]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [hcut' s hs.2]
    have hfix' : T W' = W' := by
      ext1 t
      rw [hT, PhiOp_apply, phiVal, hM _ (min_le_right t 0), hP _ (min_le_right t 0), hW',
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact C2_ext (by rw [WithLp.toLp_fst, real_smul_C2_fst]) (by rw [WithLp.toLp_snd,
        real_smul_C2_snd])
    have heq : W' = W₀ := ContractingWith.fixedPoint_unique (f := T) hC hfix'
    intro t ht
    rw [← hwOf t ht, heq]

/-- The bound `|N_±(s, w(s))| ≤ L |w(s)|` along a function with `|w(s)| ≤ 1`. -/
theorem norm_N_fst_le {N : ℝ → C2 → C2} {L : ℝ} (hN : LocalHyp N L) {x : C2} (s : ℝ)
    (hx : ‖x‖ ≤ 1) : ‖(N s x).fst‖ ≤ L * ‖x‖ := by
  have h := hN.lip_fst s x 0 hx (by simp)
  rwa [hN.zero s, WithLp.zero_fst, sub_zero, sub_zero] at h

theorem norm_N_snd_le {N : ℝ → C2 → C2} {L : ℝ} (hN : LocalHyp N L) {x : C2} (s : ℝ)
    (hx : ‖x‖ ≤ 1) : ‖(N s x).snd‖ ≤ L * ‖x‖ := by
  have h := hN.lip_snd s x 0 hx (by simp)
  rwa [hN.zero s, WithLp.zero_snd, sub_zero, sub_zero] at h

/-- **The equations (5.8) give `q(0) = q_*`**: `w₊(0) + w₋(0) = q_*`. -/
theorem localEq_q0 {N : ℝ → C2 → C2} {qst : ℂ} {w : ℝ → C2} (hw : LocalEq N qst w 0) :
    (w 0).fst + (w 0).snd = qst := by
  rw [hw.2]
  simp

/-- **The equations (5.8) give system (5.6)**: a continuous solution `w` of (5.8) on `(-∞, 0]` with
`|w(s)| ≤ e^{s/2}` satisfies `w₋' = -w₋ + N₋` and `w₊' = w₊ + N₊` at every `t < 0`. -/
theorem localEq_hasDerivAt {N : ℝ → C2 → C2} {L : ℝ} (hN : LocalHyp N L) {qst : ℂ}
    {w : ℝ → C2} (hwc : Continuous w) (hwb : ∀ s ≤ 0, ‖w s‖ ≤ Real.exp (s / 2))
    (hw : ∀ t ≤ 0, LocalEq N qst w t) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun t => (w t).snd) (-(w t).snd + (N t (w t)).snd) t ∧
      HasDerivAt (fun t => (w t).fst) ((w t).fst + (N t (w t)).fst) t := by
  have hw1 : ∀ s ≤ 0, ‖w s‖ ≤ 1 := fun s hs =>
    (hwb s hs).trans (Real.exp_le_one_iff.mpr (by linarith))
  have hNc : Continuous fun s => N s (w s) := hN.cont.comp (continuous_id.prodMk hwc)
  have hL := hN.nonneg
  -- the stable component
  set g : ℝ → ℂ := fun s => (Real.exp s : ℂ) * (N s (w s)).snd with hg
  have hgc : Continuous g := (Complex.continuous_ofReal.comp Real.continuous_exp).mul
    ((WithLp.continuous_snd _ _ _).comp hNc)
  have hgi : ∀ c ≤ (0 : ℝ), IntegrableOn g (Iic c) := by
    intro c hc
    have hb : IntegrableOn (fun s => L * Real.exp (3 / 2 * s)) (Iic c) :=
      (integrableOn_exp_mul_Iic (by norm_num) c).const_mul _
    refine hb.mono' hgc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs => ?_)
    have hs0 : s ≤ 0 := (Set.mem_Iic.mp hs).trans hc
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp s * ‖(N s (w s)).snd‖ ≤ Real.exp s * (L * ‖w s‖) := by
          gcongr
          exact norm_N_snd_le hN s (hw1 s hs0)
      _ ≤ Real.exp s * (L * Real.exp (s / 2)) := by
          gcongr
          exact hwb s hs0
      _ = L * Real.exp (3 / 2 * s) := by
          rw [show 3 / 2 * s = s + s / 2 by ring, Real.exp_add]
          ring
  have hsnd : ∀ u ≤ (0 : ℝ), (w u).snd
      = (Real.exp (-u) : ℂ) * ((∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s) := by
    intro u hu
    have h1 : (w u).snd = (Real.exp (-u) : ℂ) * ∫ s in Iic u, g s := by
      rw [(hw u hu).1, ← integral_const_mul]
      congr 1
      funext s
      rw [hg, show -(u - s) = -u + s by ring, Real.exp_add]
      push_cast
      ring
    rw [h1, ← intervalIntegral.integral_Iic_sub_Iic (hgi 0 le_rfl) (hgi u hu)]
    ring
  -- the unstable component
  set k : ℝ → ℂ := fun s => (Real.exp (-s) : ℂ) * (N s (w s)).fst with hk
  have hkc : Continuous k := (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp continuous_neg)).mul ((WithLp.continuous_fst _ _ _).comp hNc)
  have hfst : ∀ u ≤ (0 : ℝ), (w u).fst
      = (Real.exp u : ℂ) * (qst - (w 0).snd + ∫ s in (0 : ℝ)..u, k s) := by
    intro u hu
    have e1 : ∫ s in Ioc u 0, (Real.exp (u - s) : ℂ) * (N s (w s)).fst
        = (Real.exp u : ℂ) * ∫ s in Ioc u 0, k s := by
      rw [← integral_const_mul]
      congr 1
      funext s
      rw [hk, show u - s = u + -s by ring, Real.exp_add]
      push_cast
      ring
    have e2 : ∫ s in Ioc u 0, k s = -∫ s in (0 : ℝ)..u, k s := by
      rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_symm]
    rw [(hw u hu).2, e1, e2]
    ring
  have hev : ∀ᶠ u in 𝓝 t, u ≤ 0 := (eventually_lt_nhds ht).mono fun u hu => hu.le
  constructor
  · have hd : HasDerivAt (fun u => (Real.exp (-u) : ℂ) *
        ((∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s))
        (-(Real.exp (-t) : ℂ) * ((∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..t, g s)
          + (Real.exp (-t) : ℂ) * g t) t := by
      have h1 : HasDerivAt (fun u : ℝ => (Real.exp (-u) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
        have := ((hasDerivAt_neg t).exp).ofReal_comp
        simpa using this
      have h2 : HasDerivAt (fun u => (∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s)
          (g t) t := (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
      convert h1.mul h2 using 1
    have hcongr : (fun u => (w u).snd) =ᶠ[𝓝 t] fun u => (Real.exp (-u) : ℂ) *
        ((∫ s in Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..u, g s) :=
      hev.mono fun u hu => hsnd u hu
    refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have hE : (Real.exp (-t) : ℂ) * (Real.exp t : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [hsnd t ht.le, hg]
    linear_combination (N t (w t)).snd * hE
  · have hd : HasDerivAt (fun u => (Real.exp u : ℂ) * (qst - (w 0).snd + ∫ s in (0 : ℝ)..u, k s))
        ((Real.exp t : ℂ) * (qst - (w 0).snd + ∫ s in (0 : ℝ)..t, k s)
          + (Real.exp t : ℂ) * k t) t := by
      have h1 : HasDerivAt (fun u : ℝ => (Real.exp u : ℂ)) (Real.exp t : ℂ) t := by
        have := (Real.hasDerivAt_exp t).ofReal_comp
        simpa using this
      have h2 : HasDerivAt (fun u => qst - (w 0).snd + ∫ s in (0 : ℝ)..u, k s) (k t) t :=
        (hkc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
      convert h1.mul h2 using 1
    have hcongr : (fun u => (w u).fst) =ᶠ[𝓝 t] fun u =>
        (Real.exp u : ℂ) * (qst - (w 0).snd + ∫ s in (0 : ℝ)..u, k s) :=
      hev.mono fun u hu => hfst u hu
    refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have hE : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [hfst t ht.le, hk]
    linear_combination (N t (w t)).fst * hE

/-- Translation of an integral over a half-line: `∫_{-∞}^c f(d + x) dx = ∫_{-∞}^{d+c} f`. -/
theorem setIntegral_Iic_comp_add (f : ℝ → ℂ) (c d : ℝ) :
    ∫ x in Iic c, f (d + x) = ∫ x in Iic (d + c), f x := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have e : (Iic c).indicator (fun x => f (d + x))
      = fun x => (Iic (d + c)).indicator f (d + x) := by
    funext x
    by_cases hx : x ≤ c
    · have h2 : d + x ∈ Iic (d + c) := Set.mem_Iic.mpr (by linarith)
      rw [indicator_of_mem (by exact hx), indicator_of_mem h2]
    · have h2 : d + x ∉ Iic (d + c) := fun h => hx (by linarith [Set.mem_Iic.mp h])
      rw [indicator_of_notMem (by exact hx), indicator_of_notMem h2]
  rw [e, integral_add_left_eq_self (fun x => (Iic (d + c)).indicator f x) d]

/-- **Lemma 5.2, item 3, the shift**: if `w` solves (5.8) with the nonlinearity `N` and `q_*`, then
for `t₀ ≤ 0` the shifted function `s ↦ w(t₀ + s)` solves (5.8) with the nonlinearity
`N(t₀ + s, ·)` and the initial value `q(t₀) = w₊(t₀) + w₋(t₀)`. -/
theorem localEq_shift {N : ℝ → C2 → C2} {qst : ℂ} {w : ℝ → C2}
    (hNc : Continuous fun s => N s (w s)) (hw : ∀ t ≤ 0, LocalEq N qst w t) {t₀ : ℝ}
    (ht₀ : t₀ ≤ 0) :
    ∀ s ≤ 0, LocalEq (fun σ x => N (t₀ + σ) x) ((w t₀).fst + (w t₀).snd)
      (fun σ => w (t₀ + σ)) s := by
  intro s hs
  have hts : t₀ + s ≤ 0 := by linarith
  constructor
  · -- the stable component
    simp only
    rw [(hw (t₀ + s) hts).1]
    have h := setIntegral_Iic_comp_add
      (fun σ => (Real.exp (-(t₀ + s - σ)) : ℂ) * (N σ (w σ)).snd) s t₀
    rw [← h]
    congr 1
    funext σ
    rw [show -(t₀ + s - (t₀ + σ)) = -(s - σ) by ring]
  · -- the unstable component
    simp only [add_zero]
    have hc : Continuous fun σ => (N σ (w σ)).fst := (WithLp.continuous_fst _ _ _).comp hNc
    have hint : ∀ (a : ℝ) (b c : ℝ), IntervalIntegrable
        (fun σ => (Real.exp (a - σ) : ℂ) * (N σ (w σ)).fst) volume b c := fun a b c =>
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.sub
        continuous_id))).mul hc).intervalIntegrable b c
    rw [(hw (t₀ + s) hts).2, (hw t₀ ht₀).2]
    rw [← intervalIntegral.integral_of_le hts, ← intervalIntegral.integral_of_le ht₀,
      ← intervalIntegral.integral_of_le hs]
    -- the integral over `[s, 0]` of the shifted function is the integral over `[t₀ + s, t₀]`
    have hsub : ∫ σ in s..0, (Real.exp (s - σ) : ℂ) * (N (t₀ + σ) (w (t₀ + σ))).fst
        = ∫ σ in (t₀ + s)..t₀, (Real.exp (t₀ + s - σ) : ℂ) * (N σ (w σ)).fst := by
      have h := intervalIntegral.integral_comp_add_left
        (fun σ => (Real.exp (t₀ + s - σ) : ℂ) * (N σ (w σ)).fst) (a := s) (b := 0) t₀
      rw [add_zero] at h
      rw [← h]
      congr 1
      funext σ
      rw [show t₀ + s - (t₀ + σ) = s - σ by ring]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint (t₀ + s) (t₀ + s) t₀)
      (hint (t₀ + s) t₀ 0)
    have hmul : (Real.exp s : ℂ) * ∫ σ in t₀..0, (Real.exp (t₀ - σ) : ℂ) * (N σ (w σ)).fst
        = ∫ σ in t₀..0, (Real.exp (t₀ + s - σ) : ℂ) * (N σ (w σ)).fst := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext σ
      rw [show t₀ + s - σ = s + (t₀ - σ) by ring, Real.exp_add]
      push_cast
      ring
    rw [hsub, ← hsplit, ← hmul, show t₀ + s = s + t₀ by ring, Real.exp_add]
    push_cast
    ring

/-! ## Bounds of the complex sine and cosine -/

theorem norm_exp_mul_I_le (z : ℂ) : ‖Complex.exp (z * I)‖ ≤ Real.exp ‖z‖ := by
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one]

theorem norm_exp_neg_mul_I_le (z : ℂ) : ‖Complex.exp (-z * I)‖ ≤ Real.exp ‖z‖ := by
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, norm_neg]

/-- `|cos z| ≤ e^{|z|}`. -/
theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h : Complex.cos z = (Complex.exp (z * I) + Complex.exp (-z * I)) / 2 := by
    rw [← Complex.two_cos]
    ring
  rw [h, norm_div, Complex.norm_ofNat]
  have := (norm_add_le _ _).trans (add_le_add (norm_exp_mul_I_le z) (norm_exp_neg_mul_I_le z))
  linarith

/-- `|sin z| ≤ e^{|z|}`. -/
theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h : Complex.sin z = (Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2 := by
    rw [← Complex.two_sin]
    ring
  rw [h, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have := (norm_sub_le _ _).trans (add_le_add (norm_exp_neg_mul_I_le z) (norm_exp_mul_I_le z))
  linarith

/-- `|e^x - 1 - x| ≤ |x|² e^{|x|}`. -/
theorem norm_exp_sub_one_sub_le (x : ℂ) :
    ‖Complex.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 2
  simpa [Finset.sum_range_succ, sub_sub] using h

/-- `|cos z - 1| ≤ |z|² e^{|z|}`. -/
theorem norm_cos_sub_one_le (z : ℂ) : ‖Complex.cos z - 1‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  have h : Complex.cos z - 1 = ((Complex.exp (z * I) - 1 - z * I)
      + (Complex.exp (-z * I) - 1 - (-z * I))) / 2 := by
    rw [show Complex.cos z = (Complex.exp (z * I) + Complex.exp (-z * I)) / 2 by
      rw [← Complex.two_cos]; ring]
    ring
  have h1 := norm_exp_sub_one_sub_le (z * I)
  have h2 := norm_exp_sub_one_sub_le (-z * I)
  rw [norm_mul, Complex.norm_I, mul_one] at h1
  rw [norm_mul, Complex.norm_I, mul_one, norm_neg] at h2
  rw [h, norm_div, Complex.norm_ofNat]
  have := (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

/-- **Lipschitz bounds on a disc** `|ζ| ≤ R`: `|sin a - sin b| ≤ e^R |a - b|`,
`|cos a - cos b| ≤ e^R |a - b|`, `|(sin a - a) - (sin b - b)| ≤ R² e^R |a - b|`. -/
theorem norm_sin_sub_sin_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Complex.sin a - Complex.sin b‖ ≤ Real.exp R * ‖a - b‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) R) := convex_closedBall 0 R
  refine hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => Complex.differentiableAt_sin)
    (fun x hx => ?_) (by simpa using hb) (by simpa using ha)
  rw [Complex.deriv_sin]
  exact (norm_cos_le_exp x).trans (Real.exp_le_exp.mpr (by simpa using hx))

theorem norm_cos_sub_cos_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Complex.cos a - Complex.cos b‖ ≤ Real.exp R * ‖a - b‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) R) := convex_closedBall 0 R
  refine hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => Complex.differentiableAt_cos)
    (fun x hx => ?_) (by simpa using hb) (by simpa using ha)
  rw [Complex.deriv_cos, norm_neg]
  exact (norm_sin_le_exp x).trans (Real.exp_le_exp.mpr (by simpa using hx))

theorem norm_sin_sub_id_sub_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖(Complex.sin a - a) - (Complex.sin b - b)‖ ≤ R ^ 2 * Real.exp R * ‖a - b‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) R) := convex_closedBall 0 R
  have hd : ∀ x : ℂ, HasDerivAt (fun z => Complex.sin z - z) (Complex.cos x - 1) x :=
    fun x => (Complex.hasDerivAt_sin x).sub (hasDerivAt_id x)
  refine hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hd x).differentiableAt)
    (fun x hx => ?_) (by simpa using hb) (by simpa using ha)
  rw [(hd x).deriv]
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have hR : 0 ≤ R := (norm_nonneg x).trans hx'
  calc ‖Complex.cos x - 1‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := norm_cos_sub_one_le x
    _ ≤ R ^ 2 * Real.exp R := by
        gcongr

/-! ## Item 1 on a ball of radius `r` -/

/-- The assumptions of `LocalHyp` on the ball of radius `r`. -/
structure LocalHypR (N : ℝ → C2 → C2) (L r : ℝ) : Prop where
  nonneg : 0 ≤ L
  cont : Continuous (Function.uncurry N)
  zero : ∀ s, N s 0 = 0
  lip_fst : ∀ s (x y : C2), ‖x‖ ≤ r → ‖y‖ ≤ r → ‖(N s x).fst - (N s y).fst‖ ≤ L * ‖x - y‖
  lip_snd : ∀ s (x y : C2), ‖x‖ ≤ r → ‖y‖ ≤ r → ‖(N s x).snd - (N s y).snd‖ ≤ L * ‖x - y‖

/-- The rescaled nonlinearity `N_r(s, x) = r⁻¹ N(s, r x)`. -/
def Nscale (N : ℝ → C2 → C2) (r : ℝ) (s : ℝ) (x : C2) : C2 := r⁻¹ • N s (r • x)

theorem localHyp_Nscale {N : ℝ → C2 → C2} {L r : ℝ} (hr : 0 < r) (hN : LocalHypR N L r) :
    LocalHyp (Nscale N r) L := by
  have hr0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  refine ⟨hN.nonneg, ?_, fun s => by simp [Nscale, hN.zero s], ?_, ?_⟩
  · exact (hN.cont.comp (continuous_fst.prodMk (continuous_snd.const_smul r))).const_smul r⁻¹
  · intro s x y hx hy
    have hx' : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg x]
    have hy' : ‖r • y‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg y]
    have h := hN.lip_fst s _ _ hx' hy'
    rw [Nscale, Nscale, WithLp.smul_fst, WithLp.smul_fst, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr0]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h
    calc r⁻¹ * ‖(N s (r • x)).fst - (N s (r • y)).fst‖ ≤ r⁻¹ * (L * (r * ‖x - y‖)) := by gcongr
      _ = L * ‖x - y‖ := by field_simp
  · intro s x y hx hy
    have hx' : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg x]
    have hy' : ‖r • y‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg y]
    have h := hN.lip_snd s _ _ hx' hy'
    rw [Nscale, Nscale, WithLp.smul_snd, WithLp.smul_snd, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr0]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h
    calc r⁻¹ * ‖(N s (r • x)).snd - (N s (r • y)).snd‖ ≤ r⁻¹ * (L * (r * ‖x - y‖)) := by gcongr
      _ = L * ‖x - y‖ := by field_simp

/-- The equations (5.8) are homogeneous: multiplying `w`, `q_*` by `c ≠ 0` and conjugating the
nonlinearity gives a solution again. -/
theorem localEq_smul {N : ℝ → C2 → C2} {qst : ℂ} {w : ℝ → C2} {t c : ℝ} (hc : c ≠ 0)
    (h : LocalEq N qst w t) :
    LocalEq (fun s x => c • N s (c⁻¹ • x)) (c * qst) (fun s => c • w s) t := by
  have hcw : ∀ s, c⁻¹ • c • w s = w s := fun s => by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  constructor
  · simp only [hcw, real_smul_C2_snd]
    rw [h.1, ← integral_const_mul]
    congr 1
    funext s
    ring
  · simp only [hcw, real_smul_C2_fst, real_smul_C2_snd]
    rw [h.2, mul_sub, ← integral_const_mul]
    have e : ∫ s in Ioc t 0, (c : ℂ) * ((Real.exp (t - s) : ℂ) * (N s (w s)).fst)
        = ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * ((c : ℂ) * (N s (w s)).fst) := by
      congr 1
      funext s
      ring
    rw [e]
    ring

/-- **Lemma 5.2, item 1, on the ball of radius `r`**: if the nonlinearity is `L`-Lipschitz on the
ball of radius `r` (with `L ≤ 1/20`) and `|q_*| ≤ r/2`, then (5.8) has a continuous solution with
`‖w(t)‖ ≤ (3/2)|q_*| e^{t/2}`, unique among the continuous solutions with `‖w(t)‖ ≤ r e^{t/2}`
(the paper's ball `‖w‖_* ≤ 2q₁` is the case `r = 2q₁`). -/
theorem lemma_5_2_item1_radius {N : ℝ → C2 → C2} {L r : ℝ} (hr : 0 < r) (hN : LocalHypR N L r)
    (hL : L ≤ 1 / 20) {qst : ℂ} (hq : ‖qst‖ ≤ r / 2) :
    ∃ w : ℝ → C2, Continuous w ∧
      (∀ t ≤ 0, ‖w t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
      (∀ t ≤ 0, LocalEq N qst w t) ∧
      ∀ w' : ℝ → C2, ContinuousOn w' (Iic 0) → (∀ t ≤ 0, ‖w' t‖ ≤ r * Real.exp (t / 2)) →
        (∀ t ≤ 0, LocalEq N qst w' t) → ∀ t ≤ 0, w' t = w t := by
  have hr0 : r ≠ 0 := hr.ne'
  have hq' : ‖(r⁻¹ : ℂ) * qst‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  obtain ⟨w, hwc, hwb, hweq, hwu⟩ := lemma_5_2_item1 (localHyp_Nscale hr hN) hL hq'
  have hNeq : (fun s x => r • Nscale N r s (r⁻¹ • x)) = N := by
    funext s x
    simp only [Nscale, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  have hNeq' : (fun s x => r⁻¹ • N s (r⁻¹⁻¹ • x)) = Nscale N r := by
    funext s x
    simp only [Nscale, inv_inv]
  have hqeq : ((r : ℂ) * ((r⁻¹ : ℂ) * qst)) = qst := by
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr0), one_mul]
  refine ⟨fun s => r • w s, hwc.const_smul r, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h := hwb t ht
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
    calc r * ‖w t‖ ≤ r * (3 / 2 * (r⁻¹ * ‖qst‖) * Real.exp (t / 2)) := by gcongr
      _ = 3 / 2 * ‖qst‖ * Real.exp (t / 2) := by field_simp
  · have h := localEq_smul (c := r) hr0 (hweq t ht)
    rwa [hNeq, hqeq] at h
  · intro w' hw'c hw'b hw'eq t ht
    have hsc : ∀ s ≤ 0, LocalEq (Nscale N r) ((r⁻¹ : ℂ) * qst) (fun s => r⁻¹ • w' s) s := by
      intro s hs
      have h := localEq_smul (c := r⁻¹) (inv_ne_zero hr0) (hw'eq s hs)
      rwa [hNeq', Complex.ofReal_inv] at h
    have hb : ∀ s ≤ 0, ‖r⁻¹ • w' s‖ ≤ Real.exp (s / 2) := by
      intro s hs
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
      exact hw'b s hs
    have h : r⁻¹ • w' t = w t := hwu (fun s => r⁻¹ • w' s) (hw'c.const_smul r⁻¹) hb hsc t ht
    change w' t = r • w t
    rw [← h, smul_smul, mul_inv_cancel₀ hr0, one_smul]

/-! ## The nonlinearity of system (5.6) -/

/-- `q = w₊ + w₋`. -/
def qOf (x : C2) : ℂ := x.fst + x.snd

/-- `v = w₊ - w₋`. -/
def vOf (x : C2) : ℂ := x.fst - x.snd

theorem norm_qOf_le (x : C2) : ‖qOf x‖ ≤ ‖x‖ := by
  rw [qOf, norm_C2]
  exact norm_add_le _ _

theorem norm_vOf_le (x : C2) : ‖vOf x‖ ≤ ‖x‖ := by
  rw [vOf, norm_C2]
  exact norm_sub_le _ _

theorem norm_qOf_sub_le (x y : C2) : ‖qOf x - qOf y‖ ≤ ‖x - y‖ := by
  have e : qOf x - qOf y = qOf (x - y) := by
    simp only [qOf, WithLp.sub_fst, WithLp.sub_snd]
    ring
  rw [e]
  exact norm_qOf_le _

theorem norm_vOf_sub_le (x y : C2) : ‖vOf x - vOf y‖ ≤ ‖x - y‖ := by
  have e : vOf x - vOf y = vOf (x - y) := by
    simp only [vOf, WithLp.sub_fst, WithLp.sub_snd]
    ring
  rw [e]
  exact norm_vOf_le _

/-- `N_q = ϖ sin q` of system (5.6). -/
def NqC (ϖ : ℝ → ℂ) (s : ℝ) (x : C2) : ℂ := ϖ s * Complex.sin (qOf x)

/-- `N_v = (sin q - q) + V sin q - ϖ cos q (v + ϖ sin q)` of system (5.6). -/
def NvC (ϖ Vf : ℝ → ℂ) (s : ℝ) (x : C2) : ℂ :=
  (Complex.sin (qOf x) - qOf x) + Vf s * Complex.sin (qOf x)
    - ϖ s * Complex.cos (qOf x) * (vOf x + ϖ s * Complex.sin (qOf x))

/-- **The nonlinearity of system (5.6)** in the variables `w_±`: `N_± = (N_q ± N_v)/2`, where
`ϖ(s) = hz P_M(θ + s/h)` and `V(s) = V(α + ωs)` are given functions of time. -/
def Nconc (ϖ Vf : ℝ → ℂ) (s : ℝ) (x : C2) : C2 :=
  WithLp.toLp 1 ((NqC ϖ s x + NvC ϖ Vf s x) / 2, (NqC ϖ s x - NvC ϖ Vf s x) / 2)

theorem exp_le_three {r : ℝ} (hr : r ≤ 1) : Real.exp r ≤ 3 := by
  have h1 := Real.exp_le_exp.mpr hr
  have h2 := Real.exp_one_lt_d9
  linarith

theorem NqC_lip {ϖ : ℝ → ℂ} {ϖ₀ r : ℝ} (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hr : r ≤ 1) (s : ℝ)
    {x y : C2} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NqC ϖ s x - NqC ϖ s y‖ ≤ 3 * ϖ₀ * ‖x - y‖ := by
  have h1 := norm_sin_sub_sin_le ((norm_qOf_le x).trans hx) ((norm_qOf_le y).trans hy)
  have h2 := norm_qOf_sub_le x y
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ s)
  rw [NqC, NqC, ← mul_sub, norm_mul]
  calc ‖ϖ s‖ * ‖Complex.sin (qOf x) - Complex.sin (qOf y)‖
      ≤ ϖ₀ * (Real.exp r * ‖x - y‖) := by
        gcongr
        · exact hϖ s
        · exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    _ ≤ ϖ₀ * (3 * ‖x - y‖) := by
        gcongr
        exact exp_le_three hr
    _ = 3 * ϖ₀ * ‖x - y‖ := by ring

theorem NvC_lip {ϖ Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀)
    (hr : r ≤ 1) (hϖ₀ : ϖ₀ ≤ 1 / 2) (s : ℝ) {x y : C2} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NvC ϖ Vf s x - NvC ϖ Vf s y‖ ≤ (3 * r ^ 2 + 3 * v₀ + 15 * ϖ₀) * ‖x - y‖ := by
  set qx := qOf x
  set qy := qOf y
  set vx := vOf x
  set vy := vOf y
  set D := ‖x - y‖ with hD
  have hqx : ‖qx‖ ≤ r := (norm_qOf_le x).trans hx
  have hqy : ‖qy‖ ≤ r := (norm_qOf_le y).trans hy
  have hvx : ‖vx‖ ≤ r := (norm_vOf_le x).trans hx
  have hdq : ‖qx - qy‖ ≤ D := norm_qOf_sub_le x y
  have hdv : ‖vx - vy‖ ≤ D := norm_vOf_sub_le x y
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ s)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV s)
  have hD0 : 0 ≤ D := norm_nonneg _
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have he : Real.exp r ≤ 3 := exp_le_three hr
  have hsin : ‖Complex.sin qx - Complex.sin qy‖ ≤ 3 * D :=
    (norm_sin_sub_sin_le hqx hqy).trans (by nlinarith [Real.exp_pos r])
  have hcos : ‖Complex.cos qx - Complex.cos qy‖ ≤ 3 * D :=
    (norm_cos_sub_cos_le hqx hqy).trans (by nlinarith [Real.exp_pos r])
  have hsid : ‖(Complex.sin qx - qx) - (Complex.sin qy - qy)‖ ≤ 3 * r ^ 2 * D :=
    (norm_sin_sub_id_sub_le hqx hqy).trans (by
      have := Real.exp_pos r
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      calc r ^ 2 * Real.exp r * ‖qx - qy‖ ≤ r ^ 2 * 3 * D := by gcongr
        _ = 3 * r ^ 2 * D := by ring)
  have hsx : ‖Complex.sin qx‖ ≤ 3 := (norm_sin_le_exp qx).trans
    ((Real.exp_le_exp.mpr hqx).trans he)
  have hcy : ‖Complex.cos qy‖ ≤ 3 := (norm_cos_le_exp qy).trans
    ((Real.exp_le_exp.mpr hqy).trans he)
  -- the three terms
  have hA : ‖Vf s * Complex.sin qx - Vf s * Complex.sin qy‖ ≤ 3 * v₀ * D := by
    rw [← mul_sub, norm_mul]
    calc ‖Vf s‖ * ‖Complex.sin qx - Complex.sin qy‖ ≤ v₀ * (3 * D) := by
          gcongr
          exact hV s
      _ = 3 * v₀ * D := by ring
  have hB : ‖ϖ s * Complex.cos qx * (vx + ϖ s * Complex.sin qx)
      - ϖ s * Complex.cos qy * (vy + ϖ s * Complex.sin qy)‖ ≤ 15 * ϖ₀ * D := by
    have e : ϖ s * Complex.cos qx * (vx + ϖ s * Complex.sin qx)
        - ϖ s * Complex.cos qy * (vy + ϖ s * Complex.sin qy)
        = ϖ s * ((Complex.cos qx - Complex.cos qy) * (vx + ϖ s * Complex.sin qx)
          + Complex.cos qy * ((vx - vy) + ϖ s * (Complex.sin qx - Complex.sin qy))) := by ring
    have h1 : ‖vx + ϖ s * Complex.sin qx‖ ≤ r + ϖ₀ * 3 := by
      refine (norm_add_le _ _).trans (add_le_add hvx ?_)
      rw [norm_mul]
      exact mul_le_mul (hϖ s) hsx (norm_nonneg _) hϖ0
    have h2 : ‖(vx - vy) + ϖ s * (Complex.sin qx - Complex.sin qy)‖ ≤ D + ϖ₀ * (3 * D) := by
      refine (norm_add_le _ _).trans (add_le_add hdv ?_)
      rw [norm_mul]
      exact mul_le_mul (hϖ s) hsin (norm_nonneg _) hϖ0
    rw [e, norm_mul]
    calc ‖ϖ s‖ * ‖(Complex.cos qx - Complex.cos qy) * (vx + ϖ s * Complex.sin qx)
          + Complex.cos qy * ((vx - vy) + ϖ s * (Complex.sin qx - Complex.sin qy))‖
        ≤ ϖ₀ * (3 * D * (r + ϖ₀ * 3) + 3 * (D + ϖ₀ * (3 * D))) := by
          refine mul_le_mul (hϖ s) ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (norm_nonneg _) hϖ0
          · rw [norm_mul]
            exact mul_le_mul hcos h1 (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul hcy h2 (norm_nonneg _) (by norm_num)
      _ ≤ 15 * ϖ₀ * D := by
          have h3 : r + ϖ₀ * 3 ≤ 5 / 2 := by linarith
          have h4 : 3 * D * (r + ϖ₀ * 3) + 3 * (D + ϖ₀ * (3 * D)) ≤ 15 * D := by nlinarith
          nlinarith
  have e : NvC ϖ Vf s x - NvC ϖ Vf s y
      = ((Complex.sin qx - qx) - (Complex.sin qy - qy))
        + (Vf s * Complex.sin qx - Vf s * Complex.sin qy)
        - (ϖ s * Complex.cos qx * (vx + ϖ s * Complex.sin qx)
          - ϖ s * Complex.cos qy * (vy + ϖ s * Complex.sin qy)) := by
    simp only [NvC]
    ring
  rw [e]
  calc ‖((Complex.sin qx - qx) - (Complex.sin qy - qy))
        + (Vf s * Complex.sin qx - Vf s * Complex.sin qy)
        - (ϖ s * Complex.cos qx * (vx + ϖ s * Complex.sin qx)
          - ϖ s * Complex.cos qy * (vy + ϖ s * Complex.sin qy))‖
      ≤ 3 * r ^ 2 * D + 3 * v₀ * D + 15 * ϖ₀ * D :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hsid hA)) hB)
    _ = (3 * r ^ 2 + 3 * v₀ + 15 * ϖ₀) * D := by ring

theorem continuous_qOf : Continuous qOf :=
  (WithLp.continuous_fst _ _ _).add (WithLp.continuous_snd _ _ _)

theorem continuous_vOf : Continuous vOf :=
  (WithLp.continuous_fst _ _ _).sub (WithLp.continuous_snd _ _ _)

/-- **The assumptions of item 1 for the nonlinearity of system (5.6)** on the ball of radius
`r ≤ 1`, with `|ϖ| ≤ ϖ₀ ≤ 1/2` and `|V| ≤ v₀`: the Lipschitz constant is
`L = 2r² + 2v₀ + 9ϖ₀` (the paper: `L ≤ C (q₁² + ϖ₀ + C_V |ε|)`). -/
theorem localHypR_Nconc {ϖ Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hϖc : Continuous ϖ) (hVc : Continuous Vf)
    (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀) (hr : r ≤ 1) (hϖ₀ : ϖ₀ ≤ 1 / 2) :
    LocalHypR (Nconc ϖ Vf) (2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀) r := by
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ 0)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV 0)
  have hcq : Continuous fun p : ℝ × C2 => qOf p.2 := continuous_qOf.comp continuous_snd
  have hcv : Continuous fun p : ℝ × C2 => vOf p.2 := continuous_vOf.comp continuous_snd
  have hcϖ : Continuous fun p : ℝ × C2 => ϖ p.1 := hϖc.comp continuous_fst
  have hcV : Continuous fun p : ℝ × C2 => Vf p.1 := hVc.comp continuous_fst
  have hsin : Continuous fun p : ℝ × C2 => Complex.sin (qOf p.2) := Complex.continuous_sin.comp hcq
  have hcos : Continuous fun p : ℝ × C2 => Complex.cos (qOf p.2) := Complex.continuous_cos.comp hcq
  have hNq : Continuous fun p : ℝ × C2 => NqC ϖ p.1 p.2 := hcϖ.mul hsin
  have hNv : Continuous fun p : ℝ × C2 => NvC ϖ Vf p.1 p.2 :=
    ((hsin.sub hcq).add (hcV.mul hsin)).sub ((hcϖ.mul hcos).mul (hcv.add (hcϖ.mul hsin)))
  refine ⟨by positivity, ?_, fun s => ?_, fun s x y hx hy => ?_, fun s x y hx hy => ?_⟩
  · exact (WithLp.prod_continuous_toLp _ _ _).comp
      (((hNq.add hNv).div_const 2).prodMk ((hNq.sub hNv).div_const 2))
  · refine C2_ext ?_ ?_ <;> simp [Nconc, NqC, NvC, qOf, vOf]
  · have h1 := NqC_lip hϖ hr s hx hy
    have h2 := NvC_lip hϖ hV hr hϖ₀ s hx hy
    have e : (Nconc ϖ Vf s x).fst - (Nconc ϖ Vf s y).fst
        = ((NqC ϖ s x - NqC ϖ s y) + (NvC ϖ Vf s x - NvC ϖ Vf s y)) / 2 := by
      simp only [Nconc, WithLp.toLp_fst]
      ring
    rw [e, norm_div, Complex.norm_ofNat]
    have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hD := norm_nonneg (x - y)
    have hr2 : r ^ 2 ≥ 0 := sq_nonneg r
    nlinarith
  · have h1 := NqC_lip hϖ hr s hx hy
    have h2 := NvC_lip hϖ hV hr hϖ₀ s hx hy
    have e : (Nconc ϖ Vf s x).snd - (Nconc ϖ Vf s y).snd
        = ((NqC ϖ s x - NqC ϖ s y) - (NvC ϖ Vf s x - NvC ϖ Vf s y)) / 2 := by
      simp only [Nconc, WithLp.toLp_snd]
      ring
    rw [e, norm_div, Complex.norm_ofNat]
    have h3 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hD := norm_nonneg (x - y)
    have hr2 : r ^ 2 ≥ 0 := sq_nonneg r
    nlinarith

/-- **Lemma 5.2, item 1, for system (5.6)**: for continuous `ϖ`, `V` with `|ϖ| ≤ ϖ₀ ≤ 1/2`,
`|V| ≤ v₀`, a radius `0 < r ≤ 1` with `2r² + 2v₀ + 9ϖ₀ ≤ 1/20` (the choice of `q₁ = r/2`, `h₃`,
`e₁`) and `|q_*| ≤ r/2`, the equations (5.8) with the nonlinearity of (5.6) have a continuous
solution with `‖w(t)‖ ≤ (3/2)|q_*| e^{t/2}`, unique among the continuous solutions with
`‖w(t)‖ ≤ r e^{t/2}`. -/
theorem lemma_5_2_item1_system {ϖ Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : Continuous ϖ) (hVc : Continuous Vf) (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀)
    (hϖ₀ : ϖ₀ ≤ 1 / 2) (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20) {qst : ℂ}
    (hq : ‖qst‖ ≤ r / 2) :
    ∃ w : ℝ → C2, Continuous w ∧
      (∀ t ≤ 0, ‖w t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
      (∀ t ≤ 0, LocalEq (Nconc ϖ Vf) qst w t) ∧
      ∀ w' : ℝ → C2, ContinuousOn w' (Iic 0) → (∀ t ≤ 0, ‖w' t‖ ≤ r * Real.exp (t / 2)) →
        (∀ t ≤ 0, LocalEq (Nconc ϖ Vf) qst w' t) → ∀ t ≤ 0, w' t = w t :=
  lemma_5_2_item1_radius hr0 (localHypR_Nconc hϖc hVc hϖ hV hr hϖ₀) hsmall hq

/-- **Lemma 5.2, item 3 (backward invariance).** Let `N α` be a family of nonlinearities (the
phases `α`) satisfying the assumptions of item 1 on the ball of radius `r`, for which the shift of
time is the shift of the phases: `N_α(t₀ + s, ·) = N_{τ(t₀, α)}(s, ·)` (for system (5.6),
`τ(t₀, α) = α + ωt₀`). Let `w` be the solution of item 1 for the phases `α` and `|q_*| ≤ r/4`
(the paper's `|q_*| ≤ q₁/2`). Then for every `t₀ ≤ 0` the function `s ↦ w(t₀ + s)` is the solution
of item 1 for the phases `τ(t₀, α)` and the initial value `q(t₀)`; in particular
`v(t₀) = Γ(q(t₀), α + ωt₀)`. -/
theorem lemma_5_2_item3 {A : Type*} {N : A → ℝ → C2 → C2} {L r : ℝ} (hr : 0 < r)
    (hN : ∀ α, LocalHypR (N α) L r) (hL : L ≤ 1 / 20) {τ : ℝ → A → A}
    (hτ : ∀ α t₀ s x, N α (t₀ + s) x = N (τ t₀ α) s x) {α : A} {qst : ℂ} (hq : ‖qst‖ ≤ r / 4)
    {w : ℝ → C2} (hwc : Continuous w) (hwb : ∀ t ≤ 0, ‖w t‖ ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2))
    (hw : ∀ t ≤ 0, LocalEq (N α) qst w t) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    ∀ w' : ℝ → C2, ContinuousOn w' (Iic 0) → (∀ s ≤ 0, ‖w' s‖ ≤ r * Real.exp (s / 2)) →
      (∀ s ≤ 0, LocalEq (N (τ t₀ α)) (qOf (w t₀)) w' s) → ∀ s ≤ 0, w' s = w (t₀ + s) := by
  intro w' hw'c hw'b hw'eq
  have hNc : Continuous fun s => N α s (w s) := (hN α).cont.comp (continuous_id.prodMk hwc)
  have hshift := localEq_shift hNc hw ht₀
  have hfun : (fun σ x => N α (t₀ + σ) x) = N (τ t₀ α) := by
    funext σ x
    exact hτ α t₀ σ x
  rw [hfun] at hshift
  have hq0 : ‖qOf (w t₀)‖ ≤ r / 2 := by
    have h1 := (norm_qOf_le (w t₀)).trans (hwb t₀ ht₀)
    have h2 : Real.exp (t₀ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 3 / 2 * ‖qst‖ ≤ 3 / 8 * r := by linarith
    nlinarith [norm_nonneg qst, Real.exp_pos (t₀ / 2)]
  obtain ⟨u, -, -, -, hu⟩ := lemma_5_2_item1_radius hr (hN (τ t₀ α)) hL hq0
  have hb : ∀ s ≤ 0, ‖w (t₀ + s)‖ ≤ r * Real.exp (s / 2) := by
    intro s hs
    have h1 := hwb (t₀ + s) (by linarith)
    have h2 : Real.exp ((t₀ + s) / 2) ≤ Real.exp (s / 2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : 3 / 2 * ‖qst‖ ≤ r := by linarith
    calc ‖w (t₀ + s)‖ ≤ 3 / 2 * ‖qst‖ * Real.exp ((t₀ + s) / 2) := h1
      _ ≤ r * Real.exp (s / 2) := mul_le_mul h3 h2 (Real.exp_pos _).le hr.le
  have hc : ContinuousOn (fun σ => w (t₀ + σ)) (Iic 0) :=
    (hwc.comp (continuous_const.add continuous_id)).continuousOn
  intro s hs
  have e1 := hu w' hw'c hw'b hw'eq s hs
  have e2 := hu (fun σ => w (t₀ + σ)) hc hb (fun σ hσ => hshift σ hσ) s hs
  rw [e1, ← e2]

end Separatrix.Dynamics
