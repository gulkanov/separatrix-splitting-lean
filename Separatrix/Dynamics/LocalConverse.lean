module

public import Separatrix.Dynamics.LocalAnalytic

/-!
# Lemma 5.2, item 4 (first part): solutions of equation (A) and the function `Γ`

The paper, proof of Lemma 5.2: "A solution on `(-∞, 0]` with
`q(0) = q_*` and finite norm `‖w‖_*` is the same thing as a fixed point of the operator (5.8)", and
in item 4 the solution of equation (A) built from the graph of (E1) is compared with the solution
of item 1 by the uniqueness of item 1.

* `localEq_of_hasDerivAt`: **the converse of `localEq_hasDerivAt`**: a solution of system (5.6) in
  the variables `w_±` (`w₋' = -w₋ + N₋`, `w₊' = w₊ + N₊` for `t < 0`), continuous on `(-∞, 0]` and
  bounded by `r e^{t/2}`, satisfies equations (5.8) with `q_* = w₊(0) + w₋(0)` (variation of
  constants; for `w₋` the fundamental theorem of calculus on `(-∞, t]`).
* `wQP`, `hasDerivAt_wQP`: **equation (A) in the variables `w_±`**: if `q' = p`,
  `p' = (1 + m + V) sin q` and `ϖ' = m`, then `w_± = (q ± v)/2` with `v = p - ϖ sin q` solve system
  (5.6) with the nonlinearity `Nconc ϖ V` (the change of variables (5.5)).
* `pendulum_eq_Gamma`: **a solution of (A) in the ball of item 1 gives `Γ`**: if moreover
  `‖w(t)‖ ≤ r e^{t/2}` for `t ≤ 0` and `|q(0)| ≤ r/2`, then `p(0) - ϖ(0) sin q(0) = Γ(q(0))`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory

/-- **A solution of system (5.6) in the variables `w_±`, decaying like `e^{t/2}`, solves the
integral equations (5.8)** with `q_* = w₊(0) + w₋(0)`. -/
theorem localEq_of_hasDerivAt {N : ℝ → C2 → C2} {L r : ℝ} (hr : 0 < r) (hN : LocalHypR N L r)
    {w : ℝ → C2} (hwc : ContinuousOn w (Iic 0)) (hwb : ∀ s ≤ 0, ‖w s‖ ≤ r * Real.exp (s / 2))
    (hd : ∀ t < 0, HasDerivAt (fun t => (w t).snd) (-(w t).snd + (N t (w t)).snd) t ∧
      HasDerivAt (fun t => (w t).fst) ((w t).fst + (N t (w t)).fst) t) :
    ∀ t ≤ 0, LocalEq N ((w 0).fst + (w 0).snd) w t := by
  intro t ht
  have hr1 : ∀ s ≤ 0, ‖w s‖ ≤ r := fun s hs => (hwb s hs).trans (by
    have : Real.exp (s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith)
  have hNc : ContinuousOn (fun s => N s (w s)) (Iic 0) :=
    hN.cont.comp_continuousOn (continuousOn_id.prodMk hwc)
  have hL := hN.nonneg
  have hexp : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (Real.exp s : ℂ)) (Real.exp x : ℂ) x := fun x => by
    simpa using (Real.hasDerivAt_exp x).ofReal_comp
  have hexpn : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (Real.exp (-s) : ℂ)) (-(Real.exp (-x) : ℂ)) x :=
    fun x => by simpa using ((hasDerivAt_neg x).exp).ofReal_comp
  constructor
  · -- the stable component: `e^s w₋(s)` has the derivative `e^s N₋(s)` and tends to `0`
    have hderiv : ∀ x ∈ Iio t, HasDerivAt (fun s => (Real.exp s : ℂ) * (w s).snd)
        ((Real.exp x : ℂ) * (N x (w x)).snd) x := by
      intro x hx
      have hx0 : x < 0 := lt_of_lt_of_le hx ht
      have h3 : HasDerivAt (fun s => (Real.exp s : ℂ) * (w s).snd)
          ((Real.exp x : ℂ) * (w x).snd + (Real.exp x : ℂ) * (-(w x).snd + (N x (w x)).snd)) x := by
        convert (hexp x).mul (hd x hx0).1 using 1
      refine h3.congr_deriv ?_
      ring
    have hcont : ContinuousWithinAt (fun s => (Real.exp s : ℂ) * (w s).snd) (Iic t) t := by
      have h1 : ContinuousOn (fun s => (w s).snd) (Iic t) :=
        ((WithLp.continuous_snd _ _ _).comp_continuousOn hwc).mono (Iic_subset_Iic.mpr ht)
      exact (Complex.continuous_ofReal.comp Real.continuous_exp).continuousWithinAt.mul
        (h1 t (Set.mem_Iic.mpr le_rfl))
    have hint : IntegrableOn (fun s => (Real.exp s : ℂ) * (N s (w s)).snd) (Iic t) := by
      have hb : IntegrableOn (fun s => L * r * Real.exp (3 / 2 * s)) (Iic t) :=
        (integrableOn_exp_mul_Iic (by norm_num) t).const_mul _
      refine hb.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul
          ((WithLp.continuous_snd _ _ _).comp_continuousOn (hNc.mono (Iic_subset_Iic.mpr ht)))
          ).aestronglyMeasurable measurableSet_Iic
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s hs => ?_)
        have hs0 : s ≤ 0 := (Set.mem_Iic.mp hs).trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp s * ‖(N s (w s)).snd‖ ≤ Real.exp s * (L * ‖w s‖) := by
              gcongr
              exact norm_N_snd_leR hr.le hN s (hr1 s hs0)
          _ ≤ Real.exp s * (L * (r * Real.exp (s / 2))) := by
              gcongr
              exact hwb s hs0
          _ = L * r * Real.exp (3 / 2 * s) := by
              rw [show 3 / 2 * s = s + s / 2 by ring, Real.exp_add]
              ring
    have hlim : Tendsto (fun s => (Real.exp s : ℂ) * (w s).snd) atBot (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => r * Real.exp s) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.const_mul r
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp s * ‖(w s).snd‖ ≤ Real.exp s * r :=
            mul_le_mul_of_nonneg_left ((norm_snd_le_C2 _).trans (hr1 s hs)) (Real.exp_pos _).le
        _ = r * Real.exp s := by ring
    have h := integral_Iic_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
    have e : ∫ s in Iic t, (Real.exp (-(t - s)) : ℂ) * (N s (w s)).snd
        = (Real.exp (-t) : ℂ) * ∫ s in Iic t, (Real.exp s : ℂ) * (N s (w s)).snd := by
      rw [← integral_const_mul]
      congr 1
      funext s
      rw [show -(t - s) = -t + s by ring, Real.exp_add]
      push_cast
      ring
    rw [e, h, sub_zero, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  · -- the unstable component: `e^{-s} w₊(s)` has the derivative `e^{-s} N₊(s)`
    have hcont : ContinuousOn (fun s => (Real.exp (-s) : ℂ) * (w s).fst) (Icc t 0) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
        ((WithLp.continuous_fst _ _ _).comp_continuousOn hwc)).mono Icc_subset_Iic_self
    have hderiv : ∀ x ∈ Ioo t 0, HasDerivAt (fun s => (Real.exp (-s) : ℂ) * (w s).fst)
        ((Real.exp (-x) : ℂ) * (N x (w x)).fst) x := by
      intro x hx
      have h3 : HasDerivAt (fun s => (Real.exp (-s) : ℂ) * (w s).fst)
          (-(Real.exp (-x) : ℂ) * (w x).fst
            + (Real.exp (-x) : ℂ) * ((w x).fst + (N x (w x)).fst)) x := by
        convert (hexpn x).mul (hd x hx.2).2 using 1
      refine h3.congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun s => (Real.exp (-s) : ℂ) * (N s (w s)).fst) volume t 0 :=
      (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
        ((WithLp.continuous_fst _ _ _).comp_continuousOn hNc)).mono
        (by rw [uIcc_of_le ht]; exact Icc_subset_Iic_self)).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
    have e1 : ∫ s in Ioc t 0, (Real.exp (t - s) : ℂ) * (N s (w s)).fst
        = (Real.exp t : ℂ) * ∫ s in t..0, (Real.exp (-s) : ℂ) * (N s (w s)).fst := by
      rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
      congr 1
      funext s
      rw [show t - s = t + -s by ring, Real.exp_add]
      push_cast
      ring
    have hE : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [e1, hFTC]
    simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
    linear_combination -(w t).fst * hE

/-! ## Equation (A) in the variables `w_±` -/

/-- The variables `w_± = (q ± v)/2`, `v = p - ϖ sin q`, of a solution `(q, p)` of equation (A)
(the change of variables (5.5)). -/
def wQP (q p ϖ : ℝ → ℂ) (s : ℝ) : C2 :=
  WithLp.toLp 1 ((q s + (p s - ϖ s * Complex.sin (q s))) / 2,
    (q s - (p s - ϖ s * Complex.sin (q s))) / 2)

theorem qOf_wQP (q p ϖ : ℝ → ℂ) (s : ℝ) : qOf (wQP q p ϖ s) = q s := by
  simp only [wQP, qOf, WithLp.toLp_fst, WithLp.toLp_snd]
  ring

theorem vOf_wQP (q p ϖ : ℝ → ℂ) (s : ℝ) :
    vOf (wQP q p ϖ s) = p s - ϖ s * Complex.sin (q s) := by
  simp only [wQP, vOf, WithLp.toLp_fst, WithLp.toLp_snd]
  ring

/-- **Equation (A) in the variables `w_±`**: if `q' = p`, `p' = (1 + m + V) sin q` and `ϖ' = m` at
`t`, then `w = wQP q p ϖ` satisfies `w₋' = -w₋ + N₋`, `w₊' = w₊ + N₊` at `t` with the nonlinearity
`N = Nconc ϖ V` of system (5.6). -/
theorem hasDerivAt_wQP {q p ϖ m Vf : ℝ → ℂ} {t : ℝ} (hq : HasDerivAt q (p t) t)
    (hp : HasDerivAt p ((1 + m t + Vf t) * Complex.sin (q t)) t) (hϖ : HasDerivAt ϖ (m t) t) :
    HasDerivAt (fun s => (wQP q p ϖ s).snd)
        (-(wQP q p ϖ t).snd + (Nconc ϖ Vf t (wQP q p ϖ t)).snd) t ∧
      HasDerivAt (fun s => (wQP q p ϖ s).fst)
        ((wQP q p ϖ t).fst + (Nconc ϖ Vf t (wQP q p ϖ t)).fst) t := by
  have hsin : HasDerivAt (fun s => Complex.sin (q s)) (Complex.cos (q t) * p t) t :=
    (Complex.hasDerivAt_sin (q t)).comp t hq
  have hv : HasDerivAt (fun s => p s - ϖ s * Complex.sin (q s))
      ((1 + m t + Vf t) * Complex.sin (q t)
        - (m t * Complex.sin (q t) + ϖ t * (Complex.cos (q t) * p t))) t := by
    convert hp.sub (hϖ.mul hsin) using 1
  have e1 : (fun s => (wQP q p ϖ s).fst)
      = fun s => (q s + (p s - ϖ s * Complex.sin (q s))) / 2 := by
    funext s
    simp only [wQP, WithLp.toLp_fst]
  have e2 : (fun s => (wQP q p ϖ s).snd)
      = fun s => (q s - (p s - ϖ s * Complex.sin (q s))) / 2 := by
    funext s
    simp only [wQP, WithLp.toLp_snd]
  have hN1 : (Nconc ϖ Vf t (wQP q p ϖ t)).fst
      = (ϖ t * Complex.sin (q t) + ((Complex.sin (q t) - q t) + Vf t * Complex.sin (q t)
        - ϖ t * Complex.cos (q t) * ((p t - ϖ t * Complex.sin (q t))
          + ϖ t * Complex.sin (q t)))) / 2 := by
    simp only [Nconc, NqC, NvC, WithLp.toLp_fst, qOf_wQP, vOf_wQP]
  have hN2 : (Nconc ϖ Vf t (wQP q p ϖ t)).snd
      = (ϖ t * Complex.sin (q t) - ((Complex.sin (q t) - q t) + Vf t * Complex.sin (q t)
        - ϖ t * Complex.cos (q t) * ((p t - ϖ t * Complex.sin (q t))
          + ϖ t * Complex.sin (q t)))) / 2 := by
    simp only [Nconc, NqC, NvC, WithLp.toLp_snd, qOf_wQP, vOf_wQP]
  have hd2 : HasDerivAt (fun s => (q s - (p s - ϖ s * Complex.sin (q s))) / 2)
      ((p t - ((1 + m t + Vf t) * Complex.sin (q t)
        - (m t * Complex.sin (q t) + ϖ t * (Complex.cos (q t) * p t)))) / 2) t := by
    convert (hq.sub hv).div_const 2 using 1
  have hd1 : HasDerivAt (fun s => (q s + (p s - ϖ s * Complex.sin (q s))) / 2)
      ((p t + ((1 + m t + Vf t) * Complex.sin (q t)
        - (m t * Complex.sin (q t) + ϖ t * (Complex.cos (q t) * p t)))) / 2) t := by
    convert (hq.add hv).div_const 2 using 1
  constructor
  · rw [e2]
    refine hd2.congr_deriv ?_
    rw [hN2]
    simp only [wQP, WithLp.toLp_snd]
    ring
  · rw [e1]
    refine hd1.congr_deriv ?_
    rw [hN1]
    simp only [wQP, WithLp.toLp_fst]
    ring

/-- **A solution of equation (A) in the ball of item 1 gives `Γ`**: let `(q, p)` solve
`q' = p`, `p' = (1 + m + V) sin q` for `t < 0`, with `ϖ' = m`, continuous on `(-∞, 0]`, and let the
corresponding `w = wQP q p ϖ` satisfy `‖w(t)‖ ≤ r e^{t/2}` for `t ≤ 0` and `|q(0)| ≤ r/2`, under
the assumptions of item 1 for system (5.6). Then `w` is the solution of item 1 for `q_* = q(0)`,
and `p(0) - ϖ(0) sin q(0) = v(0) = Γ(q(0))`. -/
theorem pendulum_eq_Gamma {q p ϖ m Vf : ℝ → ℂ} {ϖ₀ v₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hϖc : Continuous ϖ) (hVc : Continuous Vf) (hϖ : ∀ s, ‖ϖ s‖ ≤ ϖ₀) (hV : ∀ s, ‖Vf s‖ ≤ v₀)
    (hϖ₀ : ϖ₀ ≤ 1 / 2) (hsmall : 2 * r ^ 2 + 2 * v₀ + 9 * ϖ₀ ≤ 1 / 20)
    (hqc : ContinuousOn q (Iic 0)) (hpc : ContinuousOn p (Iic 0))
    (hd : ∀ t < 0, HasDerivAt q (p t) t ∧
      HasDerivAt p ((1 + m t + Vf t) * Complex.sin (q t)) t ∧ HasDerivAt ϖ (m t) t)
    (hb : ∀ t ≤ 0, ‖wQP q p ϖ t‖ ≤ r * Real.exp (t / 2)) (hq0 : ‖q 0‖ ≤ r / 2) :
    p 0 - ϖ 0 * Complex.sin (q 0) = GammaLoc (Nconc ϖ Vf) (q 0) := by
  have hN := localHypR_Nconc hϖc hVc hϖ hV hr hϖ₀
  have hwc : ContinuousOn (wQP q p ϖ) (Iic 0) := by
    have hv : ContinuousOn (fun s => p s - ϖ s * Complex.sin (q s)) (Iic 0) :=
      hpc.sub (hϖc.continuousOn.mul (Complex.continuous_sin.comp_continuousOn hqc))
    exact (WithLp.prod_continuous_toLp _ _ _).comp_continuousOn
      (((hqc.add hv).div_const 2).prodMk ((hqc.sub hv).div_const 2))
  have hdw : ∀ t < 0, HasDerivAt (fun t => (wQP q p ϖ t).snd)
      (-(wQP q p ϖ t).snd + (Nconc ϖ Vf t (wQP q p ϖ t)).snd) t ∧
      HasDerivAt (fun t => (wQP q p ϖ t).fst)
        ((wQP q p ϖ t).fst + (Nconc ϖ Vf t (wQP q p ϖ t)).fst) t := fun t ht =>
    hasDerivAt_wQP (hd t ht).1 (hd t ht).2.1 (hd t ht).2.2
  have hloc := localEq_of_hasDerivAt hr0 hN hwc hb hdw
  have hq0' : (wQP q p ϖ 0).fst + (wQP q p ϖ 0).snd = q 0 := qOf_wQP q p ϖ 0
  rw [hq0'] at hloc
  obtain ⟨-, -, -, huniq⟩ := locSol_specR hr0 hN hsmall hq0
  have h0 := huniq (wQP q p ϖ) hwc hb hloc 0 le_rfl
  rw [GammaLoc, ← h0, vOf_wQP]

end Separatrix.Dynamics
