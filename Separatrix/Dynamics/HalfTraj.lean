module

public import Separatrix.Dynamics.LabelTraj
public import Separatrix.Dynamics.SeparatrixStrip
public import Separatrix.Dynamics.Uniqueness

/-!
# The background half-trajectory of Lemma 10.1

The paper, proof of Lemma 10.1: "We have `1 - cos q^u_B(t) = 2 cosh^{-2} U(t)`, where `U` is the
background label trajectory with `U(0) = 0`." Here `q^u_B` is the unstable half-trajectory of the
periodic problem (equation (A) with `V = 0`) with `q(0) = π` and the phase `θ` at `t = 0`. For the
solution `TSol` of (E1):

* `graph_motion_strip`: the invariance of the graph of `∇T` (`graph_motion`) in the strip
  `|Im U| < π/2`, needed near `U = 0`, where `Re U` is not negative.
* `IsHalfTraj`, `halfTraj_TSol`: along the label trajectory `U` with `U(0) = 0` the pair
  `q = q⁰(U)`, `p = ψ₀(U)(1 + E^u(U, θ + t/h))` solves (A) with `V = 0` on `(-∞, 0]`,
  `q(0) = π`, `1 - cos q = 2 cosh^{-2} U`, `(q, p) → 0` as `t → -∞`, and it is the only bounded
  solution of (A) on `(-∞, 0]` through the point `(π, ψ₀(0)(1 + E^u(0, θ)))` of the graph of (E1)
  over `q = π`.
* `evalC_neg`, `IsHalfTraj.stable`: the background is even, so the stable half-trajectory
  `q^s(t) = 2π - q^u_{-θ}(-t)`, `p^s(t) = p^u_{-θ}(-t)` given by reversibility solves (A) with the
  phase `θ` for `t ≥ 0`, `q^s(0) = π`, and `(q^s, p^s) → (2π, 0)` as `t → +∞`.
* `lemma_10_1_q_of_label`, `lemma_10_1_halfTraj_TSol`: **Lemma 10.1 in the form of the paper**,
  with `1 - cos q^u_B` and `1 - cos q^s_B`, where `q^s_B(t) = 2π - q^u_{-θ}(-t)`
  (reversibility).

The paper defines `q^u_B` as the background half-trajectory: `q⁰(U)` along the background label
trajectory with `U(0) = 0` (formula (5.13) and the proof of Lemma 10.1). This is the
half-trajectory of `IsHalfTraj`. The paper does not claim that the unstable manifold meets `q = π`
only at this point, and in general this is false: after passing near `q = 2π` the unstable
manifold returns to `q = π`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

theorem q0C_zero : q0C 0 = (Real.pi : ℂ) := by
  simp only [q0C, Complex.exp_zero]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_arctan, Real.arctan_one]
  push_cast
  ring

/-- **The invariance of the graph of `∇T` in the strip** `|Im U| < π/2` (`graph_motion` with the
condition `Re U < 0` replaced by `|Im U| < π/2`; needed near `U = 0`). -/
theorem graph_motion_strip {G : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hG : AnalyticOnNhd ℂ G Ω) {h : ℝ} {m : ℂ → ℂ}
    (hHJ : ∀ x ∈ Ω, 1 / (h : ℂ) * partTh G x + partU G x ^ 2 / (2 * psi0 x.1 ^ 2)
      - (1 + m x.2) * psi0 x.1 ^ 2 / 2 = 0)
    {U : ℝ → ℂ} {θ₀ : ℂ} {t : ℝ} (hx : (U t, θ₀ + (t : ℂ) / h) ∈ Ω)
    (hst : |(U t).im| < Real.pi / 2)
    (hU : HasDerivAt U (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2) t) :
    HasDerivAt (fun s => q0C (U s)) (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t)) t ∧
      HasDerivAt (fun s : ℝ => partU G (U s, θ₀ + (s : ℂ) / h) / psi0 (U s))
        ((1 + m (θ₀ + (t : ℂ) / h)) * Complex.sin (q0C (U t))) t := by
  have hcosh : Complex.cosh (U t) ≠ 0 := cosh_ne_zero_of_abs_im_lt (by unfold aSing; exact hst)
  have hP0 : psi0 (U t) ≠ 0 := div_ne_zero two_ne_zero hcosh
  have hsymm := ((hG _ hx).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega ((0 : ℂ), (1 : ℂ))
    ((1 : ℂ), (0 : ℂ))
  have hΘ : HasDerivAt (fun s : ℝ => θ₀ + (s : ℂ) / h) (1 / (h : ℂ)) t := by
    have := ((hasDerivAt_id t).ofReal_comp.div_const (h : ℂ)).const_add θ₀
    simpa using this
  have hγ := hU.prodMk hΘ
  have hGuT := hasDerivAt_fderiv_comp hG hx hγ ((1 : ℂ), (0 : ℂ))
  have hlin : fderiv ℂ (fderiv ℂ G) (U t, θ₀ + (t : ℂ) / h)
      (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2, 1 / (h : ℂ)) ((1 : ℂ), (0 : ℂ))
      = partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2
          * fderiv ℂ (fderiv ℂ G) (U t, θ₀ + (t : ℂ) / h) ((1 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ))
        + 1 / (h : ℂ)
          * fderiv ℂ (fderiv ℂ G) (U t, θ₀ + (t : ℂ) / h) ((1 : ℂ), (0 : ℂ))
            ((0 : ℂ), (1 : ℂ)) := by
    have e : ((partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2, 1 / (h : ℂ)) : ℂ × ℂ)
        = (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2) • ((1 : ℂ), (0 : ℂ))
          + (1 / (h : ℂ)) • ((0 : ℂ), (1 : ℂ)) := by
      simp
    rw [e, map_add, map_smul, map_smul]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsymm]
  have hpU : HasDerivAt (fun s : ℝ => partU G (U s, θ₀ + (s : ℂ) / h)) _ t := hGuT
  rw [hlin] at hpU
  have hzero := hj_deriv_u hΩ hG hHJ hx hcosh
  constructor
  · have hq := (hasDerivAt_q0C_strip hst).comp t hU
    refine hq.congr_deriv ?_
    field_simp
  · rw [sin_q0C_strip hst]
    exact graph_motion_aux hpU (hasDerivAt_psi0 hcosh |>.comp t hU) rfl rfl hP0 hzero


theorem norm_evalC_le (g : TrigPoly) {σ : ℝ} {ϑ : ℂ} (hϑ : |ϑ.im| < σ) :
    ‖g.evalC ϑ‖ ≤ gNorm g σ := by
  unfold Separatrix.Borel.TrigPoly.evalC gNorm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hn := norm_cexp_mode_le (k := n) hϑ
  have hw : Real.exp (|(n : ℝ)| * σ) = wtS σ n := by unfold wtS; rw [mul_comm]
  rw [hw] at hn
  calc |g.coeff n| * ‖cexp (n * ϑ * I)‖ ≤ |g.coeff n| * wtS σ n :=
        mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = wtS σ n * |g.coeff n| := mul_comm _ _

/-- `1 - cos q⁰(u) = 2 cosh^{-2} u` where `q⁰` has the derivative formulas: for `Re u < 0` or in
the strip `|Im u| < π/2`. -/
theorem one_sub_cos_q0C {u : ℂ} (hu : u.re < 0 ∨ |u.im| < Real.pi / 2) :
    1 - Complex.cos (q0C u) = 2 * (Complex.cosh u)⁻¹ ^ 2 := by
  have hc : Complex.cos (q0C u) = cosq0 u := by
    rcases hu with hu | hu
    · exact cos_q0C hu
    · exact cos_q0C_strip hu
  rw [hc, cosq0, psi0]
  ring

/-- **The unstable background half-trajectory with `q(0) = π`** along a label trajectory `U` of
`T^u = TSol g h`: `q = q⁰(U)` and `p = ψ₀(U)(1 + E^u(U, θ + t/h))` solve (A) with `V = 0`,
`q' = p`, `p' = (1 + z g(θ + t/h)) sin q`, on `(-∞, 0]`, `q(0) = π`, `1 - cos q = 2 cosh^{-2} U`,
`(q, p) → 0` as `t → -∞`, and `(q, p)` is the only bounded solution of (A) on `(-∞, 0]` through
`(π, ψ₀(0)(1 + E^u(0, θ)))`. -/
structure IsHalfTraj (g : TrigPoly) (h : ℝ) (θ z : ℂ) (U : ℝ → ℂ) : Prop where
  zero : U 0 = 0
  label : ∀ t : ℝ, t ≤ 0 → HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t
  eqA_q : ∀ t : ℝ, t ≤ 0 → HasDerivAt (fun s => q0C (U s))
    (psi0 (U t) * (1 + Eu (TSol g h) (U t) (θ + t / h) z)) t
  eqA_p : ∀ t : ℝ, t ≤ 0 →
    HasDerivAt (fun s : ℝ => psi0 (U s) * (1 + Eu (TSol g h) (U s) (θ + s / h) z))
      ((1 + z * g.evalC (θ + t / h)) * Complex.sin (q0C (U t))) t
  start : q0C (U 0) = Real.pi
  cos_eq : ∀ t : ℝ, t ≤ 0 → 1 - Complex.cos (q0C (U t)) = 2 * (Complex.cosh (U t))⁻¹ ^ 2
  decay_q : Tendsto (fun t => q0C (U t)) atBot (𝓝 0)
  decay_p : Tendsto (fun t => psi0 (U t) * (1 + Eu (TSol g h) (U t) (θ + t / h) z)) atBot (𝓝 0)
  unique : ∀ y : ℝ → ℂ × ℂ,
    (∀ t : ℝ, t ≤ 0 →
      HasDerivAt y ((y t).2, (1 + z * g.evalC (θ + t / h)) * Complex.sin (y t).1) t) →
    (∃ R, ∀ t : ℝ, t ≤ 0 → ‖y t‖ ≤ R) → y 0 = ((Real.pi : ℂ), psi0 0 * (1 + Eu (TSol g h) 0 θ z)) →
    ∀ t : ℝ, t ≤ 0 → y t = (q0C (U t), psi0 (U t) * (1 + Eu (TSol g h) (U t) (θ + t / h) z))

/-- The properties `IsHalfTraj` of a label trajectory `U` with `U(0) = 0` of a solution of (E1) for
`TSol`, given its bounds: `|U(t) - t| ≤ εh`-type label bound, `|U(t) - t| ≤ 1/10` on `[-t_*, 0]`
and `Re U(t) ≤ -ϱ₁ - 1` for `t ≤ -t_*` (so `U` stays in `D`). -/
theorem halfTraj_core {g : TrigPoly} {R₀ σ ϱ₁ κ CE h tS ε : ℝ}
    (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ CE h (TSol g h)) (hϱ₁ : 0 < ϱ₁) (hh : 0 < h)
    (hκh0 : 0 ≤ κ * h) (hκh : κ * h ≤ 1) (hCE : 0 ≤ CE) (hhE : CE * R₀ * h ≤ 1 / 10)
    (htS0 : 0 ≤ tS) {θ z : ℂ} (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀) {U : ℝ → ℂ} (hU0 : U 0 = 0)
    (hd : ∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t)
    (hε : ε ≤ 1 / 10) (hUb : ∀ t ≤ 0, ‖U t - t‖ ≤ ε * (1 + |t|))
    (htube : ∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ 1 / 10) (hre : ∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1) :
    IsHalfTraj g h θ z U := by
  have ha15 : 3 / 2 < aSing := by unfold aSing; linarith [Real.pi_gt_three]
  obtain ⟨hGan, hHJ, hEuG⟩ := e1Sol_sliceD hT (z := z) (by linarith)
  set G : ℂ × ℂ → ℂ := fun x => TSol g h x.1 x.2 z with hGdef
  have hΩ : IsOpen ((Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ h) ×ˢ strip σ) :=
    isOpen_D.prod (isOpen_strip σ)
  have hstripR : ∀ r : ℝ, θ + (r : ℂ) / h ∈ strip σ := by
    intro r
    have him' : (θ + (r : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (r : ℂ) / h).im| < σ
    rw [him']
    exact hθ
  -- the trajectory stays in `D`, and near `U = 0` it stays in the strip `|Im U| < π/2`
  have hpos : ∀ t : ℝ, t ≤ 0 → (U t ∈ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ h) ∧
      ((U t).re < 0 ∨ |(U t).im| < Real.pi / 2) := by
    intro t ht
    rcases le_or_gt (-tS) t with h1 | h1
    · have hb := htube t ⟨h1, ht⟩
      have hre1 := Complex.abs_re_le_norm (U t - t)
      have him1 := Complex.abs_im_le_norm (U t - t)
      have e1 : (U t - (t : ℂ)).re = (U t).re - t := by simp
      have e2 : (U t - (t : ℂ)).im = (U t).im := by simp
      rw [e1] at hre1
      rw [e2] at him1
      have hreb := abs_le.mp (hre1.trans hb)
      have himb : |(U t).im| ≤ 1 / 10 := him1.trans hb
      refine ⟨Or.inr ⟨?_, ?_⟩, Or.inr ?_⟩
      · linarith [hreb.2]
      · linarith [hreb.1]
      · have := Real.pi_gt_three
        linarith
    · have h2 := hre t h1.le
      exact ⟨Or.inl (show (U t).re < -ϱ₁ by linarith), Or.inl (by linarith)⟩
  have hmem : ∀ t : ℝ, t ≤ 0 →
      ((U t, θ + (t : ℂ) / h) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ h) ×ˢ strip σ :=
    fun t ht => ⟨(hpos t ht).1, hstripR t⟩
  have hEq : ∀ (u ϑ : ℂ), ((u, ϑ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ h) ×ˢ strip σ →
      psi0 u * (1 + Eu (TSol g h) u ϑ z) = partU G (u, ϑ) / psi0 u := by
    intro u ϑ hx
    have hc := cosh_ne_zero_of_D hϱ₁.le hκh0 hx.1
    have hP : psi0 u ≠ 0 := div_ne_zero two_ne_zero hc
    have := hEuG (u, ϑ) hx
    simp only at this
    rw [this]
    field_simp
    ring
  have hEq2 : ∀ (u ϑ : ℂ), ((u, ϑ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ h) ×ˢ strip σ →
      1 + Eu (TSol g h) u ϑ z = partU G (u, ϑ) / psi0 u ^ 2 := by
    intro u ϑ hx
    have := hEuG (u, ϑ) hx
    simp only at this
    rw [this]
    ring
  -- equation (A) along the trajectory (invariance of the graph of `∇T`)
  have hA : ∀ t : ℝ, t ≤ 0 →
      HasDerivAt (fun s => q0C (U s)) (partU G (U t, θ + (t : ℂ) / h) / psi0 (U t)) t ∧
      HasDerivAt (fun s : ℝ => partU G (U s, θ + (s : ℂ) / h) / psi0 (U s))
        ((1 + z * g.evalC (θ + (t : ℂ) / h)) * Complex.sin (q0C (U t))) t := by
    intro t ht
    have hU' : HasDerivAt U (partU G (U t, θ + (t : ℂ) / h) / psi0 (U t) ^ 2) t := by
      have := hd t ht
      rw [hEq2 _ _ (hmem t ht)] at this
      exact this
    rcases (hpos t ht).2 with h1 | h1
    · exact graph_motion (m := fun ϑ => z * g.evalC ϑ) hΩ hGan hHJ (hmem t ht) h1 hU'
    · exact graph_motion_strip (m := fun ϑ => z * g.evalC ϑ) hΩ hGan hHJ (hmem t ht) h1 hU'
  have hq : ∀ t : ℝ, t ≤ 0 → HasDerivAt (fun s => q0C (U s))
      (psi0 (U t) * (1 + Eu (TSol g h) (U t) (θ + t / h) z)) t := fun t ht =>
    (hA t ht).1.congr_deriv (hEq _ _ (hmem t ht)).symm
  have hp : ∀ t : ℝ, t ≤ 0 →
      HasDerivAt (fun s : ℝ => psi0 (U s) * (1 + Eu (TSol g h) (U s) (θ + s / h) z))
        ((1 + z * g.evalC (θ + t / h)) * Complex.sin (q0C (U t))) t := by
    intro t ht
    have hcurve : ContinuousAt (fun s : ℝ => ((U s, θ + (s : ℂ) / h) : ℂ × ℂ)) t :=
      (hd t ht).continuousAt.prodMk
        (continuous_const.add (Complex.continuous_ofReal.div_const _)).continuousAt
    have hev := hcurve.preimage_mem_nhds (hΩ.mem_nhds (hmem t ht))
    have heq : (fun s : ℝ => psi0 (U s) * (1 + Eu (TSol g h) (U s) (θ + s / h) z))
        =ᶠ[𝓝 t] fun s : ℝ => partU G (U s, θ + (s : ℂ) / h) / psi0 (U s) :=
      Filter.mem_of_superset hev fun s hs => hEq _ _ hs
    exact (hA t ht).2.congr_of_eventuallyEq heq
  -- the decay as `t → -∞`
  have hReU : ∀ t : ℝ, t ≤ 0 → (U t).re ≤ 9 / 10 * t + 1 / 10 := by
    intro t ht
    have h1 := hUb t ht
    have h2 := Complex.abs_re_le_norm (U t - t)
    have e1 : (U t - (t : ℂ)).re = (U t).re - t := by simp
    rw [e1] at h2
    have h3 : ε * (1 + |t|) ≤ 1 / 10 * (1 + |t|) := mul_le_mul_of_nonneg_right hε (by positivity)
    have h4 := (abs_le.mp (h2.trans (h1.trans h3))).2
    rw [abs_of_nonpos ht] at h4
    linarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (9 / 10 * t + 1 / 10)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (by norm_num)))
  have hlim1 : Tendsto (fun t : ℝ => 41 / 10 * Real.exp (9 / 10 * t + 1 / 10)) atBot (𝓝 0) := by
    simpa using hexp.const_mul (41 / 10)
  have hlim2 : Tendsto (fun t : ℝ => 41 / 10 * Real.exp (9 / 10 * t + 1 / 10) * (11 / 10)) atBot
      (𝓝 0) := by
    simpa using hlim1.mul_const (11 / 10)
  refine ⟨hU0, hd, hq, hp, by rw [hU0]; exact q0C_zero,
    fun t ht => one_sub_cos_q0C (hpos t ht).2, ?_, ?_, ?_⟩
  · refine squeeze_zero_norm' ?_ hlim1
    rw [eventually_atBot]
    refine ⟨-3, fun t ht => ?_⟩
    have h1 := hReU t (by linarith)
    have h2 : (U t).re ≤ -2 := by linarith
    calc ‖q0C (U t)‖ ≤ 41 / 10 * Real.exp (U t).re := norm_q0C_le h2
      _ ≤ 41 / 10 * Real.exp (9 / 10 * t + 1 / 10) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
  · refine squeeze_zero_norm' ?_ hlim2
    rw [eventually_atBot]
    refine ⟨min (-3) (-tS), fun t ht => ?_⟩
    have ht3 : t ≤ -3 := ht.trans (min_le_left _ _)
    have htS' : t ≤ -tS := ht.trans (min_le_right _ _)
    have h1 := hReU t (by linarith)
    have h2 : (U t).re ≤ -2 := by linarith
    have hE : ‖Eu (TSol g h) (U t) (θ + t / h) z‖ ≤ 1 / 10 := by
      have h3 := hT.bound_loc (U t) (show (U t).re < -ϱ₁ by linarith [hre t htS'])
        _ (hstripR t) z hz
      calc _ ≤ CE * ‖z‖ * h := h3
        _ ≤ CE * R₀ * h := by gcongr
        _ ≤ 1 / 10 := hhE
    have h1E : ‖1 + Eu (TSol g h) (U t) (θ + t / h) z‖ ≤ 11 / 10 := by
      have := norm_add_le (1 : ℂ) (Eu (TSol g h) (U t) (θ + t / h) z)
      rw [norm_one] at this
      linarith
    calc ‖psi0 (U t) * (1 + Eu (TSol g h) (U t) (θ + t / h) z)‖
        = ‖psi0 (U t)‖ * ‖1 + Eu (TSol g h) (U t) (θ + t / h) z‖ := norm_mul _ _
      _ ≤ (41 / 10 * Real.exp (U t).re) * (11 / 10) :=
          mul_le_mul (norm_psi0_le h2) h1E (norm_nonneg _) (by positivity)
      _ ≤ 41 / 10 * Real.exp (9 / 10 * t + 1 / 10) * (11 / 10) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)) (by norm_num)
  · -- uniqueness through the point of the graph over `q = π` (equation (A), backwards)
    intro y hy ⟨Ry, hRy⟩ hy0 t ht
    have hKb : ∀ s : ℝ, ‖1 + z * g.evalC (θ + (s : ℂ) / h)‖ ≤ 1 + R₀ * gNorm g σ := by
      intro s
      have h1 := norm_add_le (1 : ℂ) (z * g.evalC (θ + (s : ℂ) / h))
      rw [norm_one, norm_mul] at h1
      have h2 := norm_evalC_le g (hstripR s)
      have h3 : ‖z‖ * ‖g.evalC (θ + (s : ℂ) / h)‖ ≤ R₀ * gNorm g σ :=
        mul_le_mul hz h2 (norm_nonneg _) ((norm_nonneg z).trans hz)
      linarith
    have hYd : ∀ s : ℝ, s ≤ 0 → HasDerivAt
        (fun s : ℝ => ((q0C (U s), psi0 (U s) * (1 + Eu (TSol g h) (U s) (θ + s / h) z)) :
          ℂ × ℂ))
        (psi0 (U s) * (1 + Eu (TSol g h) (U s) (θ + s / h) z),
          (1 + z * g.evalC (θ + s / h)) * Complex.sin (q0C (U s))) s := fun s hs =>
      (hq s hs).prodMk (hp s hs)
    have hYc : ContinuousOn
        (fun s : ℝ => ((q0C (U s), psi0 (U s) * (1 + Eu (TSol g h) (U s) (θ + s / h) z)) :
          ℂ × ℂ)) (Icc t 0) := fun s hs => (hYd s hs.2).continuousAt.continuousWithinAt
    have hyc : ContinuousOn y (Icc t 0) := fun s hs =>
      (hy s hs.2).continuousAt.continuousWithinAt
    obtain ⟨RY, hRY⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
    have hEqOn := pendulum_unique_left (K := fun s : ℝ => 1 + z * g.evalC (θ + (s : ℂ) / h))
      (R := max Ry RY) hKb hyc hYc (fun s hs => (hy s hs.2).hasDerivWithinAt)
      (fun s hs => (hYd s hs.2).hasDerivWithinAt)
      (fun s hs => (hRy s hs.2).trans (le_max_left _ _))
      (fun s hs => (hRY s ⟨hs.1.le, hs.2⟩).trans (le_max_right _ _))
      (by rw [hy0]; simp [hU0, q0C_zero])
    exact hEqOn ⟨le_rfl, ht⟩

/-- **The unstable background half-trajectory with `q(0) = π` for the solution of (E1)**: for
`R₀ > 0`, a profile `g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `h₃ > 0` and
`C ≥ 0` such that for `0 < h < h₃`, `θ ∈ 𝕋_σ` and `|z| ≤ R₀` the label trajectory `U` with
`U(0) = 0` exists on `(-∞, 0]`, has the properties `IsHalfTraj` (so `(q⁰(U), ψ₀(U)(1 + E^u))` is a
solution of (A) through `(π, ψ₀(0)(1 + E^u(0, θ)))`, the point of the graph of (E1) over `q = π`,
tending to `0` as `t → -∞`, the background half-trajectory `q^u_B` of the paper), and
`|U(t) - t| ≤ Ch (1 + |t|)`, `Ch ≤ 1/10`. -/
theorem halfTraj_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∃ U : ℝ → ℂ, IsHalfTraj g h θ z U ∧ C * h ≤ 1 / 10 ∧
        ∀ t : ℝ, t ≤ 0 → ‖U t - t‖ ≤ C * h * (1 + |t|) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨h₃, C, hh₃, hC, htr⟩ := label_traj_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨K₀, CP, C₄, hK₀, hCP, hC₄, hsol⟩ :=
    E1_solution hϱ₁ (show ϱ₁ < 2 * tS + 1 by linarith) g hg
  have hGs := gNorm_nonneg g σ
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max 1 (K₀ * (R₀ + 1) * gNorm g σ) := ⟨_, rfl⟩
  obtain ⟨CE, hCEdef⟩ : ∃ x : ℝ,
      x = (2 + 1 / Real.sinh ϱ₁ + C₄) * (2 * CP * gNorm g σ) + 1 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := hκ ▸ le_max_left _ _
  have hκK : K₀ * (R₀ + 1) * gNorm g σ ≤ κ := hκ ▸ le_max_right _ _
  have hκ0 : 0 < κ := by linarith
  have hs : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ₁
  have hCE0 : 0 < CE := by rw [hCEdef]; positivity
  refine ⟨min h₃ (min (1 / κ) (1 / (10 * CE * R₀))), C,
    lt_min hh₃ (lt_min (by positivity) (by positivity)), hC, ?_⟩
  intro h hh hlt θ hθ z hz
  have hlt₃ : h < h₃ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hltκ : h < 1 / κ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hltE : h < 1 / (10 * CE * R₀) :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  have hκh : κ * h ≤ 1 := by
    rw [lt_div_iff₀ hκ0] at hltκ
    linarith
  have hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ CE h (TSol g h) := by
    rw [hCEdef]
    exact hsol κ h σ R₀ hh hκ1 hκh hσ hR₀ hκK
  have hhE : CE * R₀ * h ≤ 1 / 10 := by
    rw [lt_div_iff₀ (by positivity)] at hltE
    nlinarith
  obtain ⟨U, hU0, hd, hε, hUb, htube, hre⟩ := htr h hh hlt₃ θ hθ z hz
  exact ⟨U, halfTraj_core hT hϱ₁ hh (by positivity) hκh hCE0.le hhE htS0 hθ hz hU0 hd hε hUb
    htube hre, hε, hUb⟩

/-- **Lemma 10.1 in the form of the paper, from the label bounds**: if `|U^u(t) - t| ≤ ε(1 + |t|)`
and `|U^m(t) - t| ≤ ε(1 + |t|)` for `t ≤ 0`, `ε ≤ 1/10`, `q^u(t) = q⁰(U^u(t))` for `t ≤ 0` and
`q^s(t) = 2π - q⁰(U^m(-t))` for `t ≥ 0`, then
`|∫_{-∞}^0 Ψ (1 - cos q^u - 2 cosh^{-2} t) dt + ∫_0^∞ Ψ (1 - cos q^s - 2 cosh^{-2} t) dt|
≤ 1000 C_Ψ ε` for `|Ψ| ≤ C_Ψ`. -/
theorem lemma_10_1_q_of_label {Uu Um Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ) (hUu : ∀ t : ℝ, t ≤ 0 → ‖Uu t - t‖ ≤ ε * (1 + |t|))
    (hUm : ∀ t : ℝ, t ≤ 0 → ‖Um t - t‖ ≤ ε * (1 + |t|)) :
    ‖(∫ t in Iic (0 : ℝ), Ψ t * ((1 - Complex.cos (q0C (Uu t)))
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
      + ∫ t in Ioi (0 : ℝ), Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * ε := by
  -- the position of a trajectory with the label bound: `Re U < 0` or `|Im U| < π/2`
  have hpos : ∀ U : ℝ → ℂ, (∀ t : ℝ, t ≤ 0 → ‖U t - t‖ ≤ ε * (1 + |t|)) →
      ∀ t : ℝ, t ≤ 0 → (U t).re < 0 ∨ |(U t).im| < Real.pi / 2 := by
    intro U hU t ht
    have h1 := hU t ht
    have h3 : ε * (1 + |t|) ≤ 1 / 10 * (1 + |t|) := mul_le_mul_of_nonneg_right hε (by positivity)
    have hb := h1.trans h3
    rw [abs_of_nonpos ht] at hb
    have hre1 := Complex.abs_re_le_norm (U t - t)
    have him1 := Complex.abs_im_le_norm (U t - t)
    have e1 : (U t - (t : ℂ)).re = (U t).re - t := by simp
    have e2 : (U t - (t : ℂ)).im = (U t).im := by simp
    rw [e1] at hre1
    rw [e2] at him1
    have hreb := abs_le.mp (hre1.trans hb)
    rcases lt_or_ge (U t).re 0 with h | h
    · exact Or.inl h
    · right
      have := Real.pi_gt_three
      have hti : -(1 / 9) ≤ t := by linarith [hreb.2]
      linarith [him1.trans hb]
  have hcu : ∀ t ∈ Iic (0 : ℝ), Ψ t * ((1 - Complex.cos (q0C (Uu t)))
      - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
      = Ψ t * (2 * (Complex.cosh (Uu t))⁻¹ ^ 2 - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := by
    intro t ht
    rw [one_sub_cos_q0C (hpos Uu hUu t ht)]
  have hcs : ∀ t ∈ Ioi (0 : ℝ), Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))
      - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)
      = Ψ t * (2 * (Complex.cosh ((fun t : ℝ => -Um (-t)) t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := by
    intro t ht
    have ht' : -t ≤ 0 := by linarith [show (0 : ℝ) < t from ht]
    have hc : Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))) = Complex.cos (q0C (Um (-t))) := by
      rw [Complex.cos_sub, Complex.cos_two_pi, Complex.sin_two_pi]
      ring
    rw [hc, one_sub_cos_q0C (hpos Um hUm (-t) ht'), Complex.cosh_neg]
  rw [setIntegral_congr_fun measurableSet_Iic hcu, setIntegral_congr_fun measurableSet_Ioi hcs]
  have hUs : ∀ t : ℝ, 0 ≤ t → ‖(fun t : ℝ => -Um (-t)) t - t‖ ≤ ε * (1 + |t|) := by
    intro t ht
    have h1 := hUm (-t) (by linarith)
    rw [abs_neg] at h1
    calc ‖(fun t : ℝ => -Um (-t)) t - t‖ = ‖Um (-t) - ((-t : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          push_cast
          ring
      _ ≤ ε * (1 + |t|) := h1
  exact lemma_10_1_both hε hΨ hUu hUs

/-- **Lemma 10.1 for the solution of (E1), in the form of the paper**: for `R₀ > 0`, a profile `g`
with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `h₃ > 0` and `C ≥ 0` such that for
`0 < h < h₃`, `θ ∈ 𝕋_σ` and `|z| ≤ R₀` the half-trajectories `q^u_B = q⁰(U^u)` for the phase `θ`
and `q⁰(U^m)` for the phase `-θ` through the point of the graph of (E1) over `q = π` (both with the
properties `IsHalfTraj`) give with `q^s_B(t) = 2π - q⁰(U^m(-t))` (reversibility; it solves (A) by
`IsHalfTraj.stable`) `|∫_{-∞}^0 Ψ (1 - cos q^u_B - 2 cosh^{-2} t) dt
+ ∫_0^∞ Ψ (1 - cos q^s_B - 2 cosh^{-2} t) dt| ≤ 1000 C_Ψ C h` for every `Ψ` with `|Ψ| ≤ C_Ψ`. -/
theorem lemma_10_1_halfTraj_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∃ Uu Um : ℝ → ℂ, IsHalfTraj g h θ z Uu ∧ IsHalfTraj g h (-θ) z Um ∧
        ∀ (Ψ : ℝ → ℂ) (CΨ : ℝ), (∀ t, ‖Ψ t‖ ≤ CΨ) →
          ‖(∫ t in Iic (0 : ℝ), Ψ t * ((1 - Complex.cos (q0C (Uu t)))
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
            + ∫ t in Ioi (0 : ℝ), Ψ t * ((1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))
              - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * (C * h) := by
  obtain ⟨h₃, C, hh₃, hC, hht⟩ := halfTraj_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨h₃, C, hh₃, hC, fun h hh hlt θ hθ z hz => ?_⟩
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨Uu, hUu, hε, hUub⟩ := hht h hh hlt θ hθ z hz
  obtain ⟨Um, hUm, -, hUmb⟩ := hht h hh hlt (-θ) hθ' z hz
  exact ⟨Uu, Um, hUu, hUm, fun Ψ CΨ hΨ => lemma_10_1_q_of_label hε hΨ hUub hUmb⟩

/-- The background is even: `g(-ϑ) = g(ϑ)` (`c_{-n} = c_n`). -/
theorem evalC_neg (g : TrigPoly) (ϑ : ℂ) : g.evalC (-ϑ) = g.evalC ϑ := by
  unfold Separatrix.Borel.TrigPoly.evalC
  refine Finset.sum_bij' (fun n _ => -n) (fun n _ => -n) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n _
    simp
  · intro n _
    simp
  · intro n _
    rw [g.coeff_neg]
    push_cast
    ring_nf

/-- **The stable half-trajectory solves (A)** (reversibility, the paper's (5.10)): if `U` gives the
half-trajectory for the phase `-θ` (`IsHalfTraj`), then `q^s(t) = 2π - q⁰(U(-t))`,
`p^s(t) = ψ₀(U(-t))(1 + E^u(U(-t), -θ - t/h))` solve (A) with `V = 0` and the phase `θ`,
`q' = p`, `p' = (1 + z g(θ + t/h)) sin q`, for `t ≥ 0`, `q^s(0) = π`, and `q^s → 2π`, `p^s → 0`
as `t → +∞`. -/
theorem IsHalfTraj.stable {g : TrigPoly} {h : ℝ} {θ z : ℂ} {U : ℝ → ℂ}
    (hU : IsHalfTraj g h (-θ) z U) :
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s : ℝ => 2 * (Real.pi : ℂ) - q0C (U (-s)))
        (psi0 (U (-t)) * (1 + Eu (TSol g h) (U (-t)) (-θ + ((-t : ℝ) : ℂ) / h) z)) t ∧
      HasDerivAt
        (fun s : ℝ => psi0 (U (-s)) * (1 + Eu (TSol g h) (U (-s)) (-θ + ((-s : ℝ) : ℂ) / h) z))
        ((1 + z * g.evalC (θ + t / h)) * Complex.sin (2 * (Real.pi : ℂ) - q0C (U (-t)))) t) ∧
    2 * (Real.pi : ℂ) - q0C (U (-0)) = Real.pi ∧
    Tendsto (fun t : ℝ => 2 * (Real.pi : ℂ) - q0C (U (-t))) atTop (𝓝 (2 * Real.pi)) ∧
    Tendsto (fun t : ℝ => psi0 (U (-t)) * (1 + Eu (TSol g h) (U (-t)) (-θ + ((-t : ℝ) : ℂ) / h) z))
      atTop (𝓝 0) := by
  refine ⟨fun t ht => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := ((hU.eqA_q (-t) (by linarith)).scomp t (hasDerivAt_neg' (x := t))).const_sub
      (2 * (Real.pi : ℂ))
    have hv : -((-1 : ℝ) •
        (psi0 (U (-t)) * (1 + Eu (TSol g h) (U (-t)) (-θ + ((-t : ℝ) : ℂ) / h) z)))
        = psi0 (U (-t)) * (1 + Eu (TSol g h) (U (-t)) (-θ + ((-t : ℝ) : ℂ) / h) z) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hv] at h1
    exact h1
  · have h1 := (hU.eqA_p (-t) (by linarith)).scomp t (hasDerivAt_neg' (x := t))
    have e1 : -θ + ((-t : ℝ) : ℂ) / h = -(θ + (t : ℂ) / h) := by push_cast; ring
    have hv : (-1 : ℝ) • ((1 + z * g.evalC (-θ + ((-t : ℝ) : ℂ) / h)) * Complex.sin (q0C (U (-t))))
        = (1 + z * g.evalC (θ + t / h)) * Complex.sin (2 * (Real.pi : ℂ) - q0C (U (-t))) := by
      rw [e1, evalC_neg, Complex.sin_sub, Complex.sin_two_pi, Complex.cos_two_pi, Complex.real_smul]
      push_cast
      ring
    rw [hv] at h1
    exact h1
  · rw [neg_zero, hU.start]
    ring
  · have h2 := (tendsto_const_nhds (x := 2 * (Real.pi : ℂ))).sub
      (hU.decay_q.comp tendsto_neg_atTop_atBot)
    simpa using h2
  · exact hU.decay_p.comp tendsto_neg_atTop_atBot

end Separatrix.Dynamics
