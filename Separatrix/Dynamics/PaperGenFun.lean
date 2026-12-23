module

public import Separatrix.Dynamics.PaperHalf
public import Separatrix.Dynamics.GenFunBound
public import Separatrix.Dynamics.HamSetting

/-!
# Lemma 6.1 in the form of the paper: the generating functions

Section 6.1. For `K = 1 + zM + Σ_i ε_i f_i` and labels `u` with `δ(u) ≥ 2ρ`,
`|Re u| ≤ δ(u)/32`:

* `TuW`, `TsW`, `DW`: `T^u = F + 4`, `T^s(u, α) = -T^u(-u, -α)`, `𝒟 = T^u - T^s`, where `F` is the
  solution of (6.4) with `F → -4` as `Re u → -∞`.
* `TuW_eq_integral`: **`T^u(u, α)` is the action (6.1) along the half-trajectory** with the
  endpoint `(q⁰(u), p^u(u, α))`: `T^u = ∫_{-∞}^0 [p²/2 + K(α + ωt)(1 - cos q)] dt`.
* `norm_TuW_le`: `|T^u| ≤ C₅/δ(u)` (item 1).
* `TuW_deriv_angle`, `TuW_deriv_eps`: the formulas (6.3) (item 2).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

section

variable {ι : Type*} [Fintype ι]

/-- **The generating function `T^u`** of the unstable manifold. -/
def TuW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  FW M f h ν z ε p + 4

/-- `T^s(u, α) = -T^u(-u, -α)`. -/
def TsW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  -TuW M f h ν z ε (-p)

/-- `𝒟 = T^u - T^s`. -/
def DW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  TuW M f h ν z ε p - TsW M f h ν z ε p

section traj

variable {F : ℂ × ℂ × ℂ → ℂ} {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {ρ B B' : ℝ} {α : ℂ × ℂ} {u : ℂ}
  {U : ℝ → ℂ}

theorem IsHalfLabel.continuousOn (H : IsHalfLabel F ω ρ α u U) : ContinuousOn U (Iic 0) :=
  fun t ht => (H.deriv t ht).continuousAt.continuousWithinAt

theorem continuousWithinAt_along {G : ℂ × ℂ × ℂ → ℂ} (H : IsHalfLabel F ω ρ α u U)
    (hα : α ∈ polyStrip 1) (hG : ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1, ContinuousAt G p) :
    ContinuousOn (fun t : ℝ => G (U t, Two.shiftA α ω t)) (Iic 0) := by
  intro t ht
  exact ContinuousAt.comp_continuousWithinAt (g := G)
    (f := fun s : ℝ => ((U s, Two.shiftA α ω s) : ℂ × ℂ × ℂ))
    (hG _ ⟨H.mem t ht, Two.shiftA_mem hα ω t⟩)
    ((H.continuousOn t ht).prodMk (continuous_shiftA α ω).continuousAt.continuousWithinAt)

/-- **The action along the half-trajectory**: `F(u, α) + 4 = ∫_{-∞}^0 [p²/2 + K(1 - cos q)] dt` with
`p = ψ₀(U)(1 + E)` and `1 - cos q⁰(U) = ψ₀(U)²/2`; the integral converges absolutely. -/
theorem IsHalfLabel.action (H : IsHalfLabel F ω ρ α u U) (hF : Two.IsSol K ω (Two.Drho ρ) 1 B B' F)
    (hρ : 0 ≤ ρ) (hα : α ∈ polyStrip 1) (hKc : ContinuousOn K (polyStrip 1)) {CK : ℝ}
    (hKb : ∀ β ∈ polyStrip 1, ‖K β‖ ≤ CK) (hB : 0 ≤ B) (hδ : 0 < dltU u)
    (hre : |u.re| ≤ 1 / 32 * dltU u) :
    IntegrableOn (fun t : ℝ => Two.Pgr F (U t, Two.shiftA α ω t) ^ 2 / 2
      + K (Two.shiftA α ω t) * (1 - Complex.cos (q0C (U t)))) (Iic 0) ∧
    ∫ t in Iic (0 : ℝ), (Two.Pgr F (U t, Two.shiftA α ω t) ^ 2 / 2
      + K (Two.shiftA α ω t) * (1 - Complex.cos (q0C (U t)))) = F (u, α) + 4 := by
  obtain ⟨CU, CT', hw⟩ := H.weights hδ hre
  have hCK : 0 ≤ CK := (norm_nonneg _).trans (hKb α hα)
  have hCT0 : 0 ≤ CT' := le_trans (by positivity) (hw 0 le_rfl).2
  have hcos : ∀ t ≤ 0, 1 - Complex.cos (q0C (U t)) = psi0 (U t) ^ 2 / 2 := by
    intro t ht
    have h1 : Complex.cos (q0C (U t)) = cosq0 (U t) := by
      rcases H.strip t ht with h5 | h5
      · exact cos_q0C h5
      · exact cos_q0C_strip h5
    rw [h1, cosq0]
    ring
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t => Two.Pgr F (U t, Two.shiftA α ω t) ^ 2 / 2
      + K (Two.shiftA α ω t) * (psi0 (U t) ^ 2 / 2) := ⟨_, rfl⟩
  have hcong : ∀ t ∈ Iic (0 : ℝ), Two.Pgr F (U t, Two.shiftA α ω t) ^ 2 / 2
      + K (Two.shiftA α ω t) * (1 - Complex.cos (q0C (U t))) = g t := fun t ht => by
    rw [hg, hcos t ht]
  -- the derivative of `F` along the trajectory
  have hderiv : ∀ t ≤ 0, HasDerivAt (fun s : ℝ => F (U s, Two.shiftA α ω s)) (g t) t := by
    intro t ht
    have hp : ((U t, Two.shiftA α ω t) : ℂ × ℂ × ℂ) ∈ Two.Drho ρ ×ˢ polyStrip 1 :=
      ⟨H.mem t ht, Two.shiftA_mem hα ω t⟩
    have h1 := Two.hasDerivAt_curve (hF.analytic _ hp).differentiableAt (H.deriv t ht)
    refine h1.congr_deriv ?_
    have h2 := hF.hj _ hp
    have hψ := Two.psi0_ne_zero_Drho hρ (H.mem t ht)
    have h3 : dirD (1, 0, 0) F (U t, Two.shiftA α ω t)
        = psi0 (U t) * Two.Pgr F (U t, Two.shiftA α ω t) := by
      unfold Two.Pgr
      field_simp
    have h4 : 1 + Two.Efun F (U t, Two.shiftA α ω t)
        = Two.Pgr F (U t, Two.shiftA α ω t) / psi0 (U t) := by
      rw [Two.Pgr_eq' hρ (p := (U t, Two.shiftA α ω t)) (H.mem t ht),
        mul_div_cancel_left₀ _ hψ]
    rw [h3] at h2 ⊢
    rw [h4, hg]
    simp only at h2 ⊢
    field_simp at h2 ⊢
    linear_combination h2
  -- the integrability
  have hψ2 : ∀ t ≤ 0, ‖psi0 (U t)‖ ^ 2 ≤ CU * Real.exp t := by
    intro t ht
    refine le_trans ?_ (hw t ht).1
    unfold mWeight
    nlinarith [sq_nonneg ‖psi0 (U t)‖, norm_nonneg (Complex.tanh (U t)),
      mul_nonneg (sq_nonneg ‖psi0 (U t)‖) (norm_nonneg (Complex.tanh (U t)))]
  have hCU : 0 ≤ CU := by
    have := (sq_nonneg _).trans (hψ2 0 le_rfl)
    rwa [Real.exp_zero, mul_one] at this
  have hPb : ∀ t ≤ 0, ‖Two.Pgr F (U t, Two.shiftA α ω t)‖ ≤ (1 + CT' * B) * ‖psi0 (U t)‖ := by
    intro t ht
    have h1 := hF.norm_Efun_le hρ (p := (U t, Two.shiftA α ω t))
      ⟨H.mem t ht, Two.shiftA_mem hα ω t⟩
    rw [Two.Pgr_eq' hρ (p := (U t, Two.shiftA α ω t)) (H.mem t ht), norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one]
    have h2 : (1 + ‖Complex.tanh (U t)‖) * B ≤ CT' * B :=
      mul_le_mul_of_nonneg_right (hw t ht).2 hB
    linarith
  have hgb : ∀ t ≤ 0, ‖g t‖ ≤ ((1 + CT' * B) ^ 2 + CK) * CU * Real.exp t := by
    intro t ht
    rw [hg]
    have h1 : ‖Two.Pgr F (U t, Two.shiftA α ω t) ^ 2 / 2‖
        ≤ (1 + CT' * B) ^ 2 * ‖psi0 (U t)‖ ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat, ← mul_pow]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hPb t ht) 2
      have h3 : 0 ≤ ‖Two.Pgr F (U t, Two.shiftA α ω t)‖ ^ 2 := by positivity
      linarith
    have h2 : ‖K (Two.shiftA α ω t) * (psi0 (U t) ^ 2 / 2)‖ ≤ CK * ‖psi0 (U t)‖ ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
      have h3 := hKb _ (Two.shiftA_mem hα ω t)
      have h4 : 0 ≤ ‖psi0 (U t)‖ ^ 2 := by positivity
      calc ‖K (Two.shiftA α ω t)‖ * (‖psi0 (U t)‖ ^ 2 / 2) ≤ CK * ‖psi0 (U t)‖ ^ 2 := by
            gcongr
            linarith
        _ = _ := rfl
    calc _ ≤ (1 + CT' * B) ^ 2 * ‖psi0 (U t)‖ ^ 2 + CK * ‖psi0 (U t)‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = ((1 + CT' * B) ^ 2 + CK) * ‖psi0 (U t)‖ ^ 2 := by ring
      _ ≤ ((1 + CT' * B) ^ 2 + CK) * (CU * Real.exp t) := by
          gcongr
          exact hψ2 t ht
      _ = _ := by ring
  have hψc : ContinuousOn (fun t => psi0 (U t)) (Iic 0) := by
    intro t ht
    have h1 := (hasDerivAt_psi0 (Two.cosh_ne_zero_Drho hρ (H.mem t ht))).continuousAt
    exact h1.comp_continuousWithinAt (H.continuousOn t ht)
  have hPc := continuousWithinAt_along (G := Two.Pgr F) H hα
    fun p hp => (hF.analyticAt_Pgr hρ hp).continuousAt
  have hgc : ContinuousOn g (Iic 0) := by
    rw [hg]
    refine ((hPc.pow 2).div_const _).add (ContinuousOn.mul ?_ ((hψc.pow 2).div_const _))
    exact hKc.comp (continuous_shiftA α ω).continuousOn fun t _ => Two.shiftA_mem hα ω t
  have hgi : IntegrableOn g (Iic 0) := by
    refine Integrable.mono' ((integrableOn_exp_Iic 0).const_mul (((1 + CT' * B) ^ 2 + CK) * CU))
      (hgc.aestronglyMeasurable measurableSet_Iic) ?_
    exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => hgb t ht)
  -- the limit of `F` along the trajectory
  have hlim : Tendsto (fun s : ℝ => F (U s, Two.shiftA α ω s)) atBot (𝓝 (-4)) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp t) atBot (𝓝 0) := Real.tendsto_exp_atBot
    have h1 : Tendsto (fun s : ℝ => F (U s, Two.shiftA α ω s) - 4 * Complex.tanh (U s)) atBot
        (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => CU * Real.exp t * |B'|) atBot (𝓝 0) := by
        simpa using (hexp.const_mul CU).mul_const |B'|
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      refine (hF.bound_T (U t, Two.shiftA α ω t) ⟨H.mem t ht, Two.shiftA_mem hα ω t⟩).trans ?_
      have h3 := Two.mWeight_nonneg (U t)
      calc mWeight (U t) * B' ≤ mWeight (U t) * |B'| := by gcongr; exact le_abs_self _
        _ ≤ CU * Real.exp t * |B'| := by gcongr; exact (hw t ht).1
    have h4 : Tendsto (fun s : ℝ => Complex.tanh (U s) + 1) atBot (𝓝 0) := by
      have h5 : ∀ t ≤ 0, Complex.tanh (U t) + 1 = Complex.exp (U t) * psi0 (U t) / 2 := by
        intro t ht
        have hc := Two.cosh_ne_zero_Drho hρ (H.mem t ht)
        rw [Complex.tanh_eq_sinh_div_cosh, psi0, ← Complex.sinh_add_cosh]
        field_simp
      have h6 : Tendsto (fun t : ℝ => 1 * (CU * Real.exp t + Real.exp (9 / 10 * (t + tStar))))
          atBot (𝓝 0) := by
        have h7 : Tendsto (fun t : ℝ => Real.exp (9 / 10 * (t + tStar))) atBot (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          exact (tendsto_atBot_add_const_right _ _ tendsto_id).const_mul_atBot (by norm_num)
        simpa using ((hexp.const_mul CU).add h7)
      refine squeeze_zero_norm' ?_ h6
      filter_upwards [eventually_le_atBot (-tStar)] with t ht
      have ht0 : t ≤ 0 := by linarith [tStar_pos]
      obtain ⟨h8, h9⟩ := H.far_bounds ht
      rw [h5 t ht0, norm_div, norm_mul, Complex.norm_exp, Complex.norm_ofNat]
      have h10 := hψ2 t ht0
      have h11 := Real.exp_pos (U t).re
      have h12 := Real.exp_pos (9 / 10 * (t + tStar))
      have h13 : Real.exp (9 / 10 * (t + tStar)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have h14 := norm_nonneg (psi0 (U t))
      nlinarith [sq_nonneg (‖psi0 (U t)‖ - Real.exp (U t).re)]
    have h5 := (h1.add (h4.const_mul 4)).add_const (-4)
    simp only [mul_zero, add_zero, zero_add] at h5
    refine h5.congr fun t => ?_
    ring
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt (fun t ht => hderiv t (le_of_lt ht)) hgi hlim
  refine ⟨(integrableOn_congr_fun hcong measurableSet_Iic).mpr hgi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Iic hcong, hFTC, H.zero, Two.shiftA_zero]
  ring

end traj

/-! ## The bounds of `K` and the parameters -/

/-- `C_K = 1 + R₀‖M‖₁ + C_V`, a bound of `K` on `𝕋²₁` for `|z| ≤ R₀`, `|ε| ≤ 1`. -/
def CKb (M : TrigPoly) (f : ι → TrigPoly2) (R₀ : ℝ) : ℝ := 1 + R₀ * gNorm M 1 + CVw f 1

theorem norm_KzV_le (M : TrigPoly) (f : ι → TrigPoly2) {z : ℂ} {ε : ι → ℂ} {R₀ : ℝ}
    (hz : ‖z‖ ≤ R₀) (hε : epsN ε ≤ 1) : ∀ β ∈ polyStrip 1, ‖KzV M f z ε β‖ ≤ CKb M f R₀ := by
  intro β hβ
  have h0 : 0 ≤ gNorm M 1 := gNorm_nonneg M 1
  have h1 := CVw_nonneg f 1
  unfold KzV CKb
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_one]
  · rw [norm_mul]
    exact mul_le_mul hz (norm_evalC_le M hβ.2) (norm_nonneg _) ((norm_nonneg _).trans hz)
  · refine (norm_Vweak_le f ε hβ).trans ?_
    calc CVw f 1 * epsN ε ≤ CVw f 1 * 1 := by gcongr
      _ = CVw f 1 := mul_one _

theorem analyticOnNhd_KzV (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ)
    (S : Set (ℂ × ℂ)) : AnalyticOnNhd ℂ (KzV M f z ε) S := by
  have h1 : Differentiable ℂ (KzV M f z ε) := by
    unfold KzV Vweak
    refine (Differentiable.fun_add (differentiable_const _) (Differentiable.fun_mul
      (differentiable_const _) ?_)).fun_add (Differentiable.fun_sum fun i _ =>
        Differentiable.fun_mul (differentiable_const _) (differentiable_evalC2 (f i)))
    unfold Separatrix.Borel.TrigPoly.evalC
    fun_prop
  intro β _
  exact analyticOnNhd_of_differentiableOn isOpen_univ h1.differentiableOn β (mem_univ β)

theorem KzV_neg (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) (β : ℂ × ℂ) :
    KzV M f z ε (-β) = KzV M f z ε β := by
  unfold KzV Vweak
  rw [Prod.snd_neg, evalC_neg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [evalC2_neg]

/-- **The setting of Section 6.1**: for `ParOK K ρ h r`, `|z| ≤ R₀`, `|ε| ≤ r`: the solution `F`,
the bound `|E| ≤ 1/10` along the half-trajectories, which exist for all `u` with `δ(u) ≥ 2ρ`,
`|Re u| ≤ δ(u)/32`. -/
theorem exists_setting {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K C h₁ : ℝ, 0 < K ∧ 0 < C ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → r ≤ 1 ∧ ∀ ν z,
      ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ r →
        Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 (C * (h + r)) C (FW M f h ν z ε) ∧
        ∀ α ∈ polyStrip 1, ∀ u : ℂ, 2 * ρ ≤ dltU u → |u.re| ≤ 1 / 32 * dltU u →
          ∃ U : ℝ → ℂ, IsHalfLabel (FW M f h ν z ε) (ν, 1 / h) ρ α u U ∧
            ∀ t ≤ 0, ‖Two.Efun (FW M f h ν z ε) (U t, Two.shiftA α (ν, 1 / h) t)‖ ≤ 1 / 10 := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  obtain ⟨K₁, h₁, hK₁, hh₁, hhalf⟩ := exists_half_traj hM f hR₀
  have hT := tStar_pos
  have hCT := Two.CT_pos hT.le
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have b1 : 0 ≤ 10 * Two.CT tStar * C := by positivity
  have b2 : 0 ≤ 10 * (2 + 1 / Real.sinh 1) * C := by positivity
  refine ⟨2 * K₀ + K₁ + 10 * Two.CT tStar * C + 10 * (2 + 1 / Real.sinh 1) * C, C, h₁,
    by linarith, hC, hh₁, fun ρ h r hpar hlt => ?_⟩
  obtain ⟨hh, hr, hρ, hρ4, hKρ, hKr⟩ := hpar
  have hhr : 0 < h + r := by linarith
  have key : ∀ x : ℝ, x ≤ 2 * K₀ + K₁ + 10 * Two.CT tStar * C + 10 * (2 + 1 / Real.sinh 1) * C →
      x * (h + r) ≤ ρ := fun x hx => (mul_le_mul_of_nonneg_right hx hhr.le).trans hKρ
  have k1 := key (2 * K₀) (by linarith)
  have k3 := key (10 * Two.CT tStar * C) (by linarith)
  have k4 := key (10 * (2 + 1 / Real.sinh 1) * C) (by linarith)
  have hh1 : h ≤ 1 := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  refine ⟨hr1, fun ν z hz ε hε => ?_⟩
  have hF := (hsol ρ h r hh hh1 hρ (by linarith) hr.le (by nlinarith) ν).1 z hz ε hε
  refine ⟨hF, fun α hα u hδρ hre => ?_⟩
  obtain ⟨U, hU⟩ := hhalf ρ h r (ParOK.mono (by linarith) ⟨hh, hr, hρ, hρ4, hKρ, hKr⟩) hlt ν z hz ε
    hε α hα u hδρ hre
  have hδ : 0 < dltU u := by linarith
  refine ⟨U, hU, fun t ht => ?_⟩
  have h1 := hF.norm_Efun_le hρ.le (p := (U t, Two.shiftA α (ν, 1 / h) t))
    ⟨hU.mem t ht, Two.shiftA_mem hα _ t⟩
  refine h1.trans ?_
  rcases le_or_gt (-tStar) t with h2 | h2
  · have h3 := (hU.near_bounds hδ hre ⟨h2, ht⟩).2
    have hd : 0 < dltU u + |t| := by positivity
    calc (1 + ‖Complex.tanh (U t)‖) * (C * (h + r))
        ≤ Two.CT tStar / (dltU u + |t|) * (C * (h + r)) := by gcongr
      _ = 10 * Two.CT tStar * C * (h + r) / (10 * (dltU u + |t|)) := by field_simp
      _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [abs_nonneg t]
  · have h3 := tanh_le_of_re_le one_pos (u := U t) (by linarith [(hU.far_bounds h2.le).1])
    calc (1 + ‖Complex.tanh (U t)‖) * (C * (h + r))
        ≤ (2 + 1 / Real.sinh 1) * (C * (h + r)) := by gcongr
      _ = 10 * (2 + 1 / Real.sinh 1) * C * (h + r) / 10 := by ring
      _ ≤ 1 / 10 := by linarith

/-! ## Item 1: the bound of `T^u` -/

/-- **`|T^u(u, α)| ≤ C₅/δ(u)`** (Lemma 6.1, item 1). -/
theorem norm_TuW_le {M : TrigPoly} (f : ι → TrigPoly2) {R₀ h ν ρ B B' : ℝ} {z : ℂ} {ε : ι → ℂ}
    (hz : ‖z‖ ≤ R₀) (hε : epsN ε ≤ 1) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hF : Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε)) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {u : ℂ} (hδ : 0 < dltU u) (hre : |u.re| ≤ 1 / 32 * dltU u) {U : ℝ → ℂ}
    (H : IsHalfLabel (FW M f h ν z ε) (ν, 1 / h) ρ α u U)
    (hE : ∀ t ≤ 0, ‖Two.Efun (FW M f h ν z ε) (U t, Two.shiftA α (ν, 1 / h) t)‖ ≤ 1 / 10) :
    ‖TuW M f h ν z ε (u, α)‖ ≤ (1 + 4 / 3 * aSing) * max ((11 / 10 * Cpsi) ^ 2 / 2
      + CKb M f R₀ * (Cpsi ^ 2 / 2)) ((1 / 2 + CKb M f R₀) * 1 ^ 2) / dltU u := by
  have hK := norm_KzV_le M f hz hε
  have hCK : 0 ≤ CKb M f R₀ := (norm_nonneg _).trans (hK α hα)
  obtain ⟨hint, hval⟩ := H.action hF hρ hα (analyticOnNhd_KzV M f z ε _).continuousOn hK hB hδ hre
  have hδa : dltU u ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u.im]
  have hT := tStar_pos
  have hP : ∀ t ≤ 0, ‖Two.Pgr (FW M f h ν z ε) (U t, Two.shiftA α (ν, 1 / h) t)‖
      ≤ 11 / 10 * ‖psi0 (U t)‖ := by
    intro t ht
    rw [Two.Pgr_eq' hρ (p := (U t, Two.shiftA α (ν, 1 / h) t)) (H.mem t ht), norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one]
    linarith [hE t ht]
  have hmain := lemma_6_1_item1 (q := fun t => q0C (U t))
    (p := fun t => Two.Pgr (FW M f h ν z ε) (U t, Two.shiftA α (ν, 1 / h) t))
    (K := fun t => KzV M f z ε (Two.shiftA α (ν, 1 / h) t)) (P := 11 / 10 * Cpsi)
    (Q := Cpsi ^ 2 / 2) (κ := CKb M f R₀) (c := 1) hδ hδa hT.le (by positivity) hCK le_rfl hint
    (fun t _ => hK _ (Two.shiftA_mem hα _ t)) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · rw [hval] at hmain
    exact hmain
  · have h1 := (H.near_bounds hδ hre ht).1
    refine (hP t ht.2).trans ?_
    calc 11 / 10 * ‖psi0 (U t)‖ ≤ 11 / 10 * (Cpsi / (dltU u + |t|)) := by gcongr
      _ = _ := by ring
  · have h1 := (H.near_bounds hδ hre ht).1
    have h2 : Complex.cos (q0C (U t)) = cosq0 (U t) := by
      rcases H.strip t ht.2 with h5 | h5
      · exact cos_q0C h5
      · exact cos_q0C_strip h5
    have h3 : 1 - Complex.cos (q0C (U t)) = psi0 (U t) ^ 2 / 2 := by
      rw [h2, cosq0]
      ring
    rw [h3, norm_div, norm_pow, Complex.norm_ofNat]
    calc ‖psi0 (U t)‖ ^ 2 / 2 ≤ (Cpsi / (dltU u + |t|)) ^ 2 / 2 := by gcongr
      _ = _ := by
          rw [div_pow]
          ring
  · obtain ⟨h1, h2⟩ := H.far_bounds ht
    have ht0 : t ≤ 0 := by linarith
    have h3 := norm_q0C_le h1
    have h4 := hP t ht0
    have h5 := norm_psi0_le h1
    have h6 : Real.exp (9 / 10 * (t + tStar)) ≤ Real.exp ((t + tStar) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h7 := Real.exp_pos ((t + tStar) / 2)
    linarith

/-! ## Item 2: the first variation -/

/-- The first formula (6.3): **`∂_α T^u(u, α) = ∫_{-∞}^0 ∂_α K(α + ωt)(1 - cos q) dt`** in every
direction `v` of the angles. -/
theorem TuW_deriv_angle {M : TrigPoly} (f : ι → TrigPoly2) {R₀ h ν ρ B B' : ℝ} {z : ℂ}
    {ε : ι → ℂ} (hz : ‖z‖ ≤ R₀) (hε : epsN ε ≤ 1) (hρ : 0 ≤ ρ)
    (hF : Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε)) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {u : ℂ} (hδ : 0 < dltU u) (hre : |u.re| ≤ 1 / 32 * dltU u) {U : ℝ → ℂ}
    (H : IsHalfLabel (FW M f h ν z ε) (ν, 1 / h) ρ α u U) {v : ℂ × ℂ}
    (hv : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1) :
    IntegrableOn (fun t : ℝ => dir2 v (KzV M f z ε) (Two.shiftA α (ν, 1 / h) t)
      * (1 - Complex.cos (q0C (U t)))) (Iic 0) ∧
    dir2 v (fun β => TuW M f h ν z ε (u, β)) α = ∫ t in Iic (0 : ℝ),
      dir2 v (KzV M f z ε) (Two.shiftA α (ν, 1 / h) t) * (1 - Complex.cos (q0C (U t))) := by
  obtain ⟨CU, CT', hw⟩ := H.weights hδ hre
  obtain ⟨σ', hσ'⟩ : ∃ x : ℝ, x = (max |α.1.im| |α.2.im| + 1) / 2 := ⟨_, rfl⟩
  have hm : max |α.1.im| |α.2.im| < 1 := max_lt hα.1 hα.2
  have hασ : α ∈ polyStrip σ' := by
    rw [hσ']
    constructor
    · linarith [le_max_left |α.1.im| |α.2.im|]
    · linarith [le_max_right |α.1.im| |α.2.im|]
  obtain ⟨h1, h2⟩ := hF.deriv_angle (analyticOnNhd_KzV M f z ε _) (norm_KzV_le M f hz hε) hv
    (g := 1 - σ') (by rw [hσ']; linarith) (by ring) hασ H.mem
    (fun t ht => Two.psi0_ne_zero_Drho hρ (H.mem t ht)) (fun t ht => (H.deriv t ht).congr_deriv (by
      unfold Two.Efun
      ring)) (fun t ht => (hw t ht).1) (fun t ht => (hw t ht).2)
  have hcos : ∀ t ∈ Iic (0 : ℝ), dir2 v (KzV M f z ε) (Two.shiftA α (ν, 1 / h) t)
      * (1 - Complex.cos (q0C (U t))) = dir2 v (KzV M f z ε) (Two.shiftA α (ν, 1 / h) t)
        * (psi0 (U t) ^ 2 / 2) := by
    intro t ht
    have h3 : Complex.cos (q0C (U t)) = cosq0 (U t) := by
      rcases H.strip t ht with h5 | h5
      · exact cos_q0C h5
      · exact cos_q0C_strip h5
    rw [h3, cosq0]
    ring
  refine ⟨(integrableOn_congr_fun hcos measurableSet_Iic).mpr h1, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Iic hcos, ← h2, H.zero]
  unfold dir2 TuW
  rw [fderiv_add_const]

/-- The unit vector `e_i` of the space of the weak amplitudes. -/
def eB [DecidableEq ι] (i j : ι) : ℂ := if j = i then 1 else 0

theorem KzV_add_eB [DecidableEq ι] (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) (i : ι)
    (s : ℂ) (β : ℂ × ℂ) :
    KzV M f z (ε + s • eB i) β = KzV M f z ε β + s * (f i).evalC β := by
  have h2 : ∀ j, (ε + s • eB i) j * (f j).evalC β
      = ε j * (f j).evalC β + (if j = i then s * (f i).evalC β else 0) := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eB]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      ring
    · simp only [hj, ite_false]
      ring
  unfold KzV Vweak
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- The second formula (6.3): **`∂_{ε_i} T^u(u, α) = ∫_{-∞}^0 f_i(α + ωt)(1 - cos q) dt`**. The
family of solutions `F(z, ε + s e_i)`, `|s| < r₁`, is assumed to exist with uniform bounds. -/
theorem TuW_deriv_eps [DecidableEq ι] {M : TrigPoly} (f : ι → TrigPoly2) {h ν ρ B B' r₁ : ℝ}
    {z : ℂ} {ε : ι → ℂ} (i : ι) (hr₁ : 0 < r₁) (hρ : 0 ≤ ρ)
    (hfam : ∀ s ∈ ball (0 : ℂ) r₁, Two.IsSol (KzV M f z (ε + s • eB i)) (ν, 1 / h)
      (Two.Drho ρ) 1 B B' (FW M f h ν z (ε + s • eB i)))
    (hhol : ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1, DifferentiableOn ℂ
      (fun s : ℂ => dirD (1, 0, 0) (FW M f h ν z (ε + s • eB i)) p) (ball 0 r₁))
    {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) {u : ℂ} (hδ : 0 < dltU u)
    (hre : |u.re| ≤ 1 / 32 * dltU u) {U : ℝ → ℂ}
    (H : IsHalfLabel (FW M f h ν z ε) (ν, 1 / h) ρ α u U) :
    IntegrableOn (fun t : ℝ => (f i).evalC (Two.shiftA α (ν, 1 / h) t)
      * (1 - Complex.cos (q0C (U t)))) (Iic 0) ∧
    HasDerivAt (fun s : ℂ => TuW M f h ν z (ε + s • eB i) (u, α))
      (∫ t in Iic (0 : ℝ), (f i).evalC (Two.shiftA α (ν, 1 / h) t)
        * (1 - Complex.cos (q0C (U t)))) 0 := by
  obtain ⟨CU, CT', hw⟩ := H.weights hδ hre
  have e0 : ε + (0 : ℂ) • eB i = ε := by rw [zero_smul, add_zero]
  have hsub : ball (0 : ℂ) (r₁ / 2) ⊆ ball 0 r₁ := ball_subset_ball (by linarith)
  have hLip : ∀ s ∈ ball (0 : ℂ) (r₁ / 2), ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1,
      ‖dirD (1, 0, 0) (FW M f h ν z (ε + s • eB i)) p
        - dirD (1, 0, 0) (FW M f h ν z (ε + (0 : ℂ) • eB i)) p‖
        ≤ 2 / r₁ * B * ‖s‖ * mWeight p.1 := by
    intro s hs p hp
    rw [mem_ball_zero_iff] at hs
    have hg : DifferentiableOn ℂ (fun s : ℂ => dirD (1, 0, 0) (FW M f h ν z
        (ε + s • eB i)) p - psi0 p.1 ^ 2) (ball 0 r₁) := (hhol p hp).sub_const _
    have h3 := Two.norm_sub_zero_le (M := mWeight p.1 * B) hr₁ hg
      (fun s' hs' => (hfam s' hs').bound_w p hp) (τ := s) hs
    simp only [sub_sub_sub_cancel_right] at h3
    refine h3.trans (le_of_eq ?_)
    ring
  have hKe : ∀ s ∈ ball (0 : ℂ) (r₁ / 2), ∀ β ∈ polyStrip 1,
      ‖KzV M f z (ε + s • eB i) β - KzV M f z (ε + (0 : ℂ) • eB i) β - s * (f i).evalC β‖
        ≤ 0 * ‖s‖ ^ 2 := by
    intro s _ β _
    rw [KzV_add_eB, e0, show KzV M f z ε β + s * (f i).evalC β - KzV M f z ε β
      - s * (f i).evalC β = 0 by ring, norm_zero, zero_mul]
  have hUd : ∀ t ≤ 0, HasDerivAt U (dirD (1, 0, 0) (FW M f h ν z (ε + (0 : ℂ) • eB i))
      (U t, Two.shiftA α (ν, 1 / h) t) / psi0 (U t) ^ 2) t := by
    intro t ht
    rw [e0]
    refine (H.deriv t ht).congr_deriv ?_
    unfold Two.Efun
    ring
  obtain ⟨h1, h2⟩ := Two.first_variation (r := r₁ / 2) (F := fun s => FW M f h ν z (ε + s • eB i))
    (K := fun s => KzV M f z (ε + s • eB i)) (k := (f i).evalC) (CL := 2 / r₁ * B) (CK := 0)
    (Ck := (f i).wnorm 1) (CU := CU) (CT := CT') (by positivity) (fun s hs => hfam s (hsub hs))
    le_rfl hLip hKe (Two.TrigPoly2.continuous_evalC _).continuousOn
    (fun β hβ => Two.TrigPoly2.norm_evalC_le _ hβ) hα H.mem
    (fun t ht => Two.psi0_ne_zero_Drho hρ (H.mem t ht)) hUd (fun t ht => (hw t ht).1)
    (fun t ht => (hw t ht).2)
  have hcos : ∀ t ∈ Iic (0 : ℝ), (f i).evalC (Two.shiftA α (ν, 1 / h) t)
      * (1 - Complex.cos (q0C (U t))) = (f i).evalC (Two.shiftA α (ν, 1 / h) t)
        * (psi0 (U t) ^ 2 / 2) := by
    intro t ht
    have h3 : Complex.cos (q0C (U t)) = cosq0 (U t) := by
      rcases H.strip t ht with h5 | h5
      · exact cos_q0C h5
      · exact cos_q0C_strip h5
    rw [h3, cosq0]
    ring
  refine ⟨(integrableOn_congr_fun hcos measurableSet_Iic).mpr h1, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Iic hcos]
  rw [H.zero] at h2
  unfold TuW
  exact h2.add_const 4

/-! ## Items 3–5: the equations -/

theorem dirD_TuW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ)
    (v p : ℂ × ℂ × ℂ) : dirD v (TuW M f h ν z ε) p = dirD v (FW M f h ν z ε) p := by
  unfold dirD TuW
  rw [fderiv_add_const]

theorem dirD_TsW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ)
    (v p : ℂ × ℂ × ℂ) : dirD v (TsW M f h ν z ε) p = dirD v (TuW M f h ν z ε) (-p) := by
  unfold dirD TsW
  rw [fderiv_fun_neg, fderiv_neg_arg]
  simp

/-- `∂_u T^u = ψ₀ p^u` (Lemma 6.1, item 2). -/
theorem TuW_deriv_u {M : TrigPoly} (f : ι → TrigPoly2) {h ν ρ : ℝ} {z : ℂ} {ε : ι → ℂ}
    (hρ : 0 ≤ ρ) {u : ℂ} (hu : u ∈ Two.Drho ρ) (α : ℂ × ℂ) :
    dirD (1, 0, 0) (TuW M f h ν z ε) (u, α) = psi0 u * pU M f h ν u α z ε := by
  have hψ := Two.psi0_ne_zero_Drho hρ hu
  rw [dirD_TuW]
  unfold pU Two.Pgr
  field_simp

/-- `∂_u T^s = ψ₀ p^s`, `p^s(u, α) = p^u(-u, -α)` (Lemma 6.1, item 3). -/
theorem TsW_deriv_u {M : TrigPoly} (f : ι → TrigPoly2) {h ν ρ : ℝ} {z : ℂ} {ε : ι → ℂ}
    (hρ : 0 ≤ ρ) {u : ℂ} (hu : -u ∈ Two.Drho ρ) (α : ℂ × ℂ) :
    dirD (1, 0, 0) (TsW M f h ν z ε) (u, α) = psi0 u * pU M f h ν (-u) (-α) z ε := by
  rw [dirD_TsW]
  have h1 := TuW_deriv_u (M := M) f (h := h) (ν := ν) (z := z) (ε := ε) hρ hu (-α)
  rw [psi0_neg] at h1
  exact h1

/-- **The Hamilton–Jacobi equation (6.4)** for `T^u` and for `T^s` (Lemma 6.1, item 3). -/
theorem TuW_TsW_hj {M : TrigPoly} (f : ι → TrigPoly2) {h ν ρ B B' : ℝ} {z : ℂ} {ε : ι → ℂ}
    (hF : Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε)) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {u : ℂ} :
    (u ∈ Two.Drho ρ → dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (TuW M f h ν z ε) (u, α)
      + dirD (1, 0, 0) (TuW M f h ν z ε) (u, α) ^ 2 / (2 * psi0 u ^ 2)
      - KzV M f z ε α * psi0 u ^ 2 / 2 = 0) ∧
    (-u ∈ Two.Drho ρ → dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (TsW M f h ν z ε) (u, α)
      + dirD (1, 0, 0) (TsW M f h ν z ε) (u, α) ^ 2 / (2 * psi0 u ^ 2)
      - KzV M f z ε α * psi0 u ^ 2 / 2 = 0) := by
  constructor
  · intro hu
    have h1 := hF.hj (u, α) ⟨hu, hα⟩
    rw [dirD_TuW, dirD_TuW]
    exact h1
  · intro hu
    have hα' : -α ∈ polyStrip 1 := by
      constructor
      · simpa using hα.1
      · simpa using hα.2
    have h1 := hF.hj (-u, -α) ⟨hu, hα'⟩
    rw [dirD_TsW, dirD_TsW, dirD_TuW, dirD_TuW]
    simp only [KzV_neg, psi0_neg] at h1
    exact h1

/-- **The transport equation (6.5)**: `[(1 + E)∂_u + ω·∂_α]𝒟 = 0`, `1 + E = (p^u + p^s)/(2ψ₀)`
(Lemma 6.1, item 4). -/
theorem DW_transport {M : TrigPoly} (f : ι → TrigPoly2) {h ν ρ B B' : ℝ} {z : ℂ} {ε : ι → ℂ}
    (hρ : 0 ≤ ρ) (hF : Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε))
    {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) {u : ℂ} (hu : u ∈ Two.Drho ρ) (hu' : -u ∈ Two.Drho ρ) :
    (pU M f h ν u α z ε + pU M f h ν (-u) (-α) z ε) / (2 * psi0 u)
        * dirD (1, 0, 0) (DW M f h ν z ε) (u, α)
      + dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (DW M f h ν z ε) (u, α) = 0 := by
  have hψ := Two.psi0_ne_zero_Drho hρ hu
  have hα' : -α ∈ polyStrip 1 := by
    constructor
    · simpa using hα.1
    · simpa using hα.2
  have hd1 : DifferentiableAt ℂ (TuW M f h ν z ε) (u, α) :=
    (hF.analytic (u, α) ⟨hu, hα⟩).differentiableAt.add_const 4
  have hd2 : DifferentiableAt ℂ (TsW M f h ν z ε) (u, α) := by
    have h1 : DifferentiableAt ℂ (TuW M f h ν z ε) (-(u, α)) :=
      (hF.analytic (-u, -α) ⟨hu', hα'⟩).differentiableAt.add_const 4
    exact (DifferentiableAt.comp (g := TuW M f h ν z ε) (f := fun p : ℂ × ℂ × ℂ => -p) (u, α) h1
      differentiableAt_id.neg).neg
  have hD : ∀ v, dirD v (DW M f h ν z ε) (u, α)
      = dirD v (TuW M f h ν z ε) (u, α) - dirD v (TsW M f h ν z ε) (u, α) := by
    intro v
    unfold dirD DW
    rw [fderiv_fun_sub hd1 hd2]
    rfl
  obtain ⟨h1, h2⟩ := TuW_TsW_hj f hF hα (u := u)
  have h3 := h1 hu
  have h4 := h2 hu'
  rw [hD, hD, TuW_deriv_u f hρ hu α, TsW_deriv_u f hρ hu' α]
  rw [TuW_deriv_u f hρ hu α] at h3
  rw [TsW_deriv_u f hρ hu' α] at h4
  field_simp at h3 h4 ⊢
  linear_combination h3 - h4

/-- `𝒟(0, α) = T^u(0, α) + T^u(0, -α)`, an even function of `α` (Lemma 6.1, item 5). -/
theorem DW_zero (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (α : ℂ × ℂ) :
    DW M f h ν z ε (0, α) = TuW M f h ν z ε (0, α) + TuW M f h ν z ε (0, -α) ∧
      DW M f h ν z ε (0, -α) = DW M f h ν z ε (0, α) := by
  have h1 : ∀ β : ℂ × ℂ, DW M f h ν z ε (0, β)
      = TuW M f h ν z ε (0, β) + TuW M f h ν z ε (0, -β) := by
    intro β
    unfold DW TsW
    rw [sub_neg_eq_add]
    congr 2
    simp
  refine ⟨h1 α, ?_⟩
  rw [h1, h1, neg_neg]
  ring

end

end Separatrix.Dynamics
