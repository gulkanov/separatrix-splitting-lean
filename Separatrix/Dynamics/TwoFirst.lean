module

public import Separatrix.Dynamics.TwoReal

/-!
# The first variation of the solution of the Hamilton–Jacobi equation

The problem with the weak term, formula (6.3). Let `F`, `F'` be solutions of (6.4) for the
functions `K`, `K'` with the same frequencies, and let `U` be a label trajectory of `F`,
`U' = ∂_u F(U, α + ωt)/ψ₀(U)²`. Then along it

`d/dt [F' - F](U, α + ωt) = (K' - K)(α + ωt) ψ₀(U)²/2 - (∂_u F' - ∂_u F)²/(2ψ₀²)`.

The last term is of the second order, so for a family of solutions the derivative in the parameter
is the integral of `∂K ψ₀²/2 = ∂K (1 - cos q⁰(U))` along the trajectory. No differentiation of the
trajectories in the parameter is needed.

* `shiftA`: `α + ωt`; `hasDerivAt_along`: the identity above.
* `hasDerivAt_of_sq_bound`: `|f(s) - f(0) - sA| ≤ C|s|²` near `0` implies `f'(0) = A`.
* `first_variation`: **the first variation** for a family `F_s` with `K_s = K_0 + sk + O(s²)`.

The two formulas (6.3) are its consequences: the derivative in the weak amplitude at `τ = 0` is
`deriv_tau_TF` (`Dynamics/TwoVar.lean`), and the derivative in the phase is `SmallSol.deriv_angle`
(`Dynamics/TwoAction.lean`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-- `α + ωt`. -/
def shiftA (α : ℂ × ℂ) (ω : ℝ × ℝ) (t : ℝ) : ℂ × ℂ := (α.1 + t * ω.1, α.2 + t * ω.2)

theorem shiftA_zero (α : ℂ × ℂ) (ω : ℝ × ℝ) : shiftA α ω 0 = α := by
  unfold shiftA
  simp

theorem shiftA_mem {α : ℂ × ℂ} {σ : ℝ} (hα : α ∈ polyStrip σ) (ω : ℝ × ℝ) (t : ℝ) :
    shiftA α ω t ∈ polyStrip σ := by
  unfold shiftA
  refine ⟨?_, ?_⟩
  · have : (α.1 + (t : ℂ) * ω.1).im = α.1.im := by simp
    change |(α.1 + (t : ℂ) * ω.1).im| < σ
    rw [this]
    exact hα.1
  · have : (α.2 + (t : ℂ) * ω.2).im = α.2.im := by simp
    change |(α.2 + (t : ℂ) * ω.2).im| < σ
    rw [this]
    exact hα.2

theorem continuous_shiftA (α : ℂ × ℂ) (ω : ℝ × ℝ) : Continuous (shiftA α ω) := by
  unfold shiftA
  fun_prop

/-- **The derivative of `F' - F` along a trajectory of `F`.** -/
theorem hasDerivAt_along {K K' : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B₁ B₁' B₂ B₂' : ℝ}
    {F F' : ℂ × ℂ × ℂ → ℂ} (hF : IsSol K ω D σ B₁ B₁' F) (hF' : IsSol K' ω D σ B₂ B₂' F')
    {U : ℝ → ℂ} {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) {t : ℝ} (hUD : U t ∈ D)
    (hψ : psi0 (U t) ≠ 0)
    (hU : HasDerivAt U (dirD (1, 0, 0) F (U t, shiftA α ω t) / psi0 (U t) ^ 2) t) :
    HasDerivAt (fun s : ℝ => F' (U s, shiftA α ω s) - F (U s, shiftA α ω s))
      ((K' (shiftA α ω t) - K (shiftA α ω t)) * (psi0 (U t) ^ 2 / 2)
        - (dirD (1, 0, 0) F' (U t, shiftA α ω t) - dirD (1, 0, 0) F (U t, shiftA α ω t)) ^ 2
          / (2 * psi0 (U t) ^ 2)) t := by
  have hp : ((U t, shiftA α ω t) : ℂ × ℂ × ℂ) ∈ D ×ˢ polyStrip σ := ⟨hUD, shiftA_mem hα ω t⟩
  have hc : HasDerivAt (fun s : ℝ => ((U s, shiftA α ω s) : ℂ × ℂ × ℂ))
      (dirD (1, 0, 0) F (U t, shiftA α ω t) / psi0 (U t) ^ 2, (ω.1 : ℂ), (ω.2 : ℂ)) t := by
    refine hU.prodMk (HasDerivAt.prodMk ?_ ?_)
    · have := ((hasDerivAt_id t).ofReal_comp.mul_const (ω.1 : ℂ)).const_add α.1
      simpa using this
    · have := ((hasDerivAt_id t).ofReal_comp.mul_const (ω.2 : ℂ)).const_add α.2
      simpa using this
  have h1 := ((hF.analytic _ hp).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    hc
  have h2 := ((hF'.analytic _ hp).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    hc
  have h3 := hF.hj _ hp
  have h4 := hF'.hj _ hp
  refine (h2.sub h1).congr_deriv ?_
  simp only at h3 h4
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars']
  obtain ⟨w, hw⟩ : ∃ w, w = dirD (1, 0, 0) F (U t, shiftA α ω t) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = dirD (1, 0, 0) F' (U t, shiftA α ω t) := ⟨_, rfl⟩
  have e : ∀ (G : ℂ × ℂ × ℂ → ℂ) (q : ℂ), fderiv ℂ G (U t, shiftA α ω t) (q, (ω.1 : ℂ), (ω.2 : ℂ))
      = q * dirD (1, 0, 0) G (U t, shiftA α ω t)
        + dirD (0, (ω.1 : ℂ), (ω.2 : ℂ)) G (U t, shiftA α ω t) := by
    intro G q
    unfold dirD
    have e1 : ((q, (ω.1 : ℂ), (ω.2 : ℂ)) : ℂ × ℂ × ℂ)
        = q • ((1, 0, 0) : ℂ × ℂ × ℂ) + (0, (ω.1 : ℂ), (ω.2 : ℂ)) := by ext <;> simp
    rw [e1, map_add, map_smul, smul_eq_mul]
  rw [e, e, ← hw, ← hw']
  rw [← hw] at h3
  rw [← hw'] at h4
  have h5 : dirD (0, (ω.1 : ℂ), (ω.2 : ℂ)) F (U t, shiftA α ω t)
      = K (shiftA α ω t) * psi0 (U t) ^ 2 / 2 - w ^ 2 / (2 * psi0 (U t) ^ 2) := by
    linear_combination h3
  have h6 : dirD (0, (ω.1 : ℂ), (ω.2 : ℂ)) F' (U t, shiftA α ω t)
      = K' (shiftA α ω t) * psi0 (U t) ^ 2 / 2 - w' ^ 2 / (2 * psi0 (U t) ^ 2) := by
    linear_combination h4
  rw [h5, h6]
  field_simp
  ring

/-- `|f(s) - f(0) - s A| ≤ C|s|²` for `|s| < r` implies `f'(0) = A`. -/
theorem hasDerivAt_of_sq_bound {f : ℂ → ℂ} {A : ℂ} {C r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ ball (0 : ℂ) r, ‖f s - f 0 - s * A‖ ≤ C * ‖s‖ ^ 2) : HasDerivAt f A 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun s : ℂ => f s - f 0 - (s - 0) • A) =O[𝓝 0] fun s : ℂ => ‖s‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with s hs
    rw [sub_zero, smul_eq_mul, norm_pow, norm_norm]
    exact h s hs
  refine h1.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hc)] with s hs
  rw [mem_ball_zero_iff] at hs
  rw [sub_zero, norm_pow, norm_norm, sq]
  exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)

/-- **The first variation**: for a family `F_s` of solutions of (6.4) with `K_s = K_0 + s k + O(s²)`
and `|∂_u F_s - ∂_u F_0| ≤ C_L |s| m`, the derivative of `F_s(U(0), α)` at `s = 0` is the integral
of `k(α + ωt) ψ₀(U)²/2` along the trajectory `U` of `F_0`. -/
theorem first_variation {F : ℂ → ℂ × ℂ × ℂ → ℂ} {K : ℂ → ℂ × ℂ → ℂ} {k : ℂ × ℂ → ℂ} {ω : ℝ × ℝ}
    {D : Set ℂ} {σ r B B' CL CK Ck CU CT : ℝ} (hr : 0 < r)
    (hsol : ∀ s ∈ ball (0 : ℂ) r, IsSol (K s) ω D σ B B' (F s))
    (hCK : 0 ≤ CK)
    (hLip : ∀ s ∈ ball (0 : ℂ) r, ∀ p ∈ D ×ˢ polyStrip σ,
      ‖dirD (1, 0, 0) (F s) p - dirD (1, 0, 0) (F 0) p‖ ≤ CL * ‖s‖ * mWeight p.1)
    (hK : ∀ s ∈ ball (0 : ℂ) r, ∀ α ∈ polyStrip σ, ‖K s α - K 0 α - s * k α‖ ≤ CK * ‖s‖ ^ 2)
    (hkc : ContinuousOn k (polyStrip σ)) (hkb : ∀ α ∈ polyStrip σ, ‖k α‖ ≤ Ck)
    {U : ℝ → ℂ} {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) (hUD : ∀ t ≤ 0, U t ∈ D)
    (hψ : ∀ t ≤ 0, psi0 (U t) ≠ 0)
    (hU : ∀ t ≤ 0, HasDerivAt U (dirD (1, 0, 0) (F 0) (U t, shiftA α ω t) / psi0 (U t) ^ 2) t)
    (hdec : ∀ t ≤ 0, mWeight (U t) ≤ CU * Real.exp t)
    (htanh : ∀ t ≤ 0, 1 + ‖Complex.tanh (U t)‖ ≤ CT) :
    IntegrableOn (fun t : ℝ => k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) (Iic 0) ∧
      HasDerivAt (fun s => F s (U 0, α))
        (∫ t in Iic (0 : ℝ), k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) 0 := by
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hCU : 0 ≤ CU := by
    have := (mWeight_nonneg (U 0)).trans (hdec 0 le_rfl)
    rwa [Real.exp_zero, mul_one] at this
  have hCT : 0 ≤ CT := le_trans (by positivity) (htanh 0 le_rfl)
  have hCk : 0 ≤ Ck := (norm_nonneg _).trans (hkb α hα)
  have hexp : IntegrableOn (fun t : ℝ => Real.exp t) (Iic 0) := integrableOn_exp_Iic 0
  -- `|ψ₀²/2| ≤ C_U e^t` and `m²/(2|ψ₀|²) ≤ C_U C_T e^t`
  have hψ2 : ∀ t ≤ 0, ‖psi0 (U t) ^ 2 / 2‖ ≤ CU * Real.exp t := by
    intro t ht
    refine le_trans ?_ (hdec t ht)
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    unfold mWeight
    have h1 := norm_nonneg (Complex.tanh (U t))
    nlinarith [sq_nonneg ‖psi0 (U t)‖]
  have hmm : ∀ t ≤ 0, mWeight (U t) ^ 2 / ‖2 * psi0 (U t) ^ 2‖ ≤ CU * CT * Real.exp t := by
    intro t ht
    have h0 : 0 < ‖psi0 (U t)‖ ^ 2 := by
      have := norm_pos_iff.mpr (hψ t ht)
      positivity
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have e : mWeight (U t) ^ 2 / (2 * ‖psi0 (U t)‖ ^ 2)
        = mWeight (U t) * (1 + ‖Complex.tanh (U t)‖) / 2 := by
      unfold mWeight
      field_simp
    rw [e]
    have h1 := hdec t ht
    have h2 := htanh t ht
    have h3 := mWeight_nonneg (U t)
    calc mWeight (U t) * (1 + ‖Complex.tanh (U t)‖) / 2
        ≤ (CU * Real.exp t) * CT / 2 := by gcongr
      _ ≤ CU * CT * Real.exp t := by
          have : 0 ≤ CU * CT * Real.exp t := by positivity
          linarith
  have hUc : ContinuousOn U (Iic 0) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  -- the leading integrand
  have hlead : IntegrableOn (fun t : ℝ => k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) (Iic 0) := by
    refine Integrable.mono' (hexp.const_mul (Ck * CU)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
      refine (hkc.comp (continuous_shiftA α ω).continuousOn fun t _ => shiftA_mem hα ω t).mul ?_
      refine (ContinuousOn.pow ?_ 2).div_const 2
      intro t ht
      have hc : Complex.cosh (U t) ≠ 0 := fun h => hψ t ht (by rw [psi0, h, div_zero])
      have h1 : ContinuousAt psi0 (U t) := by
        have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
        rw [e]
        exact continuousAt_const.div Complex.continuous_cosh.continuousAt hc
      exact (h1.comp (hU t ht).continuousAt).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul]
      calc ‖k (shiftA α ω t)‖ * ‖psi0 (U t) ^ 2 / 2‖ ≤ Ck * (CU * Real.exp t) :=
            mul_le_mul (hkb _ (shiftA_mem hα ω t)) (hψ2 t ht) (norm_nonneg _) hCk
        _ = Ck * CU * Real.exp t := by ring
  refine ⟨hlead, hasDerivAt_of_sq_bound (C := (CK * CU + CL ^ 2 * (CU * CT))) hr fun s hs => ?_⟩
  -- the identity along the trajectory
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t =>
      (K s (shiftA α ω t) - K 0 (shiftA α ω t)) * (psi0 (U t) ^ 2 / 2)
        - (dirD (1, 0, 0) (F s) (U t, shiftA α ω t) - dirD (1, 0, 0) (F 0) (U t, shiftA α ω t)) ^ 2
          / (2 * psi0 (U t) ^ 2) := ⟨_, rfl⟩
  have hd : ∀ t ∈ Iic (0 : ℝ), HasDerivAt
      (fun s' : ℝ => F s (U s', shiftA α ω s') - F 0 (U s', shiftA α ω s')) (g t) t := by
    intro t ht
    rw [hg]
    exact hasDerivAt_along (hsol 0 h0r) (hsol s hs) hα (hUD t ht) (hψ t ht) (hU t ht)
  -- the second-order remainder
  have hrem : ∀ t ≤ 0, ‖g t - s * (k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2))‖
      ≤ (CK * CU + CL ^ 2 * (CU * CT)) * ‖s‖ ^ 2 * Real.exp t := by
    intro t ht
    have h1 := hK s hs _ (shiftA_mem hα ω t)
    have h2 := hLip s hs (U t, shiftA α ω t) ⟨hUD t ht, shiftA_mem hα ω t⟩
    simp only at h2
    have e : g t - s * (k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2))
        = (K s (shiftA α ω t) - K 0 (shiftA α ω t) - s * k (shiftA α ω t)) * (psi0 (U t) ^ 2 / 2)
          - (dirD (1, 0, 0) (F s) (U t, shiftA α ω t)
            - dirD (1, 0, 0) (F 0) (U t, shiftA α ω t)) ^ 2 / (2 * psi0 (U t) ^ 2) := by
      rw [hg]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h5 : ‖(dirD (1, 0, 0) (F s) (U t, shiftA α ω t)
        - dirD (1, 0, 0) (F 0) (U t, shiftA α ω t)) ^ 2 / (2 * psi0 (U t) ^ 2)‖
        = ‖dirD (1, 0, 0) (F s) (U t, shiftA α ω t)
          - dirD (1, 0, 0) (F 0) (U t, shiftA α ω t)‖ ^ 2 / ‖2 * psi0 (U t) ^ 2‖ := by
      rw [norm_div, norm_pow]
    rw [norm_mul, h5]
    have h3 : ‖dirD (1, 0, 0) (F s) (U t, shiftA α ω t)
        - dirD (1, 0, 0) (F 0) (U t, shiftA α ω t)‖ ^ 2 / ‖2 * psi0 (U t) ^ 2‖
        ≤ (CL * ‖s‖) ^ 2 * (CU * CT * Real.exp t) := by
      calc _ ≤ (CL * ‖s‖ * mWeight (U t)) ^ 2 / ‖2 * psi0 (U t) ^ 2‖ := by gcongr
        _ = (CL * ‖s‖) ^ 2 * (mWeight (U t) ^ 2 / ‖2 * psi0 (U t) ^ 2‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmm t ht) (by positivity)
    calc _ ≤ CK * ‖s‖ ^ 2 * (CU * Real.exp t) + (CL * ‖s‖) ^ 2 * (CU * CT * Real.exp t) :=
          add_le_add (mul_le_mul h1 (hψ2 t ht) (norm_nonneg _) (by positivity)) h3
      _ = _ := by ring
  have hgi : IntegrableOn g (Iic 0) := by
    have h1 : IntegrableOn (fun t => g t - s * (k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)))
        (Iic 0) := by
      refine Integrable.mono' (hexp.const_mul ((CK * CU + CL ^ 2 * (CU * CT)) * ‖s‖ ^ 2)) ?_ ?_
      · have hm : AEStronglyMeasurable g (volume.restrict (Iic 0)) := by
          have h2 := (measurable_deriv (𝕜 := ℝ) (fun s' : ℝ =>
            F s (U s', shiftA α ω s') - F 0 (U s', shiftA α ω s'))).aestronglyMeasurable
              (μ := volume.restrict (Iic 0))
          refine h2.congr ((ae_restrict_iff' measurableSet_Iic).mpr
            (Eventually.of_forall fun t ht => (hd t ht).deriv))
        exact hm.sub (hlead.aestronglyMeasurable.const_mul s)
      · exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => hrem t ht)
    refine (h1.add (hlead.const_mul s)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  -- the limit at `-∞`
  have hlim : Tendsto (fun s' : ℝ => F s (U s', shiftA α ω s') - F 0 (U s', shiftA α ω s')) atBot
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * |B'| * CU * Real.exp t) atBot (𝓝 0) := by
      have := Real.tendsto_exp_atBot.const_mul (2 * |B'| * CU)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_le_atBot 0] with t ht
    have h2 := (hsol s hs).bound_T (U t, shiftA α ω t) ⟨hUD t ht, shiftA_mem hα ω t⟩
    have h3 := (hsol 0 h0r).bound_T (U t, shiftA α ω t) ⟨hUD t ht, shiftA_mem hα ω t⟩
    simp only at h2 h3
    have h4 : mWeight (U t) * B' ≤ CU * Real.exp t * |B'| :=
      mul_le_mul (hdec t ht) (le_abs_self _) (by
        by_contra hneg
        have := (norm_nonneg _).trans h2
        have h5 := mWeight_nonneg (U t)
        rcases h5.eq_or_lt with h6 | h6
        · exact hψ t ht (by
            unfold mWeight at h6
            have h7 : ‖psi0 (U t)‖ ^ 2 = 0 := by
              have h8 := norm_nonneg (Complex.tanh (U t))
              nlinarith [sq_nonneg ‖psi0 (U t)‖]
            exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h7))
        · exact hneg (nonneg_of_mul_nonneg_right this h6)) (by positivity)
    calc ‖F s (U t, shiftA α ω t) - F 0 (U t, shiftA α ω t)‖
        = ‖(F s (U t, shiftA α ω t) - 4 * Complex.tanh (U t))
            - (F 0 (U t, shiftA α ω t) - 4 * Complex.tanh (U t))‖ := by congr 1; ring
      _ ≤ mWeight (U t) * B' + mWeight (U t) * B' :=
          (norm_sub_le _ _).trans (add_le_add h2 h3)
      _ ≤ 2 * |B'| * CU * Real.exp t := by linarith
  have hint := integral_Iic_of_hasDerivAt_of_tendsto' hd hgi hlim
  rw [sub_zero, shiftA_zero] at hint
  have e : F s (U 0, α) - F 0 (U 0, α)
      - s * ∫ t in Iic (0 : ℝ), k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)
      = ∫ t in Iic (0 : ℝ), (g t - s * (k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2))) := by
    rw [integral_sub hgi (hlead.const_mul s), hint, integral_const_mul]
  rw [e]
  have h1 : ‖∫ t in Iic (0 : ℝ), (g t - s * (k (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)))‖
      ≤ ∫ t in Iic (0 : ℝ), (CK * CU + CL ^ 2 * (CU * CT)) * ‖s‖ ^ 2 * Real.exp t :=
    norm_integral_le_of_norm_le (hexp.const_mul _) ((ae_restrict_iff' measurableSet_Iic).mpr
      (Eventually.of_forall fun t ht => hrem t ht))
  refine h1.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_Iic_zero, mul_one]

end Two

end Separatrix.Dynamics
