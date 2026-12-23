module

public import Separatrix.Laplace.Interp

/-!
# The series `B^b` (Section 11.1)

For a solution family `S : Sol M p` and real `x` beyond a threshold `X ≥ 0` such that the real
points `y > X` lie in the common domain `Dom k` of the nodes,
`S.B k x θ = -∫_x^∞ 4 w_k(x', θ)/x'² dx'` is the coefficient of `z^{k-1}` in
`B^b(x, θ) = -∫_x^∞ 4 w^b(x', θ)/x'² dx'` (termwise in `z`). Then
* `∂ₓB_k = 4w_k/x²` (`Sol.hasDerivAt_B`) and `B_k = O(x^{-2})` (`Sol.norm_B_le`), as in the paper;
* the modes of `B_k` in `θ` are differentiable in `x`, with the modes of `4w_k/x²` as derivatives
  (`Sol.hasDerivAt_mode_B`); this is used in the form of Lemma 11.4 with `∂ₓ[B^u_k - B^s_k]^{[1]}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

theorem Reg.continuous_θ {S : Set ℂ} {d : ℂ → ℝ → ℂ} (h : Reg S d) {x : ℂ} (hx : x ∈ S) :
    Continuous (d x) :=
  h.cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hx, mem_univ _⟩

namespace Sol

variable {M p : ℂ → ℂ} (S : Sol M p)

/-- The integrand `4 w_k(x', θ)/x'²` of `B_k` on the real axis. -/
def bInt (k : ℕ) (θ : ℝ) (x' : ℝ) : ℂ := 4 * S.w k x' θ / (x' : ℂ) ^ 2

/-- `B_k(x, θ) = -∫_x^∞ 4 w_k(x', θ)/x'² dx'` for real `x`. -/
def B (k : ℕ) (x : ℝ) (θ : ℝ) : ℂ := -∫ x' in Ioi x, S.bInt k θ x'

variable {S} {k : ℕ} {X : ℝ}

theorem continuousOn_bInt (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) :
    ContinuousOn (fun q : ℝ × ℝ => S.bInt k q.2 q.1) (Ioi X ×ˢ univ) := by
  have hw : ContinuousOn (fun q : ℝ × ℝ => S.w k (q.1 : ℂ) q.2) (Ioi X ×ˢ univ) :=
    (S.reg_w k).cont.comp
      ((continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨hX q.1 hq.1, mem_univ _⟩
  have h1 : ContinuousOn (fun q : ℝ × ℝ => 4 * S.w k (q.1 : ℂ) q.2) (Ioi X ×ˢ univ) :=
    continuousOn_const.mul hw
  have h2 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) ^ 2) (Ioi X ×ˢ univ) :=
    ((continuous_ofReal.comp continuous_fst).pow 2).continuousOn
  exact h1.div h2 fun q hq =>
    pow_ne_zero 2 (ofReal_ne_zero.mpr (lt_of_le_of_lt hX0 hq.1).ne')

theorem continuous_bInt_θ (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {y : ℝ} (hy : X < y) :
    Continuous fun θ => S.bInt k θ y :=
  (continuous_const.mul ((S.reg_w k).continuous_θ (hX y hy))).div_const _

/-- `|4 w_k/x'²| ≤ 4C x'^{-3}`. -/
theorem exists_norm_bInt_le (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, X < y → ∀ θ : ℝ, ‖S.bInt k θ y‖ ≤ 4 * C * y ^ (-3 : ℝ) := by
  obtain ⟨C, hC⟩ := S.bound_w k
  refine ⟨max C 0, le_max_right _ _, fun y hy θ => ?_⟩
  have hy0 : 0 < y := lt_of_le_of_lt hX0 hy
  have h1 := hC y (hX y hy) θ
  rw [norm_real, Real.norm_eq_abs, abs_of_pos hy0] at h1
  have h1' : ‖S.w k y θ‖ ≤ max C 0 / y :=
    h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hy0.le)
  have h3 : y ^ (-3 : ℝ) = (y ^ 3)⁻¹ := by
    rw [Real.rpow_neg hy0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [bInt, norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hy0, h3,
    RCLike.norm_ofNat]
  calc 4 * ‖S.w k y θ‖ / y ^ 2 ≤ 4 * (max C 0 / y) / y ^ 2 := by gcongr
    _ = 4 * max C 0 * (y ^ 3)⁻¹ := by field_simp

theorem integrableOn_bInt (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {a : ℝ}
    (ha : X < a) (θ : ℝ) : IntegrableOn (S.bInt k θ) (Ioi a) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bInt_le hX0 hX
  have ha0 : 0 < a := lt_of_le_of_lt hX0 ha
  have hg : IntegrableOn (fun y : ℝ => 4 * C * y ^ (-3 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha0).const_mul _
  have hmeas : AEStronglyMeasurable (S.bInt k θ) (volume.restrict (Ioi a)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_bInt hX0 hX).comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨lt_trans ha hy, mem_univ _⟩
  refine hg.mono' hmeas ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hC y (lt_trans ha hy) θ

/-- **`∂ₓB_k = 4w_k/x²`.** -/
theorem hasDerivAt_B (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ}
    (hx : X < x) (θ : ℝ) : HasDerivAt (fun y => S.B k y θ) (S.bInt k θ x) x := by
  set a := (X + x) / 2 with ha
  have hXa : X < a := by rw [ha]; linarith
  have hax : a < x := by rw [ha]; linarith
  have hint := integrableOn_bInt hX0 hX hXa θ
  have hc : ContinuousOn (S.bInt k θ) (Ioi X) :=
    (continuousOn_bInt hX0 hX).comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, mem_univ _⟩
  have hFTC : HasDerivAt (fun y => (∫ x' in a..y, S.bInt k θ x') - ∫ x' in Ioi a, S.bInt k θ x')
      (S.bInt k θ x) x := by
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_).sub_const _
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr
        (hint.mono_set Ioc_subset_Ioi_self)
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi x hx
    · exact hc.continuousAt (Ioi_mem_nhds hx)
  refine hFTC.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with y hy
  rw [B, ← intervalIntegral.integral_Ioi_sub_Ioi hint (le_of_lt hy)]
  ring

/-- **`B_k = O(x^{-2})`.** -/
theorem norm_B_le (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) :
    ∃ C : ℝ, ∀ x : ℝ, X < x → ∀ θ : ℝ, ‖S.B k x θ‖ ≤ C / x ^ 2 := by
  obtain ⟨C, _, hC⟩ := exists_norm_bInt_le hX0 hX
  refine ⟨2 * C, fun x hx θ => ?_⟩
  have hx0 : 0 < x := lt_of_le_of_lt hX0 hx
  have hg : Integrable (fun y : ℝ => 4 * C * y ^ (-3 : ℝ)) (volume.restrict (Ioi x)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul _
  rw [B, norm_neg]
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_mem measurableSet_Ioi).mono
    fun y hy => hC y (lt_trans hx hy) θ)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx0]
  have h1 : x ^ ((-3 : ℝ) + 1) = (x ^ 2)⁻¹ := by
    rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
  have h2 : ((-3 : ℝ) + 1) = -2 := by norm_num
  rw [h1, h2]
  ring

theorem continuous_B (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ}
    (hx : X < x) : Continuous fun θ => S.B k x θ := by
  obtain ⟨C, _, hC⟩ := exists_norm_bInt_le hX0 hX
  have hx0 : 0 < x := lt_of_le_of_lt hX0 hx
  refine (continuous_of_dominated (μ := volume.restrict (Ioi x)) (F := fun θ y => S.bInt k θ y)
    (bound := fun y => 4 * C * y ^ (-3 : ℝ)) (fun θ => ?_) (fun θ => ?_)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul _) ?_).neg
  · exact (integrableOn_bInt hX0 hX hx θ).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hC y (lt_trans hx hy) θ
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      continuous_bInt_θ hX (lt_trans hx hy)

/-- **The modes of `B_k` are differentiable in `x`**, with the modes of `4w_k/x²` as
derivatives. -/
theorem hasDerivAt_mode_B (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) (n : ℤ)
    {x : ℝ} (hx : X < x) :
    HasDerivAt (fun y => mode n fun θ => S.B k y θ) (mode n fun θ => S.bInt k θ x) x := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bInt_le hX0 hX
  set a := (X + x) / 2 with ha
  have hXa : X < a := by rw [ha]; linarith
  have hax : a < x := by rw [ha]; linarith
  have ha0 : 0 < a := lt_of_le_of_lt hX0 hXa
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π)
    (F := fun y θ => cexp (-((n : ℂ) * θ * I)) * S.B k y θ)
    (F' := fun y θ => cexp (-((n : ℂ) * θ * I)) * S.bInt k θ y)
    (x₀ := x) (bound := fun _ => 4 * C * a ^ (-3 : ℝ)) (Ioi_mem_nhds hax)
    (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
      ((continuous_cexp_mode n).mul (continuous_B hX0 hX hy)).aestronglyMeasurable)
    (((continuous_cexp_mode n).mul (continuous_B hX0 hX hx)).intervalIntegrable _ _)
    ((continuous_cexp_mode n).mul (continuous_bInt_θ hX hx)).aestronglyMeasurable
    (Eventually.of_forall fun θ _ y hy => by
      rw [norm_mul, norm_cexp_mode, one_mul]
      refine (hC y (lt_trans hXa hy) θ).trans ?_
      have hya : y ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
        Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num) ha0 (lt_trans ha0 hy) hy.le
      exact mul_le_mul_of_nonneg_left hya (by positivity))
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ y hy =>
      (hasDerivAt_B hX0 hX (lt_trans hXa hy) θ).const_mul _)
  exact key.2

end Sol

end Separatrix.Laplace
