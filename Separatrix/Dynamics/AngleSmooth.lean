module

public import Separatrix.Dynamics.Lemma72Item1Fun
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The inverse of the change of angles is smooth in `y` (Lemma 7.2, item 4)

Item 4 of the straightening lemma states that the inverse `𝔞_y` of
`𝔟_y : α ↦ α - g(y, α)` is analytic in `β` (`angle_change_inverse`) and of class `C¹` in `y`.
Here the joint regularity of the functions `f(y, α) = Σ_k f_k(y) e^{ik·α}` is proved (the
derivative in the angles as a linear map `dEvalF`, the derivative in `y` for modes with
derivatives of finite norm, the continuity of both in `(y, α)`), and from it, by the implicit
function theorem of Mathlib, the class `C¹` of `𝔞_y(β)` in `y ∈ (-y_*, y_*)`.

* `angLin`, `norm_angLin_le`: the linear form `α ↦ i (k₁ α₁ + k₂ α₂)`, of norm at most `|k|`.
* `convex_polyStrip`: `𝕋²_r` is convex.
* `hasFDerivAt_evalF_angle`: `D_α f(y, α) = Σ_k f_k(y) e^{ik·α} i (k₁ dα₁ + k₂ dα₂)` on
  `𝕋²_{ρ'}`, `ρ' < ρ`.
* `hasDerivAt_evalF_y`: `∂_y f(y, α) = Σ_k f_k'(y) e^{ik·α}` on `(-y_*, y_*)`.
* `continuousOn_evalF`, `continuousOn_dEvalF`: continuity in `(y, α)`.
* `norm_gAngle_sub_le`, `angle_inverse_lip_y`: `g_y` and `𝔞_y(β)` are Lipschitz in `y`.
* `angle_inverse_hasStrictFDerivAt_y`: **`y ↦ 𝔞_y(β)` is strictly differentiable** on
  `(-y_*, y_*)` (the implicit function theorem `implicitFunctionOfBivariate`: the partial
  derivatives of `α - g(y, α)` are continuous, and `1 - ∂_α g` is invertible as `‖∂_α g‖ ≤ 1/2`).
* `gOp2_nz_facts`, `wnzFam_eq`: the modes of `W - W₀` for the solution of items 1–2 and their
  derivatives in `y`.
* `angF1`, `angA`, `angF2`: the partial derivatives of `α - g(y, α)`; `norm_angA_lt_one`,
  `isInvertible_angF2`, `continuousAt_angF1`, `continuousAt_angF2`.
* `angle_inverse_deriv_continuousOn`: the derivative `-(1 - ∂_α g)⁻¹ ∂_y(α - g)` of `𝔞_y(β)` in
  `y` is continuous on `(-y_*, y_*)`.
* `angShift`, `evalF_add_angShift`, `angle_inverse_periodic`: `𝔞_y(β + 2π m) = 𝔞_y(β) + 2π m`.
* `lemma_7_2_item_4_smooth`: **item 4 for the solution of items 1–2**: the inverses `𝔞_y`,
  analytic in `β ∈ 𝕋²_{ρ-3ς}`, are of class `C¹` in `y ∈ (-y_*, y_*)` and commute with the
  shifts `2π m`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- The linear form `α ↦ i (k₁ α₁ + k₂ α₂)`. -/
def angLin (k : ℤ × ℤ) : ℂ × ℂ →L[ℂ] ℂ :=
  I • ((k.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (k.2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem angLin_apply (k : ℤ × ℤ) (α : ℂ × ℂ) : angLin k α = I * (k.1 * α.1 + k.2 * α.2) := by
  simp only [angLin, smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

theorem norm_angLin_le (k : ℤ × ℤ) : ‖angLin k‖ ≤ kabs k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (kabs_nonneg k) fun α => ?_
  rw [angLin_apply, norm_mul, Complex.norm_I, one_mul]
  calc ‖(k.1 : ℂ) * α.1 + k.2 * α.2‖ ≤ ‖(k.1 : ℂ) * α.1‖ + ‖(k.2 : ℂ) * α.2‖ := norm_add_le _ _
    _ = |(k.1 : ℝ)| * ‖α.1‖ + |(k.2 : ℝ)| * ‖α.2‖ := by
        rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    _ ≤ |(k.1 : ℝ)| * ‖α‖ + |(k.2 : ℝ)| * ‖α‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le α) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le α) (abs_nonneg _))
    _ = kabs k * ‖α‖ := by
        unfold kabs
        ring

/-- `𝕋²_r` is convex. -/
theorem convex_polyStrip (r : ℝ) : Convex ℝ (polyStrip r) :=
  ((convex_strip r).linear_preimage (LinearMap.fst ℝ ℂ ℂ)).inter
    ((convex_strip r).linear_preimage (LinearMap.snd ℝ ℂ ℂ))

/-- The derivative in the angles: `D_α f(y, α) = Σ_k f_k(y) e^{ik·α} i (k₁ dα₁ + k₂ dα₂)`. -/
def dEvalF (f : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  ∑' k : ℤ × ℤ, (f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) • angLin k

theorem norm_dEvalF_term_le {ρ ρ' yS : ℝ} (hρ' : ρ' < ρ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ')
    (h2 : |α.2.im| ≤ ρ') (k : ℤ × ℤ) :
    ‖(f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) • angLin k‖
      ≤ (ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k)) := by
  have hyS : 0 ≤ yS := by linarith [hy.1, hy.2]
  have he := norm_cexp_le (k := k) h1 h2
  have hfk := le_supY (hf.cont k) hy
  have hS0 := supY_nonneg hyS (hf.cont k)
  calc ‖(f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) • angLin k‖
      = ‖f k y‖ * ‖cexp (I * (k.1 * α.1 + k.2 * α.2))‖ * ‖angLin k‖ := by
        rw [norm_smul, norm_mul]
    _ ≤ supY yS (f k) * Real.exp (ρ' * kabs k) * kabs k :=
        mul_le_mul (mul_le_mul hfk he (norm_nonneg _) hS0) (norm_angLin_le k) (norm_nonneg _)
          (mul_nonneg hS0 (Real.exp_pos _).le)
    _ = (kabs k * Real.exp (ρ' * kabs k)) * supY yS (f k) := by ring
    _ ≤ ((ρ - ρ')⁻¹ * Real.exp (ρ * kabs k)) * supY yS (f k) :=
        mul_le_mul_of_nonneg_right (kabs_mul_exp_le hρ' k) hS0
    _ = (ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k)) := by ring

/-- **The derivative in the angles, term by term**: on `𝕋²_{ρ'}`, `ρ' < ρ`, the function
`α ↦ f(y, α)` has the derivative `dEvalF f y α`. -/
theorem hasFDerivAt_evalF_angle {ρ ρ' yS : ℝ} (hρ' : ρ' < ρ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ') :
    HasFDerivAt (fun α => evalF f y α) (dEvalF f y α) α := by
  have hterm : ∀ (k : ℤ × ℤ) (β : ℂ × ℂ), β ∈ polyStrip ρ' →
      HasFDerivAt (fun β : ℂ × ℂ => f k y * cexp (I * (k.1 * β.1 + k.2 * β.2)))
        ((f k y * cexp (I * (k.1 * β.1 + k.2 * β.2))) • angLin k) β := by
    intro k β _
    have hL : HasFDerivAt (fun β : ℂ × ℂ => I * (k.1 * β.1 + k.2 * β.2)) (angLin k) β := by
      have := (angLin k).hasFDerivAt (x := β)
      rwa [show (⇑(angLin k)) = fun β : ℂ × ℂ => I * (k.1 * β.1 + k.2 * β.2) from
        funext (angLin_apply k)] at this
    have := (hL.cexp).const_mul (f k y)
    convert this using 1
    rw [smul_smul]
  have hsum0 : Summable fun k : ℤ × ℤ => f k y * cexp (I * (k.1 * α.1 + k.2 * α.2)) :=
    (norm_evalF_le hf hy (hα.1.le.trans hρ'.le) (hα.2.le.trans hρ'.le)).1.of_norm
  have h' := hasFDerivAt_tsum_of_isPreconnected (hf.summable.mul_left (ρ - ρ')⁻¹)
    (isOpen_polyStrip ρ') (convex_polyStrip ρ').isPreconnected hterm
    (fun k β hβ => norm_dEvalF_term_le hρ' hf hy hβ.1.le hβ.2.le k) hα hsum0 hα
  exact h'

/-- **The derivative in `y`, term by term**: if the modes `f_k` have the derivatives `f_k'` on
`(-y_*, y_*)` and both families have finite norm, then `∂_y f(y, α) = Σ_k f_k'(y) e^{ik·α}`. -/
theorem hasDerivAt_evalF_y {ρ yS : ℝ} {f f' : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    (hf' : FinNorm ρ yS f') (hd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (f k) (f' k y) y)
    {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) :
    HasDerivAt (fun y' => evalF f y' α) (evalF f' y α) y := by
  have hterm : ∀ (k : ℤ × ℤ) (y' : ℝ), y' ∈ Ioo (-yS) yS →
      HasDerivAt (fun z => f k z * cexp (I * (k.1 * α.1 + k.2 * α.2)))
        (f' k y' * cexp (I * (k.1 * α.1 + k.2 * α.2))) y' :=
    fun k y' hy' => (hd k y' hy').mul_const _
  have hbound : ∀ (k : ℤ × ℤ) (y' : ℝ), y' ∈ Ioo (-yS) yS →
      ‖f' k y' * cexp (I * (k.1 * α.1 + k.2 * α.2))‖
        ≤ Real.exp (ρ * kabs k) * supY yS (f' k) := by
    intro k y' hy'
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_cexp_le h1 h2) (le_supY (hf'.cont k) (Ioo_subset_Icc_self hy'))
      (norm_nonneg _) (Real.exp_pos _).le
  have hsum0 : Summable fun k : ℤ × ℤ => f k y * cexp (I * (k.1 * α.1 + k.2 * α.2)) :=
    (norm_evalF_le hf (Ioo_subset_Icc_self hy) h1 h2).1.of_norm
  have h' := hasDerivAt_tsum_of_isPreconnected hf'.summable isOpen_Ioo isPreconnected_Ioo hterm
    hbound hy hsum0 hy
  exact h'

/-- `f(y, α)` is continuous in `(y, α)` on `[-y_*, y_*] × {|Im α_i| ≤ ρ}`. -/
theorem continuousOn_evalF {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    ContinuousOn (fun p : ℝ × (ℂ × ℂ) => evalF f p.1 p.2)
      (Icc (-yS) yS ×ˢ {α : ℂ × ℂ | |α.1.im| ≤ ρ ∧ |α.2.im| ≤ ρ}) := by
  refine continuousOn_tsum (fun k => ?_) hf.summable fun k p hp => ?_
  · have hc : Continuous fun p : ℝ × (ℂ × ℂ) => cexp (I * (k.1 * p.2.1 + k.2 * p.2.2)) := by
      fun_prop
    exact (((hf.cont k).comp continuous_fst).mul hc).continuousOn
  · rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_cexp_le hp.2.1 hp.2.2) (le_supY (hf.cont k) hp.1) (norm_nonneg _)
      (Real.exp_pos _).le

/-- `D_α f(y, α)` is continuous in `(y, α)` on `[-y_*, y_*] × 𝕋²_{ρ'}`, `ρ' < ρ`. -/
theorem continuousOn_dEvalF {ρ ρ' yS : ℝ} (hρ' : ρ' < ρ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) :
    ContinuousOn (fun p : ℝ × (ℂ × ℂ) => dEvalF f p.1 p.2) (Icc (-yS) yS ×ˢ polyStrip ρ') := by
  refine continuousOn_tsum (fun k => ?_) (hf.summable.mul_left (ρ - ρ')⁻¹) fun k p hp =>
    norm_dEvalF_term_le hρ' hf hp.1 hp.2.1.le hp.2.2.le k
  have hc : Continuous fun p : ℝ × (ℂ × ℂ) => cexp (I * (k.1 * p.2.1 + k.2 * p.2.2)) := by
    fun_prop
  exact ((((hf.cont k).comp continuous_fst).mul hc).smul continuous_const).continuousOn

/-- `g_y(α) = ω f(y, α)` changes by at most `(|ν| + 1/h) ‖f'‖_ρ |y' - y|` in `y`. -/
theorem norm_gAngle_sub_le {ρ yS h ν : ℝ} {X X' : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X)
    (hX' : FinNorm ρ yS X') (hXd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (X k) (X' k y) y)
    {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) {y y' : ℝ} (hy : y ∈ Ioo (-yS) yS)
    (hy' : y' ∈ Ioo (-yS) yS) :
    ‖gAngle h ν X y' α - gAngle h ν X y α‖
      ≤ (‖(ν : ℂ)‖ + ‖((1 / h : ℝ) : ℂ)‖) * (normR ρ yS X' * ‖y' - y‖) := by
  have hmvt : ‖evalF X y' α - evalF X y α‖ ≤ normR ρ yS X' * ‖y' - y‖ :=
    (convex_Ioo (-yS) yS).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => evalF X z α) (f' := fun z => evalF X' z α)
      (fun z hz => (hasDerivAt_evalF_y hX hX' hXd h1 h2 hz).hasDerivWithinAt)
      (fun z hz => (norm_evalF_le hX' (Ioo_subset_Icc_self hz) h1 h2).2) hy hy'
  have hn : ‖gAngle h ν X y' α - gAngle h ν X y α‖
      ≤ (‖(ν : ℂ)‖ + ‖((1 / h : ℝ) : ℂ)‖) * ‖evalF X y' α - evalF X y α‖ := by
    simp only [gAngle, Prod.mk_sub_mk]
    rw [Prod.norm_mk, max_le_iff, ← mul_sub, ← mul_sub, norm_mul, norm_mul]
    have hd := norm_nonneg (evalF X y' α - evalF X y α)
    constructor
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hd
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hd
  exact hn.trans (mul_le_mul_of_nonneg_left hmvt (by positivity))

/-- The assumptions of `angle_change` for `g_y = gAngle h ν X y` on the segment. -/
theorem gAngle_sep {ρ yS h ν : ℝ} {X : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) :
    (∀ α₂ : ℂ, |α₂.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X y (w, α₂)) {w : ℂ | |w.im| < ρ}) ∧
    (∀ α₁ : ℂ, |α₁.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X y (α₁, w)) {w : ℂ | |w.im| < ρ}) := by
  refine ⟨fun α₂ h2 => ?_, fun α₁ h1 => ?_⟩
  · have hd := differentiableOn_evalF_fst hX hy h2.le
    exact (hd.const_mul _).prodMk (hd.const_mul _)
  · have hd := differentiableOn_evalF_snd hX hy h1.le
    exact (hd.const_mul _).prodMk (hd.const_mul _)

/-- **`𝔞_y(β)` is Lipschitz in `y`**: `|𝔞_y(β) - 𝔞_{y₀}(β)| ≤ 2 (|ν| + 1/h) ‖f'‖_ρ |y - y₀|`. -/
theorem angle_inverse_lip_y {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X X' : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) (hX' : FinNorm ρ yS X')
    (hXd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (X k) (X' k y) y)
    (hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε)
    {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β)
    {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) {y y₀ : ℝ} (hy : y ∈ Ioo (-yS) yS)
    (hy₀ : y₀ ∈ Ioo (-yS) yS) :
    ‖𝔞 y β - 𝔞 y₀ β‖ ≤ 2 * ((‖(ν : ℂ)‖ + ‖((1 / h : ℝ) : ℂ)‖) * (normR ρ yS X' * ‖y - y₀‖)) := by
  obtain ⟨ha, e1⟩ := h𝔞 y (Ioo_subset_Icc_self hy) β hβ
  obtain ⟨ha₀, e2⟩ := h𝔞 y₀ (Ioo_subset_Icc_self hy₀) β hβ
  obtain ⟨hg1, hg2⟩ := gAngle_sep (h := h) (ν := ν) hX (Ioo_subset_Icc_self hy₀)
  obtain ⟨hL, -, -⟩ := angle_change hς hε hg1 hg2 (hb y₀ (Ioo_subset_Icc_self hy₀))
  have hρ : ∀ {r : ℝ}, r < ρ - ς → r ≤ ρ := fun hr => by linarith
  have hd := norm_gAngle_sub_le (h := h) (ν := ν) hX hX' hXd (α := 𝔞 y β)
    (by linarith [ha.1]) (by linarith [ha.2]) hy₀ hy
  have hl := hL (𝔞 y β) ha (𝔞 y₀ β) ha₀
  have he : 𝔞 y β - 𝔞 y₀ β = (gAngle h ν X y (𝔞 y β) - gAngle h ν X y₀ (𝔞 y β))
      + (gAngle h ν X y₀ (𝔞 y β) - gAngle h ν X y₀ (𝔞 y₀ β)) := by
    linear_combination e1 - e2
  have hn : ‖𝔞 y β - 𝔞 y₀ β‖
      ≤ (‖(ν : ℂ)‖ + ‖((1 / h : ℝ) : ℂ)‖) * (normR ρ yS X' * ‖y - y₀‖)
        + 1 / 2 * ‖𝔞 y β - 𝔞 y₀ β‖ :=
    calc ‖𝔞 y β - 𝔞 y₀ β‖
        = ‖(gAngle h ν X y (𝔞 y β) - gAngle h ν X y₀ (𝔞 y β))
          + (gAngle h ν X y₀ (𝔞 y β) - gAngle h ν X y₀ (𝔞 y₀ β))‖ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hd hl)
  linarith

/-- The partial derivative in `y` of `α - g(y, α)`, `g = gAngle h ν X`, the modes of `X` having
the derivatives `X'`. -/
def angF1 (h ν : ℝ) (X' : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℝ →L[ℝ] ℂ × ℂ :=
  ContinuousLinearMap.toSpanSingleton ℝ
    (-((ν : ℂ) * evalF X' y α, ((1 / h : ℝ) : ℂ) * evalF X' y α))

/-- `∂_α g(y, α)` for `g = gAngle h ν X`. -/
def angA (h ν : ℝ) (X : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((ν : ℂ) • dEvalF X y α).prod (((1 / h : ℝ) : ℂ) • dEvalF X y α)

/-- The partial derivative in `α` of `α - g(y, α)`, as a real linear map. -/
def angF2 (h ν : ℝ) (X : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X y α).restrictScalars ℝ

theorem hasFDerivAt_gAngle {ρ ς yS h ν : ℝ} (hς : 0 < ς) {X : ℤ × ℤ → ℝ → ℂ}
    (hX : FinNorm ρ yS X) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip (ρ - ς)) :
    HasFDerivAt (fun α => gAngle h ν X y α) (angA h ν X y α) α := by
  have hE := hasFDerivAt_evalF_angle (by linarith : ρ - ς < ρ) hX hy hα
  exact (hE.const_mul (ν : ℂ)).prodMk (hE.const_mul _)

/-- `‖∂_α g‖ ≤ 1/2 < 1` on `𝕋²_{ρ-ς}` under the assumptions of `angle_change`. -/
theorem norm_angA_lt_one {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) {y : ℝ} (hy : y ∈ Icc (-yS) yS)
    (hb : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip (ρ - ς)) : ‖angA h ν X y α‖ < 1 := by
  obtain ⟨hg1, hg2⟩ := gAngle_sep (h := h) (ν := ν) hX hy
  obtain ⟨hL, -, -⟩ := angle_change hς hε hg1 hg2 hb
  have hLip : LipschitzOnWith (1 / 2) (fun α => gAngle h ν X y α) (polyStrip (ρ - ς)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have := hL x hx y hy
    norm_num at this ⊢
    exact this
  have := (hasFDerivAt_gAngle hς hX hy hα).le_of_lipschitzOn
    ((isOpen_polyStrip _).mem_nhds hα) hLip
  have h2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [h2] at this
  linarith

/-- `1 - ∂_α g` is invertible on `𝕋²_{ρ-ς}`. -/
theorem isInvertible_angF2 {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) {y : ℝ} (hy : y ∈ Icc (-yS) yS)
    (hb : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip (ρ - ς)) : (angF2 h ν X y α).IsInvertible := by
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℂ (ℂ × ℂ)
    (Units.oneSub (angA h ν X y α) (norm_angA_lt_one hς hε hX hy hb hα))).restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  simp [angF2, ContinuousLinearEquiv.unitsEquiv_apply]

theorem continuousAt_angF1 {ρ ς yS h ν : ℝ} (hς : 0 < ς) {X' : ℤ × ℤ → ℝ → ℂ}
    (hX' : FinNorm ρ yS X') {v : ℝ × (ℂ × ℂ)} (hv : v ∈ Ioo (-yS) yS ×ˢ polyStrip (ρ - ς)) :
    ContinuousAt (fun p : ℝ × (ℂ × ℂ) => angF1 h ν X' p.1 p.2) v := by
  have hVn : Ioo (-yS) yS ×ˢ polyStrip (ρ - ς) ∈ 𝓝 v :=
    (isOpen_Ioo.prod (isOpen_polyStrip _)).mem_nhds hv
  have hE'c : ContinuousAt (fun p : ℝ × (ℂ × ℂ) => evalF X' p.1 p.2) v :=
    (continuousOn_evalF hX').continuousAt (Filter.mem_of_superset hVn fun w hw =>
      ⟨Ioo_subset_Icc_self hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩)
  have hv' : ContinuousAt (fun p : ℝ × (ℂ × ℂ) =>
      (-((ν : ℂ) * evalF X' p.1 p.2, ((1 / h : ℝ) : ℂ) * evalF X' p.1 p.2) : ℂ × ℂ)) v :=
    ((continuousAt_const.mul hE'c).prodMk (continuousAt_const.mul hE'c)).neg
  have h' := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
    (E := ℂ × ℂ)).continuous.continuousAt.comp hv'
  change ContinuousAt (fun p : ℝ × (ℂ × ℂ) => ContinuousLinearMap.toSpanSingleton ℝ
    (-((ν : ℂ) * evalF X' p.1 p.2, ((1 / h : ℝ) : ℂ) * evalF X' p.1 p.2))) v
  exact h'

theorem continuousAt_angF2 {ρ ς yS h ν : ℝ} (hς : 0 < ς) {X : ℤ × ℤ → ℝ → ℂ}
    (hX : FinNorm ρ yS X) {v : ℝ × (ℂ × ℂ)} (hv : v ∈ Ioo (-yS) yS ×ˢ polyStrip (ρ - ς)) :
    ContinuousAt (fun p : ℝ × (ℂ × ℂ) => angF2 h ν X p.1 p.2) v := by
  have hVn : Ioo (-yS) yS ×ˢ polyStrip (ρ - ς) ∈ 𝓝 v :=
    (isOpen_Ioo.prod (isOpen_polyStrip _)).mem_nhds hv
  have hDc : ContinuousAt (fun p : ℝ × (ℂ × ℂ) => dEvalF X p.1 p.2) v :=
    (continuousOn_dEvalF (by linarith : ρ - ς < ρ) hX).continuousAt
      (Filter.mem_of_superset hVn fun w hw => ⟨Ioo_subset_Icc_self hw.1, hw.2⟩)
  have hs1 : ContinuousAt (fun p : ℝ × (ℂ × ℂ) => (ν : ℂ) • dEvalF X p.1 p.2) v :=
    hDc.const_smul (ν : ℂ)
  have hs2 : ContinuousAt (fun p : ℝ × (ℂ × ℂ) => ((1 / h : ℝ) : ℂ) • dEvalF X p.1 p.2) v :=
    hDc.const_smul ((1 / h : ℝ) : ℂ)
  have hA : ContinuousAt (fun p : ℝ × (ℂ × ℂ) =>
      (ContinuousLinearMap.prodₗᵢ ℂ) ((ν : ℂ) • dEvalF X p.1 p.2,
        ((1 / h : ℝ) : ℂ) • dEvalF X p.1 p.2)) v :=
    (ContinuousLinearMap.prodₗᵢ ℂ).continuous.continuousAt.comp (hs1.prodMk hs2)
  have hB : ContinuousAt (fun p : ℝ × (ℂ × ℂ) =>
      ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X p.1 p.2) v :=
    continuousAt_const.sub hA
  have h' := (ContinuousLinearMap.continuous_restrictScalars (𝕜' := ℝ)).continuousAt.comp hB
  exact h'

/-- `y ↦ 𝔞_y(β)` is continuous on `(-y_*, y_*)` (it is Lipschitz, `angle_inverse_lip_y`). -/
theorem angle_inverse_continuousAt_y {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X X' : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) (hX' : FinNorm ρ yS X')
    (hXd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (X k) (X' k y) y)
    (hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε)
    {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-yS) yS) {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    ContinuousAt (fun y => 𝔞 y β) y₀ := by
  change Tendsto (fun y => 𝔞 y β) (𝓝 y₀) (𝓝 (𝔞 y₀ β))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C := 2 * ((‖(ν : ℂ)‖ + ‖((1 / h : ℝ) : ℂ)‖) * normR ρ yS X') with hC
  have hg : Tendsto (fun y : ℝ => C * ‖y - y₀‖) (𝓝 y₀) (𝓝 0) := by
    have hc : Continuous fun y : ℝ => C * ‖y - y₀‖ := by fun_prop
    exact hc.tendsto' y₀ 0 (by simp)
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hg
  filter_upwards [Ioo_mem_nhds hy₀.1 hy₀.2] with y hy
  have := angle_inverse_lip_y hς hε hX hX' hXd hb h𝔞 hβ hy hy₀
  calc ‖𝔞 y β - 𝔞 y₀ β‖ ≤ _ := this
    _ = C * ‖y - y₀‖ := by rw [hC]; ring

/-- **Lemma 7.2, item 4: `𝔞_y(β)` is differentiable in `y`.** Let the modes of `X` have the
derivatives `X'` on `(-y_*, y_*)`, `X`, `X'` of finite norm `‖·‖_ρ`, let `g_y = gAngle h ν X y`
satisfy `|g_y| ≤ ε ≤ ς/8` on `𝕋²_ρ` for `y` on the segment, and let `𝔞_y` invert `𝔟_y` on
`𝕋²_{ρ-3ς}`. Then for `y₀ ∈ (-y_*, y_*)` and `β ∈ 𝕋²_{ρ-3ς}` the map `y ↦ 𝔞_y(β)` is strictly
differentiable at `y₀` with the derivative `-(1 - ∂_α g)⁻¹ ∂_y(α - g)` at `α = 𝔞_{y₀}(β)` (the
implicit function theorem, `implicitFunctionOfBivariate`: the partial derivatives of
`α - g(y, α)` are continuous, and `1 - ∂_α g` is invertible as `‖∂_α g‖ ≤ 1/2`). -/
theorem angle_inverse_hasStrictFDerivAt_y {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X X' : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) (hX' : FinNorm ρ yS X')
    (hXd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (X k) (X' k y) y)
    (hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε)
    {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-yS) yS) {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    HasStrictFDerivAt (fun y => 𝔞 y β)
      (-(angF2 h ν X y₀ (𝔞 y₀ β)).inverse ∘L angF1 h ν X' y₀ (𝔞 y₀ β)) y₀ := by
  obtain ⟨hα₀, hfix₀⟩ := h𝔞 y₀ (Ioo_subset_Icc_self hy₀) β hβ
  set α₀ := 𝔞 y₀ β with hα₀def
  have hle : ∀ α ∈ polyStrip (ρ - ς), |α.1.im| ≤ ρ ∧ |α.2.im| ≤ ρ := fun α hα =>
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hu : ((y₀, α₀) : ℝ × (ℂ × ℂ)) ∈ Ioo (-yS) yS ×ˢ polyStrip (ρ - ς) := ⟨hy₀, hα₀⟩
  have hVn : Ioo (-yS) yS ×ˢ polyStrip (ρ - ς) ∈ 𝓝 ((y₀, α₀) : ℝ × (ℂ × ℂ)) :=
    (isOpen_Ioo.prod (isOpen_polyStrip _)).mem_nhds hu
  let f : ℝ → ℂ × ℂ → ℂ × ℂ := fun y α => α - gAngle h ν X y α
  have df₁ : ∀ᶠ v in 𝓝 ((y₀, α₀) : ℝ × (ℂ × ℂ)),
      HasFDerivAt (f · v.2) (angF1 h ν X' v.1 v.2) v.1 := by
    filter_upwards [hVn] with v hv
    have hE := hasDerivAt_evalF_y hX hX' hXd (hle v.2 hv.2).1 (hle v.2 hv.2).2 hv.1
    have h' := ((hE.const_mul (ν : ℂ)).prodMk (hE.const_mul ((1 / h : ℝ) : ℂ))).const_sub v.2
    exact h'
  have df₂ : ∀ᶠ v in 𝓝 ((y₀, α₀) : ℝ × (ℂ × ℂ)),
      HasFDerivAt (f v.1 ·) (angF2 h ν X v.1 v.2) v.2 := by
    filter_upwards [hVn] with v hv
    have h' := ((hasFDerivAt_id v.2).sub
      (hasFDerivAt_gAngle (h := h) (ν := ν) hς hX (Ioo_subset_Icc_self hv.1)
        hv.2)).restrictScalars ℝ
    exact h'
  have cf₁ : ContinuousAt ↿(angF1 h ν X') ((y₀, α₀) : ℝ × (ℂ × ℂ)) :=
    continuousAt_angF1 hς hX' hu
  have cf₂ : ContinuousAt ↿(angF2 h ν X) ((y₀, α₀) : ℝ × (ℂ × ℂ)) :=
    continuousAt_angF2 hς hX hu
  have if₂u : (angF2 h ν X ((y₀, α₀) : ℝ × (ℂ × ℂ)).1
      ((y₀, α₀) : ℝ × (ℂ × ℂ)).2).IsInvertible :=
    isInvertible_angF2 hς hε hX (Ioo_subset_Icc_self hy₀) (hb y₀ (Ioo_subset_Icc_self hy₀)) hα₀
  have hψ := hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hiff := eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have htend : Tendsto (fun y => ((y, 𝔞 y β) : ℝ × (ℂ × ℂ))) (𝓝 y₀) (𝓝 (y₀, α₀)) :=
    (tendsto_id (x := 𝓝 y₀)).prodMk_nhds
      (angle_inverse_continuousAt_y hς hε hX hX' hXd hb h𝔞 hy₀ hβ)
  have hev : ∀ᶠ y in 𝓝 y₀, implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u y = 𝔞 y β := by
    filter_upwards [htend.eventually hiff, Ioo_mem_nhds hy₀.1 hy₀.2] with y hy hyI
    refine hy.mp ?_
    change 𝔞 y β - gAngle h ν X y (𝔞 y β) = α₀ - gAngle h ν X y₀ α₀
    rw [(h𝔞 y (Ioo_subset_Icc_self hyI) β hβ).2, hfix₀]
  exact hψ.congr_of_eventuallyEq hev

/-- **The derivative of `y ↦ 𝔞_y(β)` is continuous** on `(-y_*, y_*)` (so `𝔞_y(β)` is of class
`C¹` in `y`, as stated in item 4). -/
theorem angle_inverse_deriv_continuousOn {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X X' : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) (hX' : FinNorm ρ yS X')
    (hXd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (X k) (X' k y) y)
    (hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε)
    {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β)
    {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    ContinuousOn (fun y => -(angF2 h ν X y (𝔞 y β)).inverse ∘L angF1 h ν X' y (𝔞 y β))
      (Ioo (-yS) yS) := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨hα₀, -⟩ := h𝔞 y₀ (Ioo_subset_Icc_self hy₀) β hβ
  have hu : ((y₀, 𝔞 y₀ β) : ℝ × (ℂ × ℂ)) ∈ Ioo (-yS) yS ×ˢ polyStrip (ρ - ς) := ⟨hy₀, hα₀⟩
  have hc : ContinuousAt (fun y => ((y, 𝔞 y β) : ℝ × (ℂ × ℂ))) y₀ :=
    continuousAt_id.prodMk (angle_inverse_continuousAt_y hς hε hX hX' hXd hb h𝔞 hy₀ hβ)
  have c1 : ContinuousAt (fun y => angF1 h ν X' y (𝔞 y β)) y₀ :=
    ContinuousAt.comp (f := fun y => ((y, 𝔞 y β) : ℝ × (ℂ × ℂ))) (x := y₀)
      (continuousAt_angF1 (h := h) (ν := ν) hς hX' hu) hc
  have c2 : ContinuousAt (fun y => angF2 h ν X y (𝔞 y β)) y₀ :=
    ContinuousAt.comp (f := fun y => ((y, 𝔞 y β) : ℝ × (ℂ × ℂ))) (x := y₀)
      (continuousAt_angF2 (h := h) (ν := ν) hς hX hu) hc
  obtain ⟨e, he⟩ := isInvertible_angF2 hς hε hX (Ioo_subset_Icc_self hy₀)
    (hb y₀ (Ioo_subset_Icc_self hy₀)) hα₀
  have hinv := NormedRing.inverse_continuousAt
    ((ContinuousLinearEquiv.unitsEquiv ℝ (ℂ × ℂ)).symm e)
  have hu' : (((ContinuousLinearEquiv.unitsEquiv ℝ (ℂ × ℂ)).symm e : (ℂ × ℂ →L[ℝ] ℂ × ℂ)ˣ) :
      ℂ × ℂ →L[ℝ] ℂ × ℂ) = angF2 h ν X y₀ (𝔞 y₀ β) := by
    rw [← he]
    rfl
  rw [hu'] at hinv
  have cinv : ContinuousAt (fun y => Ring.inverse (angF2 h ν X y (𝔞 y β))) y₀ :=
    ContinuousAt.comp (g := Ring.inverse) (f := fun y => angF2 h ν X y (𝔞 y β)) (x := y₀) hinv c2
  have cinv' : ContinuousAt (fun y => (angF2 h ν X y (𝔞 y β)).inverse) y₀ := by
    simpa only [ContinuousLinearMap.ringInverse_eq_inverse] using cinv
  exact cinv'.neg.clm_comp c1

theorem finNorm_I_mul {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    FinNorm ρ yS (fun k y => I * f k y) := by
  have hs : ∀ k, supY yS (fun y => I * f k y) = supY yS (f k) := fun k => by
    simp only [supY, norm_mul, Complex.norm_I, one_mul]
  exact ⟨fun k => continuous_const.mul (hf.cont k), by simpa only [hs] using hf.summable⟩

/-- The modes of `X = 𝒢F₁ + 𝒢F₂` without the zero mode have the derivatives
`i (∂_u 𝒢F₁ + ∂_u 𝒢F₂)` (without the zero mode) in `y`, and both families have finite norm. -/
theorem gOp2_nz_facts {ρ yS : ℝ} (hyS : 0 ≤ yS) (ω : ℝ × ℝ) {F₁ F₂ : ℤ × ℤ → ℝ → ℂ}
    (h1 : FinNorm ρ yS F₁) (h2 : FinNorm ρ yS F₂) {X : ℤ × ℤ → ℝ → ℂ}
    (hXeq : X = fun k => if k = 0 then 0 else gOp ω yS F₁ k + gOp ω yS F₂ k) :
    FinNorm ρ yS X ∧
    FinNorm ρ yS (fun k => if k = 0 then 0 else
      fun y => I * (dUgOp ω yS F₁ k y + dUgOp ω yS F₂ k y)) ∧
    ∀ k, ∀ y : ℝ, HasDerivAt (X k)
      ((if k = 0 then 0 else
        fun y => I * (dUgOp ω yS F₁ k y + dUgOp ω yS F₂ k y) : ℝ → ℂ) y) y := by
  subst hXeq
  obtain ⟨hG1, -, hD1, -⟩ := lemma_7_1_i hyS ω h1
  obtain ⟨hG2, -, hD2, -⟩ := lemma_7_1_i hyS ω h2
  refine ⟨(finNorm_dropZero hyS (FinNorm.add hyS hG1 hG2).1).1,
    (finNorm_dropZero hyS (finNorm_I_mul (FinNorm.add hyS hD1 hD2).1)).1, fun k y => ?_⟩
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    exact hasDerivAt_const y (0 : ℂ)
  · simp only [hk, ↓reduceIte]
    have d1 := hasDerivAt_gMode (lam := lamK ω k) (yS := yS) (h1.cont k) y
    have d2 := hasDerivAt_gMode (lam := lamK ω k) (yS := yS) (h2.cont k) y
    refine (d1.add d2).congr_deriv ?_
    simp only [dUgOp, gOp]
    linear_combination ((lamK ω k : ℂ) * (gMode (lamK ω k) yS (F₁ k) y
      + gMode (lamK ω k) yS (F₂ k) y)) * Complex.I_sq

/-- `W - W₀` for the solution of items 1–2 is `𝒢 (embF r_B) + 𝒢 r_F` without the zero mode. -/
theorem wnzFam_eq (h yS ν : ℝ) (EB HB : ℤ → ℝ → ℂ) (E1 H1 : ℤ × ℤ → ℝ → ℂ) :
    WnzFam h yS ν EB HB E1 H1 = fun k => if k = 0 then 0 else
      gOp (ν, 1 / h) yS (embF (-EB - convF1 yS EB HB)) k
        + gOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1) k := by
  funext k
  by_cases hk : k = 0
  · subst hk
    simp [WnzFam, embF, gOpNZ]
    rfl
  · by_cases hk1 : k.1 = 0
    · have hk2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext hk1 h2)
      have hl : lamK (ν, 1 / h) k = (k.2 : ℝ) / h := by
        simp only [lamK, hk1, Int.cast_zero, zero_mul, zero_add]
        ring
      simp only [WnzFam, hk, ↓reduceIte, Pi.add_apply, embF, hk1, gOpNZ, hk2, gOp, hl]
    · simp only [WnzFam, hk, ↓reduceIte, Pi.add_apply, embF, hk1, gOp]
      funext y
      simp [gMode]

/-- The shift `2π m` of the angles, `m ∈ ℤ²`. -/
def angShift (m : ℤ × ℤ) : ℂ × ℂ := (2 * (Real.pi : ℂ) * m.1, 2 * (Real.pi : ℂ) * m.2)

/-- `f(y, α)` is `2π`-periodic in each angle. -/
theorem evalF_add_angShift (f : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) (m : ℤ × ℤ) :
    evalF f y (α + angShift m) = evalF f y α := by
  unfold evalF
  refine tsum_congr fun k => ?_
  have e : I * (k.1 * (α + angShift m).1 + k.2 * (α + angShift m).2)
      = I * (k.1 * α.1 + k.2 * α.2)
        + ((k.1 * m.1 + k.2 * m.2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    simp only [angShift, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem polyStrip_add_angShift {r : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip r) (m : ℤ × ℤ) :
    α + angShift m ∈ polyStrip r := by
  have h1 : (α + angShift m).1.im = α.1.im := by simp [angShift]
  have h2 : (α + angShift m).2.im = α.2.im := by simp [angShift]
  exact ⟨by rw [h1]; exact hα.1, by rw [h2]; exact hα.2⟩

/-- **`𝔞_y` commutes with the shifts `2π m`**: `𝔞_y(β + 2π m) = 𝔞_y(β) + 2π m` (uniqueness of
the preimage under `𝔟_y`, which commutes with the shifts). -/
theorem angle_inverse_periodic {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) {y : ℝ} (hy : y ∈ Icc (-yS) yS)
    (hb : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 β ∈ polyStrip (ρ - ς) ∧ 𝔞 β - gAngle h ν X y (𝔞 β) = β)
    {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) (m : ℤ × ℤ) :
    𝔞 (β + angShift m) = 𝔞 β + angShift m := by
  obtain ⟨hg1, hg2⟩ := gAngle_sep (h := h) (ν := ν) hX hy
  obtain ⟨-, hinj, -⟩ := angle_change hς hε hg1 hg2 hb
  obtain ⟨hα, e1⟩ := h𝔞 β hβ
  obtain ⟨hα', e2⟩ := h𝔞 (β + angShift m) (polyStrip_add_angShift hβ m)
  refine hinj _ hα' _ (polyStrip_add_angShift hα m) ?_
  have hg : gAngle h ν X y (𝔞 β + angShift m) = gAngle h ν X y (𝔞 β) := by
    simp only [gAngle, evalF_add_angShift]
  rw [e2, hg]
  linear_combination -e1

/-- **Lemma 7.2, item 4, the smoothness in `y`**: for the solution of items 1–2 the inverses
`𝔞_y` of the changes of angles `𝔟_y` (analytic in `β ∈ 𝕋²_{ρ-3ς}`) form a family that is of
class `C¹` in `y ∈ (-y_*, y_*)` for every `β ∈ 𝕋²_{ρ-3ς}`: strictly differentiable, with a
continuous derivative; `𝔞_y(β + 2π m) = 𝔞_y(β) + 2π m`. -/
theorem lemma_7_2_item_4_smooth {ρ a h κ₀ ν AE εE ς : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ h ^ 2)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * h ≤ ς / 8) :
    ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
      FinNormj ρ a h 1 (a - κ₀ * h) HB ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) ∧
      normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE ∧
      FinNorm ρ (a - κ₀ * h) H1 ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
          = H1 k y) ∧
      normR ρ (a - κ₀ * h) H1 ≤ 4 * εE ∧
      ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
        (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), (∀ β ∈ polyStrip (ρ - 3 * ς),
          𝔞 y β ∈ polyStrip (ρ - ς) ∧
          𝔞 y β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 y β) = β) ∧
          AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς))) ∧
        (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m : ℤ × ℤ,
          𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
        ∀ β ∈ polyStrip (ρ - 3 * ς), ∃ D : ℝ → ℝ →L[ℝ] ℂ × ℂ,
          (∀ y₀ ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h),
            HasStrictFDerivAt (fun y => 𝔞 y β) (D y₀) y₀) ∧
          ContinuousOn D (Ioo (-(a - κ₀ * h)) (a - κ₀ * h)) := by
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hitem⟩ :=
    lemma_7_2_item_4 (ν := ν) hρ hh hh4 hκ hyS hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  refine ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, ?_⟩
  have hκ0 : 0 < κ₀ := by linarith
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  set X := WnzFam h yS ν EB HB E1 H1 with hXdef
  -- the family of the inverses
  have hex : ∀ y : ℝ, ∃ 𝔟 : ℂ × ℂ → ℂ × ℂ, y ∈ Icc (-yS) yS →
      (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔟 β ∈ polyStrip (ρ - ς) ∧ 𝔟 β - gAngle h ν X y (𝔟 β) = β) ∧
      AnalyticOnNhd ℂ 𝔟 (polyStrip (ρ - 3 * ς)) := by
    intro y
    by_cases hy : y ∈ Icc (-yS) yS
    · obtain ⟨-, -, -, 𝔟, h1, -, h3⟩ := hitem y hy
      exact ⟨𝔟, fun _ => ⟨fun β hβ' => ⟨(h1 β hβ').1, (h1 β hβ').2.2⟩, h3⟩⟩
    · exact ⟨id, fun h' => absurd h' hy⟩
  choose 𝔞 h𝔞 using hex
  -- `|g_y| ≤ ε_β` on `𝕋²_ρ`
  have hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ,
      ‖gAngle h ν X y α‖ ≤ 18 * AE / κ₀ + 4 * a * h := by
    intro y hy α hα
    obtain ⟨-, -, hgδ, -⟩ := hitem y hy
    have hδ : κ₀ * h ≤ dlt a y := dlt_pos_of_mem hy
    have hδpos : 0 < dlt a y := lt_of_lt_of_le (by positivity) hδ
    have e1 : h / dlt a y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ hδpos hκ0]
      linarith
    calc ‖gAngle h ν X y α‖ ≤ 18 * AE * (h / dlt a y) + 4 * a * h := hgδ α hα
      _ ≤ 18 * AE * (1 / κ₀) + 4 * a * h :=
          add_le_add_left (mul_le_mul_of_nonneg_left e1 (by linarith)) _
      _ = 18 * AE / κ₀ + 4 * a * h := by ring
  -- the modes of `X` and their derivatives
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ0 hyS hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hrBc).1).1
  have hEB2 := finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hEB).1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF EB) E1 (embF HB) H1) := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  obtain ⟨hXn, hX'n, hXd⟩ := gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h yS ν EB HB E1 H1)
  have h𝔞' : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β :=
    fun y hy β' hβ'' => (h𝔞 y hy).1 β' hβ''
  refine ⟨𝔞, fun y hy => h𝔞 y hy, fun y hy β' hβ'' m =>
    angle_inverse_periodic hς hβ hXn hy (hb y hy) ((h𝔞 y hy).1) hβ'' m,
    fun β hβ' => ⟨_, fun y₀ hy₀ =>
    angle_inverse_hasStrictFDerivAt_y hς hβ hXn hX'n (fun k y _ => hXd k y) hb h𝔞' hy₀ hβ',
    angle_inverse_deriv_continuousOn hς hβ hXn hX'n (fun k y _ => hXd k y) hb h𝔞' hβ'⟩⟩

end Separatrix.Dynamics
