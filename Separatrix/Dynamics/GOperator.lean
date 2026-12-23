module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 7.1: the operator `𝒢` on one Fourier mode

On the segment `u = iy`, `|y| ≤ y_*`, a Fourier mode with frequency `λ = k·ω` is inverted by
`(𝒢f)(y) = i ∫_{y_k}^y e^{λ(y-v)} f(v) dv` (formula (7.2)), where `y_k = y_*`, `-y_*` or `0` for
`λ > 0`, `λ < 0`, `λ = 0`. The lower limit is chosen so that `|e^{λ(y-v)}| ≤ 1` on the interval of
integration.

* `gMode`: the operator on one mode; `hasDerivAt_gMode`: `d/dy (𝒢f) = i f + λ 𝒢f`, that is,
  `∂_u 𝒢f = f - iλ 𝒢f` with `∂_u = -i d/dy`.
* `norm_gMode_le`, `norm_lam_mul_gMode_le`, `norm_dU_gMode_le`: **Lemma 7.1(i)** for one mode:
  `|𝒢f| ≤ 2y_* N`, `|λ 𝒢f| ≤ N`, `|∂_u 𝒢f| ≤ 2N` when `|f| ≤ N` on `[-y_*, y_*]`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set MeasureTheory intervalIntegral Filter Topology

/-- The lower limit `y_k` of the operator `𝒢` (formula (7.2)). -/
def gStart (lam yS : ℝ) : ℝ := if 0 < lam then yS else if lam < 0 then -yS else 0

/-- **The operator `𝒢` on one Fourier mode** (formula (7.2)):
`(𝒢f)(y) = i ∫_{y_k}^y e^{λ(y-v)} f(v) dv`. -/
def gMode (lam yS : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  I * ∫ v in gStart lam yS..y, cexp (lam * (y - v)) * f v

theorem gStart_mem {lam yS : ℝ} (hyS : 0 ≤ yS) : gStart lam yS ∈ Icc (-yS) yS := by
  unfold gStart
  split_ifs
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, hyS⟩

/-- On the interval of integration the exponential factor is at most one. -/
theorem lam_mul_le_zero {lam yS y v : ℝ} (hy : y ∈ Icc (-yS) yS)
    (hv : v ∈ uIoc (gStart lam yS) y) : lam * (y - v) ≤ 0 := by
  unfold gStart at hv
  split_ifs at hv with h1 h2
  · rw [uIoc_of_ge hy.2] at hv
    exact mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith [hv.1])
  · rw [uIoc_of_le hy.1] at hv
    exact mul_nonpos_of_nonpos_of_nonneg h2.le (by linarith [hv.2])
  · have h0 : lam = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    rw [h0, zero_mul]

theorem mem_Icc_of_mem_uIoc {lam yS y v : ℝ} (hyS : 0 ≤ yS) (hy : y ∈ Icc (-yS) yS)
    (hv : v ∈ uIoc (gStart lam yS) y) : v ∈ Icc (-yS) yS := by
  have hs := gStart_mem (lam := lam) hyS
  rcases le_total (gStart lam yS) y with h | h
  · rw [uIoc_of_le h] at hv
    exact ⟨by linarith [hv.1, hs.1], by linarith [hv.2, hy.2]⟩
  · rw [uIoc_of_ge h] at hv
    exact ⟨by linarith [hv.1, hy.1], by linarith [hv.2, hs.2]⟩

theorem norm_cexp_lam_le_one {lam yS y v : ℝ} (hy : y ∈ Icc (-yS) yS)
    (hv : v ∈ uIoc (gStart lam yS) y) : ‖cexp (lam * (y - v))‖ ≤ 1 := by
  have h : ((lam : ℂ) * ((y : ℂ) - v)) = ((lam * (y - v) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
  exact lam_mul_le_zero hy hv

/-- **Lemma 7.1(i), first estimate, for one mode**: `|𝒢f(y)| ≤ 2 y_* N`. -/
theorem norm_gMode_le {lam yS N : ℝ} (hyS : 0 ≤ yS) {f : ℝ → ℂ}
    (hf : ∀ v ∈ Icc (-yS) yS, ‖f v‖ ≤ N) {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    ‖gMode lam yS f y‖ ≤ 2 * yS * N := by
  have hN : 0 ≤ N := (norm_nonneg _).trans (hf y hy)
  rw [gMode, norm_mul, Complex.norm_I, one_mul]
  have h := norm_integral_le_of_norm_le_const (a := gStart lam yS) (b := y) (C := N)
    (f := fun v => cexp (lam * (y - v)) * f v) fun v hv => by
      rw [norm_mul]
      calc ‖cexp (lam * (y - v))‖ * ‖f v‖ ≤ 1 * N :=
            mul_le_mul (norm_cexp_lam_le_one hy hv) (hf v (mem_Icc_of_mem_uIoc hyS hy hv))
              (norm_nonneg _) zero_le_one
        _ = N := one_mul N
  refine h.trans ?_
  have hs := gStart_mem (lam := lam) hyS
  have habs : |y - gStart lam yS| ≤ 2 * yS := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hs.1, hs.2]
  calc N * |y - gStart lam yS| ≤ N * (2 * yS) := mul_le_mul_of_nonneg_left habs hN
    _ = 2 * yS * N := by ring

/-! ## The weighted bound `|λ 𝒢f| ≤ N` -/

theorem integral_exp_lam {lam : ℝ} (hlam : lam ≠ 0) (y a b : ℝ) :
    ∫ v in a..b, Real.exp (lam * (y - v))
      = (Real.exp (lam * (y - a)) - Real.exp (lam * (y - b))) / lam := by
  have hd : ∀ v ∈ uIcc a b, HasDerivAt (fun v => -Real.exp (lam * (y - v)) / lam)
      (Real.exp (lam * (y - v))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => lam * (y - x)) (lam * (-1)) v :=
      ((hasDerivAt_id' v).const_sub y).const_mul lam
    have h2 := (h1.exp.neg).div_const lam
    convert h2 using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun v =>
    Real.exp (lam * (y - v))).intervalIntegrable a b)]
  ring

/-- **`|λ 𝒢f(y)| ≤ N`**: the kernel `|λ| e^{-|λ||y-v|}` has mass at most one. -/
theorem norm_lam_mul_gMode_le {lam yS N : ℝ} (hyS : 0 ≤ yS) {f : ℝ → ℂ}
    (hf : ∀ v ∈ Icc (-yS) yS, ‖f v‖ ≤ N) {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    ‖(lam : ℂ) * gMode lam yS f y‖ ≤ N := by
  have hN : 0 ≤ N := (norm_nonneg _).trans (hf y hy)
  rw [gMode, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ v ∈ uIoc (gStart lam yS) y,
      ‖cexp (lam * (y - v)) * f v‖ ≤ N * Real.exp (lam * (y - v)) := fun v hv => by
    rw [norm_mul, mul_comm N]
    have h : ((lam : ℂ) * ((y : ℂ) - v)) = ((lam * (y - v) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_left (hf v (mem_Icc_of_mem_uIoc hyS hy hv)) (Real.exp_pos _).le
  have hint : IntervalIntegrable (fun v : ℝ => N * Real.exp (lam * (y - v))) volume
      (gStart lam yS) y := (by fun_prop : Continuous fun v : ℝ =>
        N * Real.exp (lam * (y - v))).intervalIntegrable _ _
  rcases lt_trichotomy lam 0 with hl | hl | hl
  · -- `λ < 0`: the start is `-y_*`
    have hl0 : lam ≠ 0 := hl.ne
    have hs : gStart lam yS = -yS := by simp [gStart, hl, not_lt.mpr hl.le]
    rw [hs] at hbound hint ⊢
    have hle := norm_integral_le_of_norm_le hy.1
      (Eventually.of_forall fun v hv => hbound v (by rw [uIoc_of_le hy.1]; exact hv)) hint
    rw [intervalIntegral.integral_const_mul, integral_exp_lam hl.ne, sub_self, mul_zero,
      Real.exp_zero] at hle
    rw [abs_of_neg hl]
    calc -lam * ‖∫ v in -yS..y, cexp (lam * (y - v)) * f v‖
        ≤ -lam * (N * ((Real.exp (lam * (y - -yS)) - 1) / lam)) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
      _ = N * (1 - Real.exp (lam * (y - -yS))) := by field_simp; ring
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (lam * (y - -yS))]) hN
      _ = N := mul_one N
  · rw [hl, abs_zero, zero_mul]
    exact hN
  · -- `λ > 0`: the start is `y_*`
    have hs : gStart lam yS = yS := by simp [gStart, hl]
    rw [hs] at hbound hint ⊢
    rw [integral_symm, norm_neg]
    have hle := norm_integral_le_of_norm_le hy.2
      (Eventually.of_forall fun v hv => hbound v (by rw [uIoc_of_ge hy.2]; exact hv))
      hint.symm
    rw [intervalIntegral.integral_const_mul, integral_exp_lam hl.ne', sub_self, mul_zero,
      Real.exp_zero] at hle
    rw [abs_of_pos hl]
    calc lam * ‖∫ v in y..yS, cexp (lam * (y - v)) * f v‖
        ≤ lam * (N * ((1 - Real.exp (lam * (y - yS))) / lam)) :=
          mul_le_mul_of_nonneg_left hle hl.le
      _ = N * (1 - Real.exp (lam * (y - yS))) := by field_simp
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (lam * (y - yS))]) hN
      _ = N := mul_one N

/-! ## The derivative of `𝒢f` -/

/-- **`d/dy (𝒢f) = i f + λ 𝒢f`**, that is, `∂_u 𝒢f = f - iλ 𝒢f` with `∂_u = -i d/dy`: the operator
`𝒢` is a right inverse of `∂_u + ω·∂_α` on each mode. -/
theorem hasDerivAt_gMode {lam yS : ℝ} {f : ℝ → ℂ} (hf : Continuous f) (y : ℝ) :
    HasDerivAt (gMode lam yS f) (I * f y + lam * gMode lam yS f y) y := by
  set Φ : ℝ → ℂ := fun y' => ∫ v in gStart lam yS..y', cexp (-(lam * v)) * f v with hΦ
  have he : gMode lam yS f = fun y' : ℝ => I * cexp (lam * (y' : ℂ)) * Φ y' := by
    funext y'
    simp only [gMode, hΦ]
    conv_rhs => rw [mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    change cexp ((lam : ℂ) * ((y' : ℂ) - v)) * f v
      = cexp ((lam : ℂ) * y') * (cexp (-((lam : ℂ) * v)) * f v)
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hcont : Continuous fun v : ℝ => cexp (-(lam * v)) * f v := by fun_prop
  have hΦd : HasDerivAt Φ (cexp (-(lam * y)) * f y) y :=
    integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hE : HasDerivAt (fun y' : ℝ => I * cexp (lam * y')) (I * (cexp (lam * y) * lam)) y := by
    have h1 : HasDerivAt (fun y' : ℝ => (lam : ℂ) * y') lam y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (lam : ℂ)
    exact (h1.cexp).const_mul I
  have h := hE.mul hΦd
  rw [he]
  convert h using 1
  have hinv : cexp (lam * y) * cexp (-(lam * y)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  change I * f y + lam * (I * cexp (lam * y) * Φ y)
    = I * (cexp (lam * y) * lam) * Φ y + I * cexp (lam * y) * (cexp (-(lam * y)) * f y)
  linear_combination (-(I * f y)) * hinv

/-- `∂_u 𝒢f = f - iλ 𝒢f`. -/
theorem dU_gMode {lam yS : ℝ} {f : ℝ → ℂ} (y : ℝ) :
    -I * (I * f y + lam * gMode lam yS f y) = f y - I * lam * gMode lam yS f y := by
  linear_combination (-(f y)) * I_mul_I

/-- **Lemma 7.1(i), second estimate, for one mode**: `|∂_u 𝒢f(y)| ≤ 2N`. -/
theorem norm_dU_gMode_le {lam yS N : ℝ} (hyS : 0 ≤ yS) {f : ℝ → ℂ}
    (hf : ∀ v ∈ Icc (-yS) yS, ‖f v‖ ≤ N) {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    ‖f y - I * lam * gMode lam yS f y‖ ≤ 2 * N := by
  have h1 := hf y hy
  have h2 := norm_lam_mul_gMode_le (lam := lam) hyS hf hy
  calc ‖f y - I * lam * gMode lam yS f y‖ ≤ ‖f y‖ + ‖I * lam * gMode lam yS f y‖ :=
        norm_sub_le _ _
    _ = ‖f y‖ + ‖(lam : ℂ) * gMode lam yS f y‖ := by
        rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
    _ ≤ N + N := add_le_add h1 h2
    _ = 2 * N := by ring

/-! ## Lemma 7.1(ii): the weighted estimate -/

/-- `r^j e^{-r/2}` decreases for `r ≥ 2j`; at `r ≥ 2κ₀ ≥ 2j` this gives
`κ₀^{-j} e^{-r/2} ≤ 2^j r^{-j}` (proof of Lemma 7.1(ii)). -/
theorem exp_half_bound {j : ℕ} {κ₀ r : ℝ} (hj : (j : ℝ) ≤ κ₀) (hκ : 0 < κ₀) (hr : 2 * κ₀ ≤ r) :
    κ₀⁻¹ ^ j * Real.exp (-(r / 2)) ≤ 2 ^ j * r⁻¹ ^ j := by
  have hr0 : 0 < r := by linarith
  set s := 2 * κ₀ with hs
  have hs0 : 0 < s := by positivity
  -- `(r/s)^j ≤ e^{j (r/s - 1)} ≤ e^{(r - s)/2}`
  have h1 : (r / s) ^ j ≤ Real.exp ((r - s) / 2) := by
    have ht : r / s ≤ Real.exp (r / s - 1) := by
      have := Real.add_one_le_exp (r / s - 1)
      linarith
    calc (r / s) ^ j ≤ Real.exp (r / s - 1) ^ j :=
          pow_le_pow_left₀ (by positivity) ht j
      _ = Real.exp (j * (r / s - 1)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp ((r - s) / 2) := by
          apply Real.exp_le_exp.mpr
          have hrs : 0 ≤ r / s - 1 := by
            rw [sub_nonneg, le_div_iff₀ hs0, one_mul]
            exact hr
          have hjs : (j : ℝ) ≤ s / 2 := by rw [hs]; linarith
          calc (j : ℝ) * (r / s - 1) ≤ s / 2 * (r / s - 1) :=
                mul_le_mul_of_nonneg_right hjs hrs
            _ = (r - s) / 2 := by field_simp
  -- hence `r^j e^{-r/2} ≤ s^j e^{-s/2} ≤ s^j`
  have h2 : r ^ j * Real.exp (-(r / 2)) ≤ s ^ j := by
    have hrj : r ^ j = s ^ j * (r / s) ^ j := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hrj]
    calc s ^ j * (r / s) ^ j * Real.exp (-(r / 2))
        ≤ s ^ j * Real.exp ((r - s) / 2) * Real.exp (-(r / 2)) := by gcongr
      _ = s ^ j * Real.exp (-(s / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ s ^ j * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
      _ = s ^ j := mul_one _
  -- divide by `κ₀^j r^j`
  have hκj : 0 < κ₀ ^ j := pow_pos hκ j
  have hrj : 0 < r ^ j := pow_pos hr0 j
  rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ hκj, mul_assoc, mul_comm (r ^ j)⁻¹,
    ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hrj]
  calc Real.exp (-(r / 2)) * r ^ j ≤ s ^ j := by rw [mul_comm]; exact h2
    _ = 2 ^ j * κ₀ ^ j := by rw [hs, mul_pow]

/-- The mass of the kernel `c e^{c(y-v)}` on `[y, m]`: `1 - e^{c(y-m)}`. -/
theorem integral_kernel {c : ℝ} (hc : 0 < c) (y m b : ℝ) :
    ∫ v in m..b, c * Real.exp (c * (y - v)) = Real.exp (c * (y - m)) - Real.exp (c * (y - b)) := by
  rw [intervalIntegral.integral_const_mul, integral_exp_lam hc.ne']
  field_simp

/-- `δ(y) = a - |y|`. -/
def dlt (a y : ℝ) : ℝ := a - |y|

/-- The weight `(h/δ(v))^j`. -/
def wt (a h : ℝ) (j : ℕ) (v : ℝ) : ℝ := (h / dlt a v) ^ j

theorem wt_nonneg {a h : ℝ} (hh : 0 < h) (j : ℕ) {v : ℝ} (hv : 0 < dlt a v) : 0 ≤ wt a h j v :=
  pow_nonneg (div_nonneg hh.le hv.le) j

theorem wt_le_of_le {a h : ℝ} (hh : 0 < h) (j : ℕ) {v D : ℝ} (hD : 0 < D) (hv : D ≤ dlt a v) :
    wt a h j v ≤ (h / D) ^ j :=
  pow_le_pow_left₀ (div_nonneg hh.le (hD.le.trans hv))
    (div_le_div_of_nonneg_left hh.le hD hv) j

theorem continuousOn_wt {a h : ℝ} (j : ℕ) {s : Set ℝ} (hs : ∀ v ∈ s, 0 < dlt a v) :
    ContinuousOn (wt a h j) s := by
  unfold wt dlt
  refine ContinuousOn.pow (ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_) j
  exact (hs v hv).ne'

section Weighted

variable {a h κ₀ : ℝ} (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a)

omit hh hκ hyS in
theorem dlt_pos_of_mem {v : ℝ} (hv : v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    κ₀ * h ≤ dlt a v := by
  unfold dlt
  have : |v| ≤ a - κ₀ * h := abs_le.mpr ⟨hv.1, hv.2⟩
  linarith

include hh hκ hyS in
/-- **The kernel bound of Lemma 7.1(ii) for `y ≥ 0`**:
`∫_y^{y_*} c e^{-c(v-y)} (h/δ(v))^j dv ≤ 2^{j+1} (h/δ(y))^j` for `c ≥ 1/h`, `j ≤ 2`. -/
theorem kernel_bound_nonneg {j : ℕ} (hj : j ≤ 2) {c : ℝ} (hc : 1 / h ≤ c) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ a - κ₀ * h) :
    ∫ v in y..(a - κ₀ * h), c * Real.exp (c * (y - v)) * wt a h j v
      ≤ 2 ^ (j + 1) * wt a h j y := by
  set yS := a - κ₀ * h with hyS'
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hκ0 : 0 < κ₀ := by linarith
  set D := dlt a y with hD
  have hDy : D = a - y := by rw [hD, dlt, abs_of_nonneg hy0]
  have hDκ : κ₀ * h ≤ D := by rw [hDy]; linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDκ
  have hwy : wt a h j y = (h / D) ^ j := rfl
  -- positivity of `δ` on `[y, y_*]`
  have hpos : ∀ v ∈ Icc y yS, κ₀ * h ≤ dlt a v := fun v hv =>
    dlt_pos_of_mem ⟨by linarith [hv.1], hv.2⟩
  have hint : ∀ p q : ℝ, y ≤ p → p ≤ q → q ≤ yS → IntervalIntegrable
      (fun v => c * Real.exp (c * (y - v)) * wt a h j v) volume p q := by
    intro p q hp hpq hq
    refine (ContinuousOn.mul (by fun_prop) (continuousOn_wt j fun v hv => ?_)).intervalIntegrable
    rw [uIcc_of_le hpq] at hv
    exact lt_of_lt_of_le (by positivity) (hpos v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  -- on `[y, m]` with `m ≤ y + D/2` the weight is at most `(2h/D)^j`
  have hnear : ∀ m : ℝ, y ≤ m → m ≤ y + D / 2 → m ≤ yS →
      ∫ v in y..m, c * Real.exp (c * (y - v)) * wt a h j v ≤ (2 * h / D) ^ j := by
    intro m hym hmD hmS
    have hle : ∫ v in y..m, c * Real.exp (c * (y - v)) * wt a h j v
        ≤ ∫ v in y..m, c * Real.exp (c * (y - v)) * (2 * h / D) ^ j := by
      refine intervalIntegral.integral_mono_on hym (hint y m le_rfl hym hmS)
        ((by fun_prop : Continuous fun v => c * Real.exp (c * (y - v)) * (2 * h / D) ^ j)
          |>.intervalIntegrable _ _) fun v hv => ?_
      have hdv : D / 2 ≤ dlt a v := by
        rw [dlt, abs_of_nonneg (by linarith [hv.1]), hDy] at *
        linarith [hv.2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := wt_le_of_le hh j (by positivity) hdv
      rwa [show h / (D / 2) = 2 * h / D by field_simp] at this
    refine hle.trans ?_
    rw [intervalIntegral.integral_mul_const, integral_kernel hc0, sub_self, mul_zero,
      Real.exp_zero]
    have h1 : 1 - Real.exp (c * (y - m)) ≤ 1 := by linarith [Real.exp_pos (c * (y - m))]
    have h2 : 0 ≤ (2 * h / D) ^ j := by positivity
    calc (1 - Real.exp (c * (y - m))) * (2 * h / D) ^ j ≤ 1 * (2 * h / D) ^ j :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = (2 * h / D) ^ j := one_mul _
  have h2j : (2 * h / D) ^ j = 2 ^ j * wt a h j y := by
    rw [hwy, ← mul_pow, mul_div_assoc]
  by_cases hcase : y + D / 2 ≤ yS
  · -- split at `m = y + D/2`
    set m := y + D / 2 with hm
    have hym : y ≤ m := by rw [hm]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint y m le_rfl hym hcase)
      (hint m yS hym hcase le_rfl)]
    have hfar : ∫ v in m..yS, c * Real.exp (c * (y - v)) * wt a h j v
        ≤ 2 ^ j * wt a h j y := by
      have hle : ∫ v in m..yS, c * Real.exp (c * (y - v)) * wt a h j v
          ≤ ∫ v in m..yS, c * Real.exp (c * (y - v)) * κ₀⁻¹ ^ j := by
        refine intervalIntegral.integral_mono_on hcase (hint m yS hym hcase le_rfl)
          ((by fun_prop : Continuous fun v => c * Real.exp (c * (y - v)) * κ₀⁻¹ ^ j)
            |>.intervalIntegrable _ _) fun v hv => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := wt_le_of_le hh j (by positivity) (hpos v ⟨by linarith [hv.1], hv.2⟩)
        rwa [show h / (κ₀ * h) = κ₀⁻¹ by field_simp] at this
      refine hle.trans ?_
      rw [intervalIntegral.integral_mul_const, integral_kernel hc0]
      have he1 : Real.exp (c * (y - m)) ≤ Real.exp (-(D / h / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [hm]
        have : D / h ≤ c * D := by
          rw [div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (by rwa [one_div] at hc) hD0.le
        nlinarith
      have hr : 2 * κ₀ ≤ D / h := by
        rw [le_div_iff₀ hh]
        have : D / 2 ≥ κ₀ * h := by rw [hDy]; linarith
        linarith
      have hjκ : (j : ℝ) ≤ κ₀ := by
        have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
        linarith
      have hb := exp_half_bound hjκ hκ0 hr
      calc (Real.exp (c * (y - m)) - Real.exp (c * (y - yS))) * κ₀⁻¹ ^ j
          ≤ Real.exp (-(D / h / 2)) * κ₀⁻¹ ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [Real.exp_pos (c * (y - yS))]
        _ = κ₀⁻¹ ^ j * Real.exp (-(D / h / 2)) := mul_comm _ _
        _ ≤ 2 ^ j * (D / h)⁻¹ ^ j := hb
        _ = 2 ^ j * wt a h j y := by rw [hwy, inv_div]
    have hn := hnear m hym le_rfl hcase
    rw [h2j] at hn
    calc (∫ v in y..m, c * Real.exp (c * (y - v)) * wt a h j v)
          + ∫ v in m..yS, c * Real.exp (c * (y - v)) * wt a h j v
        ≤ 2 ^ j * wt a h j y + 2 ^ j * wt a h j y := add_le_add hn hfar
      _ = 2 ^ (j + 1) * wt a h j y := by rw [pow_succ]; ring
  · -- the whole interval lies within `D/2` of `y`
    have hn := hnear yS hy (by linarith) le_rfl
    rw [h2j] at hn
    refine hn.trans ?_
    have h0 : 0 ≤ wt a h j y := wt_nonneg hh j hD0
    rw [pow_succ]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]

end Weighted

theorem dlt_neg (a v : ℝ) : dlt a (-v) = dlt a v := by
  unfold dlt
  rw [abs_neg]

theorem wt_neg (a h : ℝ) (j : ℕ) (v : ℝ) : wt a h j (-v) = wt a h j v := by
  unfold wt
  rw [dlt_neg]

section Weighted2

variable {a h κ₀ : ℝ} (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a)

include hh hκ hyS in
/-- **The kernel bound of Lemma 7.1(ii)**:
`∫_y^{y_*} c e^{-c(v-y)} (h/δ(v))^j dv ≤ 9 (h/δ(y))^j` for `c ≥ 1/h`, `j ≤ 2`, `|y| ≤ y_*`. -/
theorem kernel_bound {j : ℕ} (hj : j ≤ 2) {c : ℝ} (hc : 1 / h ≤ c) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ∫ v in y..(a - κ₀ * h), c * Real.exp (c * (y - v)) * wt a h j v ≤ 9 * wt a h j y := by
  set yS := a - κ₀ * h with hyS'
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hwy0 : 0 ≤ wt a h j y :=
    wt_nonneg hh j (lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hy))
  have h2j : (2 : ℝ) ^ (j + 1) ≤ 8 := by
    calc (2 : ℝ) ^ (j + 1) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 8 := by norm_num
  rcases le_or_gt 0 y with hy0 | hy0
  · refine (kernel_bound_nonneg hh hκ hyS hj hc hy0 hy.2).trans ?_
    nlinarith
  · -- split at `|y| = -y`
    have hpos : ∀ v ∈ Icc y yS, κ₀ * h ≤ dlt a v := fun v hv =>
      dlt_pos_of_mem ⟨by linarith [hv.1, hy.1], hv.2⟩
    have hint : ∀ p q : ℝ, y ≤ p → p ≤ q → q ≤ yS → IntervalIntegrable
        (fun v => c * Real.exp (c * (y - v)) * wt a h j v) volume p q := by
      intro p q hp hpq hq
      refine (ContinuousOn.mul (by fun_prop) (continuousOn_wt j fun v hv => ?_)).intervalIntegrable
      rw [uIcc_of_le hpq] at hv
      exact lt_of_lt_of_le (by positivity) (hpos v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    have hyy : y ≤ -y := by linarith
    have hyS2 : -y ≤ yS := by linarith [hy.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint y (-y) le_rfl hyy hyS2)
      (hint (-y) yS hyy hyS2 le_rfl)]
    -- the middle part: the weight is at most its value at `y`
    have hmid : ∫ v in y..(-y), c * Real.exp (c * (y - v)) * wt a h j v ≤ wt a h j y := by
      have hle : ∫ v in y..(-y), c * Real.exp (c * (y - v)) * wt a h j v
          ≤ ∫ v in y..(-y), c * Real.exp (c * (y - v)) * wt a h j y := by
        refine intervalIntegral.integral_mono_on hyy (hint y (-y) le_rfl hyy hyS2)
          ((by fun_prop : Continuous fun v => c * Real.exp (c * (y - v)) * wt a h j y)
            |>.intervalIntegrable _ _) fun v hv => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdv : dlt a y ≤ dlt a v := by
          unfold dlt
          have : |v| ≤ |y| := by
            rw [abs_of_neg hy0, abs_le]
            exact ⟨by linarith [hv.1], hv.2⟩
          linarith
        exact wt_le_of_le hh j (lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hy)) hdv
      refine hle.trans ?_
      rw [intervalIntegral.integral_mul_const, integral_kernel hc0, sub_self, mul_zero,
        Real.exp_zero]
      have h1 : 1 - Real.exp (c * (y - -y)) ≤ 1 := by linarith [Real.exp_pos (c * (y - -y))]
      calc (1 - Real.exp (c * (y - -y))) * wt a h j y ≤ 1 * wt a h j y :=
            mul_le_mul_of_nonneg_right h1 hwy0
        _ = wt a h j y := one_mul _
    -- the far part: compare with the kernel centred at `-y`
    have hfar : ∫ v in (-y)..yS, c * Real.exp (c * (y - v)) * wt a h j v
        ≤ 2 ^ (j + 1) * wt a h j y := by
      have hle : ∫ v in (-y)..yS, c * Real.exp (c * (y - v)) * wt a h j v
          ≤ ∫ v in (-y)..yS, c * Real.exp (c * (-y - v)) * wt a h j v := by
        refine intervalIntegral.integral_mono_on hyS2 (hint (-y) yS hyy hyS2 le_rfl) ?_
          fun v hv => ?_
        · refine (ContinuousOn.mul (by fun_prop) (continuousOn_wt j fun v hv => ?_))
            |>.intervalIntegrable
          rw [uIcc_of_le hyS2] at hv
          exact lt_of_lt_of_le (by positivity) (hpos v ⟨by linarith [hv.1], hv.2⟩)
        · have hwv : 0 ≤ wt a h j v :=
            wt_nonneg hh j (lt_of_lt_of_le (by positivity) (hpos v ⟨by linarith [hv.1], hv.2⟩))
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc0.le) hwv
          exact Real.exp_le_exp.mpr (by nlinarith)
      refine hle.trans ?_
      have h := kernel_bound_nonneg hh hκ hyS hj hc (by linarith : (0 : ℝ) ≤ -y) hyS2
      rwa [wt_neg] at h
    calc (∫ v in y..(-y), c * Real.exp (c * (y - v)) * wt a h j v)
          + ∫ v in (-y)..yS, c * Real.exp (c * (y - v)) * wt a h j v
        ≤ wt a h j y + 2 ^ (j + 1) * wt a h j y := add_le_add hmid hfar
      _ ≤ 9 * wt a h j y := by nlinarith

include hh hκ hyS in
/-- `|c 𝒢_c f(y)| ≤ 9 N (h/δ(y))^j` for `c ≥ 1/h` if `|f(v)| ≤ N (h/δ(v))^j`. -/
theorem norm_gMode_weighted_pos {j : ℕ} (hj : j ≤ 2) {c : ℝ} (hc : 1 / h ≤ c) {f : ℝ → ℂ}
    {N : ℝ} (hf : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖f v‖ ≤ N * wt a h j v) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖(c : ℂ) * gMode c (a - κ₀ * h) f y‖ ≤ 9 * N * wt a h j y := by
  set yS := a - κ₀ * h with hyS'
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hpos : ∀ v ∈ Icc (-yS) yS, 0 < wt a h j v := fun v hv =>
    pow_pos (div_pos hh (lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hv))) j
  have hN : 0 ≤ N := by
    have := (norm_nonneg _).trans (hf y hy)
    exact nonneg_of_mul_nonneg_left this (hpos y hy)
  have hs : gStart c yS = yS := by simp [gStart, hc0]
  rw [gMode, hs, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc0, intervalIntegral.integral_symm, norm_neg]
  have hint : IntervalIntegrable (fun v => N * (Real.exp (c * (y - v)) * wt a h j v)) volume
      y yS := by
    refine (ContinuousOn.mul continuousOn_const (ContinuousOn.mul (by fun_prop)
      (continuousOn_wt j fun v hv => ?_))).intervalIntegrable
    rw [uIcc_of_le hy.2] at hv
    exact lt_of_lt_of_le (by positivity) (dlt_pos_of_mem ⟨by linarith [hv.1, hy.1], hv.2⟩)
  have hpt : ∀ v ∈ Ioc y yS, ‖cexp ((c : ℂ) * ((y : ℂ) - v)) * f v‖
      ≤ N * (Real.exp (c * (y - v)) * wt a h j v) := fun v hv => by
    have hv' : v ∈ Icc (-yS) yS := ⟨by linarith [hv.1, hy.1], hv.2⟩
    rw [norm_mul]
    have hcv : ((c : ℂ) * ((y : ℂ) - v)) = ((c * (y - v) : ℝ) : ℂ) := by push_cast; ring
    rw [hcv, Complex.norm_exp_ofReal]
    calc Real.exp (c * (y - v)) * ‖f v‖ ≤ Real.exp (c * (y - v)) * (N * wt a h j v) :=
          mul_le_mul_of_nonneg_left (hf v hv') (Real.exp_pos _).le
      _ = N * (Real.exp (c * (y - v)) * wt a h j v) := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le hy.2
    (Eventually.of_forall fun v hv => hpt v hv) hint
  have hk := kernel_bound hh hκ hyS hj hc hy
  rw [intervalIntegral.integral_const_mul] at hle
  calc c * ‖∫ v in y..yS, cexp (c * (y - v)) * f v‖
      ≤ c * (N * ∫ v in y..yS, Real.exp (c * (y - v)) * wt a h j v) :=
        mul_le_mul_of_nonneg_left hle hc0.le
    _ = N * ∫ v in y..yS, c * Real.exp (c * (y - v)) * wt a h j v := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        congr 1
        funext v
        ring
    _ ≤ N * (9 * wt a h j y) := mul_le_mul_of_nonneg_left hk hN
    _ = 9 * N * wt a h j y := by ring

/-- Reflection: `𝒢_{-c} f(y) = -𝒢_c (f ∘ neg)(-y)` for `c > 0`. -/
theorem gMode_neg {c yS : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (y : ℝ) :
    gMode (-c) yS f y = -gMode c yS (fun v => f (-v)) (-y) := by
  have hs1 : gStart (-c) yS = -yS := by simp [gStart, hc, not_lt.mpr hc.le]
  have hs2 : gStart c yS = yS := by simp [gStart, hc]
  rw [gMode, gMode, hs1, hs2]
  have h := intervalIntegral.integral_comp_neg (a := -y) (b := yS)
    (fun v : ℝ => cexp ((-c : ℝ) * ((y : ℂ) - v)) * f v)
  simp only [neg_neg] at h
  rw [← h, intervalIntegral.integral_symm (-y) yS]
  have e : ∀ x : ℝ, cexp ((-c : ℝ) * ((y : ℂ) - ((-x : ℝ) : ℂ))) * f (-x)
      = cexp ((c : ℂ) * (((-y : ℝ) : ℂ) - x)) * f (-x) := fun x => by
    congr 2
    push_cast
    ring
  simp only [e]
  ring

include hh hκ hyS in
/-- **Lemma 7.1(ii) for one mode `k ≠ 0`** (one angle, `λ = k/h`, `κ₀ ≥ 2`, `j ≤ 2`): if
`|f(v)| ≤ N (h/δ(v))^j`, then `|𝒢f(y)| ≤ 9h N (h/δ(y))^j` and
`|∂_u 𝒢f(y)| ≤ 10 N (h/δ(y))^j`. -/
theorem lemma_7_1_ii_mode {j : ℕ} (hj : j ≤ 2) {k : ℤ} (hk : k ≠ 0) {f : ℝ → ℂ} {N : ℝ}
    (hf : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖f v‖ ≤ N * wt a h j v) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖gMode (k / h) (a - κ₀ * h) f y‖ ≤ 9 * h * N * wt a h j y ∧
      ‖f y - I * (k / h : ℝ) * gMode (k / h) (a - κ₀ * h) f y‖ ≤ 10 * N * wt a h j y := by
  set yS := a - κ₀ * h with hyS'
  have hpos : ∀ v ∈ Icc (-yS) yS, 0 < wt a h j v := fun v hv =>
    pow_pos (div_pos hh (lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hv))) j
  have hN : 0 ≤ N := by
    have := (norm_nonneg _).trans (hf y hy)
    exact nonneg_of_mul_nonneg_left this (hpos y hy)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  set c := |(k : ℝ)| / h with hcdef
  have hc : 1 / h ≤ c := div_le_div_of_nonneg_right hk1 hh.le
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  -- the weighted bound `|λ 𝒢f| ≤ 9 N w(y)`
  have hlam : ‖((k / h : ℝ) : ℂ) * gMode (k / h) yS f y‖ ≤ 9 * N * wt a h j y := by
    rcases lt_or_gt_of_ne hk with hkn | hkp
    · have hkc : (k : ℝ) / h = -c := by
        rw [hcdef, abs_of_neg (by exact_mod_cast hkn), neg_div, neg_neg]
      rw [hkc, gMode_neg hc0, mul_neg, norm_neg]
      have hf' : ∀ v ∈ Icc (-yS) yS, ‖f (-v)‖ ≤ N * wt a h j v := fun v hv => by
        rw [← wt_neg]
        exact hf (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have h := norm_gMode_weighted_pos hh hκ hyS hj hc hf' (y := -y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [wt_neg] at h
      have he : ((-c : ℝ) : ℂ) = -(c : ℂ) := by push_cast; ring
      rw [he, neg_mul, norm_neg]
      exact h
    · have hkc : (k : ℝ) / h = c := by
        rw [hcdef, abs_of_pos (by exact_mod_cast hkp)]
      rw [hkc]
      exact norm_gMode_weighted_pos hh hκ hyS hj hc hf hy
  refine ⟨?_, ?_⟩
  · -- divide by `|λ| ≥ 1/h`
    have hlam' : ‖((k / h : ℝ) : ℂ)‖ = c := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh]
    rw [norm_mul, hlam'] at hlam
    have hhc : 1 ≤ h * c := by
      rw [← div_le_iff₀' hh]
      exact hc
    have hG := norm_nonneg (gMode (k / h) yS f y)
    have hw0 : 0 ≤ N * wt a h j y := mul_nonneg hN (hpos y hy).le
    nlinarith
  · calc ‖f y - I * (k / h : ℝ) * gMode (k / h) yS f y‖
        ≤ ‖f y‖ + ‖I * (k / h : ℝ) * gMode (k / h) yS f y‖ := norm_sub_le _ _
      _ = ‖f y‖ + ‖((k / h : ℝ) : ℂ) * gMode (k / h) yS f y‖ := by
          rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
      _ ≤ N * wt a h j y + 9 * N * wt a h j y := add_le_add (hf y hy) hlam
      _ = 10 * N * wt a h j y := by ring

end Weighted2

end Separatrix.Dynamics
