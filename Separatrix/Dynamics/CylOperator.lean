module

public import Separatrix.Dynamics.CylOperatorB
public import Separatrix.Dynamics.OsgoodProd

/-!
# S4. The solution operator on the segment of complex time

The operator `𝒢` (`Gcyl`) gives the solution of `-i∂_y g + h⁻¹∂_θ g = f` on `|y| ≤ Y`,
`|Im θ| < 1/2`, for `f` continuous, holomorphic and `2π`-periodic in `θ`, bounded (`StripFun`). The
Fourier coefficient `g_ℓ` is the integral from the end of the segment where `e^{ℓ(y - v)/h}` decays.

* `Gcyl_bound`: **`|𝒢f - (mean)| ≤ 4h sup|f|`** in the same strip. On the line `Im θ = const`,
  Bessel's inequality and the Cauchy-Schwarz inequality give for the harmonics `ℓ > 0` the bound
  `∫_y^Y (e^{2(v-y)/h} - 1)^{-1/2} dv · sup|f| ≤ 2h sup|f|`; the harmonics `ℓ < 0` are obtained by
  the reflection `(y, θ) ↦ (-y, -θ)`.
* `Gcyl_props`: **`𝒢f` belongs to the same class and solves the equation**; its mean in `θ`.
* `Gcyl_sub`, `Gcyl_congr`, `Gcyl_odd`, `Gcyl_pi`: linearity, dependence on the values in the
  segment and the strip, oddness, the period `π`.
* `Gcyl_param`: **holomorphic dependence on a parameter**, jointly with `θ` (Osgood's lemma).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- Functions `f(y, θ)`, `|y| ≤ Y`, `|Im θ| < 1/2`: continuous, holomorphic and `2π`-periodic in
`θ`, bounded. -/
structure StripFun (Y : ℝ) (f : ℝ → ℂ → ℂ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc (-Y) Y ×ˢ strip (1 / 2))
  holo : ∀ y : ℝ, |y| ≤ Y → DifferentiableOn ℂ (f y) (strip (1 / 2))
  per : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), f y (θ + 2 * π) = f y θ
  bdd : ∃ B : ℝ, ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B

/-! ## The coefficients of a function of the class -/

theorem s4_zero_mem_strip : (0 : ℂ) ∈ strip (1 / 2) := by
  have h1 := s4_ofReal_mem_strip (σ := 1 / 2) (by norm_num) 0
  rwa [Complex.ofReal_zero] at h1

theorem s4_bound_nonneg {Y B : ℝ} (hY : 0 < Y) {f : ℝ → ℂ → ℂ}
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) : 0 ≤ B :=
  (norm_nonneg _).trans (hB 0 (by rw [abs_zero]; exact hY.le) 0 s4_zero_mem_strip)

/-- `|f_ℓ(v)| ≤ B e^{-|ℓ|/2}`. -/
theorem s4_norm_fcoeff_le {Y B : ℝ} {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) {v : ℝ} (hv : |v| ≤ Y) (ℓ : ℤ) :
    ‖fcoeff (f v) ℓ‖ ≤ B * Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) :=
  norm_fcoeff_le_strip (by norm_num) (hf.holo v hv) (hf.per v hv) (hB v hv) ℓ

theorem s4_continuousOn_coeff {Y : ℝ} {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) (ℓ : ℤ) :
    ContinuousOn (fun v => fcoeff (f v) ℓ) (Icc (-Y) Y) :=
  s4_continuousOn_fcoeff (by norm_num) hf.cont ℓ

/-- `f(v, ·)` is continuous on the real line. -/
theorem s4_continuous_real {Y : ℝ} {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) {v : ℝ} (hv : |v| ≤ Y) :
    Continuous fun x : ℝ => f v x :=
  (hf.holo v hv).continuousOn.comp_continuous Complex.continuous_ofReal
    fun x => s4_ofReal_mem_strip (by norm_num) x

/-- The reflected function belongs to the same class. -/
theorem s4_stripFun_neg {Y : ℝ} {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) :
    StripFun Y fun v θ => f (-v) (-θ) := by
  have habs : ∀ {y : ℝ}, |y| ≤ Y → |-y| ≤ Y := fun hy => by rwa [abs_neg]
  refine ⟨?_, fun y hy => ?_, fun y hy θ hθ => ?_, ?_⟩
  · refine hf.cont.comp (f := fun p : ℝ × ℂ => (-p.1, -p.2)) (by fun_prop) fun p hp => ?_
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, s4_neg_mem_strip hp.2⟩
  · exact (hf.holo (-y) (habs hy)).comp (f := fun θ : ℂ => -θ) (by fun_prop)
      fun θ hθ => s4_neg_mem_strip hθ
  · have h1 := hf.per (-y) (habs hy) _ (s4_neg_mem_strip (s4_add_two_pi_mem_strip hθ))
    rw [← h1]
    congr 1
    ring
  · obtain ⟨B, hB⟩ := hf.bdd
    exact ⟨B, fun y hy θ hθ => hB (-y) (habs hy) (-θ) (s4_neg_mem_strip hθ)⟩

/-! ## The bound of the oscillating part -/

theorem s4_Gmode_zero (h Y : ℝ) (f : ℝ → ℂ → ℂ) (y : ℝ) :
    Gmode h Y f 0 y = I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0 := by simp [Gmode]

/-- **The positive harmonics of `𝒢f`**: every finite sum is at most `2h sup|f|`. -/
theorem s4_pos_half {h Y B : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) {y : ℝ} (hy : |y| ≤ Y) {θ : ℂ}
    (hθ : θ ∈ strip (1 / 2)) {S : Finset ℤ} (hS : ∀ ℓ ∈ S, 0 < ℓ) :
    ‖∑ ℓ ∈ S, Gmode h Y f ℓ y * cexp (I * ℓ * θ)‖ ≤ 2 * h * B := by
  have hy' := abs_le.mp hy
  have hB0 := s4_bound_nonneg hY hB
  have e : ∑ ℓ ∈ S, Gmode h Y f ℓ y * cexp (I * ℓ * θ)
      = -(I * ∫ v in y..Y, ∑ ℓ ∈ S,
          cexp (-(ℓ * (((v - y) / h : ℝ) : ℂ))) * fcoeff (f v) ℓ * cexp (I * ℓ * θ)) := by
    rw [intervalIntegral.integral_finsetSum fun ℓ _ => (s4_intervalIntegrable
      (s4_continuousOn_coeff hf ℓ) (by fun_prop) ⟨hy'.1, hy'.2⟩
      ⟨by linarith, le_rfl⟩).mul_const _, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Gmode]
    simp only [(hS ℓ hℓ).ne', hS ℓ hℓ, ite_false, ite_true]
    rw [intervalIntegral.integral_mul_const, neg_mul, mul_assoc]
    congr 3
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 2
    push_cast
    ring
  obtain ⟨hI, hle⟩ := s4_kernel hh hy'.2
  rw [e, norm_neg, norm_mul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le hy'.2 (Eventually.of_forall fun v hv => ?_)
    (hI.mul_const B)).trans ?_
  · have hv' : |v| ≤ Y := abs_le.mpr ⟨hy'.1.trans hv.1.le, hv.2⟩
    exact s4_damped_le (hf.holo v hv') (hf.per v hv') (hB v hv')
      (div_pos (sub_pos.mpr hv.1) hh) hS hθ
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right hle hB0

/-- **The negative harmonics of `𝒢f`**, by the reflection. -/
theorem s4_neg_half {h Y B : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) {y : ℝ} (hy : |y| ≤ Y) {θ : ℂ}
    (hθ : θ ∈ strip (1 / 2)) {S : Finset ℤ} (hS : ∀ ℓ ∈ S, ℓ < 0) :
    ‖∑ ℓ ∈ S, Gmode h Y f ℓ y * cexp (I * ℓ * θ)‖ ≤ 2 * h * B := by
  have hB' : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖(fun v θ => f (-v) (-θ)) y θ‖ ≤ B :=
    fun y hy θ hθ => hB (-y) (by rwa [abs_neg]) (-θ) (s4_neg_mem_strip hθ)
  have h1 := s4_pos_half hh hY (s4_stripFun_neg hf) hB' (y := -y) (by rwa [abs_neg])
    (s4_neg_mem_strip hθ) (S := S.map (Equiv.neg ℤ).toEmbedding) (fun ℓ hℓ => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hℓ
      have := hS m hm
      change 0 < -m
      lia)
  rw [Finset.sum_map] at h1
  have h2 : ∀ ℓ ∈ S, Gmode h Y (fun v θ => f (-v) (-θ)) ((Equiv.neg ℤ).toEmbedding ℓ) (-y)
      * cexp (I * ((Equiv.neg ℤ).toEmbedding ℓ : ℤ) * -θ)
        = -(Gmode h Y f ℓ y * cexp (I * ℓ * θ)) := fun ℓ _ => by
    have h3 : (Equiv.neg ℤ).toEmbedding ℓ = -ℓ := rfl
    rw [h3, s4_Gmode_neg (f := f) (fun v hv => ?_) hy, neg_mul]
    · congr 3
      push_cast
      ring
    · simp only [neg_neg]
      exact s4_fcoeff_comp_neg (F := f v) (fun x => hf.per v hv x
        (s4_ofReal_mem_strip (by norm_num) x)) ℓ
  rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib, norm_neg] at h1
  exact h1

/-- `|g_ℓ(y) e^{iℓθ}| ≤ 2YB e^{-|ℓ|/2} e^{|ℓ|s}` for `|Im θ| ≤ s`. -/
theorem s4_norm_term_le {h Y B : ℝ} (hh : 0 < h) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) {y : ℝ} (hy : |y| ≤ Y) {θ : ℂ}
    {s : ℝ} (hs : |θ.im| ≤ s) (ℓ : ℤ) :
    ‖Gmode h Y f ℓ y * cexp (I * ℓ * θ)‖
      ≤ 2 * Y * B * Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) * Real.exp (|(ℓ : ℝ)| * s) := by
  have h1 := s4_norm_Gmode_le hh (fun v hv => s4_norm_fcoeff_le hf hB hv ℓ) hy
  rw [norm_mul]
  rw [← mul_assoc] at h1
  exact mul_le_mul h1 (s4_norm_cexp_le hs ℓ) (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- The series of `𝒢f` converges absolutely in the open strip. -/
theorem s4_summable_term {h Y : ℝ} (hh : 0 < h) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) {y : ℝ}
    (hy : |y| ≤ Y) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    Summable fun ℓ : ℤ => Gmode h Y f ℓ y * cexp (I * ℓ * θ) := by
  obtain ⟨B, hB⟩ := hf.bdd
  exact Summable.of_norm_bounded (s4_summable (2 * Y * B) hθ)
    fun ℓ => s4_norm_term_le hh hf hB hy le_rfl ℓ

/-- **The bound of the oscillating part in the sup norm without loss of the strip**:
`|𝒢f - (mean)| ≤ 4h sup|f|`. (Parseval and `∫₀^∞ (e^{2w} - 1)^{-1/2} dw = π/2`.) -/
theorem Gcyl_bound {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) {B : ℝ}
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) {y : ℝ} (hy : |y| ≤ Y) {θ : ℂ}
    (hθ : θ ∈ strip (1 / 2)) :
    ‖Gcyl h Y f y θ - I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0‖ ≤ 4 * h * B := by
  have h1 := (s4_summable_term hh hf hy hθ).hasSum
  have h2 := h1.sub (hasSum_ite_eq (0 : ℤ) (Gmode h Y f 0 y))
  rw [← s4_Gmode_zero h Y f y]
  refine le_of_tendsto (Filter.Tendsto.norm h2) (Eventually.of_forall fun S => ?_)
  have h4 : ∀ ℓ : ℤ, (Gmode h Y f ℓ y * cexp (I * ℓ * θ) - if ℓ = 0 then Gmode h Y f 0 y else 0)
      = (if 0 < ℓ then Gmode h Y f ℓ y * cexp (I * ℓ * θ) else 0)
        + if ℓ < 0 then Gmode h Y f ℓ y * cexp (I * ℓ * θ) else 0 := fun ℓ => by
    rcases lt_trichotomy ℓ 0 with hℓ | hℓ | hℓ
    · simp [hℓ, hℓ.ne, not_lt.mpr hℓ.le]
    · subst hℓ
      simp
    · simp [hℓ, hℓ.ne', not_lt.mpr hℓ.le]
  rw [Finset.sum_congr rfl fun ℓ _ => h4 ℓ, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter]
  refine (norm_add_le _ _).trans ((add_le_add
    (s4_pos_half hh hY hf hB hy hθ fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    (s4_neg_half hh hY hf hB hy hθ fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)).trans (le_of_eq ?_))
  ring

/-- **The bound of `𝒢f`**: `|𝒢f| ≤ (4h + 2Y) sup|f|`. -/
theorem s4_norm_Gcyl_le {h Y B : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hB : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B) {y : ℝ} (hy : |y| ≤ Y) {θ : ℂ}
    (hθ : θ ∈ strip (1 / 2)) : ‖Gcyl h Y f y θ‖ ≤ 4 * h * B + 2 * Y * B := by
  have h1 := Gcyl_bound hh hY hf hB hy hθ
  have h2 : ‖Gmode h Y f 0 y‖ ≤ 2 * Y * B := s4_norm_Gmode_le hh (fun v hv => by
    have h3 := s4_norm_fcoeff_le hf hB hv 0
    simpa using h3) hy
  rw [← s4_Gmode_zero h Y f y] at h1
  calc ‖Gcyl h Y f y θ‖ = ‖(Gcyl h Y f y θ - Gmode h Y f 0 y) + Gmode h Y f 0 y‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ## The equation -/

theorem s4_continuousOn_Gmode {h Y : ℝ} (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) (ℓ : ℤ) :
    ContinuousOn (Gmode h Y f ℓ) (Icc (-Y) Y) := fun _ hy =>
  (s4_hasDerivWithinAt_Gmode hY (s4_continuousOn_coeff hf ℓ) hy).continuousWithinAt

/-- `𝒢f` is continuous in `(y, θ)`. -/
theorem s4_Gcyl_cont {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) :
    ContinuousOn (fun p : ℝ × ℂ => Gcyl h Y f p.1 p.2) (Icc (-Y) Y ×ˢ strip (1 / 2)) := by
  obtain ⟨B, hB⟩ := hf.bdd
  intro p hp
  obtain ⟨s, hs1, hs2⟩ := exists_between (show |p.2.im| < 1 / 2 from hp.2)
  have h1 : ContinuousOn (fun p : ℝ × ℂ => Gcyl h Y f p.1 p.2) (Icc (-Y) Y ×ˢ strip s) := by
    unfold Gcyl
    refine continuousOn_tsum (fun ℓ => ?_) (s4_summable (2 * Y * B) hs2)
      fun ℓ q hq => s4_norm_term_le hh hf hB (abs_le.mpr hq.1) (le_of_lt hq.2) ℓ
    have h2 : ContinuousOn (fun q : ℝ × ℂ => Gmode h Y f ℓ q.1) (Icc (-Y) Y ×ˢ strip s) :=
      (s4_continuousOn_Gmode hY hf ℓ).comp continuousOn_fst fun q hq => hq.1
    exact h2.mul (Continuous.continuousOn (by fun_prop))
  refine (h1 p ⟨hp.1, hs1⟩).mono_of_mem_nhdsWithin ?_
  have h3 : {q : ℝ × ℂ | q.2 ∈ strip s} ∈ 𝓝 p :=
    ((isOpen_strip s).preimage continuous_snd).mem_nhds hs1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with q hq1 hq2
  exact ⟨hq1.1, hq2⟩

/-- `𝒢f` is holomorphic in `θ`, and its derivative is the sum of the derivatives of the terms. -/
theorem s4_Gcyl_deriv {h Y : ℝ} (hh : 0 < h) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) {y : ℝ}
    (hy : |y| ≤ Y) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    DifferentiableAt ℂ (Gcyl h Y f y) θ ∧
      HasSum (fun ℓ : ℤ => Gmode h Y f ℓ y * (cexp (I * ℓ * θ) * (I * ℓ)))
        (deriv (Gcyl h Y f y) θ) := by
  obtain ⟨B, hB⟩ := hf.bdd
  obtain ⟨s, hs1, hs2⟩ := exists_between (show |θ.im| < 1 / 2 from hθ)
  have h1 : ∀ ℓ : ℤ, DifferentiableOn ℂ (fun θ : ℂ => Gmode h Y f ℓ y * cexp (I * ℓ * θ))
      (strip s) := fun ℓ => Differentiable.differentiableOn (by fun_prop)
  have h2 : ∀ ℓ : ℤ, ∀ w ∈ strip s, ‖Gmode h Y f ℓ y * cexp (I * ℓ * w)‖
      ≤ 2 * Y * B * Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) * Real.exp (|(ℓ : ℝ)| * s) :=
    fun ℓ w hw => s4_norm_term_le hh hf hB hy (le_of_lt hw) ℓ
  have h3 := s4_summable (2 * Y * B) hs2
  have hθs : θ ∈ strip s := hs1
  refine ⟨(differentiableOn_tsum_of_summable_norm h3 h1 (isOpen_strip s) h2).differentiableAt
    ((isOpen_strip s).mem_nhds hθs), ?_⟩
  refine (hasSum_deriv_of_summable_norm h3 h1 (isOpen_strip s) h2 hθs).congr_fun fun ℓ => ?_
  have h4 : HasDerivAt (fun w : ℂ => I * (ℓ : ℂ) * w) (I * ℓ) θ := by
    have h5 := (hasDerivAt_id θ).const_mul (I * (ℓ : ℂ))
    rwa [mul_one] at h5
  exact (h4.cexp.const_mul _).deriv.symm

/-- **The equation** `∂_y g = i f - (i/h) ∂_θ g`. -/
theorem s4_Gcyl_pde {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) {y : ℝ}
    (hy : |y| ≤ Y) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    HasDerivWithinAt (fun y' => Gcyl h Y f y' θ)
      (I * f y θ - I / h * deriv (Gcyl h Y f y) θ) (Icc (-Y) Y) y := by
  obtain ⟨B, hB⟩ := hf.bdd
  obtain ⟨g', hg'⟩ : ∃ g' : ℤ → ℝ → ℂ, g' = fun ℓ y =>
    (ℓ / h * Gmode h Y f ℓ y + I * fcoeff (f y) ℓ) * cexp (I * ℓ * θ) := ⟨_, rfl⟩
  have hu := (s4_summable_mul (2 * Y * B / h) hθ).add (s4_summable B hθ)
  have h1 := s4_hasDerivWithinAt_tsum (a := -Y) (b := Y)
    (g := fun ℓ y => Gmode h Y f ℓ y * cexp (I * ℓ * θ)) (g' := g') hu
    (fun ℓ y hy => by
      rw [hg']
      exact (s4_hasDerivWithinAt_Gmode hY (s4_continuousOn_coeff hf ℓ) hy).mul_const _)
    (fun ℓ => by
      rw [hg']
      exact ((continuousOn_const.mul (s4_continuousOn_Gmode hY hf ℓ)).add
        (continuousOn_const.mul (s4_continuousOn_coeff hf ℓ))).mul continuousOn_const)
    (fun ℓ v hv => by
      have hv' := abs_le.mpr hv
      have h2 := s4_norm_Gmode_le hh (fun v hv => s4_norm_fcoeff_le hf hB hv ℓ) hv'
      have h3 := s4_norm_fcoeff_le hf hB hv' ℓ
      have h4 := s4_norm_cexp_le (θ := θ) le_rfl ℓ
      have h5 : ‖(ℓ : ℂ) / h‖ = |(ℓ : ℝ)| / h := by
        rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg hh.le]
      rw [hg']
      simp only
      rw [norm_mul]
      have h6 : ‖(ℓ : ℂ) / h * Gmode h Y f ℓ v + I * fcoeff (f v) ℓ‖
          ≤ |(ℓ : ℝ)| / h * (2 * Y * (B * Real.exp (-(1 / 2 * |(ℓ : ℝ)|))))
            + B * Real.exp (-(1 / 2 * |(ℓ : ℝ)|)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, h5]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        · rw [norm_mul, Complex.norm_I, one_mul]
          exact h3
      refine (mul_le_mul h6 h4 (norm_nonneg _) ((norm_nonneg _).trans h6)).trans (le_of_eq ?_)
      ring)
    (s4_summable_term hh hf (by rw [abs_neg, abs_of_pos hY]) hθ) (abs_le.mp hy)
  obtain ⟨-, h7⟩ := s4_Gcyl_deriv hh hf hy hθ
  have h8 := s4_hasSum_fcoeff (hf.holo y hy) (hf.per y hy) (hB y hy) hθ
  have h9 : HasSum (fun ℓ => g' ℓ y) (I * f y θ - I / h * deriv (Gcyl h Y f y) θ) := by
    refine ((h8.mul_left I).sub (h7.mul_left (I / (h : ℂ)))).congr_fun fun ℓ => ?_
    rw [hg']
    simp only
    linear_combination ((ℓ : ℂ) / h * Gmode h Y f ℓ y * cexp (I * ℓ * θ)) * I_sq
  rw [h9.tsum_eq] at h1
  exact h1

/-- **`g = 𝒢f` solves `-i∂_y g + h^{-1}∂_θ g = f`** and belongs to the same class; its mean in
`θ`. -/
theorem Gcyl_props {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) :
    StripFun Y (Gcyl h Y f) ∧
      (∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), HasDerivWithinAt (fun y' => Gcyl h Y f y' θ)
        (I * f y θ - I / h * deriv (Gcyl h Y f y) θ) (Icc (-Y) Y) y) ∧
      ∀ y : ℝ, |y| ≤ Y → fcoeff (Gcyl h Y f y) 0 = I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0 := by
  obtain ⟨B, hB⟩ := hf.bdd
  refine ⟨⟨s4_Gcyl_cont hh hY hf, fun y hy θ hθ =>
    (s4_Gcyl_deriv hh hf hy hθ).1.differentiableWithinAt, fun y hy θ _ => ?_,
    4 * h * B + 2 * Y * B, fun y hy θ hθ => s4_norm_Gcyl_le hh hY hf hB hy hθ⟩,
    fun y hy θ hθ => s4_Gcyl_pde hh hY hf hy hθ, fun y hy => ?_⟩
  · unfold Gcyl
    exact tsum_congr fun ℓ => by rw [s4_cexp_add_two_pi]
  · rw [← s4_Gmode_zero h Y f y]
    have h1 : Summable fun ℓ : ℤ => ‖Gmode h Y f ℓ y‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_)
        (s4_summable (2 * Y * B) (s := 0) (by norm_num))
      have h2 := s4_norm_term_le hh hf hB hy (θ := 0) (s := 0) (by simp) ℓ
      rwa [mul_zero (I * (ℓ : ℂ)), Complex.exp_zero, mul_one] at h2
    exact s4_fcoeff_tsum h1 0

/-! ## Linearity and symmetries -/

theorem s4_Gmode_sub {h Y : ℝ} (hY : 0 < Y) {f f' : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hf' : StripFun Y f') (ℓ : ℤ) {y : ℝ} (hy : |y| ≤ Y) :
    Gmode h Y (fun y θ => f y θ - f' y θ) ℓ y = Gmode h Y f ℓ y - Gmode h Y f' ℓ y := by
  have hc : ∀ v : ℝ, |v| ≤ Y → fcoeff (fun θ => f v θ - f' v θ) ℓ
      = fcoeff (f v) ℓ - fcoeff (f' v) ℓ := fun v hv =>
    s4_fcoeff_sub (s4_continuous_real hf hv) (s4_continuous_real hf' hv) ℓ
  have h0 : (0 : ℝ) ∈ Icc (-Y) Y := ⟨by linarith, hY.le⟩
  have hYm : Y ∈ Icc (-Y) Y := ⟨by linarith, le_rfl⟩
  have hYm' : -Y ∈ Icc (-Y) Y := ⟨le_rfl, by linarith⟩
  have hym : y ∈ Icc (-Y) Y := abs_le.mp hy
  have key : ∀ (k : ℝ → ℂ), Continuous k → ∀ a ∈ Icc (-Y) Y, ∀ b ∈ Icc (-Y) Y,
      ∫ v in a..b, k v * fcoeff (fun θ => f v θ - f' v θ) ℓ
        = (∫ v in a..b, k v * fcoeff (f v) ℓ) - ∫ v in a..b, k v * fcoeff (f' v) ℓ := by
    intro k hk a ha b hb
    rw [← intervalIntegral.integral_sub
      (s4_intervalIntegrable (s4_continuousOn_coeff hf ℓ) hk ha hb)
      (s4_intervalIntegrable (s4_continuousOn_coeff hf' ℓ) hk ha hb)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [hc v (abs_le.mpr (uIcc_subset_Icc ha hb hv))]
    ring
  unfold Gmode
  split_ifs with h1 h2
  · subst h1
    have h3 := key (fun _ => 1) continuous_const 0 h0 y hym
    simp only [one_mul] at h3
    rw [h3]
    ring
  · rw [key (fun v => cexp (-(ℓ * (v - y) / h))) (by fun_prop) y hym Y hYm]
    ring
  · rw [key (fun v => cexp (ℓ * (y - v) / h)) (by fun_prop) (-Y) hYm' y hym]
    ring

/-- `𝒢` is linear: the difference. -/
theorem Gcyl_sub {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f f' : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hf' : StripFun Y f') {y : ℝ} (hy : |y| ≤ Y) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    Gcyl h Y (fun y θ => f y θ - f' y θ) y θ = Gcyl h Y f y θ - Gcyl h Y f' y θ := by
  unfold Gcyl
  rw [← (s4_summable_term hh hf hy hθ).tsum_sub (s4_summable_term hh hf' hy hθ)]
  refine tsum_congr fun ℓ => ?_
  rw [s4_Gmode_sub hY hf hf' ℓ hy, sub_mul]

set_option linter.unusedVariables false in
/-- The value depends only on `f` on the segment and the strip. -/
theorem Gcyl_congr {h Y : ℝ} (hY : 0 < Y) {f f' : ℝ → ℂ → ℂ}
    (hff : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), f y θ = f' y θ) {y : ℝ} (hy : |y| ≤ Y) (θ : ℂ) :
    Gcyl h Y f y θ = Gcyl h Y f' y θ := by
  unfold Gcyl
  refine tsum_congr fun ℓ => ?_
  rw [s4_Gmode_congr (fun v hv => s4_fcoeff_congr (fun x => hff v hv x
    (s4_ofReal_mem_strip (by norm_num) x)) ℓ) hy]

set_option linter.unusedVariables false in
/-- If `f` is even in `(y, θ)`, then `𝒢f` is odd. -/
theorem Gcyl_odd {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hev : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), f (-y) (-θ) = f y θ) {y : ℝ} (hy : |y| ≤ Y)
    {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) : Gcyl h Y f (-y) (-θ) = -Gcyl h Y f y θ := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ strip (1 / 2) := s4_ofReal_mem_strip (by norm_num)
  have hc : ∀ ℓ : ℤ, ∀ v : ℝ, |v| ≤ Y → fcoeff (f (-v)) (-ℓ) = fcoeff (f v) ℓ := by
    intro ℓ v hv
    rw [← s4_fcoeff_comp_neg (F := f v) (fun x => hf.per v hv x (hreal x)) ℓ]
    refine s4_fcoeff_congr (fun x => ?_) _
    have h1 := hev v hv (-(x : ℂ)) (s4_neg_mem_strip (hreal x))
    rwa [neg_neg] at h1
  unfold Gcyl
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun ℓ => ?_
  rw [Equiv.neg_apply, s4_Gmode_neg (hc ℓ) hy, neg_mul]
  congr 3
  push_cast
  ring

set_option linter.unusedVariables false in
/-- If `f` has the period `π` in `θ`, then so has `𝒢f`: the odd harmonics vanish. -/
theorem Gcyl_pi {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {f : ℝ → ℂ → ℂ} (hf : StripFun Y f)
    (hpi : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), f y (θ + π) = f y θ) {y : ℝ} (hy : |y| ≤ Y)
    {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) : Gcyl h Y f y (θ + π) = Gcyl h Y f y θ := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ strip (1 / 2) := s4_ofReal_mem_strip (by norm_num)
  unfold Gcyl
  refine tsum_congr fun ℓ => ?_
  have h1 : cexp (I * ℓ * (θ + π)) = (-1) ^ ℓ * cexp (I * ℓ * θ) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_add]
    congr 1
    ring
  rcases Int.even_or_odd ℓ with he | ho
  · rw [h1, he.neg_one_zpow, one_mul]
  · -- the odd harmonics vanish
    have h2 : ∀ v : ℝ, |v| ≤ Y → ‖fcoeff (f v) ℓ‖ ≤ 0 := by
      intro v hv
      have h3 := fcoeff_add_pi (F := f v) (fun x => hf.per v hv x (hreal x)) ℓ
      rw [s4_fcoeff_congr (G := f v) (fun x => hpi v hv x (hreal x)) ℓ, ho.neg_one_zpow] at h3
      have h4 : fcoeff (f v) ℓ = 0 := by linear_combination (1 / 2 : ℂ) * h3
      rw [h4, norm_zero]
    have h5 := s4_norm_Gmode_le hh h2 hy
    rw [mul_zero] at h5
    rw [norm_le_zero_iff.mp h5, zero_mul, zero_mul]

/-! ## Holomorphic dependence on a parameter -/

/-- The integrals of the coefficients with a continuous factor are holomorphic in the parameter. -/
theorem s4_differentiableOn_integral {Y : ℝ} {Z : Set ℂ} (hZ : IsOpen Z) {f : ℂ → ℝ → ℂ → ℂ}
    (hf : ∀ w ∈ Z, StripFun Y (f w)) {B : ℝ}
    (hB : ∀ w ∈ Z, ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f w y θ‖ ≤ B)
    (hd : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), DifferentiableOn ℂ (fun w => f w y θ) Z)
    (ℓ : ℤ) {k : ℝ → ℂ} (hk : Continuous k) {a b : ℝ} (ha : a ∈ Icc (-Y) Y)
    (hb : b ∈ Icc (-Y) Y) :
    DifferentiableOn ℂ (fun w => ∫ v in a..b, k v * fcoeff (f w v) ℓ) Z := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ strip (1 / 2) := s4_ofReal_mem_strip (by norm_num)
  have key : ∀ a ∈ Icc (-Y) Y, ∀ b ∈ Icc (-Y) Y,
      DifferentiableOn ℂ (fun w => ∫ v in Ioc a b, k v * fcoeff (f w v) ℓ) Z := by
    intro a ha b hb
    have hsub : Ioc a b ⊆ Icc (-Y) Y := fun v hv => ⟨ha.1.trans hv.1.le, hv.2.trans hb.2⟩
    refine differentiableOn_integral_of_bound hZ (g := fun v => ‖k v‖ * B) (fun w hw => ?_)
      ?_ ?_ ?_
    · exact ((hk.continuousOn.mul (s4_continuousOn_coeff (hf w hw) ℓ)).mono
        hsub).aestronglyMeasurable measurableSet_Ioc
    · exact ((hk.norm.mul continuous_const).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun v hv w hw => ?_
      have hv' : |v| ≤ Y := abs_le.mpr (hsub hv)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_fcoeff_le_of_real (s4_continuous_real (hf w hw) hv')
        (fun x => hB w hw v hv' x (hreal x)) ℓ) (norm_nonneg _)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun v hv => ?_
      have hv' : |v| ≤ Y := abs_le.mpr (hsub hv)
      exact (s4_differentiableOn_fcoeff hZ (fun w hw => s4_continuous_real (hf w hw) hv')
        (fun w hw x => hB w hw v hv' x (hreal x)) (fun x => hd v hv' x (hreal x)) ℓ).const_mul _
  unfold intervalIntegral
  exact (key a ha b hb).sub (key b hb a ha)

/-- The modes are holomorphic in the parameter. -/
theorem s4_differentiableOn_Gmode {h Y : ℝ} (hY : 0 < Y) {Z : Set ℂ} (hZ : IsOpen Z)
    {f : ℂ → ℝ → ℂ → ℂ} (hf : ∀ w ∈ Z, StripFun Y (f w)) {B : ℝ}
    (hB : ∀ w ∈ Z, ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f w y θ‖ ≤ B)
    (hd : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), DifferentiableOn ℂ (fun w => f w y θ) Z)
    (ℓ : ℤ) {y : ℝ} (hy : |y| ≤ Y) : DifferentiableOn ℂ (fun w => Gmode h Y (f w) ℓ y) Z := by
  have h0 : (0 : ℝ) ∈ Icc (-Y) Y := ⟨by linarith, hY.le⟩
  have hYm : Y ∈ Icc (-Y) Y := ⟨by linarith, le_rfl⟩
  have hYm' : -Y ∈ Icc (-Y) Y := ⟨le_rfl, by linarith⟩
  have hym : y ∈ Icc (-Y) Y := abs_le.mp hy
  unfold Gmode
  split_ifs with h1 h2
  · have h3 := s4_differentiableOn_integral hZ hf hB hd 0 (k := fun _ => 1) continuous_const
      h0 hym
    simp only [one_mul] at h3
    exact h3.const_mul I
  · exact ((s4_differentiableOn_integral hZ hf hB hd ℓ
      (k := fun v => cexp (-(ℓ * (v - y) / h))) (by fun_prop) hym hYm).const_mul I).neg
  · exact (s4_differentiableOn_integral hZ hf hB hd ℓ
      (k := fun v => cexp (ℓ * (y - v) / h)) (by fun_prop) hYm' hym).const_mul I

/-- **Holomorphic dependence on a parameter** `w`, jointly with `θ`. -/
theorem Gcyl_param {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) {Z : Set ℂ} (hZ : IsOpen Z)
    {f : ℂ → ℝ → ℂ → ℂ} (hf : ∀ w ∈ Z, StripFun Y (f w)) {B : ℝ}
    (hB : ∀ w ∈ Z, ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖f w y θ‖ ≤ B)
    (hd : ∀ y : ℝ, |y| ≤ Y →
      DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 y p.2) (Z ×ˢ strip (1 / 2)))
    {y : ℝ} (hy : |y| ≤ Y) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => Gcyl h Y (f p.1) y p.2) (Z ×ˢ strip (1 / 2)) := by
  have hd1 : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2),
      DifferentiableOn ℂ (fun w => f w y θ) Z := fun y hy θ hθ =>
    (hd y hy).comp (f := fun w : ℂ => (w, θ)) (by fun_prop) fun w hw => ⟨hw, hθ⟩
  have hU : IsOpen (Z ×ˢ strip (1 / 2)) := hZ.prod (isOpen_strip (1 / 2))
  refine AnalyticOnNhd.differentiableOn
    (osgood2_of_bounded hU (B := 4 * h * B + 2 * Y * B)
      (fun p hp => s4_norm_Gcyl_le hh hY (hf p.1 hp.1) (hB p.1 hp.1) hy hp.2) (fun p hp => ?_)
      fun p hp => (s4_Gcyl_deriv hh (hf p.1 hp.1) hy hp.2).1)
  refine (differentiableOn_tsum_of_summable_norm (s4_summable (2 * Y * B) hp.2) (fun ℓ => ?_)
    hZ fun ℓ w hw => s4_norm_term_le hh (hf w hw) (hB w hw) hy le_rfl ℓ).differentiableAt
    (hZ.mem_nhds hp.1)
  exact (s4_differentiableOn_Gmode hY hZ hf hB hd1 ℓ hy).mul_const _

end Separatrix.Dynamics.Cyl
