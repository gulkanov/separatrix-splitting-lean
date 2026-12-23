module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The Borel class `𝔸_N` (Section 11.2)

* `Omega N` is `Ω_N = ℂ ∖ {s ∈ ℝ : |s| ≥ N}`.
* `Sigma N δ` is `Σ_δ = {s : δ ≤ |arg s| ≤ π - δ} ∪ {s : |s| ≤ N/2}`.
* `ClassA N f`: `f` is holomorphic in `Ω_N` and polynomially bounded on every `Σ_δ`, `δ > 0`.
* Lemma 11.5, first part: the class is closed under addition, multiplication by constants and
  by `s` (hence by polynomials), and division by `n - s` for real `n` with `|n| ≥ N`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Metric Set Real
open scoped Interval

/-- `Ω_N = ℂ ∖ {s ∈ ℝ : |s| ≥ N}`. -/
def Omega (N : ℝ) : Set ℂ := {s | s.im = 0 → |s.re| < N}

/-- `Σ_δ = {s : δ ≤ |arg s| ≤ π - δ} ∪ {s : |s| ≤ N/2}`. -/
def Sigma (N δ : ℝ) : Set ℂ :=
  {s | δ ≤ |arg s| ∧ |arg s| ≤ π - δ} ∪ closedBall 0 (N / 2)

/-- **The class `𝔸_N`**: functions holomorphic in `Ω_N` and polynomially bounded on each `Σ_δ`,
that is, `|f(s)| ≤ C_δ (1 + |s|)^{K_δ}` on `Σ_δ`. -/
structure ClassA (N : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (Omega N)
  bound : ∀ δ > 0, ∃ C : ℝ, ∃ K : ℕ, ∀ s ∈ Sigma N δ, ‖f s‖ ≤ C * (1 + ‖s‖) ^ K

theorem isOpen_Omega (N : ℝ) : IsOpen (Omega N) := by
  have h : Omega N = {s : ℂ | s.im ≠ 0} ∪ {s : ℂ | |s.re| < N} := by
    ext s
    simp only [Omega, mem_ofPred_eq, mem_union]
    tauto
  rw [h]
  exact (isOpen_ne_fun continuous_im continuous_const).union
    (isOpen_lt (continuous_abs.comp continuous_re) continuous_const)

/-- A point of the sector part of `Σ_δ` is not real. -/
theorem im_ne_zero_of_mem_sector {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ |arg s|)
    (hs' : |arg s| ≤ π - δ) : s.im ≠ 0 := by
  intro him
  rcases le_or_gt 0 s.re with hre | hre
  · have : arg s = 0 := arg_eq_zero_iff.mpr ⟨hre, him⟩
    rw [this, abs_zero] at hs
    linarith
  · have : arg s = π := arg_eq_pi_iff.mpr ⟨hre, him⟩
    rw [this, abs_of_pos pi_pos] at hs'
    linarith

theorem Sigma_subset_Omega {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) : Sigma N δ ⊆ Omega N := by
  intro s hs him
  rcases hs with ⟨h1, h2⟩ | hb
  · exact absurd him (im_ne_zero_of_mem_sector hδ h1 h2)
  · have hb' : ‖s‖ ≤ N / 2 := by simpa using hb
    calc |s.re| ≤ ‖s‖ := abs_re_le_norm s
      _ ≤ N / 2 := hb'
      _ < N := by linarith

/-- On the sector part of `Σ_δ`, `|Im s| ≥ sin δ' · |s|` with `δ' = min δ (π/2)`. -/
theorem sin_mul_norm_le_abs_im {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ |arg s|)
    (hs' : |arg s| ≤ π - δ) : Real.sin (min δ (π / 2)) * ‖s‖ ≤ |s.im| := by
  set δ' := min δ (π / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'π : δ' ≤ π / 2 := min_le_right _ _
  have h1 : δ' ≤ |arg s| := (min_le_left _ _).trans hs
  have h2 : |arg s| ≤ π - δ' := hs'.trans (by linarith [min_le_left δ (π / 2)])
  -- `sin δ' ≤ sin |arg s|`
  have hsin : Real.sin δ' ≤ Real.sin |arg s| := by
    rcases le_or_gt |arg s| (π / 2) with ha | ha
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ha h1
    · rw [← Real.sin_pi_sub |arg s|]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have himabs : |s.im| = ‖s‖ * Real.sin |arg s| := by
    rw [← norm_mul_sin_arg s, abs_mul, abs_norm]
    congr 1
    rcases le_or_gt 0 (arg s) with ha | ha
    · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha (arg_le_pi s))]
    · rw [abs_of_neg ha, Real.sin_neg, abs_of_nonpos
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le ha.le (neg_pi_lt_arg s).le)]
  rw [himabs, mul_comm]
  exact mul_le_mul_of_nonneg_left hsin (norm_nonneg s)

/-- On `Σ_δ`, `|n - s| ≥ min{|n| sin δ', N/2}` for real `n` with `|n| ≥ N`
(proof of Lemma 11.5). -/
theorem norm_sub_ge {N δ n : ℝ} (hδ : 0 < δ) (hn : N ≤ |n|) {s : ℂ} (hs : s ∈ Sigma N δ) :
    min (|n| * Real.sin (min δ (π / 2))) (N / 2) ≤ ‖(n : ℂ) - s‖ := by
  rcases hs with ⟨h1, h2⟩ | hb
  · refine (min_le_left _ _).trans ?_
    have him := sin_mul_norm_le_abs_im hδ h1 h2
    have hsin0 : 0 ≤ Real.sin (min δ (π / 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_min hδ.le (by positivity))
        ((min_le_right _ _).trans (by linarith [pi_pos]))
    -- `|n - s|² = (r - n cos α)² + n² sin² α ≥ n² sin² α`, written with `Re`, `Im`
    have key : (|n| * Real.sin (min δ (π / 2))) ^ 2 ≤ ‖(n : ℂ) - s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
      have hS : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      -- `(n - Re s)² + (Im s)² ≥ n² (Im s)²/|s|² ≥ n² sin² δ'`
      have hsq : (Real.sin (min δ (π / 2))) ^ 2 * ‖s‖ ^ 2 ≤ s.im ^ 2 := by
        have := mul_le_mul him him (mul_nonneg hsin0 (norm_nonneg s)) (abs_nonneg _)
        nlinarith [sq_abs s.im]
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp only [arg_zero, abs_zero] at h1
        linarith
      -- Lagrange: `((n - x)² + y²)(x² + y²) ≥ n² y²`
      have hL : n ^ 2 * s.im ^ 2 ≤ ((n - s.re) * (n - s.re) + -s.im * -s.im) * ‖s‖ ^ 2 := by
        rw [hS]
        nlinarith [sq_nonneg (n * s.re - s.re ^ 2 - s.im ^ 2)]
      have hns : n ^ 2 * ((Real.sin (min δ (π / 2))) ^ 2 * ‖s‖ ^ 2)
          ≤ ((n - s.re) * (n - s.re) + -s.im * -s.im) * ‖s‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg n)).trans hL
      have hp : 0 < ‖s‖ ^ 2 := by
        have := norm_pos_iff.mpr hs0
        positivity
      rw [mul_pow, sq_abs]
      nlinarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg (abs_nonneg n) hsin0) (norm_nonneg _)
      two_ne_zero).mp key
  · refine (min_le_right _ _).trans ?_
    have hb' : ‖s‖ ≤ N / 2 := by simpa using hb
    have hnorm : ‖(n : ℂ)‖ = |n| := by simp
    calc N / 2 ≤ |n| - ‖s‖ := by linarith
      _ = ‖(n : ℂ)‖ - ‖s‖ := by rw [hnorm]
      _ ≤ ‖(n : ℂ) - s‖ := norm_sub_norm_le _ _

/-! ## Lemma 11.5: first closure properties -/

theorem le_abs_mul_pow {C x : ℝ} {K K' : ℕ} (hx : 1 ≤ x) (hK : K ≤ K') :
    C * x ^ K ≤ |C| * x ^ K' :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hK) (abs_nonneg C))

theorem one_le_one_add_norm (s : ℂ) : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)

theorem ClassA.add {N : ℝ} {f g : ℂ → ℂ} (hf : ClassA N f) (hg : ClassA N g) :
    ClassA N (fun s => f s + g s) := by
  refine ⟨hf.diff.add hg.diff, fun δ hδ => ?_⟩
  obtain ⟨C₁, K₁, h₁⟩ := hf.bound δ hδ
  obtain ⟨C₂, K₂, h₂⟩ := hg.bound δ hδ
  refine ⟨|C₁| + |C₂|, max K₁ K₂, fun s hs => ?_⟩
  have e₁ := le_abs_mul_pow (C := C₁) (one_le_one_add_norm s) (le_max_left K₁ K₂)
  have e₂ := le_abs_mul_pow (C := C₂) (one_le_one_add_norm s) (le_max_right K₁ K₂)
  calc ‖f s + g s‖ ≤ ‖f s‖ + ‖g s‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖s‖) ^ K₁ + C₂ * (1 + ‖s‖) ^ K₂ := add_le_add (h₁ s hs) (h₂ s hs)
    _ ≤ |C₁| * (1 + ‖s‖) ^ max K₁ K₂ + |C₂| * (1 + ‖s‖) ^ max K₁ K₂ := add_le_add e₁ e₂
    _ = (|C₁| + |C₂|) * (1 + ‖s‖) ^ max K₁ K₂ := by ring

theorem ClassA.const_mul {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) (c : ℂ) :
    ClassA N (fun s => c * f s) := by
  refine ⟨(differentiableOn_const c).mul hf.diff, fun δ hδ => ?_⟩
  obtain ⟨C, K, h⟩ := hf.bound δ hδ
  refine ⟨‖c‖ * |C|, K, fun s hs => ?_⟩
  have h1 := (h s hs).trans (le_abs_mul_pow (C := C) (one_le_one_add_norm s) (le_refl K))
  calc ‖c * f s‖ = ‖c‖ * ‖f s‖ := norm_mul _ _
    _ ≤ ‖c‖ * (|C| * (1 + ‖s‖) ^ K) := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
    _ = ‖c‖ * |C| * (1 + ‖s‖) ^ K := by ring

/-- Multiplication by `s`; together with `add` and `const_mul` this gives multiplication by
polynomials. -/
theorem ClassA.mul_id {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) : ClassA N (fun s => s * f s) := by
  refine ⟨differentiableOn_id.mul hf.diff, fun δ hδ => ?_⟩
  obtain ⟨C, K, h⟩ := hf.bound δ hδ
  refine ⟨|C|, K + 1, fun s hs => ?_⟩
  have h1 := (h s hs).trans (le_abs_mul_pow (C := C) (one_le_one_add_norm s) (le_refl K))
  calc ‖s * f s‖ = ‖s‖ * ‖f s‖ := norm_mul _ _
    _ ≤ (1 + ‖s‖) * (|C| * (1 + ‖s‖) ^ K) :=
        mul_le_mul (by linarith [norm_nonneg s]) h1 (norm_nonneg _) (by linarith [norm_nonneg s])
    _ = |C| * (1 + ‖s‖) ^ (K + 1) := by ring

theorem sub_ne_zero_of_mem_Omega {N n : ℝ} (hn : N ≤ |n|) {s : ℂ} (hs : s ∈ Omega N) :
    (n : ℂ) - s ≠ 0 := by
  intro h
  have hsn : s = (n : ℂ) := (sub_eq_zero.mp h).symm
  have him : s.im = 0 := by rw [hsn, ofReal_im]
  have hlt : |s.re| < N := hs him
  rw [hsn, ofReal_re] at hlt
  linarith

/-- Division by `n - s` for real `n` with `|n| ≥ N`. -/
theorem ClassA.div_sub {N n : ℝ} (hN : 0 < N) (hn : N ≤ |n|) {f : ℂ → ℂ} (hf : ClassA N f) :
    ClassA N (fun s => f s / ((n : ℂ) - s)) := by
  refine ⟨hf.diff.div ((differentiableOn_const _).sub differentiableOn_id)
    fun s hs => sub_ne_zero_of_mem_Omega hn hs, fun δ hδ => ?_⟩
  obtain ⟨C, K, h⟩ := hf.bound δ hδ
  set c := min (|n| * Real.sin (min δ (π / 2))) (N / 2) with hc
  have hc0 : 0 < c := lt_min (mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδ (by positivity)) (by linarith [min_le_right δ (π / 2), pi_pos]))) (by linarith)
  refine ⟨|C| / c, K, fun s hs => ?_⟩
  have hd : c ≤ ‖(n : ℂ) - s‖ := norm_sub_ge hδ hn hs
  have h1 := (h s hs).trans (le_abs_mul_pow (C := C) (one_le_one_add_norm s) (le_refl K))
  have hc0' : c ≠ 0 := hc0.ne'
  have hpow : 0 ≤ (1 + ‖s‖) ^ K := pow_nonneg (by linarith [norm_nonneg s]) K
  rw [norm_div, div_le_iff₀ (hc0.trans_le hd)]
  calc ‖f s‖ ≤ |C| * (1 + ‖s‖) ^ K := h1
    _ = |C| / c * (1 + ‖s‖) ^ K * c := by field_simp
    _ ≤ |C| / c * (1 + ‖s‖) ^ K * ‖(n : ℂ) - s‖ :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (div_nonneg (abs_nonneg C) hc0.le) hpow)

/-! ## Holomorphic integrals over `[0, 1]` depending on a parameter -/

/-- If `Φ(s, τ)` is holomorphic in `s ∈ U` with derivative `Φ'(s, τ)`, and `Φ`, `Φ'` are continuous
on `U × [0, 1]`, then `s ↦ ∫₀¹ Φ(s, τ) dτ` is holomorphic on `U`. -/
theorem differentiableOn_integral_param {U : Set ℂ} (hU : IsOpen U) {Φ Φ' : ℂ → ℝ → ℂ}
    (hd : ∀ s ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun w => Φ w τ) (Φ' s τ) s)
    (hc : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (U ×ˢ Icc 0 1))
    (hc' : ContinuousOn (fun p : ℂ × ℝ => Φ' p.1 p.2) (U ×ˢ Icc 0 1)) :
    DifferentiableOn ℂ (fun s => ∫ τ in (0 : ℝ)..1, Φ s τ) U := by
  intro s₀ hs₀
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  have hKU : closedBall s₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ U ×ˢ Icc 0 1 :=
    prod_mono ((closedBall_subset_ball (by linarith)).trans hr) le_rfl
  obtain ⟨M, hM⟩ := ((isCompact_closedBall s₀ (r / 2)).prod
    isCompact_Icc).exists_bound_of_continuousOn (hc'.mono hKU)
  have hslice : ∀ x ∈ U, ContinuousOn (fun τ => Φ x τ) (Icc (0 : ℝ) 1) := fun x hx =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hx, hτ⟩
  have hslice' : ∀ x ∈ U, ContinuousOn (fun τ => Φ' x τ) (Icc (0 : ℝ) 1) := fun x hx =>
    hc'.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hx, hτ⟩
  have hIoc : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := Φ) (F' := Φ') (x₀ := s₀)
    (bound := fun _ => M) (s := ball s₀ (r / 2)) (ball_mem_nhds s₀ (by linarith))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr0)) fun x hx => by
      rw [hIoc]
      exact ((hslice x (hr hx)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hslice s₀ hs₀).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [hIoc]
      exact ((hslice' s₀ hs₀).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [hIoc] at ht
      exact hM (x, t) ⟨ball_subset_closedBall hx, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [hIoc] at ht
      exact hd x (hr (ball_subset_ball (by linarith) hx)) t (Ioc_subset_Icc_self ht))
  exact key.2.differentiableAt.differentiableWithinAt

/-! ## Lemma 11.5: integration `∫₀ˢ` -/

/-- `(∫₀ˢ f)(s) = s ∫₀¹ f(τ s) dτ`, the integral along the segment `[0, s]`. -/
def intZero (f : ℂ → ℂ) (s : ℂ) : ℂ := s * ∫ τ in (0 : ℝ)..1, f (τ * s)

/-- `Ω_N` is star-shaped with respect to `0`. -/
theorem ofReal_mul_mem_Omega {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : s ∈ Omega N) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (τ : ℂ) * s ∈ Omega N := by
  intro him
  rw [im_ofReal_mul] at him
  rw [re_ofReal_mul, abs_mul, abs_of_nonneg hτ.1]
  rcases eq_or_lt_of_le hτ.1 with h0 | hpos
  · rw [← h0, zero_mul]
    exact hN
  · have him' : s.im = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact absurd h hpos.ne'
      · exact h
    have hlt := hs him'
    calc τ * |s.re| ≤ 1 * |s.re| := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg _)
      _ < N := by rw [one_mul]; exact hlt

/-- `Σ_δ` is star-shaped with respect to `0`. -/
theorem ofReal_mul_mem_Sigma {N δ : ℝ} (hN : 0 ≤ N) {s : ℂ} (hs : s ∈ Sigma N δ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (τ : ℂ) * s ∈ Sigma N δ := by
  rcases eq_or_lt_of_le hτ.1 with h0 | hpos
  · right
    rw [← h0, ofReal_zero, zero_mul, mem_closedBall, dist_self]
    positivity
  · rcases hs with ⟨h1, h2⟩ | hb
    · left
      rw [mem_ofPred_eq, arg_ofReal_mul hpos s]
      exact ⟨h1, h2⟩
    · right
      rw [mem_closedBall, dist_zero_right] at hb ⊢
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      calc τ * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
        _ ≤ N / 2 := by rw [one_mul]; exact hb

theorem norm_ofReal_mul_le {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℂ) : ‖(τ : ℂ) * s‖ ≤ ‖s‖ := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  calc τ * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
    _ = ‖s‖ := one_mul _

theorem continuous_ofReal_mul : Continuous fun p : ℂ × ℝ => (p.2 : ℂ) * p.1 :=
  (continuous_ofReal.comp continuous_snd).mul continuous_fst

/-- **Lemma 11.5, integration**: `𝔸_N` is closed under `∫₀ˢ`. -/
theorem ClassA.intZero {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) :
    ClassA N (intZero f) := by
  have hcf : ContinuousOn f (Omega N) := hf.diff.continuousOn
  have hdf : ContinuousOn (deriv f) (Omega N) := (hf.diff.deriv (isOpen_Omega N)).continuousOn
  have hmaps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (Omega N ×ˢ Icc 0 1) (Omega N) :=
    fun p hp => ofReal_mul_mem_Omega hN hp.1 hp.2
  refine ⟨differentiableOn_id.mul (differentiableOn_integral_param (isOpen_Omega N)
    (Φ' := fun s τ => (τ : ℂ) * deriv f (τ * s)) ?_ (hcf.comp continuous_ofReal_mul.continuousOn
      hmaps) (((continuous_ofReal.comp continuous_snd).continuousOn).mul
      (hdf.comp continuous_ofReal_mul.continuousOn hmaps))), fun δ hδ => ?_⟩
  · intro s hs τ hτ
    have h1 : HasDerivAt (fun w : ℂ => (τ : ℂ) * w) (τ : ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul (τ : ℂ)
    have h2 : HasDerivAt f (deriv f (τ * s)) (τ * s) :=
      (hf.diff.differentiableAt ((isOpen_Omega N).mem_nhds
        (ofReal_mul_mem_Omega hN hs hτ))).hasDerivAt
    have h3 : HasDerivAt (fun w => f ((τ : ℂ) * w)) (deriv f ((τ : ℂ) * s) * τ) s := h2.comp s h1
    exact h3.congr_deriv (mul_comm _ _)
  · obtain ⟨C, K, h⟩ := hf.bound δ hδ
    refine ⟨|C|, K + 1, fun s hs => ?_⟩
    have hint : ‖∫ τ in (0 : ℝ)..1, f (τ * s)‖ ≤ |C| * (1 + ‖s‖) ^ K * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      calc ‖f (τ * s)‖ ≤ C * (1 + ‖(τ : ℂ) * s‖) ^ K := h _ (ofReal_mul_mem_Sigma hN.le hs hτ')
        _ ≤ |C| * (1 + ‖(τ : ℂ) * s‖) ^ K :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by positivity) K)
        _ ≤ |C| * (1 + ‖s‖) ^ K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith [norm_ofReal_mul_le hτ' s]) K) (abs_nonneg C)
    rw [sub_zero, abs_one, mul_one] at hint
    calc ‖_root_.Separatrix.Laplace.intZero f s‖
        = ‖s‖ * ‖∫ τ in (0 : ℝ)..1, f (τ * s)‖ := norm_mul _ _
      _ ≤ (1 + ‖s‖) * (|C| * (1 + ‖s‖) ^ K) :=
          mul_le_mul (by linarith [norm_nonneg s]) hint (norm_nonneg _) (by positivity)
      _ = |C| * (1 + ‖s‖) ^ (K + 1) := by ring

/-! ## Lemma 11.5: convolution -/

/-- The convolution `(f * g)(s) = s ∫₀¹ f(s τ) g(s (1 - τ)) dτ` (proof of Lemma 11.5). -/
def convA (f g : ℂ → ℂ) (s : ℂ) : ℂ :=
  s * ∫ τ in (0 : ℝ)..1, f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)

theorem one_sub_mem_Icc {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : 1 - τ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

theorem continuous_one_sub_mul : Continuous fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) * p.1 :=
  (continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul continuous_fst

theorem hasDerivAt_comp_ofReal_mul {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Omega N)) {s : ℂ} (hs : s ∈ Omega N) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun w => f ((τ : ℂ) * w)) (deriv f ((τ : ℂ) * s) * τ) s := by
  have h1 : HasDerivAt (fun w : ℂ => (τ : ℂ) * w) (τ : ℂ) s := by
    simpa using (hasDerivAt_id s).const_mul (τ : ℂ)
  have h2 : HasDerivAt f (deriv f (τ * s)) (τ * s) :=
    (hf.differentiableAt ((isOpen_Omega N).mem_nhds (ofReal_mul_mem_Omega hN hs hτ))).hasDerivAt
  exact h2.comp s h1

/-- **Lemma 11.5, convolution**: `𝔸_N` is closed under convolution. -/
theorem ClassA.convA {N : ℝ} (hN : 0 < N) {f g : ℂ → ℂ} (hf : ClassA N f) (hg : ClassA N g) :
    ClassA N (convA f g) := by
  have hcf : ContinuousOn f (Omega N) := hf.diff.continuousOn
  have hcg : ContinuousOn g (Omega N) := hg.diff.continuousOn
  have hdf : ContinuousOn (deriv f) (Omega N) := (hf.diff.deriv (isOpen_Omega N)).continuousOn
  have hdg : ContinuousOn (deriv g) (Omega N) := (hg.diff.deriv (isOpen_Omega N)).continuousOn
  have hm1 : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (Omega N ×ˢ Icc 0 1) (Omega N) :=
    fun p hp => ofReal_mul_mem_Omega hN hp.1 hp.2
  have hm2 : MapsTo (fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) * p.1) (Omega N ×ˢ Icc 0 1)
      (Omega N) := fun p hp => ofReal_mul_mem_Omega hN hp.1 (one_sub_mem_Icc hp.2)
  have hτc : Continuous fun p : ℂ × ℝ => (p.2 : ℂ) := continuous_ofReal.comp continuous_snd
  have hτc' : Continuous fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.sub continuous_snd)
  refine ⟨differentiableOn_id.mul (differentiableOn_integral_param (isOpen_Omega N)
    (Φ' := fun s τ => (τ : ℂ) * deriv f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)
      + ((1 - τ : ℝ) : ℂ) * f ((τ : ℂ) * s) * deriv g (((1 - τ : ℝ) : ℂ) * s)) ?_
    ((hcf.comp continuous_ofReal_mul.continuousOn hm1).mul
      (hcg.comp continuous_one_sub_mul.continuousOn hm2))
    (((hτc.continuousOn.mul (hdf.comp continuous_ofReal_mul.continuousOn hm1)).mul
      (hcg.comp continuous_one_sub_mul.continuousOn hm2)).add
      ((hτc'.continuousOn.mul (hcf.comp continuous_ofReal_mul.continuousOn hm1)).mul
      (hdg.comp continuous_one_sub_mul.continuousOn hm2)))), fun δ hδ => ?_⟩
  · intro s hs τ hτ
    have h := (hasDerivAt_comp_ofReal_mul hN hf.diff hs hτ).mul
      (hasDerivAt_comp_ofReal_mul hN hg.diff hs (one_sub_mem_Icc hτ))
    exact h.congr_deriv (by ring)
  · obtain ⟨C₁, K₁, h₁⟩ := hf.bound δ hδ
    obtain ⟨C₂, K₂, h₂⟩ := hg.bound δ hδ
    refine ⟨|C₁| * |C₂|, K₁ + K₂ + 1, fun s hs => ?_⟩
    have hb : ∀ {C : ℝ} {K : ℕ} {u : ℂ → ℂ}, (∀ w ∈ Sigma N δ, ‖u w‖ ≤ C * (1 + ‖w‖) ^ K) →
        ∀ τ ∈ Icc (0 : ℝ) 1, ‖u ((τ : ℂ) * s)‖ ≤ |C| * (1 + ‖s‖) ^ K := by
      intro C K u hu τ hτ
      calc ‖u ((τ : ℂ) * s)‖ ≤ C * (1 + ‖(τ : ℂ) * s‖) ^ K :=
            hu _ (ofReal_mul_mem_Sigma hN.le hs hτ)
        _ ≤ |C| * (1 + ‖(τ : ℂ) * s‖) ^ K :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by positivity) K)
        _ ≤ |C| * (1 + ‖s‖) ^ K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith [norm_ofReal_mul_le hτ s]) K) (abs_nonneg C)
    have hint : ‖∫ τ in (0 : ℝ)..1, f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)‖
        ≤ |C₁| * (1 + ‖s‖) ^ K₁ * (|C₂| * (1 + ‖s‖) ^ K₂) * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      rw [norm_mul]
      exact mul_le_mul (hb h₁ τ hτ') (hb h₂ (1 - τ) (one_sub_mem_Icc hτ')) (norm_nonneg _)
        (by positivity)
    rw [sub_zero, abs_one, mul_one] at hint
    calc ‖_root_.Separatrix.Laplace.convA f g s‖
        = ‖s‖ * ‖∫ τ in (0 : ℝ)..1, f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)‖ := norm_mul _ _
      _ ≤ (1 + ‖s‖) * (|C₁| * (1 + ‖s‖) ^ K₁ * (|C₂| * (1 + ‖s‖) ^ K₂)) :=
          mul_le_mul (by linarith [norm_nonneg s]) hint (norm_nonneg _) (by positivity)
      _ = |C₁| * |C₂| * (1 + ‖s‖) ^ (K₁ + K₂ + 1) := by ring

/-! ## Lemma 11.5: division by `(n - s)^m` and differentiation -/

/-- Division by `(n - s)^m` for real `n` with `|n| ≥ N`. -/
theorem ClassA.div_sub_pow {N n : ℝ} (hN : 0 < N) (hn : N ≤ |n|) {f : ℂ → ℂ} (hf : ClassA N f)
    (m : ℕ) : ClassA N (fun s => f s / ((n : ℂ) - s) ^ m) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    have h := ih.div_sub hN hn
    have he : (fun s => f s / ((n : ℂ) - s) ^ m / ((n : ℂ) - s))
        = fun s => f s / ((n : ℂ) - s) ^ (m + 1) := by
      funext s
      rw [pow_succ, div_div]
    rwa [he] at h

theorem abs_im_eq_norm_mul_sin_abs_arg (s : ℂ) : |s.im| = ‖s‖ * Real.sin |arg s| := by
  rw [← norm_mul_sin_arg s, abs_mul, abs_norm]
  congr 1
  rcases le_or_gt 0 (arg s) with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha (arg_le_pi s))]
  · rw [abs_of_neg ha, Real.sin_neg, abs_of_nonpos
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ha.le (neg_pi_lt_arg s).le)]

/-- The converse of `sin_mul_norm_le_abs_im`: if `|Im w| ≥ sin δ · |w|`, then `w` lies in the
sector `δ ≤ |arg w| ≤ π - δ`. -/
theorem mem_sector_of_le_abs_im {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π / 2) {w : ℂ} (hw : w ≠ 0)
    (h : Real.sin δ * ‖w‖ ≤ |w.im|) : δ ≤ |arg w| ∧ |arg w| ≤ π - δ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [abs_im_eq_norm_mul_sin_abs_arg, mul_comm] at h
  have hs : Real.sin δ ≤ Real.sin |arg w| := le_of_mul_le_mul_left h hn
  have hπ : |arg w| ≤ π := abs_le.mpr ⟨by linarith [neg_pi_lt_arg w], arg_le_pi w⟩
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg (arg w)]) hδπ hlt
    linarith
  · by_contra hgt
    rw [not_le] at hgt
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := π - |arg w|) (y := δ)
      (by linarith) hδπ (by linarith)
    rw [Real.sin_pi_sub] at h1
    linarith

/-- **Lemma 11.5, differentiation**: `𝔸_N` is closed under `d/ds` (Cauchy's inequality on a disc
lying in a smaller sector). -/
theorem ClassA.deriv {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) :
    ClassA N (deriv f) := by
  refine ⟨hf.diff.deriv (isOpen_Omega N), fun δ hδ => ?_⟩
  set σ := Real.sin (min δ (π / 2)) with hσdef
  have hσ0 : 0 < σ := Real.sin_pos_of_pos_of_lt_pi (lt_min hδ (by positivity))
    (by linarith [min_le_right δ (π / 2), pi_pos])
  have hσ1 : σ ≤ 1 := Real.sin_le_one _
  set δt := Real.arcsin (σ / 4) with hδt
  have hδt0 : 0 < δt := Real.arcsin_pos.mpr (by linarith)
  have hδtπ : δt ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have hsinδt : Real.sin δt = σ / 4 := Real.sin_arcsin (by linarith) (by linarith)
  obtain ⟨Ct, Kt, ht⟩ := hf.bound δt hδt0
  have hcb : closedBall (0 : ℂ) (3 * N / 4) ⊆ Omega N := by
    intro w hw _
    rw [mem_closedBall, dist_zero_right] at hw
    calc |w.re| ≤ ‖w‖ := abs_re_le_norm w
      _ ≤ 3 * N / 4 := hw
      _ < N := by linarith
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) (3 * N / 4)).exists_bound_of_continuousOn
    (hf.diff.continuousOn.mono hcb)
  set B := max (|M0| * 4 / N) (|Ct| * 2 ^ Kt * 4 / (σ * N)) with hB
  have hB0 : 0 ≤ B := le_max_of_le_left (by positivity)
  refine ⟨B, Kt, fun s hs => ?_⟩
  have hpow1 : 1 ≤ (1 + ‖s‖) ^ Kt := one_le_pow₀ (one_le_one_add_norm s)
  rcases le_or_gt ‖s‖ (N / 2) with hsmall | hlarge
  · -- the disc of radius `N/4` around `s`
    have hR : (0 : ℝ) < N / 4 := by positivity
    have hsub : closedBall s (N / 4) ⊆ closedBall 0 (3 * N / 4) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_closedBall, dist_zero_right]
      calc ‖w‖ = ‖(w - s) + s‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ N / 4 + N / 2 := add_le_add hw hsmall
        _ = 3 * N / 4 := by ring
    have hd : DiffContOnCl ℂ f (ball s (N / 4)) :=
      (hf.diff.mono (by rw [closure_ball s hR.ne']; exact hsub.trans hcb)).diffContOnCl
    have hC : ∀ z ∈ sphere s (N / 4), ‖f z‖ ≤ |M0| :=
      fun z hz => (hM0 z (hsub (sphere_subset_closedBall hz))).trans (le_abs_self M0)
    calc ‖_root_.deriv f s‖ ≤ |M0| / (N / 4) :=
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hC
      _ = |M0| * 4 / N := by field_simp
      _ ≤ B := le_max_left _ _
      _ ≤ B * (1 + ‖s‖) ^ Kt := le_mul_of_one_le_right hB0 hpow1
  · -- `s` lies in the sector part of `Σ_δ`
    have hsec : δ ≤ |arg s| ∧ |arg s| ≤ π - δ := by
      rcases hs with h | hb
      · exact h
      · rw [mem_closedBall, dist_zero_right] at hb
        linarith
    have hsn : 0 < ‖s‖ := by linarith
    have hims : σ * ‖s‖ ≤ |s.im| := sin_mul_norm_le_abs_im hδ hsec.1 hsec.2
    set ρ := σ * ‖s‖ / 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hdisc : ∀ w ∈ closedBall s ρ, ‖w‖ ≤ 2 * ‖s‖ ∧ σ / 4 * ‖w‖ ≤ |w.im| ∧ w ≠ 0 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h1 : ‖w‖ ≤ ‖s‖ + ρ := by
        calc ‖w‖ = ‖(w - s) + s‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
          _ ≤ ρ + ‖s‖ := add_le_add_left hw _
          _ = ‖s‖ + ρ := add_comm _ _
      have h2 : |s.im| - ρ ≤ |w.im| := by
        have hdiff : |s.im - w.im| ≤ ρ := by
          calc |s.im - w.im| = |(s - w).im| := by rw [sub_im]
            _ ≤ ‖s - w‖ := abs_im_le_norm _
            _ = ‖w - s‖ := norm_sub_rev _ _
            _ ≤ ρ := hw
        have := abs_sub_abs_le_abs_sub s.im w.im
        linarith
      have hw2 : ‖w‖ ≤ 2 * ‖s‖ := by nlinarith
      have him : σ / 4 * ‖w‖ ≤ |w.im| := by nlinarith
      have hwne : w ≠ 0 := by
        intro hw0
        rw [hw0, zero_im, abs_zero] at h2
        nlinarith
      exact ⟨hw2, him, hwne⟩
    have hmem : ∀ w ∈ closedBall s ρ, w ∈ Sigma N δt := by
      intro w hw
      obtain ⟨-, him, hwne⟩ := hdisc w hw
      left
      rw [mem_ofPred_eq]
      exact mem_sector_of_le_abs_im hδt0 hδtπ hwne (by rw [hsinδt]; exact him)
    have hsubΩ : closedBall s ρ ⊆ Omega N := fun w hw => Sigma_subset_Omega hN hδt0 (hmem w hw)
    have hd : DiffContOnCl ℂ f (ball s ρ) :=
      (hf.diff.mono (by rw [closure_ball s hρ0.ne']; exact hsubΩ)).diffContOnCl
    have hC : ∀ z ∈ sphere s ρ, ‖f z‖ ≤ |Ct| * 2 ^ Kt * (1 + ‖s‖) ^ Kt := by
      intro z hz
      have hz' := sphere_subset_closedBall hz
      obtain ⟨hz2, -, -⟩ := hdisc z hz'
      calc ‖f z‖ ≤ Ct * (1 + ‖z‖) ^ Kt := ht z (hmem z hz')
        _ ≤ |Ct| * (1 + ‖z‖) ^ Kt :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by positivity) _)
        _ ≤ |Ct| * (2 * (1 + ‖s‖)) ^ Kt := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg s]) Kt) (abs_nonneg _)
        _ = |Ct| * 2 ^ Kt * (1 + ‖s‖) ^ Kt := by rw [mul_pow]; ring
    have hk : 1 ≤ 4 / (σ * N) * ρ := by
      rw [hρ, div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    calc ‖_root_.deriv f s‖ ≤ |Ct| * 2 ^ Kt * (1 + ‖s‖) ^ Kt / ρ :=
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hd hC
      _ ≤ |Ct| * 2 ^ Kt * 4 / (σ * N) * (1 + ‖s‖) ^ Kt := by
          rw [div_le_iff₀ hρ0]
          have hA : 0 ≤ |Ct| * 2 ^ Kt * (1 + ‖s‖) ^ Kt := by positivity
          calc |Ct| * 2 ^ Kt * (1 + ‖s‖) ^ Kt
              ≤ |Ct| * 2 ^ Kt * (1 + ‖s‖) ^ Kt * (4 / (σ * N) * ρ) := le_mul_of_one_le_right hA hk
            _ = |Ct| * 2 ^ Kt * 4 / (σ * N) * (1 + ‖s‖) ^ Kt * ρ := by ring
      _ ≤ B * (1 + ‖s‖) ^ Kt := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Lemma 11.5: division by `s` -/

theorem zero_mem_Omega {N : ℝ} (hN : 0 < N) : (0 : ℂ) ∈ Omega N := fun _ => by simpa using hN

/-- **Lemma 11.5, division by `s`**: `dslope f 0`, which equals `(f(s) - f(0))/s` for `s ≠ 0`
(so `f(s)/s` when `f(0) = 0`), is in `𝔸_N`. Applied `m` times, it divides by `s^m` a function
with a zero of order at least `m` at `0`. -/
theorem ClassA.dslope {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) :
    ClassA N (_root_.dslope f 0) := by
  have hd : DifferentiableOn ℂ (_root_.dslope f 0) (Omega N) :=
    (Complex.differentiableOn_dslope ((isOpen_Omega N).mem_nhds (zero_mem_Omega hN))).mpr hf.diff
  refine ⟨hd, fun δ hδ => ?_⟩
  obtain ⟨C, K, h⟩ := hf.bound δ hδ
  set r0 := min 1 (N / 2) with hr0
  have hr0pos : 0 < r0 := lt_min one_pos (by positivity)
  have hball : closedBall (0 : ℂ) r0 ⊆ Omega N := by
    intro w hw _
    rw [mem_closedBall, dist_zero_right] at hw
    calc |w.re| ≤ ‖w‖ := abs_re_le_norm w
      _ ≤ r0 := hw
      _ ≤ N / 2 := min_le_right _ _
      _ < N := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r0).exists_bound_of_continuousOn
    (hd.continuousOn.mono hball)
  refine ⟨|M| + (|C| + ‖f 0‖) / r0, K, fun s hs => ?_⟩
  have hpow1 : 1 ≤ (1 + ‖s‖) ^ K := one_le_pow₀ (one_le_one_add_norm s)
  have hq : 0 ≤ (|C| + ‖f 0‖) / r0 := by positivity
  rcases le_or_gt ‖s‖ r0 with hsm | hlg
  · calc ‖_root_.dslope f 0 s‖ ≤ M := hM s (by rw [mem_closedBall, dist_zero_right]; exact hsm)
      _ ≤ |M| + (|C| + ‖f 0‖) / r0 := (le_abs_self M).trans (le_add_of_nonneg_right hq)
      _ ≤ (|M| + (|C| + ‖f 0‖) / r0) * (1 + ‖s‖) ^ K :=
          le_mul_of_one_le_right (by positivity) hpow1
  · have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlg
      linarith
    rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, norm_div]
    have hnum : ‖f s - f 0‖ ≤ (|C| + ‖f 0‖) * (1 + ‖s‖) ^ K := by
      calc ‖f s - f 0‖ ≤ ‖f s‖ + ‖f 0‖ := norm_sub_le _ _
        _ ≤ |C| * (1 + ‖s‖) ^ K + ‖f 0‖ * (1 + ‖s‖) ^ K :=
            add_le_add ((h s hs).trans (le_abs_mul_pow (one_le_one_add_norm s) le_rfl))
              (le_mul_of_one_le_right (norm_nonneg _) hpow1)
        _ = (|C| + ‖f 0‖) * (1 + ‖s‖) ^ K := by ring
    calc ‖f s - f 0‖ / ‖s‖ ≤ (|C| + ‖f 0‖) * (1 + ‖s‖) ^ K / r0 :=
          div_le_div₀ (by positivity) hnum hr0pos hlg.le
      _ = (|C| + ‖f 0‖) / r0 * (1 + ‖s‖) ^ K := by ring
      _ ≤ (|M| + (|C| + ‖f 0‖) / r0) * (1 + ‖s‖) ^ K :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg M)) (by positivity)

end Separatrix.Laplace
