module

public import Separatrix.Dynamics.SharpTransport
public import Separatrix.Dynamics.Lemma82Core

/-!
# S6, second part: harmonics of functions on the strip `|Im θ| < 1/2`

General facts for the method of cylinders.

* `s6_tail`: the first two derivatives at `0` of a function on the strip with exponentially small
  harmonics are given by the harmonics `±1` up to the square of the exponent.
* `s6_harm`, `s6_harm_bound`, `s6_harm_sub`: the harmonics of a solution of
  `-i∂_yP + h^{-1}∂_θP = 0` are `d_ℓ(y) = d_ℓ(0)e^{ℓy/h}`; the bounds of `d_ℓ(0)`.
* `s6_fcoeff_param`, `s6_deriv_param`: holomorphic dependence on a parameter.
* `s6_schwarz`: the Schwarz lemma in the form used here.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The derivatives at zero through the harmonics `±1` -/

/-- The harmonics of `F - c`. -/
theorem s6_fcoeff_sub_const {F : ℂ → ℂ} (hF : Continuous fun x : ℝ => F x) (c : ℂ) (k : ℤ) :
    fcoeff (fun w => F w - c) k = fcoeff F k - if k = 0 then c else 0 := by
  have h1 := fcoeff_add (F := F) (G := fun _ => -c) hF continuous_const k
  have h2 : fcoeff (fun _ => -c) k = -if k = 0 then c else 0 := by
    have h3 := fcoeff_exp 0 k
    have h4 := fcoeff_const_mul (-c) (fun w => cexp (I * ((0 : ℤ) * w))) k
    rw [h3] at h4
    have h5 : (fun w : ℂ => -c * cexp (I * (((0 : ℤ) : ℂ) * w))) = fun _ => -c := by
      funext w
      simp
    rw [h5] at h4
    rw [h4]
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : ¬ (0 : ℤ) = k := fun h => hk h.symm
      simp [hk, hk']
  rw [h2] at h1
  simp only [sub_eq_add_neg]
  exact h1

/-- The constant of `s6_tail`. -/
def s6cT : ℝ := 512 * cConst1 (1 / 4)

/-- The constant of `s6_tail` is not negative. -/
theorem s6cT_nonneg : 0 ≤ s6cT := by
  have h1 : 0 ≤ cConst1 (1 / 4) := tsum_nonneg fun _ => (Real.exp_pos _).le
  unfold s6cT
  positivity

/-- The strip `|Im θ| < σ` is open. -/
theorem s6_isOpen_strip (σ : ℝ) : IsOpen (strip σ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The real line lies in the strip. -/
theorem s6_real_mem_strip (x : ℝ) : (x : ℂ) ∈ strip (1 / 2) := by
  change |((x : ℂ)).im| < 1 / 2
  rw [Complex.ofReal_im, abs_zero]
  norm_num

/-- **The derivatives at zero**: if the harmonics satisfy `|c_k| ≤ M e^{-|k|/2} e^{-|k|D}` for
`k ≠ 0`, then `P''(0) = -(c_1 + c_{-1}) + O(M e^{-2D})` and
`P'(0) = i(c_1 - c_{-1}) + O(M e^{-2D})`. -/
theorem s6_tail {P : ℂ → ℂ} {M₀ M D : ℝ} (hP : DifferentiableOn ℂ P (strip (1 / 2)))
    (hper : ∀ w ∈ strip (1 / 2), P (w + 2 * π) = P w) (hbd : ∀ w ∈ strip (1 / 2), ‖P w‖ ≤ M₀)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖fcoeff P k‖
      ≤ M * Real.exp (-(1 / 2 * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * D)))
    (hD : 0 ≤ D) (hM : 0 ≤ M) :
    ‖deriv (deriv P) 0 + fcoeff P 1 + fcoeff P (-1)‖ ≤ s6cT * M * Real.exp (-(2 * D)) ∧
      ‖deriv P 0 - I * fcoeff P 1 + I * fcoeff P (-1)‖ ≤ s6cT * M * Real.exp (-(2 * D)) := by
  have hO := s6_isOpen_strip (1 / 2)
  have hPc : Continuous fun x : ℝ => P x :=
    hP.continuousOn.comp_continuous Complex.continuous_ofReal s6_real_mem_strip
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun w => P w - fcoeff P 0 := ⟨_, rfl⟩
  have hGc : ∀ k, fcoeff G k = fcoeff P k - if k = 0 then fcoeff P 0 else 0 := fun k => by
    rw [hG]
    exact s6_fcoeff_sub_const hPc _ k
  have hG0 : fcoeff G 0 = 0 := by rw [hGc]; simp
  have hG1 : fcoeff G 1 = fcoeff P 1 := by rw [hGc]; simp
  have hG1' : fcoeff G (-1) = fcoeff P (-1) := by rw [hGc]; simp
  have hGd : DifferentiableOn ℂ G (strip (1 / 2)) := by
    rw [hG]
    exact hP.sub_const _
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = fcoeff P 1 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = fcoeff P (-1) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, R = fun w => G w - c₁ * cexp (I * w) - c₂ * cexp (-(I * w)) :=
    ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = M * cConst1 (1 / 4) * Real.exp (-(2 * D)) := ⟨_, rfl⟩
  have hRb : ∀ w : ℂ, |w.im| < 1 / 4 → ‖R w‖ ≤ ε := by
    intro w hw
    have h1 := fourier_tail_le (F := G) (s := 1 / 2) (M₀ := M₀ + ‖fcoeff P 0‖) (M := M) (m := 1 / 2)
      (D := D) (r₁ := 1 / 4) (by norm_num) hGd (fun w hw => by
        rw [hG]
        simp only
        rw [hper w hw]) (fun w hw => by
        rw [hG]
        exact (norm_sub_le _ _).trans (add_le_add (hbd w hw) le_rfl)) hG0 (fun k => by
        by_cases hk : k = 0
        · rw [hk, hG0, norm_zero]
          positivity
        · rw [hGc, ite_eq_right hk, sub_zero]
          exact hc k hk) hD hM (by norm_num) (by norm_num) (by norm_num) hw
    rw [hG1, hG1', ← hc₁, ← hc₂] at h1
    rw [hR, hε]
    norm_num at h1 ⊢
    exact h1
  have hRd : DifferentiableOn ℂ R (strip (1 / 2)) := by
    rw [hR]
    refine (hGd.sub ?_).sub ?_ <;>
      exact Differentiable.differentiableOn (by fun_prop)
  -- the first derivative
  have hd1 : ∀ w ∈ strip (1 / 2), deriv R w
      = deriv P w - c₁ * (I * cexp (I * w)) + c₂ * (I * cexp (-(I * w))) := by
    intro w hw
    have h1 : HasDerivAt P (deriv P w) w := (hP.differentiableAt (hO.mem_nhds hw)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => cexp (I * w)) (I * cexp (I * w)) w := by
      have h3 : HasDerivAt (fun w : ℂ => I * w) I w := by
        simpa using (hasDerivAt_id w).const_mul I
      exact h3.cexp.congr_deriv (by ring)
    have h2' : HasDerivAt (fun w : ℂ => cexp (-(I * w))) (-(I * cexp (-(I * w)))) w := by
      have h3 : HasDerivAt (fun w : ℂ => -(I * w)) (-I) w := by
        simpa using ((hasDerivAt_id w).const_mul I).fun_neg
      exact h3.cexp.congr_deriv (by ring)
    have h4 := ((h1.sub_const (fcoeff P 0)).sub (h2.const_mul c₁)).sub (h2'.const_mul c₂)
    have h5 : R = ((fun w => P w - fcoeff P 0) - fun w => c₁ * cexp (I * w))
        - fun w => c₂ * cexp (-(I * w)) := by
      rw [hR, hG]
      rfl
    rw [h5, h4.deriv]
    ring
  have h0s : (0 : ℂ) ∈ strip (1 / 2) := by simpa using s6_real_mem_strip 0
  have hd2 : deriv (deriv R) 0 = deriv (deriv P) 0 + c₁ + c₂ := by
    have h1 : deriv R =ᶠ[𝓝 0] fun w => deriv P w - c₁ * (I * cexp (I * w))
        + c₂ * (I * cexp (-(I * w))) := by
      filter_upwards [hO.mem_nhds h0s] with w hw
      exact hd1 w hw
    rw [h1.deriv_eq]
    have h2 : HasDerivAt (deriv P) (deriv (deriv P) 0) 0 :=
      ((hP.deriv hO).differentiableAt (hO.mem_nhds h0s)).hasDerivAt
    have h3 : HasDerivAt (fun w : ℂ => cexp (I * w)) (I * cexp (I * 0)) 0 := by
      have h3 : HasDerivAt (fun w : ℂ => I * w) I 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul I
      exact h3.cexp.congr_deriv (by ring)
    have h3' : HasDerivAt (fun w : ℂ => cexp (-(I * w))) (-(I * cexp (-(I * 0)))) 0 := by
      have h3 : HasDerivAt (fun w : ℂ => -(I * w)) (-I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul I).fun_neg
      exact h3.cexp.congr_deriv (by ring)
    have h4 := (h2.fun_sub ((h3.const_mul I).const_mul c₁)).fun_add ((h3'.const_mul I).const_mul c₂)
    rw [h4.deriv]
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one]
    linear_combination (-c₁ - c₂) * I_mul_I
  have hR4 : DifferentiableOn ℂ R {w : ℂ | |w.im| < 1 / 4} := hRd.mono fun w hw =>
    lt_trans (show |w.im| < 1 / 4 from hw) (by norm_num)
  have hR1 : ∀ w : ℂ, |w.im| < 1 / 8 → ‖deriv R w‖ ≤ 16 * ε := by
    intro w hw
    refine (norm_deriv_le_strip (ρ := 1 / 4) (ς := 1 / 8) (by norm_num) hR4 hRb
      (by linarith)).trans (le_of_eq ?_)
    ring
  have hR8 : DifferentiableOn ℂ (deriv R) {w : ℂ | |w.im| < 1 / 8} :=
    (hR4.deriv (isOpen_imStrip _)).mono fun w hw =>
      lt_trans (show |w.im| < 1 / 8 from hw) (by norm_num)
  have hR2 : ‖deriv (deriv R) 0‖ ≤ 512 * ε := by
    refine (norm_deriv_le_strip (ρ := 1 / 8) (ς := 1 / 16) (by norm_num) hR8 hR1
      (by norm_num)).trans (le_of_eq ?_)
    ring
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hRb 0 (by simp))
  have e : 512 * ε = s6cT * M * Real.exp (-(2 * D)) := by
    rw [hε]
    unfold s6cT
    ring
  constructor
  · rw [← e, ← hc₁, ← hc₂, ← hd2]
    exact hR2
  · have h1 := hR1 0 (by simp)
    rw [hd1 0 h0s] at h1
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at h1
    rw [← e, ← hc₁, ← hc₂]
    calc ‖deriv P 0 - I * c₁ + I * c₂‖ = ‖deriv P 0 - c₁ * I + c₂ * I‖ := by
          rw [mul_comm I c₁, mul_comm I c₂]
      _ ≤ 16 * ε := h1
      _ ≤ 512 * ε := by linarith

/-! ## The transport of the harmonics -/

/-- **A solution `P(y, θ)` of `-i∂_yP + h^{-1}∂_θP = 0`** for `|y| < Y`, `|Im θ| < 1/2`: holomorphic
and `2π`-periodic in `θ`, bounded by `M`. -/
structure S6Wave (h Y M : ℝ) (P : ℝ → ℂ → ℂ) : Prop where
  holo : ∀ y ∈ Ioo (-Y) Y, DifferentiableOn ℂ (P y) (strip (1 / 2))
  per : ∀ y ∈ Ioo (-Y) Y, ∀ w ∈ strip (1 / 2), P y (w + 2 * π) = P y w
  bdd : ∀ y ∈ Ioo (-Y) Y, ∀ w ∈ strip (1 / 2), ‖P y w‖ ≤ M
  pde : ∀ y ∈ Ioo (-Y) Y, ∀ w ∈ strip (1 / 2),
    HasDerivAt (fun y' => P y' w) (-(I / h) * deriv (P y) w) y

section

variable {h Y M : ℝ} {P : ℝ → ℂ → ℂ}

/-- **The harmonics are exponentials**: `d_ℓ(y) = d_ℓ(0)e^{ℓy/h}`. -/
theorem S6Wave.harm (H : S6Wave h Y M P) (hh : 0 < h) (hY : 0 < Y) (k : ℤ) {y : ℝ}
    (hy : y ∈ Ioo (-Y) Y) :
    fcoeff (P y) k = fcoeff (P 0) k * cexp (((k / h * y : ℝ) : ℂ)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-Y) Y := ⟨by linarith, hY⟩
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hode := fun (y : ℝ) (hy : y ∈ Ioo (-Y) Y) =>
    hasDerivAt_fcoeff_transport (F := P) (c := fun _ => -(I / h)) (r := 1 / 2) (M := M)
      (Mc := 1 / h) (by norm_num) H.holo (fun y hy => by
        have h1 := H.per y hy 0 (by simpa using s6_real_mem_strip 0)
        rw [zero_add] at h1
        push_cast
        exact h1) H.bdd (fun y _ => by
        rw [norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hh.le])
      (fun y hy x => H.pde y hy x (s6_real_mem_strip x)) hy k
  have h1 := eq_mul_cexp_of_transport (X := fun y => fcoeff (P y) k) (W₀ := fun _ => 0)
    (H₀ := fun _ => 0) (lam := k / h) h0 rfl (fun y hy => by
      refine (hode y hy).congr_deriv ?_
      push_cast
      field_simp
      linear_combination (-(k : ℂ) * fcoeff (P y) k) * I_mul_I) (fun y _ => by
      rw [mul_zero]
      exact hasDerivAt_const _ _) hy
  rw [h1]
  congr 2
  push_cast
  ring

/-- `d_ℓ(0)` through the value at the end where the exponential is large. -/
theorem S6Wave.exists_end (H : S6Wave h Y M P) (hh : 0 < h) (k : ℤ) {Y' : ℝ} (hY' : 0 < Y')
    (hYY : Y' < Y) : ∃ y ∈ Ioo (-Y) Y, |y| = Y' ∧ ((k / h * y : ℝ)) = |(k : ℝ)| * (Y' / h) ∧
      fcoeff (P 0) k = fcoeff (P y) k * ((Real.exp (-(|(k : ℝ)| * (Y' / h))) : ℝ) : ℂ) := by
  have hY : 0 < Y := hY'.trans hYY
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, |y| = Y' ∧ (k / h * y : ℝ) = |(k : ℝ)| * (Y' / h) := by
    rcases le_or_gt 0 (k : ℝ) with hk | hk
    · exact ⟨Y', abs_of_pos hY', by rw [abs_of_nonneg hk]; ring⟩
    · exact ⟨-Y', by rw [abs_neg, abs_of_pos hY'], by rw [abs_of_neg hk]; ring⟩
  have hy : y ∈ Ioo (-Y) Y := abs_lt.mp (by rw [hy1]; exact hYY)
  refine ⟨y, hy, hy1, hy2, ?_⟩
  rw [H.harm hh hY k hy, hy2, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  push_cast
  rw [add_neg_cancel, Complex.exp_zero, mul_one]

/-- **The bound of the harmonics at `y = 0`**: `|d_ℓ(0)| ≤ M e^{-|ℓ|/2} e^{-|ℓ|Y'/h}`, `Y' < Y`. -/
theorem S6Wave.bound (H : S6Wave h Y M P) (hh : 0 < h) (k : ℤ) {Y' : ℝ} (hY' : 0 < Y')
    (hYY : Y' < Y) : ‖fcoeff (P 0) k‖
      ≤ M * Real.exp (-(1 / 2 * |(k : ℝ)|)) * Real.exp (-(|(k : ℝ)| * (Y' / h))) := by
  obtain ⟨y, hy, -, -, h1⟩ := H.exists_end hh k hY' hYY
  have h2 := norm_fcoeff_le_strip (F := P y) (σ := 1 / 2) (M := M) (by norm_num) (H.holo y hy)
    (H.per y hy) (H.bdd y hy) k
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- **The difference of the harmonics of two solutions** through their difference at `|y| = Y'`. -/
theorem S6Wave.sub {M' : ℝ} {P' : ℝ → ℂ → ℂ} (H : S6Wave h Y M P) (H' : S6Wave h Y M' P')
    (hh : 0 < h) (k : ℤ) {Y' m : ℝ} (hY' : 0 < Y') (hYY : Y' < Y)
    (hm : ∀ y : ℝ, |y| = Y' → ∀ x : ℝ, ‖P y x - P' y x‖ ≤ m) :
    ‖fcoeff (P 0) k - fcoeff (P' 0) k‖ ≤ m * Real.exp (-(|(k : ℝ)| * (Y' / h))) := by
  obtain ⟨y, hy, hy1, hy2, h1⟩ := H.exists_end hh k hY' hYY
  have hY : 0 < Y := hY'.trans hYY
  have h1' : fcoeff (P' 0) k
      = fcoeff (P' y) k * ((Real.exp (-(|(k : ℝ)| * (Y' / h))) : ℝ) : ℂ) := by
    rw [H'.harm hh hY k hy, hy2, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    push_cast
    rw [add_neg_cancel, Complex.exp_zero, mul_one]
  have hc : ∀ {Q : ℂ → ℂ}, DifferentiableOn ℂ Q (strip (1 / 2)) → Continuous fun x : ℝ => Q x :=
    fun hQ => hQ.continuousOn.comp_continuous Complex.continuous_ofReal s6_real_mem_strip
  have h2 := norm_fcoeff_sub_le (hc (H.holo y hy)) (hc (H'.holo y hy)) (hm y hy1) k
  rw [h1, h1', ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end

/-! ## Parameters and the Schwarz lemma -/

/-- **The harmonics depend holomorphically on a parameter.** -/
theorem s6_fcoeff_param {Z : Set ℂ} (hZ : IsOpen Z) {f : ℂ → ℂ → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) (Z ×ˢ strip (1 / 2)))
    (hB : ∀ w ∈ Z, ∀ x : ℝ, ‖f w x‖ ≤ B) (k : ℤ) :
    DifferentiableOn ℂ (fun w => fcoeff (f w) k) Z := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hmem : ∀ (x : ℝ), ∀ w ∈ Z, ((w, (x : ℂ)) : ℂ × ℂ) ∈ Z ×ˢ strip (1 / 2) := fun x w hw =>
    ⟨hw, s6_real_mem_strip x⟩
  unfold fcoeff
  refine DifferentiableOn.const_mul ?_ _
  simp only [intervalIntegral.integral_of_le hpi]
  refine differentiableOn_integral_of_bound hZ (g := fun _ => B) (fun w hw => ?_) ?_ ?_ ?_
  · have h1 : Continuous fun x : ℝ => f w x :=
      hf.continuousOn.comp_continuous (f := fun x : ℝ => ((w, (x : ℂ)) : ℂ × ℂ)) (by fun_prop)
        fun x => hmem x w hw
    exact (h1.mul (by fun_prop)).aestronglyMeasurable
  · exact integrable_const B
  · refine Filter.Eventually.of_forall fun x w hw => ?_
    rw [norm_mul, norm_cexp_neg_I_mul, mul_one]
    exact hB w hw x
  · refine Filter.Eventually.of_forall fun x => DifferentiableOn.mul_const ?_ _
    exact hf.comp (f := fun w : ℂ => ((w, (x : ℂ)) : ℂ × ℂ)) (by fun_prop) fun w hw => hmem x w hw

/-- A function holomorphic in `(w, θ)` is jointly analytic. -/
theorem s6_analytic {Z : Set ℂ} (hZ : IsOpen Z) {f : ℂ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) (Z ×ˢ strip (1 / 2))) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => f p.1 p.2) (Z ×ˢ strip (1 / 2)) := by
  have hU : IsOpen (Z ×ˢ strip (1 / 2)) := hZ.prod (s6_isOpen_strip _)
  have hd : ∀ p ∈ Z ×ˢ strip (1 / 2), DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) p :=
    fun p hp => hf.differentiableAt (hU.mem_nhds hp)
  refine osgood2 hU hf.continuousOn (fun p hp => ?_) (fun p hp => ?_)
  · exact (hasDerivAt_dir2_fst (f := fun p : ℂ × ℂ => f p.1 p.2) (x := p.1) (θ := p.2)
      (hd p hp)).differentiableAt
  · exact (hasDerivAt_dir2_snd (f := fun p : ℂ × ℂ => f p.1 p.2) (x := p.1) (θ := p.2)
      (hd p hp)).differentiableAt

/-- **The derivative in `θ` at `0` depends holomorphically on a parameter.** -/
theorem s6_deriv_param {Z : Set ℂ} (hZ : IsOpen Z) {f : ℂ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) (Z ×ˢ strip (1 / 2))) :
    DifferentiableOn ℂ (fun w => deriv (f w) 0) Z := by
  intro w hw
  have h0 : ((w, 0) : ℂ × ℂ) ∈ Z ×ˢ strip (1 / 2) := ⟨hw, by simpa using s6_real_mem_strip 0⟩
  have han := s6_analytic hZ hf
  have h1 := (analyticAt_dir2 (han _ h0) (0, 1)).differentiableAt
  have h2 : DifferentiableAt ℂ
      (fun w' : ℂ => dir2 (0, 1) (fun p : ℂ × ℂ => f p.1 p.2) (w', 0)) w :=
    DifferentiableAt.comp w (g := dir2 (0, 1) (fun p : ℂ × ℂ => f p.1 p.2))
      (f := fun w' : ℂ => ((w', 0) : ℂ × ℂ)) h1 (by fun_prop)
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hZ.mem_nhds hw] with w' hw'
  have h3 : ((w', 0) : ℂ × ℂ) ∈ Z ×ˢ strip (1 / 2) := ⟨hw', h0.2⟩
  exact (hasDerivAt_dir2_snd (f := fun p : ℂ × ℂ => f p.1 p.2) (x := w') (θ := 0)
    (han _ h3).differentiableAt).deriv

/-- **The Schwarz lemma**: `|Δ(z)| ≤ M|z|` for `Δ` holomorphic in the unit disc, `Δ(0) = 0`,
`|Δ| ≤ M`. -/
theorem s6_schwarz {Δ : ℂ → ℂ} {M : ℝ} (hd : DifferentiableOn ℂ Δ (ball 0 1)) (h0 : Δ 0 = 0)
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖Δ z‖ ≤ M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖Δ z‖ ≤ M * ‖z‖ := by
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M) hd (fun w hw => by
    rw [h0, mem_closedBall_zero_iff]
    exact hM w hw) hz
  rwa [h0, dist_zero_right, dist_zero_right, div_one] at h1

end Separatrix.Dynamics.Cyl
