module

public import Separatrix.Dynamics.CylOperator
public import Separatrix.Dynamics.Lemma82Core

/-!
# S5a. The equation of a cylinder: the estimates of one step

The equation `g = 𝒢[𝓔(y, g, θ)]` on `|y| ≤ Y = a - κh`, `|Im θ| < 1/2`, `κ ≥ max(1, 640A)`.

* `s5_lip`: **Cauchy's estimate** `|𝓔(y, ζ, θ) - 𝓔(y, ζ', θ)| ≤ (64Ah/δ(y)²)|ζ - ζ'|` for
  `|ζ|, |ζ'| ≤ δ(y)/32`.
* `s5_comp`: the composition `(y, θ) ↦ 𝓔(y, g(y, θ), θ)` belongs to the class `StripFun`.
* `s5_integral_dy`, `s5_norm_integral_le`: `∫₀^y h/δ² ≤ 1/κ` and the bound of the zero mode.
* `s5_Gcyl_le`: the bound of `𝒢f` in the sup norm by `sup|f|` and by the mean of `f` in `θ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The standing hypotheses on the constants: `κ ≥ max(1, 640A)`, `0 < h ≤ 1`, `κh ≤ 1`. -/
structure S5Hyp (A κ h : ℝ) : Prop where
  hA : 0 < A
  hκ : 1 ≤ κ
  hκA : 640 * A ≤ κ
  hh : 0 < h
  hh1 : h ≤ 1
  hκh : κ * h ≤ 1

theorem s5_aSing_bounds : (3 / 2 : ℝ) < aSing ∧ aSing < 2 := by
  unfold aSing
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_four
  constructor <;> linarith

theorem S5Hyp.Y_pos {A κ h : ℝ} (H : S5Hyp A κ h) : 0 < aSing - κ * h := by
  have h1 := s5_aSing_bounds.1
  have h2 := H.hκh
  linarith

theorem S5Hyp.κ_pos {A κ h : ℝ} (H : S5Hyp A κ h) : 0 < κ := zero_lt_one.trans_le H.hκ

theorem S5Hyp.κh_pos {A κ h : ℝ} (H : S5Hyp A κ h) : 0 < κ * h := mul_pos H.κ_pos H.hh

theorem s5_dy_ge {κ h y : ℝ} (hy : |y| ≤ aSing - κ * h) : κ * h ≤ dy y := by
  unfold dy
  linarith

theorem s5_dy_neg (y : ℝ) : dy (-y) = dy y := by
  unfold dy
  rw [abs_neg]

theorem s5_real_mem_strip (x : ℝ) : (x : ℂ) ∈ strip (1 / 2) := by
  change |((x : ℝ) : ℂ).im| < 1 / 2
  rw [ofReal_im, abs_zero]
  norm_num

theorem s5_neg_mem_strip {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) : -θ ∈ strip (1 / 2) := by
  change |(-θ).im| < 1 / 2
  rw [neg_im, abs_neg]
  exact hθ

theorem s5_add_real_mem_strip {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) (x : ℝ) :
    θ + (x : ℂ) ∈ strip (1 / 2) := by
  change |(θ + (x : ℂ)).im| < 1 / 2
  rw [add_im, ofReal_im, add_zero]
  exact hθ

theorem s5_isOpen_strip (σ : ℝ) : IsOpen (strip σ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-! ## The field -/

/-- **Cauchy's estimate**: on the disc `|ζ| ≤ δ(y)/32` the field is Lipschitz in `ζ` with the
constant `64Ah/δ(y)²`. -/
theorem s5_lip {A Y h : ℝ} {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A Y h 𝓔) {y : ℝ} (hy : |y| ≤ Y)
    (hd : 0 < dy y) {ζ ζ' θ : ℂ} (hζ : ‖ζ‖ ≤ dy y / 32) (hζ' : ‖ζ'‖ ≤ dy y / 32)
    (hθ : θ ∈ strip (1 / 2)) :
    ‖𝓔 y ζ θ - 𝓔 y ζ' θ‖ ≤ 64 * A * (h / dy y ^ 2) * ‖ζ - ζ'‖ := by
  have hdiff : DifferentiableOn ℂ (fun ζ => 𝓔 y ζ θ) (ball 0 (dy y / 16)) :=
    (hE.holo y hy).comp (f := fun ζ : ℂ => (ζ, θ)) (by fun_prop) fun ζ hζ => ⟨hζ, hθ⟩
  have hsub : ∀ ξ : ℂ, ‖ξ‖ ≤ dy y / 32 → closedBall ξ (dy y / 64) ⊆ ball (0 : ℂ) (dy y / 16) := by
    intro ξ hξ w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - ξ) + ξ‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ dy y / 64 + dy y / 32 := add_le_add hw hξ
      _ < dy y / 16 := by linarith
  have hder : ∀ ξ ∈ closedBall (0 : ℂ) (dy y / 32),
      ‖deriv (fun ζ => 𝓔 y ζ θ) ξ‖ ≤ 64 * A * (h / dy y ^ 2) := by
    intro ξ hξ
    rw [mem_closedBall_zero_iff] at hξ
    have h1 : DiffContOnCl ℂ (fun ζ => 𝓔 y ζ θ) (ball ξ (dy y / 64)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (by positivity)]
      exact hdiff.mono (hsub ξ hξ)
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := dy y / 64)
      (C := A * h / dy y) (by positivity) h1
      fun z hz => hE.bound y hy z (hsub ξ hξ (sphere_subset_closedBall hz)) θ hθ
    refine h2.trans (le_of_eq ?_)
    field_simp
  have hat : ∀ ξ ∈ closedBall (0 : ℂ) (dy y / 32), DifferentiableAt ℂ (fun ζ => 𝓔 y ζ θ) ξ := by
    intro ξ hξ
    refine hdiff.differentiableAt (isOpen_ball.mem_nhds ?_)
    rw [mem_closedBall_zero_iff] at hξ
    rw [mem_ball_zero_iff]
    linarith
  exact Convex.norm_image_sub_le_of_norm_deriv_le (f := fun ζ => 𝓔 y ζ θ)
    (s := closedBall (0 : ℂ) (dy y / 32)) hat hder (convex_closedBall _ _)
    (mem_closedBall_zero_iff.mpr hζ') (mem_closedBall_zero_iff.mpr hζ)

/-- The field along a function `g` of the class `StripFun` belongs to the same class. -/
theorem s5_comp {A Y h d : ℝ} {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A Y h 𝓔) (hA : 0 ≤ A)
    (hh : 0 ≤ h) (hd : 0 < d) (hdy : ∀ y : ℝ, |y| ≤ Y → d ≤ dy y) {g : ℝ → ℂ → ℂ}
    (hg : StripFun Y g)
    (hr : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), g y θ ∈ ball (0 : ℂ) (dy y / 16)) :
    StripFun Y (fun y θ => 𝓔 y (g y θ) θ) ∧
      ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖𝓔 y (g y θ) θ‖ ≤ A * h / d := by
  have hb : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖𝓔 y (g y θ) θ‖ ≤ A * h / d := by
    intro y hy θ hθ
    refine (hE.bound y hy _ (hr y hy θ hθ) θ hθ).trans ?_
    have := hdy y hy
    gcongr
  refine ⟨⟨?_, fun y hy => ?_, fun y hy θ hθ => ?_, _, hb⟩, hb⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℂ => ((p.1, g p.1 p.2, p.2) : ℝ × ℂ × ℂ))
        (Icc (-Y) Y ×ˢ strip (1 / 2)) :=
      continuousOn_fst.prodMk (hg.cont.prodMk continuousOn_snd)
    exact hE.cont.comp (g := fun p : ℝ × ℂ × ℂ => 𝓔 p.1 p.2.1 p.2.2) h1 fun p hp =>
      ⟨abs_le.mpr hp.1, mem_ball_zero_iff.mp (hr p.1 (abs_le.mpr hp.1) p.2 hp.2), hp.2⟩
  · have h1 : DifferentiableOn ℂ (fun θ : ℂ => ((g y θ, θ) : ℂ × ℂ)) (strip (1 / 2)) :=
      (hg.holo y hy).prodMk differentiableOn_id
    exact (hE.holo y hy).comp (g := fun p : ℂ × ℂ => 𝓔 y p.1 p.2) h1 fun θ hθ =>
      ⟨hr y hy θ hθ, hθ⟩
  · rw [hg.per y hy θ hθ]
    exact hE.per y hy _ (hr y hy θ hθ) θ hθ

/-! ## The class `StripFun` -/

theorem s5_continuous_real {Y : ℝ} {f : ℝ → ℂ → ℂ} (hf : StripFun Y f) {y : ℝ} (hy : |y| ≤ Y) :
    Continuous fun x : ℝ => f y x :=
  (hf.holo y hy).continuousOn.comp_continuous Complex.continuous_ofReal s5_real_mem_strip

theorem s5_sub {Y : ℝ} {f f' : ℝ → ℂ → ℂ} (hf : StripFun Y f) (hf' : StripFun Y f') :
    StripFun Y fun y θ => f y θ - f' y θ where
  cont := hf.cont.sub hf'.cont
  holo y hy := (hf.holo y hy).sub (hf'.holo y hy)
  per y hy θ hθ := by
    rw [hf.per y hy θ hθ, hf'.per y hy θ hθ]
  bdd := by
    obtain ⟨B, hB⟩ := hf.bdd
    obtain ⟨B', hB'⟩ := hf'.bdd
    exact ⟨B + B', fun y hy θ hθ =>
      (norm_sub_le _ _).trans (add_le_add (hB y hy θ hθ) (hB' y hy θ hθ))⟩

/-! ## The zero mode -/

/-- **`∫₀^y h/δ(v)² dv ≤ 1/κ`** for `0 ≤ y ≤ a - κh`. -/
theorem s5_integral_dy {κ h y : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hy0 : 0 ≤ y)
    (hy : y ≤ aSing - κ * h) :
    IntervalIntegrable (fun v => h / dy v ^ 2) volume 0 y ∧
      ∫ v in (0 : ℝ)..y, h / dy v ^ 2 ≤ 1 / κ := by
  have ha : 0 < aSing := by linarith [s5_aSing_bounds.1]
  have hκh := mul_pos hκ hh
  have hpos : ∀ v ∈ uIcc 0 y, 0 < aSing - v := by
    intro v hv
    rw [uIcc_of_le hy0] at hv
    linarith [hv.2]
  have hcont : ContinuousOn (fun v : ℝ => h / (aSing - v) ^ 2) (uIcc 0 y) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => (pow_pos (hpos v hv) 2).ne'
  have heq : EqOn (fun v => h / (aSing - v) ^ 2) (fun v => h / dy v ^ 2) (uIcc 0 y) := by
    intro v hv
    rw [uIcc_of_le hy0] at hv
    simp only [dy, abs_of_nonneg hv.1]
  have hint : IntervalIntegrable (fun v => h / (aSing - v) ^ 2) volume 0 y :=
    hcont.intervalIntegrable
  refine ⟨(hcont.congr heq.symm).intervalIntegrable, ?_⟩
  rw [← intervalIntegral.integral_congr heq]
  have hder : ∀ v ∈ uIcc 0 y, HasDerivAt (fun v => h / (aSing - v)) (h / (aSing - v) ^ 2) v := by
    intro v hv
    have h1 : HasDerivAt (fun v => aSing - v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub aSing
    have h2 := (hasDerivAt_const v h).div h1 (hpos v hv).ne'
    refine h2.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  have h3 : h / (aSing - y) ≤ 1 / κ := by
    rw [div_le_div_iff₀ (hpos y right_mem_uIcc) hκ]
    nlinarith
  have h4 : 0 ≤ h / (aSing - 0) := by
    rw [sub_zero]
    positivity
  linarith

/-- **The zero mode**: if `|m(v)| ≤ a₁ + a₂h/δ(v)²` on the segment, then
`|∫₀^y m| ≤ 2a₁ + a₂/κ`. -/
theorem s5_norm_integral_le {κ h a₁ a₂ : ℝ} (hκ : 0 < κ) (hh : 0 < h) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂)
    {m : ℝ → ℂ} (hm : ∀ v : ℝ, |v| ≤ aSing - κ * h → ‖m v‖ ≤ a₁ + a₂ * (h / dy v ^ 2)) {y : ℝ}
    (hy : |y| ≤ aSing - κ * h) : ‖∫ v in (0 : ℝ)..y, m v‖ ≤ 2 * a₁ + a₂ / κ := by
  -- the case `0 ≤ y`
  have key : ∀ m : ℝ → ℂ,
      (∀ v : ℝ, |v| ≤ aSing - κ * h → ‖m v‖ ≤ a₁ + a₂ * (h / dy v ^ 2)) →
      ∀ y : ℝ, 0 ≤ y → y ≤ aSing - κ * h → ‖∫ v in (0 : ℝ)..y, m v‖ ≤ 2 * a₁ + a₂ / κ := by
    intro m hm y hy0 hy
    obtain ⟨hi, hI⟩ := s5_integral_dy hκ hh hy0 hy
    have h3 := intervalIntegral.norm_integral_le_of_norm_le (f := m) (μ := volume)
      (g := fun v => a₁ + a₂ * (h / dy v ^ 2)) hy0
      (Eventually.of_forall fun v hv => hm v (by
        rw [abs_of_pos hv.1]
        exact hv.2.trans hy))
      (intervalIntegrable_const.add (hi.const_mul a₂))
    refine h3.trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul a₂),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    have h4 : y ≤ 2 := by
      have h5 := s5_aSing_bounds.2
      have h6 := mul_pos hκ hh
      linarith
    have h5 : a₂ * (∫ v in (0 : ℝ)..y, h / dy v ^ 2) ≤ a₂ * (1 / κ) :=
      mul_le_mul_of_nonneg_left hI h2
    have h6 : a₂ * (1 / κ) = a₂ / κ := by ring
    have h7 : y * a₁ ≤ 2 * a₁ := mul_le_mul_of_nonneg_right h4 h1
    linarith
  rcases le_total 0 y with h0 | h0
  · exact key m hm y h0 (by rwa [abs_of_nonneg h0] at hy)
  · have h3 : ∫ v in (0 : ℝ)..y, m v = -∫ v in (0 : ℝ)..(-y), m (-v) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    rw [h3, norm_neg]
    refine key (fun v => m (-v)) (fun v hv => ?_) (-y) (by linarith)
      (by rwa [abs_of_nonpos h0] at hy)
    have h4 := hm (-v) (by rwa [abs_neg])
    rwa [s5_dy_neg] at h4

/-- **The bound of `𝒢f`** by the sup of `f` and by its mean in `θ`. -/
theorem s5_Gcyl_le {κ h a₁ a₂ B : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hY : 0 < aSing - κ * h)
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) {f : ℝ → ℂ → ℂ} (hf : StripFun (aSing - κ * h) f)
    (hB : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖f y θ‖ ≤ B)
    (hm : ∀ v : ℝ, |v| ≤ aSing - κ * h → ‖fcoeff (f v) 0‖ ≤ a₁ + a₂ * (h / dy v ^ 2)) {y : ℝ}
    (hy : |y| ≤ aSing - κ * h) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    ‖Gcyl h (aSing - κ * h) f y θ‖ ≤ 4 * h * B + (2 * a₁ + a₂ / κ) := by
  have h3 := Gcyl_bound hh hY hf hB hy hθ
  have h5 : ‖I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0‖ ≤ 2 * a₁ + a₂ / κ := by
    rw [norm_mul, norm_I, one_mul]
    exact s5_norm_integral_le hκ hh h1 h2 hm hy
  calc ‖Gcyl h (aSing - κ * h) f y θ‖
      = ‖(Gcyl h (aSing - κ * h) f y θ - I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0)
          + I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0‖ := by rw [sub_add_cancel]
    _ ≤ 4 * h * B + (2 * a₁ + a₂ / κ) := (norm_add_le _ _).trans (add_le_add h3 h5)

end Separatrix.Dynamics.Cyl
