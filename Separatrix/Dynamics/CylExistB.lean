module

public import Separatrix.Dynamics.CylExistA

/-!
# S5b. The equation of a cylinder: the contraction and the limit of the iterations

* `s5_diff`: **the contraction**, for two fields that differ by `h(B₁ + B₂h/δ(y))`: the images of
  `g`, `g'` differ by at most `½sup|g - g'| + 6h(B₁ + B₂√h)`.
* `s5_image`: the ball `|g| ≤ 8Ah` is mapped into itself.
* `s5_it`, `s5_it_sub`: the iterations `cylIt` stay in this ball and converge geometrically.
* `s5_tendsto`: `cylIt n → cylSol` with `|cylIt n - cylSol| ≤ 16Ah·2⁻ⁿ`.
* `s5_sol`: **the limit** `cylSol` belongs to the class `StripFun`, is bounded by `8Ah` and
  satisfies the fixed point equation `g = 𝒢[𝓔(y, g, θ)]`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Elementary inequalities -/

theorem S5Hyp.A_div_le {A κ h : ℝ} (H : S5Hyp A κ h) : A / κ ≤ 1 / 640 := by
  rw [div_le_div_iff₀ H.κ_pos (by norm_num)]
  linarith [H.hκA]

theorem S5Hyp.one_div_le {A κ h : ℝ} (H : S5Hyp A κ h) : 1 / κ ≤ 1 := by
  rw [div_le_one H.κ_pos]
  exact H.hκ

theorem S5Hyp.h_le_sqrt {A κ h : ℝ} (H : S5Hyp A κ h) : h ≤ √h := by
  have h1 : √h ≤ 1 := Real.sqrt_le_one.mpr H.hh1
  have h2 : √h * √h = h := Real.mul_self_sqrt H.hh.le
  have h3 := Real.sqrt_nonneg h
  nlinarith

/-- `h/δ ≤ ½√h(1 + h/δ²)`. -/
theorem s5_h_div_le {h : ℝ} (hh : 0 ≤ h) (δ : ℝ) :
    h / δ ≤ √h / 2 + √h / 2 * (h / δ ^ 2) := by
  have h2 : √h * √h = h := Real.mul_self_sqrt hh
  have h3 := Real.sqrt_nonneg h
  have h4 : 0 ≤ √h * (√h / δ - 1) ^ 2 := by positivity
  have h5 : √h * (√h / δ - 1) ^ 2 = √h + √h * (h / δ ^ 2) - 2 * (h / δ) := by
    have h6 : (√h / δ) ^ 2 = h / δ ^ 2 := by rw [div_pow, Real.sq_sqrt hh]
    have h7 : √h * (√h / δ) = h / δ := by rw [← mul_div_assoc, h2]
    calc √h * (√h / δ - 1) ^ 2 = √h + √h * (√h / δ) ^ 2 - 2 * (√h * (√h / δ)) := by ring
      _ = _ := by rw [h6, h7]
  linarith

/-- The arithmetic of `s5_diff`: this is where `κ ≥ 640A` gives the factor `1/2`. -/
theorem s5_arith_diff {A κ h D B₁ B₂ : ℝ} (H : S5Hyp A κ h) (hD : 0 ≤ D) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) :
    4 * h * (64 * A * (h / (κ * h) ^ 2) * D + h * (B₁ + B₂ * (h / (κ * h))))
        + (2 * (h * (B₁ + B₂ * (√h / 2))) + (64 * A * D + h * (B₂ * (√h / 2))) / κ)
      ≤ D / 2 + 6 * h * (B₁ + B₂ * √h) := by
  have hκ := H.κ_pos
  have hh := H.hh
  have hA := H.hA
  have hs := Real.sqrt_nonneg h
  have hx := H.one_div_le
  have hx0 : 0 ≤ 1 / κ := by positivity
  have hy := H.A_div_le
  have hy0 : 0 ≤ A / κ := by positivity
  have e1 : 4 * h * (64 * A * (h / (κ * h) ^ 2) * D) = 256 * (A / κ * (1 / κ)) * D := by
    field_simp
    ring
  have e2 : h / (κ * h) = 1 / κ := by field_simp
  have e3 : (64 * A * D + h * (B₂ * (√h / 2))) / κ
      = 64 * (A / κ) * D + h * (B₂ * √h) / 2 * (1 / κ) := by
    field_simp
  have h1 : A / κ * (1 / κ) ≤ 1 / 640 := by
    calc A / κ * (1 / κ) ≤ 1 / 640 * 1 := mul_le_mul hy hx hx0 (by norm_num)
      _ = 1 / 640 := mul_one _
  have h2 : 256 * (A / κ * (1 / κ)) * D ≤ 256 * (1 / 640) * D := by gcongr
  have h3 : 64 * (A / κ) * D ≤ 64 * (1 / 640) * D := by gcongr
  have hBs : 0 ≤ B₂ * √h := mul_nonneg hB₂ hs
  have h4 : h * (B₂ * √h) / 2 * (1 / κ) ≤ h * (B₂ * √h) / 2 * 1 := by gcongr
  have h5 : h * B₁ ≤ 1 * B₁ := mul_le_mul_of_nonneg_right H.hh1 hB₁
  have h6 : h * (B₂ * (1 / κ)) ≤ B₂ * √h := by
    calc h * (B₂ * (1 / κ)) ≤ √h * (B₂ * 1) := by
          gcongr
          exact H.h_le_sqrt
      _ = B₂ * √h := by ring
  have h7 : h * (h * B₁ + h * (B₂ * (1 / κ))) ≤ h * (B₁ + B₂ * √h) := by
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    linarith
  have h8 : 0 ≤ h * (B₂ * √h) := mul_nonneg hh.le hBs
  have h9 : 0 ≤ h * B₁ := mul_nonneg hh.le hB₁
  rw [mul_add, e1, e2, e3]
  have e4 : 4 * h * (h * (B₁ + B₂ * (1 / κ))) = 4 * (h * (h * B₁ + h * (B₂ * (1 / κ)))) := by ring
  rw [e4]
  nlinarith

/-- The arithmetic of `s5_image`. -/
theorem s5_arith_image {A κ h : ℝ} (H : S5Hyp A κ h) :
    4 * h * (A * h / (κ * h)) + (2 * (A * h) + (A * h + 64 * A * (8 * A * h)) / κ)
      ≤ 8 * A * h := by
  have hκ := H.κ_pos
  have hh := H.hh
  have hA := H.hA
  have hx := H.one_div_le
  have hy := H.A_div_le
  have hAh : 0 < A * h := mul_pos hA hh
  have e1 : 4 * h * (A * h / (κ * h)) = 4 * (A * h) * (1 / κ) := by field_simp
  have e2 : (A * h + 64 * A * (8 * A * h)) / κ
      = A * h * (1 / κ) + 512 * (A * h) * (A / κ) := by
    field_simp
    ring
  have h1 : A * h * (1 / κ) ≤ A * h * 1 := by gcongr
  have h2 : A * h * (A / κ) ≤ A * h * (1 / 640) := by gcongr
  rw [e1, e2]
  nlinarith

/-! ## One step -/

section

variable {A κ h : ℝ}

/-- The ball `|g| ≤ κh/32` lies in the domain of the field. -/
theorem s5_mem_ball (H : S5Hyp A κ h) {y : ℝ} (hy : |y| ≤ aSing - κ * h) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ κ * h / 32) : ζ ∈ ball (0 : ℂ) (dy y / 16) := by
  have h1 := s5_dy_ge hy
  have h2 := H.κh_pos
  rw [mem_ball_zero_iff]
  linarith

/-- The invariant ball `|g| ≤ 8Ah` lies in the ball `|g| ≤ κh/32`, where the field is Lipschitz. -/
theorem s5_ball_le (H : S5Hyp A κ h) : 8 * A * h ≤ κ * h / 32 := by
  have h1 := H.hκA
  have h2 := H.hh
  have h3 := H.hA
  nlinarith

/-- The field along a function bounded by `κh/32`. -/
theorem s5_comp' (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔)
    {g : ℝ → ℂ → ℂ} (hg : StripFun (aSing - κ * h) g)
    (hr : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖g y θ‖ ≤ κ * h / 32) :
    StripFun (aSing - κ * h) (fun y θ => 𝓔 y (g y θ) θ) ∧
      ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖𝓔 y (g y θ) θ‖ ≤ A * h / (κ * h) :=
  s5_comp hE H.hA.le H.hh.le H.κh_pos (fun _ hy => s5_dy_ge hy) hg
    fun y hy θ hθ => s5_mem_ball H hy (hr y hy θ hθ)

/-- **One step, the difference of two images** (contraction and stability): if `|g - g'| ≤ D` and
the fields differ by `h(B₁ + B₂h/δ(y))`, then the images differ by at most
`D/2 + 6h(B₁ + B₂√h)`. -/
theorem s5_diff (H : S5Hyp A κ h) {𝓔 𝓔' : ℝ → ℂ → ℂ → ℂ}
    (hE : CylField A (aSing - κ * h) h 𝓔) (hE' : CylField A (aSing - κ * h) h 𝓔') {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hEE : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16), ∀ θ ∈ strip (1 / 2),
      ‖𝓔 y ζ θ - 𝓔' y ζ θ‖ ≤ h * (B₁ + B₂ * (h / dy y)))
    {g g' : ℝ → ℂ → ℂ} (hg : StripFun (aSing - κ * h) g) (hg' : StripFun (aSing - κ * h) g')
    (hr : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖g y θ‖ ≤ κ * h / 32)
    (hr' : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖g' y θ‖ ≤ κ * h / 32)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖g y θ - g' y θ‖ ≤ D) {y : ℝ}
    (hy : |y| ≤ aSing - κ * h) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    ‖Gcyl h (aSing - κ * h) (fun y θ => 𝓔 y (g y θ) θ) y θ
        - Gcyl h (aSing - κ * h) (fun y θ => 𝓔' y (g' y θ) θ) y θ‖
      ≤ D / 2 + 6 * h * (B₁ + B₂ * √h) := by
  have hh := H.hh
  have hA := H.hA
  have hκh := H.κh_pos
  have hs := Real.sqrt_nonneg h
  obtain ⟨hf, -⟩ := s5_comp' H hE hg hr
  obtain ⟨hf', -⟩ := s5_comp' H hE' hg' hr'
  -- the pointwise bound
  have hpt : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      ‖𝓔 y (g y θ) θ - 𝓔' y (g' y θ) θ‖
        ≤ 64 * A * (h / dy y ^ 2) * D + h * (B₁ + B₂ * (h / dy y)) := by
    intro y hy θ hθ
    have h1 := s5_dy_ge hy
    have h2 : 0 < dy y := hκh.trans_le h1
    have h3 := s5_lip hE hy h2 (ζ := g y θ) (ζ' := g' y θ) ((hr y hy θ hθ).trans (by linarith))
      ((hr' y hy θ hθ).trans (by linarith)) hθ
    have h4 : 64 * A * (h / dy y ^ 2) * ‖g y θ - g' y θ‖ ≤ 64 * A * (h / dy y ^ 2) * D := by
      have := hD y hy θ hθ
      gcongr
    have h5 := hEE y hy _ (s5_mem_ball H hy (hr' y hy θ hθ)) θ hθ
    calc ‖𝓔 y (g y θ) θ - 𝓔' y (g' y θ) θ‖
        = ‖(𝓔 y (g y θ) θ - 𝓔 y (g' y θ) θ) + (𝓔 y (g' y θ) θ - 𝓔' y (g' y θ) θ)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h3.trans h4) h5)
  -- the sup bound
  have hsup : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      ‖𝓔 y (g y θ) θ - 𝓔' y (g' y θ) θ‖
        ≤ 64 * A * (h / (κ * h) ^ 2) * D + h * (B₁ + B₂ * (h / (κ * h))) := by
    intro y hy θ hθ
    have h1 := s5_dy_ge hy
    refine (hpt y hy θ hθ).trans ?_
    gcongr
  -- the mean
  have hmean : ∀ v : ℝ, |v| ≤ aSing - κ * h →
      ‖fcoeff (fun θ => 𝓔 v (g v θ) θ - 𝓔' v (g' v θ) θ) 0‖
        ≤ h * (B₁ + B₂ * (√h / 2)) + (64 * A * D + h * (B₂ * (√h / 2))) * (h / dy v ^ 2) := by
    intro v hv
    refine (norm_fcoeff_le_of_real (s5_continuous_real (s5_sub hf hf') hv)
      (fun x => hpt v hv x (s5_real_mem_strip x)) 0).trans ?_
    have h3 : B₂ * (h / dy v) ≤ B₂ * (√h / 2 + √h / 2 * (h / dy v ^ 2)) :=
      mul_le_mul_of_nonneg_left (s5_h_div_le hh.le (dy v)) hB₂
    have h4 := mul_le_mul_of_nonneg_left h3 hh.le
    linarith
  rw [← Gcyl_sub hh H.Y_pos hf hf' hy hθ]
  refine (s5_Gcyl_le H.κ_pos hh H.Y_pos (by positivity) (by positivity) (s5_sub hf hf') hsup hmean
    hy hθ).trans ?_
  exact s5_arith_diff H hD0 hB₁ hB₂

/-- **One step, the ball** `|g| ≤ 8Ah` is mapped into itself. -/
theorem s5_image (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔)
    {g : ℝ → ℂ → ℂ} (hg : StripFun (aSing - κ * h) g)
    (hr : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖g y θ‖ ≤ 8 * A * h) {y : ℝ}
    (hy : |y| ≤ aSing - κ * h) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    ‖Gcyl h (aSing - κ * h) (fun y θ => 𝓔 y (g y θ) θ) y θ‖ ≤ 8 * A * h := by
  have hh := H.hh
  have hA := H.hA
  have hκh := H.κh_pos
  have hr' : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2), ‖g y θ‖ ≤ κ * h / 32 :=
    fun y hy θ hθ => (hr y hy θ hθ).trans (s5_ball_le H)
  obtain ⟨hf, hfB⟩ := s5_comp' H hE hg hr'
  have hmean : ∀ v : ℝ, |v| ≤ aSing - κ * h →
      ‖fcoeff (fun θ => 𝓔 v (g v θ) θ) 0‖
        ≤ A * h + (A * h + 64 * A * (8 * A * h)) * (h / dy v ^ 2) := by
    intro v hv
    have h1 := s5_dy_ge hv
    have h2 : 0 < dy v := hκh.trans_le h1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (dy v / 16) := mem_ball_self (by positivity)
    have hc0 : Continuous fun x : ℝ => 𝓔 v 0 x := by
      have h3 : DifferentiableOn ℂ (fun θ : ℂ => 𝓔 v 0 θ) (strip (1 / 2)) :=
        (hE.holo v hv).comp (g := fun p : ℂ × ℂ => 𝓔 v p.1 p.2) (f := fun θ : ℂ => ((0 : ℂ), θ))
          (by fun_prop) fun θ hθ => ⟨h0, hθ⟩
      exact h3.continuousOn.comp_continuous Complex.continuous_ofReal s5_real_mem_strip
    have h4 : ‖fcoeff (fun θ => 𝓔 v (g v θ) θ) 0 - fcoeff (𝓔 v 0) 0‖
        ≤ 64 * A * (h / dy v ^ 2) * (8 * A * h) := by
      refine norm_fcoeff_sub_le (s5_continuous_real hf hv) hc0 (fun x => ?_) 0
      have hx := s5_real_mem_strip x
      have h5 := s5_lip hE hv h2 (ζ := g v x) (ζ' := 0) ((hr' v hv x hx).trans (by linarith))
        (by rw [norm_zero]; positivity) hx
      rw [sub_zero] at h5
      refine h5.trans ?_
      have h6 := hr v hv x hx
      gcongr
    have h5 := hE.mean v hv 0 h0
    have h6 : ‖fcoeff (fun θ => 𝓔 v (g v θ) θ) 0‖
        ≤ ‖fcoeff (𝓔 v 0) 0‖ + ‖fcoeff (fun θ => 𝓔 v (g v θ) θ) 0 - fcoeff (𝓔 v 0) 0‖ :=
      norm_le_norm_add_norm_sub' _ _
    have h7 : A * ((h / dy v) ^ 2 + h) = A * h + A * h * (h / dy v ^ 2) := by
      rw [div_pow]
      ring
    calc _ ≤ A * ((h / dy v) ^ 2 + h) + 64 * A * (h / dy v ^ 2) * (8 * A * h) :=
          h6.trans (add_le_add h5 h4)
      _ = _ := by
          rw [h7]
          ring
  refine (s5_Gcyl_le H.κ_pos hh H.Y_pos (by positivity) (by positivity) hf hfB hmean hy hθ).trans ?_
  exact s5_arith_image H

/-! ## The iterations -/

theorem s5_zero (Y : ℝ) : StripFun Y fun _ _ => 0 where
  cont := continuousOn_const
  holo _ _ := differentiableOn_const _
  per _ _ _ _ := rfl
  bdd := ⟨0, fun _ _ _ _ => by rw [norm_zero]⟩

/-- **The iterations stay in the ball** `|g_n| ≤ 8Ah`. -/
theorem s5_it (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔)
    (n : ℕ) : StripFun (aSing - κ * h) (cylIt h (aSing - κ * h) 𝓔 n) ∧
      ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
        ‖cylIt h (aSing - κ * h) 𝓔 n y θ‖ ≤ 8 * A * h := by
  have hh := H.hh
  have hA := H.hA
  induction n with
  | zero =>
    refine ⟨s5_zero _, fun y _ θ _ => ?_⟩
    change ‖(0 : ℂ)‖ ≤ 8 * A * h
    rw [norm_zero]
    positivity
  | succ n ih =>
    have h1 := s5_comp' H hE ih.1 fun y hy θ hθ => (ih.2 y hy θ hθ).trans (s5_ball_le H)
    exact ⟨(Gcyl_props hh H.Y_pos h1.1).1, fun y hy θ hθ => s5_image H hE ih.1 ih.2 hy hθ⟩

theorem s5_it_le (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔)
    (n : ℕ) : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      ‖cylIt h (aSing - κ * h) 𝓔 n y θ‖ ≤ κ * h / 32 := fun y hy θ hθ =>
  ((s5_it H hE n).2 y hy θ hθ).trans (s5_ball_le H)

/-- **The iterations converge geometrically.** -/
theorem s5_it_sub (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔)
    (n : ℕ) : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      ‖cylIt h (aSing - κ * h) 𝓔 (n + 1) y θ - cylIt h (aSing - κ * h) 𝓔 n y θ‖
        ≤ 8 * A * h * (1 / 2) ^ n := by
  have hh := H.hh
  have hA := H.hA
  induction n with
  | zero =>
    intro y hy θ hθ
    have h1 := (s5_it H hE 1).2 y hy θ hθ
    have h2 : cylIt h (aSing - κ * h) 𝓔 0 y θ = 0 := rfl
    rw [h2, sub_zero, pow_zero, mul_one]
    exact h1
  | succ n ih =>
    intro y hy θ hθ
    have h1 := s5_diff H hE hE le_rfl le_rfl
      (fun y _ ζ _ θ _ => by rw [sub_self, norm_zero, zero_mul, add_zero, mul_zero])
      (s5_it H hE (n + 1)).1 (s5_it H hE n).1 (s5_it_le H hE (n + 1)) (s5_it_le H hE n)
      (by positivity) ih hy hθ
    refine h1.trans (le_of_eq ?_)
    rw [pow_succ]
    ring

/-- **The iterations converge to `cylSol`**, uniformly. -/
theorem s5_tendsto (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔)
    {y : ℝ} (hy : |y| ≤ aSing - κ * h) {θ : ℂ} (hθ : θ ∈ strip (1 / 2)) :
    Tendsto (fun n => cylIt h (aSing - κ * h) 𝓔 n y θ) atTop
        (𝓝 (cylSol h (aSing - κ * h) 𝓔 y θ)) ∧
      ∀ n : ℕ, ‖cylIt h (aSing - κ * h) 𝓔 n y θ - cylSol h (aSing - κ * h) 𝓔 y θ‖
        ≤ 16 * A * h * (1 / 2) ^ n := by
  have hu : ∀ n : ℕ, dist (cylIt h (aSing - κ * h) 𝓔 n y θ)
      (cylIt h (aSing - κ * h) 𝓔 (n + 1) y θ) ≤ 8 * A * h * (1 / 2) ^ n := fun n => by
    rw [dist_comm, dist_eq_norm]
    exact s5_it_sub H hE n y hy θ hθ
  have hlim : Tendsto (fun n => cylIt h (aSing - κ * h) 𝓔 n y θ) atTop
      (𝓝 (cylSol h (aSing - κ * h) 𝓔 y θ)) :=
    (cauchySeq_of_le_geometric (1 / 2) (8 * A * h) (by norm_num) hu).tendsto_limUnder
  refine ⟨hlim, fun n => ?_⟩
  have h1 := dist_le_of_le_geometric_of_tendsto (1 / 2) (8 * A * h) (by norm_num) hu hlim n
  rw [dist_eq_norm] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- A geometric bound implies the uniform convergence. -/
theorem s5_tendstoUniformlyOn {α : Type*} {F : ℕ → α → ℂ} {f : α → ℂ} {S : Set α} {C : ℝ}
    (hF : ∀ n, ∀ x ∈ S, ‖F n x - f x‖ ≤ C * (1 / 2) ^ n) : TendstoUniformlyOn F f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const hε] with n hn x hx
  rw [dist_comm, dist_eq_norm]
  exact (hF n x hx).trans_lt hn

/-- **The limit of the iterations** belongs to the class `StripFun`, is bounded by `8Ah` and is a
fixed point: `g = 𝒢[𝓔(y, g, θ)]`. -/
theorem s5_sol (H : S5Hyp A κ h) {𝓔 : ℝ → ℂ → ℂ → ℂ} (hE : CylField A (aSing - κ * h) h 𝓔) :
    StripFun (aSing - κ * h) (cylSol h (aSing - κ * h) 𝓔) ∧
      (∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
        ‖cylSol h (aSing - κ * h) 𝓔 y θ‖ ≤ 8 * A * h) ∧
      ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
        cylSol h (aSing - κ * h) 𝓔 y θ
          = Gcyl h (aSing - κ * h) (fun y θ => 𝓔 y (cylSol h (aSing - κ * h) 𝓔 y θ) θ) y θ := by
  have hh := H.hh
  have hA := H.hA
  have hb : ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      ‖cylSol h (aSing - κ * h) 𝓔 y θ‖ ≤ 8 * A * h := fun y hy θ hθ =>
    le_of_tendsto (s5_tendsto H hE hy hθ).1.norm
      (Eventually.of_forall fun n => (s5_it H hE n).2 y hy θ hθ)
  have hS : StripFun (aSing - κ * h) (cylSol h (aSing - κ * h) 𝓔) := by
    refine ⟨?_, fun y hy => ?_, fun y hy θ hθ => ?_, _, hb⟩
    · have h1 : TendstoUniformlyOn
          (fun (n : ℕ) (p : ℝ × ℂ) => cylIt h (aSing - κ * h) 𝓔 n p.1 p.2)
          (fun p : ℝ × ℂ => cylSol h (aSing - κ * h) 𝓔 p.1 p.2) atTop
          (Icc (-(aSing - κ * h)) (aSing - κ * h) ×ˢ strip (1 / 2)) :=
        s5_tendstoUniformlyOn fun n p hp => (s5_tendsto H hE (abs_le.mpr hp.1) hp.2).2 n
      exact h1.continuousOn (Frequently.of_forall fun n => (s5_it H hE n).1.cont)
    · have h1 : TendstoUniformlyOn (fun (n : ℕ) (θ : ℂ) => cylIt h (aSing - κ * h) 𝓔 n y θ)
          (cylSol h (aSing - κ * h) 𝓔 y) atTop (strip (1 / 2)) :=
        s5_tendstoUniformlyOn fun n θ hθ => (s5_tendsto H hE hy hθ).2 n
      exact h1.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n => (s5_it H hE n).1.holo y hy) (s5_isOpen_strip _)
    · have hθ' : θ + 2 * π ∈ strip (1 / 2) := by
        have h1 := s5_add_real_mem_strip hθ (2 * π)
        push_cast at h1
        exact h1
      refine tendsto_nhds_unique (s5_tendsto H hE hy hθ').1 ?_
      refine (s5_tendsto H hE hy hθ).1.congr fun n => ?_
      exact ((s5_it H hE n).1.per y hy θ hθ).symm
  refine ⟨hS, hb, fun y hy θ hθ => ?_⟩
  -- the fixed point equation
  have h1 : Tendsto (fun n => cylIt h (aSing - κ * h) 𝓔 (n + 1) y θ) atTop
      (𝓝 (cylSol h (aSing - κ * h) 𝓔 y θ)) :=
    (s5_tendsto H hE hy hθ).1.comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h1 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun n : ℕ => 16 * A * h * (1 / 2 : ℝ) ^ n) atTop (𝓝 (16 * A * h * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h2
  have h3 := s5_diff H hE hE le_rfl le_rfl
    (fun y _ ζ _ θ _ => by rw [sub_self, norm_zero, zero_mul, add_zero, mul_zero])
    (s5_it H hE n).1 hS (s5_it_le H hE n)
    (fun y hy θ hθ => (hb y hy θ hθ).trans (s5_ball_le H)) (D := 16 * A * h * (1 / 2) ^ n)
    (by positivity) (fun y hy θ hθ => (s5_tendsto H hE hy hθ).2 n) hy hθ
  refine h3.trans ?_
  have h4 : 0 ≤ 16 * A * h * (1 / 2 : ℝ) ^ n := by positivity
  rw [zero_mul, add_zero, mul_zero, add_zero]
  linarith

end

end Separatrix.Dynamics.Cyl
