module

public import Separatrix.Dynamics.CylExist
public import Separatrix.Dynamics.TwoLabel

/-!
# S6, first part: the transport equation of `𝒟` and the field of a cylinder

* `s6_NR_mem`: the neighbourhood `NR κ h` of the segment lies in `D_{κh}` together with its
  opposite.
* `DD_transport`: **the transport equation** `(1 + E)∂_u𝒟 + ν∂_x𝒟 + h^{-1}∂_θ𝒟 = 0`, the difference
  of the Hamilton-Jacobi equations at `p` and `-p`.
* `s6_point_mem`, `s6_angle_mem`: the points `iy + ζ`, `|ζ| < δ(y)/16`, and the slow angle `b + iνy`
  of a cylinder.
* `s6_Efun_add`, `s6_Esym_add`, `s6_DD_add`: the period in `θ` of `E^u`, `E`, `𝒟`.
* `s6_cylField`, `cylField_of_input`: **the hypotheses `CylField` of the theorems on cylinders**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The points of the neighbourhood `NR κ h` and their opposites lie in `D_{κh}`. -/
theorem s6_NR_mem {κ h : ℝ} (hh : 0 < h) (hκ : 1 ≤ κ) {u : ℂ} (hu : u ∈ NR κ h) :
    u ∈ Two.Drho (κ * h) ∧ -u ∈ Two.Drho (κ * h) := by
  have h1 : 2 * κ * h ≤ dltU u := hu.1
  have h2 : |u.re| ≤ 1 / 8 * dltU u := hu.2
  have h3 : 0 < κ * h := by positivity
  have h4 : dltU u = aSing - |u.im| := rfl
  have h5 := aSing_lt_two
  have h6 := abs_nonneg u.im
  have h7 := abs_le.mp h2
  refine ⟨Or.inr ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
  · nlinarith
  · linarith
  · rw [Complex.neg_im, abs_neg, Complex.neg_re]
    nlinarith
  · rw [Complex.neg_re]
    linarith

/-- The derivative of `p ↦ F(-p)`. -/
theorem s6_hasFDerivAt_neg {F : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ}
    (hF : DifferentiableAt ℂ F (-p)) :
    HasFDerivAt (fun q => F (-q)) (-(fderiv ℂ F (-p))) p := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => -q)
      (-(ContinuousLinearMap.id ℂ (ℂ × ℂ × ℂ))) p := (hasFDerivAt_id p).neg
  have h2 := HasFDerivAt.comp p (g := F) (f := fun q : ℂ × ℂ × ℂ => -q) hF.hasFDerivAt h1
  refine h2.congr_fderiv ?_
  ext <;> simp

/-- **The transport equation** `(1 + E)∂_u𝒟 + ν∂_x𝒟 + h^{-1}∂_θ𝒟 = 0` near the segment. -/
theorem DD_transport {K : ℂ × ℂ → ℂ} {h ν κ B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ} (hh : 0 < h)
    (hκ : 1 ≤ κ) (hK : ∀ α, K (-α) = K α)
    (hF : Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F) {p : ℂ × ℂ × ℂ} (hp : p.1 ∈ NR κ h)
    (hp' : p.2 ∈ polyStrip 1) :
    p.1 ∈ Two.Drho (κ * h) ∧ -p.1 ∈ Two.Drho (κ * h) ∧ AnalyticAt ℂ (DD F) p ∧
      AnalyticAt ℂ (Esym F) p ∧
      (1 + Esym F p) * dirD (1, 0, 0) (DD F) p
        + dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (DD F) p = 0 := by
  obtain ⟨hu, hu'⟩ := s6_NR_mem hh hκ hp
  have hρ : 0 ≤ κ * h := by positivity
  have hm : p ∈ Two.Drho (κ * h) ×ˢ polyStrip 1 := ⟨hu, hp'⟩
  have hm' : -p ∈ Two.Drho (κ * h) ×ˢ polyStrip 1 := ⟨hu', Two.neg_mem_polyStrip hp'⟩
  have hneg : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => -q) p := analyticAt_id.neg
  have ha := hF.analytic p hm
  have ha' := hF.analytic (-p) hm'
  have hD : AnalyticAt ℂ (DD F) p :=
    ha.add (AnalyticAt.comp (g := F) (f := fun q : ℂ × ℂ × ℂ => -q) (x := p) ha' hneg)
  have hE : AnalyticAt ℂ (Esym F) p := by
    refine AnalyticAt.div ((hF.analyticAt_Efun hρ hm).add ?_) analyticAt_const two_ne_zero
    exact AnalyticAt.comp (g := Two.Efun F) (f := fun q : ℂ × ℂ × ℂ => -q) (x := p)
      (hF.analyticAt_Efun hρ hm') hneg
  refine ⟨hu, hu', hD, hE, ?_⟩
  have hd : ∀ v, dirD v (DD F) p = dirD v F p - dirD v F (-p) := by
    intro v
    have h1 := (ha.differentiableAt.hasFDerivAt).add (s6_hasFDerivAt_neg ha'.differentiableAt)
    have h2 : fderiv ℂ (DD F) p = fderiv ℂ F p + -(fderiv ℂ F (-p)) := h1.fderiv
    unfold dirD
    rw [h2, add_apply, neg_apply]
    ring
  have h1 := hF.hj p hm
  have h2 := hF.hj (-p) hm'
  have hψ : psi0 p.1 ≠ 0 := Two.psi0_ne_zero_Drho hρ hu
  have e1 : (-p).1 = -p.1 := rfl
  have e2 : (-p).2 = -p.2 := rfl
  rw [e1, e2, hK, psi0_neg] at h2
  rw [hd, hd]
  unfold Esym Two.Efun
  rw [e1, psi0_neg]
  simp only at h1 h2
  field_simp at h1 h2 ⊢
  linear_combination h1 - h2

/-! ## The geometry of the cylinders -/

/-- For `|y| ≤ a - 3κh` and `|ζ| < δ(y)/16` the point `iy + ζ` lies in the neighbourhood `NR κ h`,
and `δ(iy + ζ) ≥ (15/16) δ(y)`, `δ(y) ≥ 3κh`. -/
theorem s6_point_mem {κ h : ℝ} (hh : 0 < h) (hκ : 1 ≤ κ) {y : ℝ} (hy : |y| ≤ Yk κ h) {ζ : ℂ}
    (hζ : ‖ζ‖ < dy y / 16) :
    ((y : ℂ) * I + ζ) ∈ NR κ h ∧ 15 / 16 * dy y ≤ dltU ((y : ℂ) * I + ζ) ∧ 3 * κ * h ≤ dy y := by
  have h1 : dy y = aSing - |y| := rfl
  have h2 : Yk κ h = aSing - 3 * κ * h := rfl
  have h3 : 0 < κ * h := by positivity
  have h4 : 3 * κ * h ≤ dy y := by rw [h1]; linarith
  have h5 : ((y : ℂ) * I + ζ).im = y + ζ.im := by simp
  have h6 : ((y : ℂ) * I + ζ).re = ζ.re := by simp
  have h7 := (Complex.abs_im_le_norm ζ).trans hζ.le
  have h8 := (Complex.abs_re_le_norm ζ).trans hζ.le
  have h9 := abs_add_le y ζ.im
  have h10 : 15 / 16 * dy y ≤ dltU ((y : ℂ) * I + ζ) := by
    unfold dltU
    rw [h5]
    linarith
  refine ⟨⟨?_, ?_⟩, h10, h4⟩
  · nlinarith
  · rw [h6]
    linarith

/-- The slow angle on the cylinder: `|b + iνy| ≤ 2√h` for `|b| ≤ √h`, `|ν| ≤ Ah` and small `h`. -/
theorem s6_angle_mem {A h ν : ℝ} (hh : 0 < h) (hh1 : √h ≤ 1 / 4) (hA1 : 2 * A * √h ≤ 1)
    (hν : |ν| ≤ A * h) {b : ℂ} (hb : ‖b‖ ≤ √h) {y : ℝ} (hy : |y| ≤ aSing) :
    ‖b + ν * y * I‖ ≤ 2 * √h ∧ ∀ θ ∈ strip (1 / 2), ((b + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1 := by
  have h1 : ‖(ν : ℂ) * y * I‖ = |ν| * |y| := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : √h * √h = h := Real.mul_self_sqrt hh.le
  have h3 := aSing_lt_two
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have h4 : |ν| * |y| ≤ √h := by
    have h5 : 0 ≤ A * h := (abs_nonneg ν).trans hν
    calc |ν| * |y| ≤ (A * h) * 2 := mul_le_mul hν (by linarith) (abs_nonneg y) h5
      _ = (2 * A * √h) * √h := by rw [mul_assoc (2 * A), h2]; ring
      _ ≤ 1 * √h := mul_le_mul_of_nonneg_right hA1 hs.le
      _ = √h := one_mul _
  have h5 : ‖b + ν * y * I‖ ≤ 2 * √h := by
    refine (norm_add_le _ _).trans ?_
    rw [h1]
    linarith
  refine ⟨h5, fun θ hθ => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h5) (by linarith)
  · exact lt_trans hθ (by norm_num)

/-! ## The symmetries of `E` and `𝒟` -/

/-- A period `T` in the last variable is inherited by `E^u`. -/
theorem s6_Efun_add {F : ℂ × ℂ × ℂ → ℂ} {T : ℂ} (hper : ∀ u x θ, F (u, x, θ + T) = F (u, x, θ))
    (u x θ : ℂ) : Two.Efun F (u, x, θ + T) = Two.Efun F (u, x, θ) := by
  have h1 : (fun q : ℂ × ℂ × ℂ => F (q + (0, 0, T))) = F := by
    funext q
    obtain ⟨u, x, θ⟩ := q
    simpa using hper u x θ
  have h2 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := (u, x, θ)) (0, 0, T)
  rw [h1] at h2
  have h3 : ((u, x, θ) : ℂ × ℂ × ℂ) + (0, 0, T) = (u, x, θ + T) := by simp
  rw [h3] at h2
  unfold Two.Efun dirD
  rw [← h2]

/-- A period `T` in the last variable is inherited by `E`. -/
theorem s6_Esym_add {F : ℂ × ℂ × ℂ → ℂ} {T : ℂ} (hper : ∀ u x θ, F (u, x, θ + T) = F (u, x, θ))
    (u x θ : ℂ) : Esym F (u, x, θ + T) = Esym F (u, x, θ) := by
  have h1 := s6_Efun_add hper u x θ
  have h2 := s6_Efun_add hper (-u) (-x) (-(θ + T))
  have e1 : -(θ + T) + T = -θ := by ring
  rw [e1] at h2
  unfold Esym
  simp only [Prod.neg_mk]
  rw [h1, h2]

/-- A period `T` in the last variable is inherited by `𝒟`. -/
theorem s6_DD_add {F : ℂ × ℂ × ℂ → ℂ} {T : ℂ} (hper : ∀ u x θ, F (u, x, θ + T) = F (u, x, θ))
    (u x θ : ℂ) : DD F (u, x, θ + T) = DD F (u, x, θ) := by
  have h2 := hper (-u) (-x) (-(θ + T))
  have e1 : -(θ + T) + T = -θ := by ring
  rw [e1] at h2
  unfold DD
  simp only [Prod.neg_mk]
  rw [hper, h2]

/-! ## The field of the equation of a cylinder -/

/-- The hypotheses `CylField` for one solution. -/
theorem s6_cylField {A κ h ν B B' : ℝ} {K : ℂ × ℂ → ℂ} {F : ℂ × ℂ × ℂ → ℂ} (hA : 0 < A)
    (hh : 0 < h) (hκ : 1 ≤ κ) (hh1 : √h ≤ 1 / 4) (hA1 : 2 * A * √h ≤ 1) (hν : |ν| ≤ A * h)
    (hK : ∀ α, K (-α) = K α) (hF : Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F)
    (hper : ∀ u x θ, F (u, x, θ + 2 * π) = F (u, x, θ))
    (hE : ∀ u ∈ NR κ h, ∀ x θ : ℂ, ‖x‖ ≤ 2 * √h → θ ∈ strip (1 / 2) →
      ‖Esym F (u, x, θ)‖ ≤ A * h / dltU u)
    (hEm : ∀ u ∈ NR κ h, ∀ x : ℂ, ‖x‖ ≤ 2 * √h →
      ‖fcoeff (fun θ => Esym F (u, x, θ)) 0‖ ≤ A * ((h / dltU u) ^ 2 + h))
    {b : ℂ} (hb : ‖b‖ ≤ √h) : CylField (2 * A) (Yk κ h) h (fieldOf F ν b) := by
  have h3κ : 0 < κ * h := by positivity
  have hya : ∀ y : ℝ, |y| ≤ Yk κ h → |y| ≤ aSing := fun y hy => by
    have : Yk κ h = aSing - 3 * κ * h := rfl
    linarith
  have han : ∀ y : ℝ, |y| ≤ Yk κ h → ∀ ζ : ℂ, ‖ζ‖ < dy y / 16 → ∀ θ ∈ strip (1 / 2),
      AnalyticAt ℂ (Esym F) ((y : ℂ) * I + ζ, b + ν * y * I, θ) := fun y hy ζ hζ θ hθ =>
    (DD_transport hh hκ hK hF (p := ((y : ℂ) * I + ζ, b + ν * y * I, θ))
      (s6_point_mem hh hκ hy hζ).1 ((s6_angle_mem hh hh1 hA1 hν hb (hya y hy)).2 θ hθ)).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h1 := (han p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).continuousAt
    have h2 : Continuous fun p : ℝ × ℂ × ℂ =>
        (((p.1 : ℂ) * I + p.2.1, b + ν * p.1 * I, p.2.2) : ℂ × ℂ × ℂ) := by fun_prop
    exact (ContinuousAt.comp (g := Esym F) (f := fun p : ℝ × ℂ × ℂ =>
      (((p.1 : ℂ) * I + p.2.1, b + ν * p.1 * I, p.2.2) : ℂ × ℂ × ℂ)) h1
        h2.continuousAt).continuousWithinAt
  · intro y hy p hp
    have h1 := (han y hy p.1 (mem_ball_zero_iff.mp hp.1) p.2 hp.2).differentiableAt
    have h2 : Differentiable ℂ fun p : ℂ × ℂ =>
        (((y : ℂ) * I + p.1, b + ν * y * I, p.2) : ℂ × ℂ × ℂ) := by fun_prop
    exact (DifferentiableAt.comp p (g := Esym F) (f := fun p : ℂ × ℂ =>
      (((y : ℂ) * I + p.1, b + ν * y * I, p.2) : ℂ × ℂ × ℂ)) h1
        h2.differentiableAt).differentiableWithinAt
  · intro y hy ζ hζ θ hθ
    exact s6_Esym_add hper _ _ _
  · intro y hy ζ hζ θ hθ
    obtain ⟨h1, h2, h3⟩ := s6_point_mem hh hκ hy (mem_ball_zero_iff.mp hζ)
    have h4 : 0 < dy y := by nlinarith
    refine (hE _ h1 _ θ (s6_angle_mem hh hh1 hA1 hν hb (hya y hy)).1 hθ).trans ?_
    rw [div_le_div_iff₀ (by linarith) h4]
    have : 0 < A * h := by positivity
    nlinarith
  · intro y hy ζ hζ
    obtain ⟨h1, h2, h3⟩ := s6_point_mem hh hκ hy (mem_ball_zero_iff.mp hζ)
    have h4 : 0 < dy y := by nlinarith
    refine (hEm _ h1 _ (s6_angle_mem hh hh1 hA1 hν hb (hya y hy)).1).trans ?_
    have h5 : h / dltU ((y : ℂ) * I + ζ) ≤ 16 / 15 * (h / dy y) := by
      rw [show 16 / 15 * (h / dy y) = h / (15 / 16 * dy y) by field_simp]
      exact div_le_div_of_nonneg_left hh.le (by positivity) h2
    have h6 : 0 ≤ h / dltU ((y : ℂ) * I + ζ) := div_nonneg hh.le (by linarith)
    have h7 : (h / dltU ((y : ℂ) * I + ζ)) ^ 2 ≤ 2 * (h / dy y) ^ 2 := by
      have h8 := pow_le_pow_left₀ h6 h5 2
      nlinarith [sq_nonneg (h / dy y)]
    calc A * ((h / dltU ((y : ℂ) * I + ζ)) ^ 2 + h) ≤ A * (2 * (h / dy y) ^ 2 + 2 * h) := by
          gcongr
          linarith
      _ = 2 * A * ((h / dy y) ^ 2 + h) := by ring

/-- Small `h`: `√h ≤ 1/4`, `2A√h ≤ 1`. -/
theorem s6_small {A : ℝ} (hA : 0 < A) {h : ℝ} (h1 : h < min (1 / 16) (1 / (4 * A ^ 2))) :
    √h ≤ 1 / 4 ∧ 2 * A * √h ≤ 1 := by
  have h2 : h ≤ 1 / 16 := (h1.le).trans (min_le_left _ _)
  have h3 : h ≤ 1 / (4 * A ^ 2) := (h1.le).trans (min_le_right _ _)
  constructor
  · rw [show (1 / 4 : ℝ) = √(1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h2
  · have h4 : √h ≤ 1 / (2 * A) := by
      rw [show 1 / (2 * A) = √(1 / (4 * A ^ 2)) by
        rw [show 1 / (4 * A ^ 2) = (1 / (2 * A)) ^ 2 by field_simp; norm_num,
          Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt h3
    calc 2 * A * √h ≤ 2 * A * (1 / (2 * A)) := by gcongr
      _ = 1 := by field_simp

/-- The field of the cylinder with the slow phase `b`, `|b| ≤ √h`, satisfies the hypotheses of the
existence theorem on `|y| ≤ a - 3κh`. -/
theorem cylField_of_input {A : ℝ} (hA : 0 < A) :
    ∀ κ : ℝ, 1 ≤ κ → ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν s : ℝ, |ν| ≤ A * h → 0 ≤ s →
      s ≤ 1 → ∀ F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ, CylInput A κ s h ν F F₀ → ∀ z ∈ ball (0 : ℂ) 1,
        ∀ b : ℂ, ‖b‖ ≤ √h → CylField (2 * A) (Yk κ h) h (fieldOf (F z) ν b) ∧
          CylField (2 * A) (Yk κ h) h (fieldOf (F₀ z) ν b) := by
  intro κ hκ
  refine ⟨min (1 / 16) (1 / (4 * A ^ 2)), by positivity, ?_⟩
  intro h hh hh₁ ν s hν _ _ F F₀ H z hz b hb
  obtain ⟨h1, h2⟩ := s6_small hA hh₁
  obtain ⟨K, B, B', hK, hF⟩ := H.sol z hz
  obtain ⟨K₀, B₀, B₀', hK₀, hF₀⟩ := H.sol₀ z hz
  exact ⟨s6_cylField hA hh hκ h1 h2 hν hK hF (H.per z) (H.E_le z hz) (H.E_mean z hz) hb,
    s6_cylField hA hh hκ h1 h2 hν hK₀ hF₀ (H.per₀ z) (fun u hu x θ _ hθ => H.E₀_le z hz u hu x θ hθ)
      (fun u hu x _ => H.E₀_mean z hz u hu x) hb⟩

end Separatrix.Dynamics.Cyl
