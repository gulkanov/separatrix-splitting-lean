module

public import Separatrix.Dynamics.CylHarmonicsD

/-!
# S6. The harmonics of `𝒟` on a cylinder

The main results of this part:

* `DD_transport` (file `S6a`): the transport equation `(1 + E)∂_u𝒟 + ν∂_x𝒟 + h^{-1}∂_θ𝒟 = 0`.
* `cylField_of_input` (file `S6a`): the field of the cylinder satisfies the hypotheses of S5.
* `pull_estimates`: **the exponentially small harmonics**.

Here: `s6_diff`, `s6_field_sub` (the difference of the two solutions on their cylinders), `s6_facts`
(the facts `S6Facts` from the input `CylInput` and the theorems of S5) and `pull_estimates`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The facts about `𝒟` on the cylinders from the input -/

/-- **The difference of `𝒟` on two cylinders**: `|𝒟(iy + g, iνy, θ) - 𝒟⁰(iy + g⁰, iνy, θ)|` is
`O((s + √h)/h)` if `|g - g⁰| = O(h(s + √h))`. -/
theorem s6_diff {A κ s h ν Cb : ℝ} {F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ} (hA : 0 < A) (hh : 0 < h)
    (hh1 : h ≤ 1) (hκ : 1 ≤ κ) (hs : 0 ≤ s) (hCb : 0 < Cb) (H : CylInput A κ s h ν F F₀) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {y : ℝ} (hy : |y| ≤ Yk κ h) {g g₀ θ : ℂ} (hg : ‖g‖ < dy y / 16)
    (hg₀ : ‖g₀‖ < dy y / 16) (hgg : ‖g - g₀‖ ≤ Cb * h * (A * s + 2 * A * √h))
    (hθ : θ ∈ strip (1 / 2)) (hx : ((0 + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1) :
    ‖DD (F z) ((y : ℂ) * I + g, 0 + ν * y * I, θ) - DD (F₀ z) ((y : ℂ) * I + g₀, 0 + ν * y * I, θ)‖
      ≤ (A + A ^ 2 * Cb) * (s + √h) / h := by
  have hκ0 : 0 < κ * h := by positivity
  have hsq : h ≤ √h := by
    have h3 := Real.mul_self_sqrt hh.le
    have h4 : √h ≤ 1 := Real.sqrt_le_one.mpr hh1
    nlinarith [Real.sqrt_nonneg h]
  have hy2 : |y| ≤ 2 := by
    have h1 : Yk κ h = aSing - 3 * κ * h := rfl
    have := aSing_lt_two
    linarith
  have hxn : ‖(0 + ν * y * I : ℂ)‖ ≤ 2 * |ν| := by
    rw [zero_add, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg ν)
  have hδ : ∀ u ∈ NR κ h, 2 * h ≤ dltU u ∧ 4 * h ^ 2 ≤ dltU u ^ 2 := by
    intro u hu
    have h1 : 2 * κ * h ≤ dltU u := hu.1
    have h2 : 2 * h ≤ dltU u := by nlinarith
    refine ⟨h2, ?_⟩
    calc 4 * h ^ 2 = (2 * h) ^ 2 := by ring
      _ ≤ dltU u ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hp := fun (ζ : ℂ) (hζ : ‖ζ‖ < dy y / 16) => (s6_point_mem hh hκ hy hζ).1
  -- the difference of the two solutions at one point
  have h1 : ‖DD (F z) ((y : ℂ) * I + g, 0 + ν * y * I, θ)
      - DD (F₀ z) ((y : ℂ) * I + g, 0 + ν * y * I, θ)‖ ≤ A * (s + √h) / h := by
    refine (H.cmpD z hz _ (hp g hg) _ θ hxn hθ).trans ?_
    have h2 := (hδ _ (hp g hg)).1
    calc A * h * (s + h) / dltU ((y : ℂ) * I + g) ^ 2 ≤ A * h * (s + √h) / (h ^ 2) := by
          gcongr
          linarith
      _ = A * (s + √h) / h := by field_simp
  -- the displacement of the point
  have h2 : ‖DD (F₀ z) ((y : ℂ) * I + g, 0 + ν * y * I, θ)
      - DD (F₀ z) ((y : ℂ) * I + g₀, 0 + ν * y * I, θ)‖ ≤ A / (4 * h ^ 2) * ‖g - g₀‖ := by
    obtain ⟨K₀, B₀, B₀', hK₀, hF₀⟩ := H.sol₀ z hz
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun ζ : ℂ => DD (F₀ z) ((y : ℂ) * I + ζ, 0 + ν * y * I, θ))
      (f' := fun ζ : ℂ => dirD (1, 0, 0) (DD (F₀ z)) ((y : ℂ) * I + ζ, 0 + ν * y * I, θ))
      (s := ball (0 : ℂ) (dy y / 16)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) (convex_ball _ _)
      (mem_ball_zero_iff.mpr hg₀) (mem_ball_zero_iff.mpr hg)
    · have hD := (DD_transport hh hκ hK₀ hF₀ (p := ((y : ℂ) * I + ζ, 0 + ν * y * I, θ))
        (hp ζ (mem_ball_zero_iff.mp hζ)) hx).2.2.1
      have h3 := HasDerivAt.comp_const_add ((y : ℂ) * I) ζ
        (hasDerivAt_dirU (F := DD (F₀ z)) hD.differentiableAt)
      exact h3.hasDerivWithinAt
    · have h3 := hp ζ (mem_ball_zero_iff.mp hζ)
      refine (H.dD₀_le z hz _ h3 _ θ hθ).trans ?_
      have h4 := (hδ _ h3).2
      gcongr
  have h3 : A / (4 * h ^ 2) * ‖g - g₀‖ ≤ A ^ 2 * Cb * (s + √h) / h := by
    have hsn := Real.sqrt_nonneg h
    calc A / (4 * h ^ 2) * ‖g - g₀‖
        ≤ A / (4 * h ^ 2) * (Cb * h * (A * s + 2 * A * √h)) := by gcongr
      _ ≤ A / (4 * h ^ 2) * (Cb * h * (4 * A * (s + √h))) := by
          gcongr
          nlinarith [mul_nonneg hA.le hs, mul_nonneg hA.le hsn]
      _ = A ^ 2 * Cb * (s + √h) / h := by
          field_simp
  have e : (A + A ^ 2 * Cb) * (s + √h) / h
      = A * (s + √h) / h + A ^ 2 * Cb * (s + √h) / h := by ring
  have h4 := norm_add_le (DD (F z) ((y : ℂ) * I + g, 0 + ν * y * I, θ)
      - DD (F₀ z) ((y : ℂ) * I + g, 0 + ν * y * I, θ))
    (DD (F₀ z) ((y : ℂ) * I + g, 0 + ν * y * I, θ)
      - DD (F₀ z) ((y : ℂ) * I + g₀, 0 + ν * y * I, θ))
  rw [sub_add_sub_cancel] at h4
  rw [e]
  linarith

/-- The difference of the fields of the two cylinders. -/
theorem s6_field_sub {A κ s h ν : ℝ} {F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ} (hA : 0 < A) (hh : 0 < h)
    (hκ : 1 ≤ κ) (H : CylInput A κ s h ν F F₀) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {y : ℝ}
    (hy : |y| ≤ Yk κ h) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (dy y / 16)) {θ : ℂ}
    (hθ : θ ∈ strip (1 / 2)) :
    ‖fieldOf (F z) ν 0 y ζ θ - fieldOf (F₀ z) ν 0 y ζ θ‖
      ≤ h * (A * s + 2 * A * (h / dy y)) := by
  obtain ⟨h1, h2, h3⟩ := s6_point_mem hh hκ hy (mem_ball_zero_iff.mp hζ)
  have h4 : 0 < dy y := by nlinarith
  have hy2 : |y| ≤ 2 := by
    have h1 : Yk κ h = aSing - 3 * κ * h := rfl
    have := aSing_lt_two
    have : 0 < κ * h := by positivity
    linarith
  have hxn : ‖(0 + ν * y * I : ℂ)‖ ≤ 2 * |ν| := by
    rw [zero_add, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg ν)
  refine (H.cmpE z hz _ h1 _ θ hxn hθ).trans ?_
  have h5 : h / dltU ((y : ℂ) * I + ζ) ≤ 2 * (h / dy y) := by
    rw [show 2 * (h / dy y) = h / (1 / 2 * dy y) by field_simp]
    exact div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)
  calc A * h * (s + h / dltU ((y : ℂ) * I + ζ)) ≤ A * h * (s + 2 * (h / dy y)) := by gcongr
    _ = h * (A * s + 2 * A * (h / dy y)) := by ring

/-- The wave equation of `𝒟` on the cylinder `gC` of one solution, if `|g| ≤ r < 3κh/16`; the bound
is `|𝒟| ≤ A/h²`. -/
theorem s6_wave_gC {A κ h ν B B' r : ℝ} {K : ℂ × ℂ → ℂ} {F : ℂ × ℂ × ℂ → ℂ} {b : ℂ}
    (hA : 0 < A) (hh : 0 < h) (hκ : 1 ≤ κ) (hh1 : √h ≤ 1 / 4) (hA1 : 2 * A * √h ≤ 1)
    (hν : |ν| ≤ A * h) (hb : ‖b‖ ≤ √h) (hK : ∀ α, K (-α) = K α)
    (hF : Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F)
    (hper : ∀ u x θ, F (u, x, θ + 2 * π) = F (u, x, θ))
    (hg : IsCyl r h (Yk κ h) (fieldOf F ν b) (gC F κ h ν b)) (hr : r < 3 * κ * h / 16)
    (hD : ∀ u ∈ NR κ h, ∀ x θ : ℂ, ‖x‖ ≤ 2 * √h → θ ∈ strip (1 / 2) →
      ‖DD F (u, x, θ)‖ ≤ A / dltU u ^ 2) :
    S6Wave h (Yk κ h) (A / h ^ 2) (pull F κ h ν b) := by
  have h3κ : 0 < κ * h := by positivity
  have hya : ∀ y : ℝ, |y| ≤ Yk κ h → |y| ≤ aSing := fun y hy => by
    have : Yk κ h = aSing - 3 * κ * h := rfl
    linarith
  have hang := fun (y : ℝ) (hy : |y| ≤ Yk κ h) => s6_angle_mem hh hh1 hA1 hν hb (hya y hy)
  refine s6_wave (g := gC F κ h ν b) hh hκ hK hF hper hg hr (fun y hy => (hang y hy).2)
    fun y hy u hu θ hθ => ?_
  refine (hD u hu _ θ (hang y hy).1 hθ).trans ?_
  have h1 : 2 * κ * h ≤ dltU u := hu.1
  have h2 : h ≤ dltU u := by nlinarith
  gcongr

/-- **The facts about `𝒟` on the cylinders** from the input and the theorems on cylinders. -/
theorem s6_facts {A : ℝ} (hA : 0 < A) :
    ∃ κ₁ C : ℝ, 1 ≤ κ₁ ∧ 0 < C ∧ ∀ κ : ℝ, κ₁ ≤ κ → ∀ h : ℝ, 0 < h →
      h < min (min (1 / 16) (1 / (4 * A ^ 2))) (1 / (8 * κ)) → ∀ ν s : ℝ, |ν| ≤ A * h → 0 ≤ s →
        ∀ F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ, CylInput A κ s h ν F F₀ → S6Facts A κ h ν s C F F₀ := by
  obtain ⟨κa, Ca, hκa, hCa, hprops⟩ := cylSol_props (A := 2 * A) (by positivity)
  obtain ⟨κb, Cb, hκb, hCb, hstab⟩ := cylSol_stab (A := 2 * A) (by positivity)
  obtain ⟨κc, hκc, hpi⟩ := cylSol_pi (A := 2 * A) (by positivity)
  obtain ⟨κd, hκd, hparam⟩ := cylSol_param (A := 2 * A) (by positivity)
  refine ⟨max (max κa κb) (max κc κd), A + A ^ 2 * Cb,
    hκa.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, ?_⟩
  intro κ hκ₁ h hh hhs ν s hν hs F F₀ H
  have ka : κa ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ₁
  have kb : κb ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ₁
  have kc : κc ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ₁
  have kd : κd ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ₁
  have hκ : 1 ≤ κ := hκa.trans ka
  have hκ0 : 0 < κ * h := by positivity
  obtain ⟨hh1, hA1⟩ := s6_small hA (hhs.trans_le (min_le_left _ _))
  have hh2 : h ≤ 1 := by
    have h1 := hhs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h8 : 8 * κ * h < 1 := by
    have h1 := hhs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have h3 : 3 * κ * h ≤ 1 := by linarith
  have hs0 : ‖(0 : ℂ)‖ ≤ √h := by rw [norm_zero]; exact Real.sqrt_nonneg _
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hY0 : |(0 : ℝ)| ≤ Yk κ h := by
    have h1 : Yk κ h = aSing - 3 * κ * h := rfl
    have := one_le_aSing
    rw [abs_zero]
    linarith
  have hya : ∀ y : ℝ, |y| ≤ Yk κ h → |y| ≤ aSing := fun y hy => by
    have : Yk κ h = aSing - 3 * κ * h := rfl
    linarith
  -- the fields of the cylinders
  have hf : ∀ z ∈ ball (0 : ℂ) 1, ∀ b : ℂ, ‖b‖ ≤ √h →
      CylField (2 * A) (Yk κ h) h (fieldOf (F z) ν b) := by
    intro z hz b hb
    obtain ⟨K, B, B', hK, hF⟩ := H.sol z hz
    exact s6_cylField hA hh hκ hh1 hA1 hν hK hF (H.per z) (H.E_le z hz) (H.E_mean z hz) hb
  have hf₀ : ∀ z ∈ ball (0 : ℂ) 1, ∀ b : ℂ, ‖b‖ ≤ √h →
      CylField (2 * A) (Yk κ h) h (fieldOf (F₀ z) ν b) := by
    intro z hz b hb
    obtain ⟨K, B, B', hK, hF⟩ := H.sol₀ z hz
    exact s6_cylField hA hh hκ hh1 hA1 hν hK hF (H.per₀ z)
      (fun u hu x θ _ hθ => H.E₀_le z hz u hu x θ hθ) (fun u hu x _ => H.E₀_mean z hz u hu x) hb
  -- the cylinders
  have hc : ∀ 𝓔 : ℝ → ℂ → ℂ → ℂ, CylField (2 * A) (Yk κ h) h 𝓔 →
      IsCyl (Ca * h) h (Yk κ h) 𝓔 (cylSol h (Yk κ h) 𝓔) ∧ Ca * h < 3 * κ * h / 16 := by
    intro 𝓔 h𝓔
    obtain ⟨h1, h2, -⟩ := hprops (3 * κ) h (by linarith) hh hh2 h3 𝓔 h𝓔
    exact ⟨h1, by linarith⟩
  have hgb : ∀ 𝓔 : ℝ → ℂ → ℂ → ℂ, CylField (2 * A) (Yk κ h) h 𝓔 → ∀ y : ℝ, |y| ≤ Yk κ h →
      ∀ θ ∈ strip (1 / 2), ‖cylSol h (Yk κ h) 𝓔 y θ‖ < dy y / 16 := by
    intro 𝓔 h𝓔 y hy θ hθ
    obtain ⟨h1, h2⟩ := hc 𝓔 h𝓔
    have h4 : Yk κ h = aSing - 3 * κ * h := rfl
    have h5 : dy y = aSing - |y| := rfl
    have h6 := h1.bound y hy θ hθ
    rw [h5]
    linarith
  have hang : ∀ b : ℂ, ‖b‖ ≤ √h → ∀ y : ℝ, |y| ≤ Yk κ h → ∀ θ ∈ strip (1 / 2),
      ((b + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1 := fun b hb y hy =>
    (s6_angle_mem hh hh1 hA1 hν hb (hya y hy)).2
  have hw : ∀ z ∈ ball (0 : ℂ) 1, ∀ b : ℂ, ‖b‖ ≤ √h →
      S6Wave h (Yk κ h) (A / h ^ 2) (pull (F z) κ h ν b) := by
    intro z hz b hb
    obtain ⟨K, B, B', hK, hF⟩ := H.sol z hz
    obtain ⟨h1, h2⟩ := hc _ (hf z hz b hb)
    exact s6_wave_gC hA hh hκ hh1 hA1 hν hb hK hF (H.per z) h1 h2 (H.D_le z hz)
  have hw₀ : ∀ z ∈ ball (0 : ℂ) 1, S6Wave h (Yk κ h) (A / h ^ 2) (pull (F₀ z) κ h ν 0) := by
    intro z hz
    obtain ⟨K, B, B', hK, hF⟩ := H.sol₀ z hz
    obtain ⟨h1, h2⟩ := hc _ (hf₀ z hz 0 hs0)
    exact s6_wave_gC hA hh hκ hh1 hA1 hν hs0 hK hF (H.per₀ z) h1 h2
      fun u hu x θ _ hθ => H.D₀_le z hz u hu x θ hθ
  refine ⟨hw, hw₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- holomorphy in `z`
    refine s6_pull_param (F := F) (β := fun _ => 0) hh hκ isOpen_ball (by fun_prop)
      (fun _ _ => hang 0 hs0) (fun w hw p hp hp' => (s6_joint hh hκ H.joint hw hp hp').1) hY0
      (fun w hw => hgb _ (hf w hw 0 hs0) 0 hY0) ?_
    exact hparam (3 * κ) h (by linarith) hh hh2 h3 (ball 0 1) isOpen_ball
      (fun w => fieldOf (F w) ν 0) (fun w hw => hf w hw 0 hs0) (fun y hy =>
        s6_field_param (F := F) (β := fun _ => 0) hh hκ (by fun_prop) (fun _ _ => hang 0 hs0)
          (fun w hw p hp hp' => (s6_joint hh hκ H.joint hw hp hp').2) hy) 0 hY0
  · refine s6_pull_param (F := F₀) (β := fun _ => 0) hh hκ isOpen_ball (by fun_prop)
      (fun _ _ => hang 0 hs0) (fun w hw p hp hp' => (s6_joint hh hκ H.joint₀ hw hp hp').1) hY0
      (fun w hw => hgb _ (hf₀ w hw 0 hs0) 0 hY0) ?_
    exact hparam (3 * κ) h (by linarith) hh hh2 h3 (ball 0 1) isOpen_ball
      (fun w => fieldOf (F₀ w) ν 0) (fun w hw => hf₀ w hw 0 hs0) (fun y hy =>
        s6_field_param (F := F₀) (β := fun _ => 0) hh hκ (by fun_prop) (fun _ _ => hang 0 hs0)
          (fun w hw p hp hp' => (s6_joint hh hκ H.joint₀ hw hp hp').2) hy) 0 hY0
  · -- holomorphy in `b`
    intro z hz
    obtain ⟨K, B, B', hK, hF⟩ := H.sol z hz
    have hbb : ∀ b ∈ ball (0 : ℂ) (√h), ‖b‖ ≤ √h := fun b hb => (mem_ball_zero_iff.mp hb).le
    have hDE := fun (p : ℂ × ℂ × ℂ) (hp : p.1 ∈ NR κ h) (hp' : p.2 ∈ polyStrip 1) =>
      (DD_transport hh hκ hK hF hp hp').2.2
    refine s6_pull_param (F := fun _ => F z) (β := fun b => b) hh hκ isOpen_ball (by fun_prop)
      (fun b hb => hang b (hbb b hb)) (fun w _ p hp hp' => s6_joint_const (hDE p hp hp').1) hY0
      (fun b hb => hgb _ (hf z hz b (hbb b hb)) 0 hY0) ?_
    exact hparam (3 * κ) h (by linarith) hh hh2 h3 (ball 0 (√h)) isOpen_ball
      (fun b => fieldOf (F z) ν b) (fun b hb => hf z hz b (hbb b hb)) (fun y hy =>
        s6_field_param (F := fun _ => F z) (β := fun b => b) hh hκ (by fun_prop)
          (fun b hb => hang b (hbb b hb))
          (fun w _ p hp hp' => s6_joint_const (hDE p hp hp').2.1) hy) 0 hY0
  · -- the period `π` for `z = 0`
    intro x
    have h1 := hpi (3 * κ) h (by linarith) hh hh2 h3 (fieldOf (F 0) ν 0) (hf 0 hz0 0 hs0)
      (fun y _ ζ _ θ _ => s6_Esym_add H.perPi _ _ _) 0 hY0 x (s6_real_mem_strip x)
    have h2 : gC (F 0) κ h ν 0 0 (x + π) = gC (F 0) κ h ν 0 0 x := h1
    unfold pull
    rw [h2]
    exact s6_DD_add H.perPi _ _ _
  · intro x
    have h1 := hpi (3 * κ) h (by linarith) hh hh2 h3 (fieldOf (F₀ 0) ν 0) (hf₀ 0 hz0 0 hs0)
      (fun y _ ζ _ θ _ => s6_Esym_add H.perPi₀ _ _ _) 0 hY0 x (s6_real_mem_strip x)
    have h2 : gC (F₀ 0) κ h ν 0 0 (x + π) = gC (F₀ 0) κ h ν 0 0 x := h1
    unfold pull
    rw [h2]
    exact s6_DD_add H.perPi₀ _ _ _
  · -- the difference at `|y| = a - 4κh`
    intro z hz y hy x
    have hy' : |y| ≤ Yk κ h := by
      have h1 : Yk κ h = aSing - 3 * κ * h := rfl
      rw [hy, h1]
      linarith
    have hxs := s6_real_mem_strip x
    have h1 := hstab (3 * κ) h (by linarith) hh hh2 h3 _ _ (hf z hz 0 hs0) (hf₀ z hz 0 hs0)
      (A * s) (2 * A) (by positivity) (by positivity)
      (fun y hy ζ hζ θ hθ => s6_field_sub hA hh hκ H hz hy hζ hθ) y hy' x hxs
    exact s6_diff hA hh hh2 hκ hs hCb H hz hy' (hgb _ (hf z hz 0 hs0) y hy' x hxs)
      (hgb _ (hf₀ z hz 0 hs0) y hy' x hxs) h1 hxs (hang 0 hs0 y hy' x hxs)

/-- **The exponentially small harmonics**: the estimates of `P(b, θ) = 𝒟(g_b(0, θ), b, θ)` at
`(0, 0)`, for the solution `F` and for the frozen solution `F₀`. -/
theorem pull_estimates {A : ℝ} (hA : 0 < A) :
    ∃ κ₁ : ℝ, 1 ≤ κ₁ ∧ ∀ κ : ℝ, κ₁ ≤ κ → ∃ (C h₁ : ℝ) (N : ℕ), 0 < C ∧ 0 < h₁ ∧
      ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν s : ℝ, |ν| ≤ A * h → 0 ≤ s → s ≤ 1 →
        ∀ F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ, CylInput A κ s h ν F F₀ → ∀ z ∈ ball (0 : ℂ) 1,
          ‖deriv (deriv fun θ => pull (F z) κ h ν 0 0 θ) 0
            - deriv (deriv fun θ => pull (F₀ z) κ h ν 0 0 θ) 0‖
            ≤ C * ‖z‖ * (s + √h) * Lh h + C * (1 / h) ^ N * Real.exp (-(2 * aSing / h)) ∧
          ‖deriv (fun b => deriv (fun θ => pull (F z) κ h ν b 0 θ) 0) 0‖
            ≤ C * (1 / h) ^ N * Real.exp (-(aSing / h)) ∧
          ‖deriv (deriv fun θ => pull (F z) κ h ν 0 0 θ) 0‖
            ≤ C * (1 / h) ^ N * Real.exp (-(aSing / h)) := by
  obtain ⟨κ₁, C₀, hκ₁, hC₀, hfacts⟩ := s6_facts hA
  refine ⟨κ₁, hκ₁, fun κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := hκ₁.trans hκ
  have hcT := s6cT_nonneg
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = 2 * C₀ * Real.exp (4 * κ) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = 2 * s6cT * A * Real.exp (8 * κ) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C, C = (s6cT + 2) * A * Real.exp (4 * κ) := ⟨_, rfl⟩
  have h1 : 0 < C₁ := by rw [hC₁]; positivity
  have h2 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have h3 : 0 < C₃ := by rw [hC₃]; positivity
  refine ⟨C₁ + C₂ + 2 * C₃, min (min (1 / 16) (1 / (4 * A ^ 2))) (1 / (8 * κ)), 3, by positivity,
    by positivity, ?_⟩
  intro h hh hhs ν s hν hs _ F F₀ H z hz
  have h8 : 8 * κ * h < 1 := by
    have h4 := hhs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    linarith
  have hκ0 : 0 < κ * h := by positivity
  have hh1 : 1 ≤ 1 / h := by
    rw [le_div_iff₀ hh]
    nlinarith
  have hpow : (1 / h) ^ 2 ≤ (1 / h) ^ 3 := pow_le_pow_right₀ hh1 (by norm_num)
  have hL : 0 ≤ Lh h := by unfold Lh; positivity
  obtain ⟨e1, e2, e3⟩ := (hfacts κ hκ h hh hhs ν s hν hs F F₀ H).estimates hA hh hκ1
    (by linarith) hz
  rw [← hC₁, ← hC₂] at e1
  rw [show 2 * (s6cT + 2) * A * Real.exp (4 * κ) = 2 * C₃ by rw [hC₃]; ring] at e2
  rw [← hC₃] at e3
  have hsq := Real.sqrt_nonneg h
  refine ⟨e1.trans (add_le_add ?_ ?_), e2.trans ?_, e3.trans ?_⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith

end Separatrix.Dynamics.Cyl
