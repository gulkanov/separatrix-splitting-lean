module

public import Separatrix.Dynamics.Periodic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Appendix A.7: the rays of the direct proof of (E1)

The direct proof of statement (E1), Section A.7 of the paper. The operator
`L = h⁻¹∂_θ + ∂_u` is inverted by integration along the rays `γ_k(u) = {u - d_k t : t ≥ 0}` with
`d₀ = 1`, `d_k = (1 - i)/√2` for `k > 0` and `d_k = (1 + i)/√2` for `k < 0`.

* `rayDir`: the directions `d_k`.
* `ray_mem_D`: a ray in a direction `d` with `|Im d| ≤ Re d` starting in `D = D^loc ∪ D^out` stays
  in `D` (if `ϱ₁ < ϱ₂`).
* `lemma_A_2`: **Lemma A.2**: `γ_k(u) ⊆ D` for `u ∈ D` and every `k`.
* `norm_exp_ray`: for `k ≠ 0`, `|e^{-ik d_k t/h}| = e^{-|k|t/(√2 h)}`.
* `norm_sub_pole_ge`: **(m3), first part**: `r(u) ≥ κh/√2` on `D^out`.
* `lemma_A_3`: **Lemma A.3** in abstract form: if the weight `m` satisfies (m1) and (m2), then
  `m(u - d_k t) ≤ C₁ m(u) e^{t/(2√2h)}` for `u ∈ D`, `k ≠ 0`, `t ≥ 0`, with an explicit `C₁`
  (helpers: the distances to the poles `±ia` along the rays, `near_pole_inv_cube`,
  `cube_le_exp`: `x³ ≤ 27(4√2)³ e^{x/(4√2)}`). The properties (m1), (m2) of the weight
  `m = |ψ₀|²(1 + |tanh u|)` are proved in `AppendixAWeight.lean` (`weight_m1_m2`).
* `lemma_A_4_item1`: **Lemma A.4, item 1** for one mode: if `|f_k| ≤ S m` along the ray and the
  weight satisfies Lemma A.3 there, then `|G[f]_k(u)| ≤ C_P (h/|k|) m(u) S`, `C_P = 2√2 C₁`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter

/-- The directions of the rays: `d₀ = 1`, `d_k = (1 - i)/√2` for `k > 0`, `(1 + i)/√2` for
`k < 0`. -/
def rayDir (k : ℤ) : ℂ :=
  if k = 0 then 1 else if 0 < k then ⟨1 / Real.sqrt 2, -(1 / Real.sqrt 2)⟩
    else ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩

theorem rayDir_good (k : ℤ) : |(rayDir k).im| ≤ (rayDir k).re := by
  unfold rayDir
  split_ifs
  · simp
  · change |-(1 / Real.sqrt 2)| ≤ 1 / Real.sqrt 2
    rw [abs_neg, abs_of_pos (by positivity)]
  · change |1 / Real.sqrt 2| ≤ 1 / Real.sqrt 2
    rw [abs_of_pos (by positivity)]

/-- A ray in a direction `d` with `|Im d| ≤ Re d`, starting in `D = D^loc ∪ D^out`, stays in `D`:
along it `Re s ± Im s` do not increase, which keeps the wedge condition of `D^out`, and once
`Re s ≤ -ϱ₂` the point is in `D^loc`. -/
theorem ray_mem_D {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) {d : ℂ} (hd : |d.im| ≤ d.re) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) {t : ℝ} (ht : 0 ≤ t) :
    u - d * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := by
  have hre : (u - d * t).re = u.re - d.re * t := by simp [Complex.mul_re]
  have him : (u - d * t).im = u.im - d.im * t := by simp [Complex.mul_im]
  have hdr : 0 ≤ d.re := (abs_nonneg _).trans hd
  obtain ⟨hdi1, hdi2⟩ := abs_le.mp hd
  have hp1 : 0 ≤ (d.re + d.im) * t := mul_nonneg (by linarith) ht
  have hp2 : 0 ≤ (d.re - d.im) * t := mul_nonneg (by linarith) ht
  have hp3 : 0 ≤ d.re * t := mul_nonneg hdr ht
  rcases hu with hmem | hmem
  · left
    have h1 : u.re < -ϱ₁ := hmem
    change (u - d * t).re < -ϱ₁
    rw [hre]
    linarith
  · have h1 : |u.im| < aSing - κ * h - u.re ∧ -ϱ₂ < u.re := hmem
    obtain ⟨h1a, h1b⟩ := abs_lt.mp h1.1
    by_cases hc : -ϱ₂ < (u - d * t).re
    · right
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hc⟩
      · rw [hre, him]
        linarith
      · rw [hre, him]
        linarith
    · left
      push Not at hc
      change (u - d * t).re < -ϱ₁
      linarith

/-- **Lemma A.2**: if `u ∈ D = D^loc ∪ D^out` (with `ϱ₁ < ϱ₂`), then the ray
`γ_k(u) = {u - d_k t : t ≥ 0}` lies in `D` for every `k`. -/
theorem lemma_A_2 {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h)
    (k : ℤ) {t : ℝ} (ht : 0 ≤ t) : u - rayDir k * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h :=
  ray_mem_D hϱ (rayDir_good k) hu ht

/-- The real part of the exponent `-ik d t/h`. -/
theorem re_ray_exponent (k : ℤ) (d : ℂ) (t h : ℝ) :
    (-(I * k * d * t / h)).re = k * d.im * t / h := by
  rw [neg_re, div_ofReal_re]
  simp only [mul_re, mul_im, I_re, I_im, intCast_re, intCast_im, ofReal_re, ofReal_im]
  ring

/-- For `k ≠ 0` the factor `e^{-ik d_k t/h}` decays: `|e^{-ik d_k t/h}| = e^{-|k|t/(√2 h)}`. -/
theorem norm_exp_ray {k : ℤ} (hk : k ≠ 0) (t h : ℝ) :
    ‖Complex.exp (-(I * k * rayDir k * t / h))‖
      = Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h))) := by
  rw [Complex.norm_exp, re_ray_exponent]
  congr 1
  unfold rayDir
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · simp only [hk, not_lt.mpr hneg.le, ↓reduceIte]
    rw [abs_of_neg (by exact_mod_cast hneg : (k : ℝ) < 0)]
    change (k : ℝ) * (1 / Real.sqrt 2) * t / h = -(-(k : ℝ) * t / (Real.sqrt 2 * h))
    ring
  · simp only [hk, hpos, ↓reduceIte]
    rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < k)]
    change (k : ℝ) * -(1 / Real.sqrt 2) * t / h = -((k : ℝ) * t / (Real.sqrt 2 * h))
    ring


/-! ## Lemma A.3: the weight along the rays -/

/-- `r(u) = min(|u - ia|, |u + ia|)`, the distance to the nearest of the poles `±ia`. -/
def rSing (u : ℂ) : ℝ := min ‖u - (aSing : ℂ) * I‖ ‖u + (aSing : ℂ) * I‖

theorem abs_re_add_im_le (z : ℂ) : |z.re + z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (z.re - z.im)]

theorem abs_re_sub_im_le (z : ℂ) : |z.re - z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (z.re + z.im)]

/-- **(m3), first part**: on `D^out` the distances to the poles `±ia` are at least `κh/√2`. -/
theorem norm_sub_pole_ge {u : ℂ} {ϱ₂ κ h : ℝ} (hu : u ∈ Dout ϱ₂ κ h) :
    κ * h / Real.sqrt 2 ≤ ‖u - (aSing : ℂ) * I‖ ∧ κ * h / Real.sqrt 2 ≤ ‖u + (aSing : ℂ) * I‖ := by
  have h1 : |u.im| < aSing - κ * h - u.re ∧ -ϱ₂ < u.re := hu
  obtain ⟨ha, hb⟩ := abs_lt.mp h1.1
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · have h2 := abs_re_add_im_le (u - (aSing : ℂ) * I)
    have hre : (u - (aSing : ℂ) * I).re = u.re := by simp
    have him : (u - (aSing : ℂ) * I).im = u.im - aSing := by simp
    rw [hre, him] at h2
    have h3 := neg_le_abs (u.re + (u.im - aSing))
    rw [div_le_iff₀ hs]
    linarith
  · have h2 := abs_re_sub_im_le (u + (aSing : ℂ) * I)
    have hre : (u + (aSing : ℂ) * I).re = u.re := by simp
    have him : (u + (aSing : ℂ) * I).im = u.im + aSing := by simp
    rw [hre, him] at h2
    have h3 := neg_le_abs (u.re - (u.im + aSing))
    rw [div_le_iff₀ hs]
    linarith

theorem rayDir_pos {k : ℤ} (hk : 0 < k) :
    rayDir k = ⟨1 / Real.sqrt 2, -(1 / Real.sqrt 2)⟩ := by
  unfold rayDir
  simp [hk.ne', hk]

theorem rayDir_neg {k : ℤ} (hk : k < 0) : rayDir k = ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩ := by
  unfold rayDir
  simp [hk.ne, not_lt.mpr hk.le]

theorem norm_rayDir_le (k : ℤ) : ‖rayDir k‖ ≤ 1 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have key : ‖rayDir k‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold rayDir
    split_ifs
    · simp
    · change 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + -(1 / Real.sqrt 2) * -(1 / Real.sqrt 2) ≤ 1
      field_simp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · change 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2) ≤ 1
      field_simp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  nlinarith [norm_nonneg (rayDir k)]

/-- `x³ ≤ C₂ e^{x/(4√2)}` with `C₂ = 27(4√2)³`. -/
theorem cube_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 ≤ 27 * (4 * Real.sqrt 2) ^ 3 * Real.exp (x / (4 * Real.sqrt 2)) := by
  have hc : 0 < 4 * Real.sqrt 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = x / (4 * Real.sqrt 2) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg hx hc.le
  have hxy : x = 4 * Real.sqrt 2 * y := by rw [hy]; field_simp
  have h1 : y / 3 ≤ Real.exp (y / 3) := by
    have := Real.add_one_le_exp (y / 3)
    linarith
  have h2 : (y / 3) ^ 3 ≤ Real.exp (y / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : Real.exp (y / 3) ^ 3 = Real.exp y := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h4 : y ^ 3 ≤ 27 * Real.exp y := by
    rw [h3] at h2
    nlinarith
  rw [hxy]
  calc (4 * Real.sqrt 2 * y) ^ 3 = (4 * Real.sqrt 2) ^ 3 * y ^ 3 := by ring
    _ ≤ (4 * Real.sqrt 2) ^ 3 * (27 * Real.exp y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 27 * (4 * Real.sqrt 2) ^ 3 * Real.exp y := by ring

/-- The bound of `|s - N|⁻³` along a ray approaching a pole `N`: if `|s - N| ≥ |u - N| - t` and
`|s - N| ≥ κh/√2` with `κ ≥ 1`, then `|s - N|⁻³ ≤ (8 + 2√2 C₂) e^{t/(2√2h)} |u - N|⁻³`. -/
theorem near_pole_inv_cube {A S t h κ : ℝ} (hA : 0 < A) (hh : 0 < h) (hκ : 1 ≤ κ) (ht : 0 ≤ t)
    (hS1 : A - t ≤ S) (hS2 : κ * h / Real.sqrt 2 ≤ S) :
    S⁻¹ ^ 3 ≤ (8 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
      * Real.exp (t / (2 * Real.sqrt 2 * h)) * A⁻¹ ^ 3 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhs : 0 < h / Real.sqrt 2 := div_pos hh hs
  have hS2' : h / Real.sqrt 2 ≤ S := by
    refine le_trans ?_ hS2
    rw [div_le_div_iff_of_pos_right hs]
    nlinarith
  have hS0 : 0 < S := lt_of_lt_of_le hhs hS2'
  have he : 1 ≤ Real.exp (t / (2 * Real.sqrt 2 * h)) := Real.one_le_exp (by positivity)
  set C₂ := 27 * (4 * Real.sqrt 2) ^ 3 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hAi : 0 < A⁻¹ ^ 3 := by positivity
  rcases le_or_gt t (A / 2) with hta | hta
  · -- `|s - N| ≥ A/2`
    have hSA : A / 2 ≤ S := by linarith
    have h1 : S⁻¹ ≤ 2 * A⁻¹ := by
      rw [inv_le_comm₀ hS0 (by positivity)]
      calc (2 * A⁻¹)⁻¹ = A / 2 := by field_simp
        _ ≤ S := hSA
    have h2 : S⁻¹ ^ 3 ≤ 8 * A⁻¹ ^ 3 := by
      calc S⁻¹ ^ 3 ≤ (2 * A⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = 8 * A⁻¹ ^ 3 := by ring
    have h3 : 8 * A⁻¹ ^ 3 ≤ (8 + 2 * Real.sqrt 2 * C₂) * Real.exp (t / (2 * Real.sqrt 2 * h))
        * A⁻¹ ^ 3 := by
      have h4 : (8 : ℝ) ≤ (8 + 2 * Real.sqrt 2 * C₂) * Real.exp (t / (2 * Real.sqrt 2 * h)) := by
        have : 0 ≤ 2 * Real.sqrt 2 * C₂ := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right h4 hAi.le
    linarith
  · -- `|s - N| ≥ h/√2` and `A < 2t`
    have h1 : S⁻¹ ≤ Real.sqrt 2 / h := by
      rw [inv_le_comm₀ hS0 (by positivity)]
      calc (Real.sqrt 2 / h)⁻¹ = h / Real.sqrt 2 := by rw [inv_div]
        _ ≤ S := hS2'
    have h2 : S⁻¹ ^ 3 ≤ (Real.sqrt 2 / h) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hx := cube_le_exp (x := A / h) (by positivity)
    have hexp : Real.exp (A / h / (4 * Real.sqrt 2)) ≤ Real.exp (t / (2 * Real.sqrt 2 * h)) := by
      apply Real.exp_le_exp.mpr
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < 2 * Real.sqrt 2 * h := by positivity
      have := mul_lt_mul_of_pos_right (show A < 2 * t by linarith) hpos
      nlinarith
    have h5 : (Real.sqrt 2 / h) ^ 3 = 2 * Real.sqrt 2 * (A / h) ^ 3 * A⁻¹ ^ 3 := by
      have hA0 : A ≠ 0 := hA.ne'
      have hh0 : h ≠ 0 := hh.ne'
      have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        rw [pow_succ, Real.sq_sqrt (by norm_num)]
      rw [div_pow, h3]
      field_simp
    calc S⁻¹ ^ 3 ≤ (Real.sqrt 2 / h) ^ 3 := h2
      _ = 2 * Real.sqrt 2 * (A / h) ^ 3 * A⁻¹ ^ 3 := h5
      _ ≤ 2 * Real.sqrt 2 * (C₂ * Real.exp (t / (2 * Real.sqrt 2 * h))) * A⁻¹ ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ hAi.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hx.trans (mul_le_mul_of_nonneg_left hexp hC₂0)
      _ ≤ (8 + 2 * Real.sqrt 2 * C₂) * Real.exp (t / (2 * Real.sqrt 2 * h)) * A⁻¹ ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ hAi.le
          have : 0 ≤ 8 * Real.exp (t / (2 * Real.sqrt 2 * h)) := by positivity
          nlinarith


theorem sq_norm_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem inv_rSing_cube_le (z : ℂ) (h1 : 0 < ‖z - (aSing : ℂ) * I‖)
    (h2 : 0 < ‖z + (aSing : ℂ) * I‖) :
    (rSing z)⁻¹ ^ 3 ≤ ‖z - (aSing : ℂ) * I‖⁻¹ ^ 3 + ‖z + (aSing : ℂ) * I‖⁻¹ ^ 3 := by
  have h1' : 0 ≤ ‖z - (aSing : ℂ) * I‖⁻¹ ^ 3 := by positivity
  have h2' : 0 ≤ ‖z + (aSing : ℂ) * I‖⁻¹ ^ 3 := by positivity
  unfold rSing
  rcases min_choice ‖z - (aSing : ℂ) * I‖ ‖z + (aSing : ℂ) * I‖ with h | h
  · rw [h]
    linarith
  · rw [h]
    linarith

theorem inv_cube_le_rSing (z : ℂ) (h1 : 0 < ‖z - (aSing : ℂ) * I‖)
    (h2 : 0 < ‖z + (aSing : ℂ) * I‖) :
    ‖z - (aSing : ℂ) * I‖⁻¹ ^ 3 ≤ (rSing z)⁻¹ ^ 3 ∧
      ‖z + (aSing : ℂ) * I‖⁻¹ ^ 3 ≤ (rSing z)⁻¹ ^ 3 := by
  have hr : 0 < rSing z := lt_min h1 h2
  constructor
  · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (min_le_left _ _)) 3
  · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (min_le_right _ _)) 3

/-- The last step of Lemma A.3 with abbreviations: `X ≤ C'ER + R`, `E ≥ 1` give
`max(1, X) ≤ (C' + 2) E max(1, R)`. -/
theorem max_bound_aux {X R C' E : ℝ} (hC' : 0 ≤ C') (hE : 1 ≤ E)
    (hX : X ≤ C' * E * R + R) : max 1 X ≤ (C' + 2) * E * max 1 R := by
  have hM1 : 1 ≤ max 1 R := le_max_left _ _
  have hMR : R ≤ max 1 R := le_max_right _ _
  have hEM : 1 ≤ E * max 1 R := by nlinarith
  have h1 : C' * E * R ≤ C' * (E * max 1 R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMR (by linarith)) hC'
  have h2 : R ≤ E * max 1 R := by nlinarith
  apply max_le
  · nlinarith
  · nlinarith

/-- **Lemma A.3**, in abstract form: let the weight `m` satisfy the properties (m1) and (m2) of
Section A.7 (`m ≤ M₁ max(1, r⁻³)` on `D` and `m ≤ M₁ e^{2 Re}` for `Re ≤ -ϱ₁`;
`m ≥ μ₁ max(1, r⁻³)` on `D^out` and `m ≥ μ₁ e^{2 Re}` for `Re ≤ -ϱ₁`), with `κ ≥ 1`, `h > 0`,
`ϱ₁ < ϱ₂`. Then for `u ∈ D`, `k ≠ 0`, `t ≥ 0`: `m(u - d_k t) ≤ C₁ m(u) e^{t/(2√2h)}` with
`C₁ = (M₁/μ₁)(10 + 2√2 C₂)`, `C₂ = 27(4√2)³`. The distance to the pole the ray moves away from
does not decrease (this sharpens the paper's `|s + ia| ≥ min(|u + ia|, ϱ₁)`). -/
theorem lemma_A_3 {m : ℂ → ℝ} {ϱ₁ ϱ₂ κ h M₁ μ₁ : ℝ} (hϱ : ϱ₁ < ϱ₂) (hh : 0 < h) (hκ : 1 ≤ κ)
    (hμ : 0 < μ₁) (hM : 0 ≤ M₁)
    (hm1 : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, m s ≤ M₁ * max 1 ((rSing s)⁻¹ ^ 3))
    (hm1' : ∀ s : ℂ, s.re ≤ -ϱ₁ → m s ≤ M₁ * Real.exp (2 * s.re))
    (hm2 : ∀ u ∈ Dout ϱ₂ κ h, μ₁ * max 1 ((rSing u)⁻¹ ^ 3) ≤ m u)
    (hm2' : ∀ u : ℂ, u.re ≤ -ϱ₁ → μ₁ * Real.exp (2 * u.re) ≤ m u)
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) {k : ℤ} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    m (u - rayDir k * t) ≤ M₁ / μ₁ * (10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
      * m u * Real.exp (t / (2 * Real.sqrt 2 * h)) := by
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hC₂0 : 0 ≤ 27 * (4 * Real.sqrt 2) ^ 3 := by positivity
  have hE1 : 1 ≤ Real.exp (t / (2 * Real.sqrt 2 * h)) := Real.one_le_exp (by positivity)
  have hEC : 1 ≤ (10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
      * Real.exp (t / (2 * Real.sqrt 2 * h)) := by
    have : 0 ≤ 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3) := by positivity
    nlinarith
  have hsre : (u - rayDir k * t).re = u.re - (rayDir k).re * t := by simp [Complex.mul_re]
  have hsim : (u - rayDir k * t).im = u.im - (rayDir k).im * t := by simp [Complex.mul_im]
  have hdr : 0 ≤ (rayDir k).re := (abs_nonneg _).trans (rayDir_good k)
  rcases hu with hloc | hout
  · -- `u ∈ D^loc`: the bounds `e^{2 Re}`
    have hu1 : u.re < -ϱ₁ := hloc
    have hs1 : (u - rayDir k * t).re ≤ u.re := by
      rw [hsre]
      nlinarith [mul_nonneg hdr ht]
    have h1 := hm1' (u - rayDir k * t) (by linarith)
    have h2 := hm2' u hu1.le
    have h3 : Real.exp (2 * (u - rayDir k * t).re) ≤ Real.exp (2 * u.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmu : 0 < m u := lt_of_lt_of_le (mul_pos hμ (Real.exp_pos _)) h2
    have h4 : M₁ * Real.exp (2 * u.re) ≤ M₁ / μ₁ * m u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      nlinarith [mul_le_mul_of_nonneg_left h2 hM]
    have hK : 0 ≤ M₁ / μ₁ * m u := mul_nonneg (div_nonneg hM hμ.le) hmu.le
    calc m (u - rayDir k * t) ≤ M₁ * Real.exp (2 * (u - rayDir k * t).re) := h1
      _ ≤ M₁ * Real.exp (2 * u.re) := mul_le_mul_of_nonneg_left h3 hM
      _ ≤ M₁ / μ₁ * m u := h4
      _ = M₁ / μ₁ * m u * 1 := by ring
      _ ≤ M₁ / μ₁ * m u * ((10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
          * Real.exp (t / (2 * Real.sqrt 2 * h))) := mul_le_mul_of_nonneg_left hEC hK
      _ = _ := by ring
  · -- `u ∈ D^out`: the distances to the poles `±ia`
    have hsD := lemma_A_2 hϱ (Or.inr hout) k ht
    obtain ⟨hAm, hAp⟩ := norm_sub_pole_ge hout
    have hκh : 0 < κ * h / Real.sqrt 2 := div_pos (mul_pos (by linarith) hh) hsq
    have hAm0 : 0 < ‖u - (aSing : ℂ) * I‖ := lt_of_lt_of_le hκh hAm
    have hAp0 : 0 < ‖u + (aSing : ℂ) * I‖ := lt_of_lt_of_le hκh hAp
    have hDout : |u.im| < aSing - κ * h - u.re ∧ -ϱ₂ < u.re := hout
    obtain ⟨ha, hb⟩ := abs_lt.mp hDout.1
    have hκh0 : 0 ≤ κ * h := mul_nonneg (by linarith) hh.le
    have hsu : ‖(u - rayDir k * t) - u‖ ≤ t := by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_left ht (norm_rayDir_le k)
    have hsu' : ‖u - (u - rayDir k * t)‖ ≤ t := by rw [norm_sub_rev]; exact hsu
    have hSm1 : ‖u - (aSing : ℂ) * I‖ - t ≤ ‖(u - rayDir k * t) - (aSing : ℂ) * I‖ := by
      have := norm_sub_norm_le (u - (aSing : ℂ) * I) ((u - rayDir k * t) - (aSing : ℂ) * I)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hSp1 : ‖u + (aSing : ℂ) * I‖ - t ≤ ‖(u - rayDir k * t) + (aSing : ℂ) * I‖ := by
      have := norm_sub_norm_le (u + (aSing : ℂ) * I) ((u - rayDir k * t) + (aSing : ℂ) * I)
      rw [add_sub_add_right_eq_sub] at this
      linarith
    have hmu := hm2 u hout
    have hR := inv_cube_le_rSing u hAm0 hAp0
    -- in both cases: the far pole and the near pole
    obtain ⟨hfar, hnear⟩ : ‖(u - rayDir k * t) - (aSing : ℂ) * I‖⁻¹ ^ 3
        + ‖(u - rayDir k * t) + (aSing : ℂ) * I‖⁻¹ ^ 3
        ≤ (8 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
          * Real.exp (t / (2 * Real.sqrt 2 * h)) * (rSing u)⁻¹ ^ 3 + (rSing u)⁻¹ ^ 3
        ∧ 0 < ‖(u - rayDir k * t) - (aSing : ℂ) * I‖
          ∧ 0 < ‖(u - rayDir k * t) + (aSing : ℂ) * I‖ := by
      have hc0 : 0 ≤ t / Real.sqrt 2 := div_nonneg ht hsq.le
      have hK8 : 0 ≤ (8 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
          * Real.exp (t / (2 * Real.sqrt 2 * h)) := by positivity
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · -- `k < 0`: the ray moves away from `ia` and approaches `-ia`
        have hd := rayDir_neg hneg
        have hdre : (rayDir k).re = 1 / Real.sqrt 2 := by rw [hd]
        have hdim : (rayDir k).im = 1 / Real.sqrt 2 := by rw [hd]
        have em_re : ((u - rayDir k * t) - (aSing : ℂ) * I).re = u.re - 1 / Real.sqrt 2 * t := by
          rw [Complex.sub_re, hsre, hdre]
          simp
        have em_im : ((u - rayDir k * t) - (aSing : ℂ) * I).im
            = u.im - 1 / Real.sqrt 2 * t - aSing := by
          rw [Complex.sub_im, hsim, hdim]
          simp
        have ep_re : ((u - rayDir k * t) + (aSing : ℂ) * I).re = u.re - 1 / Real.sqrt 2 * t := by
          rw [Complex.add_re, hsre, hdre]
          simp
        have ep_im : ((u - rayDir k * t) + (aSing : ℂ) * I).im
            = u.im - 1 / Real.sqrt 2 * t + aSing := by
          rw [Complex.add_im, hsim, hdim]
          simp
        have hu_re : (u - (aSing : ℂ) * I).re = u.re := by simp
        have hu_im : (u - (aSing : ℂ) * I).im = u.im - aSing := by simp
        have hfar0 : ‖u - (aSing : ℂ) * I‖ ≤ ‖(u - rayDir k * t) - (aSing : ℂ) * I‖ := by
          apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          rw [sq_norm_eq_re_im, sq_norm_eq_re_im, em_re, em_im, hu_re, hu_im]
          have : 0 ≤ 1 / Real.sqrt 2 * t * (aSing - u.re - u.im) :=
            mul_nonneg (mul_nonneg (by positivity) ht) (by linarith)
          nlinarith [sq_nonneg (1 / Real.sqrt 2 * t)]
        have hnear0 : κ * h / Real.sqrt 2 ≤ ‖(u - rayDir k * t) + (aSing : ℂ) * I‖ := by
          have h2 := abs_re_sub_im_le ((u - rayDir k * t) + (aSing : ℂ) * I)
          rw [ep_re, ep_im] at h2
          have h3 := neg_le_abs (u.re - 1 / Real.sqrt 2 * t - (u.im - 1 / Real.sqrt 2 * t + aSing))
          rw [div_le_iff₀ hsq]
          linarith
        have hSm0 : 0 < ‖(u - rayDir k * t) - (aSing : ℂ) * I‖ := lt_of_lt_of_le hAm0 hfar0
        have hSp0 : 0 < ‖(u - rayDir k * t) + (aSing : ℂ) * I‖ := lt_of_lt_of_le hκh hnear0
        have hf : ‖(u - rayDir k * t) - (aSing : ℂ) * I‖⁻¹ ^ 3 ≤ ‖u - (aSing : ℂ) * I‖⁻¹ ^ 3 :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ hAm0 hfar0) 3
        have hn := near_pole_inv_cube hAp0 hh hκ ht hSp1 hnear0
        refine ⟨?_, hSm0, hSp0⟩
        have h1 := mul_le_mul_of_nonneg_left hR.2 hK8
        linarith [hR.1]
      · -- `k > 0`: the ray moves away from `-ia` and approaches `ia`
        have hd := rayDir_pos hpos
        have hdre : (rayDir k).re = 1 / Real.sqrt 2 := by rw [hd]
        have hdim : (rayDir k).im = -(1 / Real.sqrt 2) := by rw [hd]
        have em_re : ((u - rayDir k * t) - (aSing : ℂ) * I).re = u.re - 1 / Real.sqrt 2 * t := by
          rw [Complex.sub_re, hsre, hdre]
          simp
        have em_im : ((u - rayDir k * t) - (aSing : ℂ) * I).im
            = u.im + 1 / Real.sqrt 2 * t - aSing := by
          rw [Complex.sub_im, hsim, hdim]
          simp
        have ep_re : ((u - rayDir k * t) + (aSing : ℂ) * I).re = u.re - 1 / Real.sqrt 2 * t := by
          rw [Complex.add_re, hsre, hdre]
          simp
        have ep_im : ((u - rayDir k * t) + (aSing : ℂ) * I).im
            = u.im + 1 / Real.sqrt 2 * t + aSing := by
          rw [Complex.add_im, hsim, hdim]
          simp
        have hu_re : (u + (aSing : ℂ) * I).re = u.re := by simp
        have hu_im : (u + (aSing : ℂ) * I).im = u.im + aSing := by simp
        have hfar0 : ‖u + (aSing : ℂ) * I‖ ≤ ‖(u - rayDir k * t) + (aSing : ℂ) * I‖ := by
          apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          rw [sq_norm_eq_re_im, sq_norm_eq_re_im, ep_re, ep_im, hu_re, hu_im]
          have : 0 ≤ 1 / Real.sqrt 2 * t * (u.im + aSing - u.re) :=
            mul_nonneg (mul_nonneg (by positivity) ht) (by linarith)
          nlinarith [sq_nonneg (1 / Real.sqrt 2 * t)]
        have hnear0 : κ * h / Real.sqrt 2 ≤ ‖(u - rayDir k * t) - (aSing : ℂ) * I‖ := by
          have h2 := abs_re_add_im_le ((u - rayDir k * t) - (aSing : ℂ) * I)
          rw [em_re, em_im] at h2
          have h3 := neg_le_abs (u.re - 1 / Real.sqrt 2 * t + (u.im + 1 / Real.sqrt 2 * t - aSing))
          rw [div_le_iff₀ hsq]
          linarith
        have hSp0 : 0 < ‖(u - rayDir k * t) + (aSing : ℂ) * I‖ := lt_of_lt_of_le hAp0 hfar0
        have hSm0 : 0 < ‖(u - rayDir k * t) - (aSing : ℂ) * I‖ := lt_of_lt_of_le hκh hnear0
        have hf : ‖(u - rayDir k * t) + (aSing : ℂ) * I‖⁻¹ ^ 3 ≤ ‖u + (aSing : ℂ) * I‖⁻¹ ^ 3 :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ hAp0 hfar0) 3
        have hn := near_pole_inv_cube hAm0 hh hκ ht hSm1 hnear0
        refine ⟨?_, hSm0, hSp0⟩
        have h1 := mul_le_mul_of_nonneg_left hR.1 hK8
        linarith [hR.2]
    obtain ⟨hSm0, hSp0⟩ := hnear
    have hrs := inv_rSing_cube_le (u - rayDir k * t) hSm0 hSp0
    have hm1s := hm1 (u - rayDir k * t) hsD
    have hR0 : 0 ≤ (rSing u)⁻¹ ^ 3 := by
      have : 0 < rSing u := lt_min hAm0 hAp0
      positivity
    have hmax : max 1 ((rSing (u - rayDir k * t))⁻¹ ^ 3)
        ≤ (10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
          * Real.exp (t / (2 * Real.sqrt 2 * h)) * max 1 ((rSing u)⁻¹ ^ 3) := by
      have e : (10 : ℝ) + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3)
          = (8 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3)) + 2 := by ring
      rw [e]
      exact max_bound_aux (by positivity) hE1 (hrs.trans hfar)
    have hmu0 : 0 < m u := lt_of_lt_of_le (mul_pos hμ (lt_of_lt_of_le one_pos (le_max_left _ _)))
      hmu
    calc m (u - rayDir k * t) ≤ M₁ * max 1 ((rSing (u - rayDir k * t))⁻¹ ^ 3) := hm1s
      _ ≤ M₁ * ((10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
          * Real.exp (t / (2 * Real.sqrt 2 * h)) * max 1 ((rSing u)⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left hmax hM
      _ ≤ M₁ * ((10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3))
          * Real.exp (t / (2 * Real.sqrt 2 * h)) * (m u / μ₁)) := by
          apply mul_le_mul_of_nonneg_left _ hM
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hμ]
          linarith
      _ = _ := by ring


/-- **Lemma A.4, item 1**, for one mode `k ≠ 0`: if `|f(s)| ≤ S m(s)` on the ray `γ_k(u)` and the
weight satisfies the bound of Lemma A.3 along it, then
`|G[f]_k(u)| = |d_k ∫_0^∞ e^{-ik d_k t/h} f(u - d_k t) dt| ≤ C_P (h/|k|) m(u) S` with
`C_P = 2√2 C₁` (since `|k| - 1/2 ≥ |k|/2`). -/
theorem lemma_A_4_item1 {f : ℂ → ℂ} {m : ℂ → ℝ} {u : ℂ} {k : ℤ} {h S C₁ : ℝ} (hk : k ≠ 0)
    (hh : 0 < h) (hS : 0 ≤ S) (hC₁ : 0 ≤ C₁) (hmu : 0 ≤ m u)
    (hf : ∀ t : ℝ, 0 ≤ t → ‖f (u - rayDir k * t)‖ ≤ S * m (u - rayDir k * t))
    (hA3 : ∀ t : ℝ, 0 ≤ t →
      m (u - rayDir k * t) ≤ C₁ * m u * Real.exp (t / (2 * Real.sqrt 2 * h))) :
    ‖rayDir k * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(I * k * rayDir k * t / h)) * f (u - rayDir k * t)‖
      ≤ 2 * Real.sqrt 2 * C₁ * (h / |(k : ℝ)|) * m u * S := by
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
    rw [← h2]
    exact_mod_cast h1
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (|(k : ℝ)| - 1 / 2) / (Real.sqrt 2 * h) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact div_pos (by linarith) (by positivity)
  have hK : 0 ≤ S * C₁ * m u := mul_nonneg (mul_nonneg hS hC₁) hmu
  -- the integrand is bounded by `S C₁ m(u) e^{-bt}`
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-(I * k * rayDir k * t / h)) * f (u - rayDir k * t)‖
        ≤ S * C₁ * m u * Real.exp (-b * t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [norm_mul, norm_exp_ray hk t h]
    have h1 := hf t ht0
    have h2 := hA3 t ht0
    have he : Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h)))
        * Real.exp (t / (2 * Real.sqrt 2 * h)) = Real.exp (-b * t) := by
      rw [← Real.exp_add, hb]
      congr 1
      ring
    calc Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h))) * ‖f (u - rayDir k * t)‖
        ≤ Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h)))
          * (S * (C₁ * m u * Real.exp (t / (2 * Real.sqrt 2 * h)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hS))
            (Real.exp_pos _).le
      _ = S * C₁ * m u * (Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h)))
          * Real.exp (t / (2 * Real.sqrt 2 * h))) := by ring
      _ = S * C₁ * m u * Real.exp (-b * t) := by rw [he]
  have hint : IntegrableOn (fun t : ℝ => S * C₁ * m u * Real.exp (-b * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb0) 0).const_mul _
  have hI := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
  have hval : ∫ t in Ioi (0 : ℝ), S * C₁ * m u * Real.exp (-b * t) = S * C₁ * m u * (1 / b) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hb0) 0, mul_zero,
      Real.exp_zero, neg_div_neg_eq]
  rw [hval] at hI
  have hkey : 1 / b ≤ 2 * Real.sqrt 2 * h / |(k : ℝ)| := by
    rw [hb, one_div_div, div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_left hk1 (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * h)
    nlinarith
  calc ‖rayDir k * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(I * k * rayDir k * t / h)) * f (u - rayDir k * t)‖
      ≤ 1 * ‖∫ t in Ioi (0 : ℝ),
        Complex.exp (-(I * k * rayDir k * t / h)) * f (u - rayDir k * t)‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_rayDir_le k) (norm_nonneg _)
    _ ≤ 1 * (S * C₁ * m u * (1 / b)) := by rw [one_mul, one_mul]; exact hI
    _ ≤ 1 * (S * C₁ * m u * (2 * Real.sqrt 2 * h / |(k : ℝ)|)) := by
        rw [one_mul, one_mul]
        exact mul_le_mul_of_nonneg_left hkey hK
    _ = 2 * Real.sqrt 2 * C₁ * (h / |(k : ℝ)|) * m u * S := by ring

end Separatrix.Dynamics
