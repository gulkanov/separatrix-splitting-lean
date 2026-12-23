module

public import Separatrix.Dynamics.CylHarmonicsC

/-!
# S6, fourth part: the estimates of the harmonics

* `S6Facts`: what is used about `𝒟` on the cylinders of the two solutions.
* `S6Facts.harm_sub`: the first harmonics of the difference (the Schwarz lemma in `z`).
* `S6Facts.estimates`: the estimates of `pull_estimates` with explicit constants.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The estimates from the facts about `𝒟` on the cylinders -/

/-- **What is used about `𝒟` on the cylinders of the solutions `F z`, `F₀ z`**: the equation
`-i∂_yP + h^{-1}∂_θP = 0`, holomorphy in `z` and in the slow phase `b`, the period `π` for `z = 0`,
and the difference at `|y| = a - 4κh`. -/
structure S6Facts (A κ h ν s C : ℝ) (F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ) : Prop where
  wave : ∀ z ∈ ball (0 : ℂ) 1, ∀ b : ℂ, ‖b‖ ≤ √h →
    S6Wave h (Yk κ h) (A / h ^ 2) (pull (F z) κ h ν b)
  wave₀ : ∀ z ∈ ball (0 : ℂ) 1, S6Wave h (Yk κ h) (A / h ^ 2) (pull (F₀ z) κ h ν 0)
  holo : DifferentiableOn ℂ (fun p : ℂ × ℂ => pull (F p.1) κ h ν 0 0 p.2)
    (ball (0 : ℂ) 1 ×ˢ strip (1 / 2))
  holo₀ : DifferentiableOn ℂ (fun p : ℂ × ℂ => pull (F₀ p.1) κ h ν 0 0 p.2)
    (ball (0 : ℂ) 1 ×ˢ strip (1 / 2))
  holob : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (fun p : ℂ × ℂ => pull (F z) κ h ν p.1 0 p.2)
    (ball (0 : ℂ) (√h) ×ˢ strip (1 / 2))
  perPi : ∀ x : ℝ, pull (F 0) κ h ν 0 0 (x + π) = pull (F 0) κ h ν 0 0 x
  perPi₀ : ∀ x : ℝ, pull (F₀ 0) κ h ν 0 0 (x + π) = pull (F₀ 0) κ h ν 0 0 x
  diff : ∀ z ∈ ball (0 : ℂ) 1, ∀ y : ℝ, |y| = aSing - 4 * κ * h → ∀ x : ℝ,
    ‖pull (F z) κ h ν 0 y x - pull (F₀ z) κ h ν 0 y x‖ ≤ C * (s + √h) / h

/-- The odd harmonics of a function of period `π` vanish. -/
theorem s6_fcoeff_odd {P : ℂ → ℂ} (h2 : ∀ x : ℝ, P ((x : ℂ) + 2 * π) = P x)
    (h1 : ∀ x : ℝ, P ((x : ℂ) + π) = P x) {k : ℤ} (hk : Odd k) : fcoeff P k = 0 := by
  have h3 := fcoeff_add_pi h2 k
  have h4 : fcoeff (fun w => P (w + π)) k = fcoeff P k := by
    unfold fcoeff
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by simp only [h1]
  rw [h4, hk.neg_one_zpow] at h3
  linear_combination h3 / 2

/-- **The derivatives at `θ = 0` of a wave**: `P'(0)` and `P''(0)` are `O(M e^{-D})`, and
`P''(0) = -(d_1 + d_{-1}) + O(M e^{-2D})`, `D = Y'/h`. -/
theorem s6_wave_derivs {h Y M Y' : ℝ} {P : ℝ → ℂ → ℂ} (H : S6Wave h Y M P) (hh : 0 < h)
    (hY' : 0 < Y') (hYY : Y' < Y) :
    ‖deriv (deriv (P 0)) 0 + fcoeff (P 0) 1 + fcoeff (P 0) (-1)‖
        ≤ s6cT * M * Real.exp (-(2 * (Y' / h))) ∧
      ‖deriv (P 0) 0‖ ≤ (s6cT + 2) * M * Real.exp (-(Y' / h)) ∧
      ‖deriv (deriv (P 0)) 0‖ ≤ (s6cT + 2) * M * Real.exp (-(Y' / h)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-Y) Y := ⟨by linarith, by linarith⟩
  have hD : 0 ≤ Y' / h := by positivity
  have hM : 0 ≤ M := (norm_nonneg _).trans (H.bdd 0 h0 0 (by simpa using s6_real_mem_strip 0))
  have hcT := s6cT_nonneg
  obtain ⟨h1, h2⟩ := s6_tail (H.holo 0 h0) (H.per 0 h0) (H.bdd 0 h0)
    (fun k _ => H.bound hh k hY' hYY) hD hM
  have h3 : ∀ k : ℤ, |(k : ℝ)| = 1 → ‖fcoeff (P 0) k‖ ≤ M * Real.exp (-(Y' / h)) := by
    intro k hk
    refine (H.bound hh k hY' hYY).trans ?_
    rw [hk, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by norm_num))
  have h4 := h3 1 (by norm_num)
  have h5 := h3 (-1) (by norm_num)
  have h6 : Real.exp (-(2 * (Y' / h))) ≤ Real.exp (-(Y' / h)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h7 : s6cT * M * Real.exp (-(2 * (Y' / h))) ≤ s6cT * M * Real.exp (-(Y' / h)) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  refine ⟨h1, ?_, ?_⟩
  · have e : deriv (P 0) 0 = (deriv (P 0) 0 - I * fcoeff (P 0) 1 + I * fcoeff (P 0) (-1))
        + (I * fcoeff (P 0) 1 - I * fcoeff (P 0) (-1)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h8 : ‖I * fcoeff (P 0) 1 - I * fcoeff (P 0) (-1)‖
        ≤ ‖fcoeff (P 0) 1‖ + ‖fcoeff (P 0) (-1)‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    linarith
  · have e : deriv (deriv (P 0)) 0
        = (deriv (deriv (P 0)) 0 + fcoeff (P 0) 1 + fcoeff (P 0) (-1))
          - (fcoeff (P 0) 1 + fcoeff (P 0) (-1)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h8 := norm_add_le (fcoeff (P 0) 1) (fcoeff (P 0) (-1))
    linarith

section

variable {A κ h ν s C : ℝ} {F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ}

/-- **The first harmonics of the difference**: `|d_{±1}(z) - d⁰_{±1}(z)| ≤ C|z|(s + √h)L_h`
(the Schwarz lemma). -/
theorem S6Facts.harm_sub (H : S6Facts A κ h ν s C F F₀) (hh : 0 < h) (hκ : 1 ≤ κ)
    (hκh : 4 * κ * h < 1) {k : ℤ} (hk : |(k : ℝ)| = 1) (hko : Odd k) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fcoeff (pull (F z) κ h ν 0 0) k - fcoeff (pull (F₀ z) κ h ν 0 0) k‖
      ≤ C * Real.exp (4 * κ) * ‖z‖ * (s + √h) * Lh h := by
  have ha1 := one_le_aSing
  have hs0 : ‖(0 : ℂ)‖ ≤ √h := by rw [norm_zero]; exact Real.sqrt_nonneg _
  have hκ0 : 0 < κ * h := by positivity
  have hY' : 0 < aSing - 4 * κ * h := by linarith
  have hYY : aSing - 4 * κ * h < Yk κ h := by
    unfold Yk
    linarith
  have h0Y : (0 : ℝ) ∈ Ioo (-(Yk κ h)) (Yk κ h) := ⟨by linarith, by linarith⟩
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd1 := s6_fcoeff_param isOpen_ball (f := fun z θ => pull (F z) κ h ν 0 0 θ) H.holo
    (B := A / h ^ 2) (fun w hw x => (H.wave w hw 0 hs0).bdd 0 h0Y x (s6_real_mem_strip x)) k
  have hd2 := s6_fcoeff_param isOpen_ball (f := fun z θ => pull (F₀ z) κ h ν 0 0 θ) H.holo₀
    (B := A / h ^ 2) (fun w hw x => (H.wave₀ w hw).bdd 0 h0Y x (s6_real_mem_strip x)) k
  have h1 := s6_schwarz (M := C * (s + √h) / h
      * Real.exp (-(|(k : ℝ)| * ((aSing - 4 * κ * h) / h)))) (hd1.fun_sub hd2) (by
    rw [s6_fcoeff_odd (fun x => (H.wave 0 hz0 0 hs0).per 0 h0Y x (s6_real_mem_strip x)) H.perPi hko,
      s6_fcoeff_odd (fun x => (H.wave₀ 0 hz0).per 0 h0Y x (s6_real_mem_strip x)) H.perPi₀ hko,
      sub_zero]) (fun w hw => (H.wave w hw 0 hs0).sub (H.wave₀ w hw) hh k hY' hYY (H.diff w hw)) hz
  refine h1.trans (le_of_eq ?_)
  have e : Real.exp (-(|(k : ℝ)| * ((aSing - 4 * κ * h) / h)))
      = Real.exp (4 * κ) * Real.exp (-(aSing / h)) := by
    rw [hk, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e]
  unfold Lh
  field_simp

/-- **The estimates of `pull_estimates` with explicit constants.** -/
theorem S6Facts.estimates (H : S6Facts A κ h ν s C F F₀) (hA : 0 < A) (hh : 0 < h) (hκ : 1 ≤ κ)
    (hκh : 4 * κ * h < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (deriv fun θ => pull (F z) κ h ν 0 0 θ) 0
        - deriv (deriv fun θ => pull (F₀ z) κ h ν 0 0 θ) 0‖
        ≤ 2 * C * Real.exp (4 * κ) * ‖z‖ * (s + √h) * Lh h
          + 2 * s6cT * A * Real.exp (8 * κ) * (1 / h) ^ 2 * Real.exp (-(2 * aSing / h)) ∧
      ‖deriv (fun b => deriv (fun θ => pull (F z) κ h ν b 0 θ) 0) 0‖
        ≤ 2 * (s6cT + 2) * A * Real.exp (4 * κ) * (1 / h) ^ 3 * Real.exp (-(aSing / h)) ∧
      ‖deriv (deriv fun θ => pull (F z) κ h ν 0 0 θ) 0‖
        ≤ (s6cT + 2) * A * Real.exp (4 * κ) * (1 / h) ^ 2 * Real.exp (-(aSing / h)) := by
  have ha1 := one_le_aSing
  have hsq : 0 < √h := Real.sqrt_pos.mpr hh
  have hs0 : ‖(0 : ℂ)‖ ≤ √h := by rw [norm_zero]; exact hsq.le
  have hcT := s6cT_nonneg
  have hκ0 : 0 < κ * h := by positivity
  have hh1 : h ≤ 1 := by nlinarith
  have hY' : 0 < aSing - 4 * κ * h := by linarith
  have hYY : aSing - 4 * κ * h < Yk κ h := by
    unfold Yk
    linarith
  have e1 : Real.exp (-((aSing - 4 * κ * h) / h)) = Real.exp (4 * κ) * Real.exp (-(aSing / h)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-(2 * ((aSing - 4 * κ * h) / h)))
      = Real.exp (8 * κ) * Real.exp (-(2 * aSing / h)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  obtain ⟨p1, p2, p3⟩ := s6_wave_derivs (H.wave z hz 0 hs0) hh hY' hYY
  obtain ⟨q1, -, -⟩ := s6_wave_derivs (H.wave₀ z hz) hh hY' hYY
  refine ⟨?_, ?_, ?_⟩
  · have h1 := H.harm_sub hh hκ hκh (k := 1) (by norm_num) (by decide) hz
    have h2 := H.harm_sub hh hκ hκh (k := -1) (by norm_num) (by decide) hz
    rw [e2] at p1 q1
    change ‖deriv (deriv (pull (F z) κ h ν 0 0)) 0 - deriv (deriv (pull (F₀ z) κ h ν 0 0)) 0‖ ≤ _
    obtain ⟨X, hX⟩ : ∃ X, X = deriv (deriv (pull (F z) κ h ν 0 0)) 0 := ⟨_, rfl⟩
    obtain ⟨X₀, hX₀⟩ : ∃ X, X = deriv (deriv (pull (F₀ z) κ h ν 0 0)) 0 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fcoeff (pull (F z) κ h ν 0 0) := ⟨_, rfl⟩
    obtain ⟨c₀, hc₀⟩ : ∃ c : ℤ → ℂ, c = fcoeff (pull (F₀ z) κ h ν 0 0) := ⟨_, rfl⟩
    rw [← hX, ← hc] at p1
    rw [← hX₀, ← hc₀] at q1
    rw [← hc, ← hc₀] at h1 h2
    rw [← hX, ← hX₀]
    have e : X - X₀ = ((X + c 1 + c (-1)) - (X₀ + c₀ 1 + c₀ (-1)))
        - ((c 1 - c₀ 1) + (c (-1) - c₀ (-1))) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_sub_le (X + c 1 + c (-1)) (X₀ + c₀ 1 + c₀ (-1))
    have h4 := norm_add_le (c 1 - c₀ 1) (c (-1) - c₀ (-1))
    have h5 : s6cT * (A / h ^ 2) * (Real.exp (8 * κ) * Real.exp (-(2 * aSing / h)))
        = s6cT * A * Real.exp (8 * κ) * (1 / h) ^ 2 * Real.exp (-(2 * aSing / h)) := by
      field_simp
    rw [h5] at p1 q1
    linarith
  · -- Cauchy's estimate in `b`
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun b => deriv (fun θ => pull (F z) κ h ν b 0 θ) 0 := ⟨_, rfl⟩
    have hQd : DifferentiableOn ℂ Q (ball 0 (√h)) := by
      rw [hQ]
      exact s6_deriv_param isOpen_ball (f := fun b θ => pull (F z) κ h ν b 0 θ) (H.holob z hz)
    have hQb : ∀ b : ℂ, ‖b‖ ≤ √h →
        ‖Q b‖ ≤ (s6cT + 2) * (A / h ^ 2) * (Real.exp (4 * κ) * Real.exp (-(aSing / h))) := by
      intro b hb
      rw [hQ, ← e1]
      exact (s6_wave_derivs (H.wave z hz b hb) hh hY' hYY).2.1
    have hsub : closedBall (0 : ℂ) (√h / 2) ⊆ ball 0 (√h) :=
      closedBall_subset_ball (by linarith)
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < √h / 2)
      (hQd.diffContOnCl_ball hsub) (fun b hb => hQb b (by
        have := mem_sphere_zero_iff_norm.mp hb
        linarith))
    rw [← hQ]
    refine h1.trans ?_
    have h2 : h ≤ √h := by
      have h3 := Real.mul_self_sqrt hh.le
      have h4 : √h ≤ 1 := Real.sqrt_le_one.mpr hh1
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h5 : (s6cT + 2) * (A / h ^ 2) * (Real.exp (4 * κ) * Real.exp (-(aSing / h)))
        = 2 * (s6cT + 2) * A * Real.exp (4 * κ) * (1 / h) ^ 3 * Real.exp (-(aSing / h))
          * (h / 2) := by
      field_simp
    rw [h5]
    gcongr
  · rw [e1] at p3
    refine p3.trans (le_of_eq ?_)
    field_simp

end

end Separatrix.Dynamics.Cyl
