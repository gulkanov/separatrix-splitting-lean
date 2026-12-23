module

public import Separatrix.Dynamics.CylHessianA
public import Separatrix.Dynamics.CylHessianB

/-!
# S7. The determinant through the harmonics on a cylinder

`F = det ∂²_α 𝒟(0, 0)` for the solution with two angles is expressed through the entry `𝒟_xx` and
the second derivatives of `P(b, θ) = 𝒟(g_b(0, θ), b, θ)`, which are exponentially small. The entry
`𝒟⁰_θθ` of the frozen solution is expressed in the same way through `P⁰_θθ`.

* `s7_det_one`: the identities for the determinant of one solution.
* `s7_frozen_entries`: for the frozen solution `𝒟⁰_xx = 𝒟⁰_xθ = 0`.
* `s7_num`: the numerical part, with `q = (j₂⁰/j₂)²`.
* **`det_of_cylInput`**: `F = q 𝒟_xx 𝒟⁰_θθ + (error)`, `q = 1 + O(s + √h)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `P(b, θ) = 𝒟(g_b(0, θ), b, θ)` on the section `y = 0`. -/
theorem s7_pull_zero (F : ℂ × ℂ × ℂ → ℂ) (κ h ν : ℝ) (b θ : ℂ) :
    pull F κ h ν b 0 θ = DD F (gC F κ h ν b 0 θ, b, θ) := by
  unfold pull
  simp

/-- A neighbourhood of `u = 0` lies in `NR κ h`. -/
theorem s7_eventually_NR {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hκh : 3 * κ * h ≤ 1) :
    ∀ᶠ p in 𝓝 (0 : ℂ × ℂ × ℂ), p.1 ∈ NR κ h ∧ p.2 ∈ polyStrip 1 := by
  have h0 : |(0 : ℝ)| ≤ Yk κ h := by
    unfold Yk
    rw [abs_zero]
    linarith [one_le_aSing]
  have h1 : 0 < dy 0 / 16 := by
    unfold dy
    rw [abs_zero]
    linarith [one_le_aSing]
  have h2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ × ℂ), p.1 ∈ ball (0 : ℂ) (dy 0 / 16) :=
    (continuous_fst.tendsto (0 : ℂ × ℂ × ℂ)).eventually (ball_mem_nhds _ h1)
  have h3 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ × ℂ), p.2 ∈ polyStrip 1 :=
    (continuous_snd.tendsto (0 : ℂ × ℂ × ℂ)).eventually
      ((isOpen_polyStrip 1).mem_nhds (Two.zero_mem_polyStrip one_pos))
  filter_upwards [h2, h3] with p hp hp'
  have h4 := (s7_mem_NR hκ hh h0 hp).1
  rw [Complex.ofReal_zero, zero_mul, zero_add] at h4
  exact ⟨h4, hp'⟩

/-- **The determinant of one solution** through the second derivatives `Q = P_θθ`, `R = P_bθ` of `𝒟`
on the cylinders: with `e = 1 + E(0)`, `k = 1/h`, `g = G_θ`, `g' = G_b` at `(0, 0)`
`(e - kg)² det = e² 𝒟_xx Q - X²`, `(e - kg - νg')X = e((e - kg)R + kg'Q)`. -/
theorem s7_det_one {K : ℂ × ℂ → ℂ} {κ h ν B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ} (hh : 0 < h)
    (hκ : 1 ≤ κ) (hκh : 3 * κ * h ≤ 1) (hK : ∀ α, K (-α) = K α)
    (hF : Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F)
    (hG : AnalyticAt ℂ (fun q : ℂ × ℂ => gC F κ h ν q.1 0 q.2) 0) (hG0 : gC F κ h ν 0 0 0 = 0)
    {e k g g' Q R : ℂ} (he : e = 1 + Esym F 0) (he0 : e ≠ 0) (hk : k = ((1 / h : ℝ) : ℂ))
    (hg : g = deriv (fun θ => gC F κ h ν 0 0 θ) 0) (hg' : g' = deriv (fun b => gC F κ h ν b 0 0) 0)
    (hQ : Q = deriv (deriv fun θ => pull F κ h ν 0 0 θ) 0)
    (hR : R = deriv (fun b => deriv (fun θ => pull F κ h ν b 0 θ) 0) 0) :
    ∃ X : ℂ,
      (e - k * g) ^ 2 * (hes11 (Two.Dsym F 0) * hes22 (Two.Dsym F 0) - hes12 (Two.Dsym F 0) ^ 2)
          = e ^ 2 * hes11 (Two.Dsym F 0) * Q - X ^ 2 ∧
        (e - k * g - ν * g') * X = e * ((e - k * g) * R + k * g' * Q) ∧
        e ^ 2 * Q = ν ^ 2 * g ^ 2 * hes11 (Two.Dsym F 0)
          - 2 * ν * g * (e - k * g) * hes12 (Two.Dsym F 0)
          + (e - k * g) ^ 2 * hes22 (Two.Dsym F 0) := by
  have hev := s7_eventually_NR (by linarith) hh hκh
  have h0 := hev.self_of_nhds
  obtain ⟨-, -, hD, hE, -⟩ := DD_transport hh hκ hK hF h0.1 h0.2
  have hker := s7_hess_kernel hD (s7_DD_neg F) hE (ν := (ν : ℂ)) (k := ((1 / h : ℝ) : ℂ))
    (hev.mono fun p hp => (DD_transport hh hκ hK hF hp.1 hp.2).2.2.2.2)
  rw [← he, ← hk] at hker
  have hsec : Two.Dsym F 0 = fun α => DD F (0, α) := funext fun α => rfl
  obtain ⟨h11, h12, h22⟩ := s7_hes_section hD (s7_DD_neg F)
  obtain ⟨hθθ, hbθ⟩ := s7_pull_second hD (s7_DD_neg F) hG hG0
  simp only at hθθ hbθ
  simp only [s7_pull_zero] at hQ hR
  rw [← hQ, ← hg] at hθθ
  rw [← hR, ← hg, ← hg'] at hbθ
  rw [hsec, h11, h12, h22, hθθ, hbθ]
  exact s7_det_algebra (s7Hess (DD F)) (s7_hess_symm hD) he0 hker g g'

/-- For a solution that does not depend on `x` the entries `𝒟_xx`, `𝒟_xθ` vanish. -/
theorem s7_frozen_entries {F : ℂ × ℂ × ℂ → ℂ} (hi : ∀ u x x' θ, F (u, x, θ) = F (u, x', θ)) :
    hes11 (Two.Dsym F 0) = 0 ∧ hes12 (Two.Dsym F 0) = 0 := by
  have h1 : ∀ x θ : ℂ, Two.Dsym F 0 (x, θ) = Two.Dsym F 0 (0, θ) := by
    intro x θ
    change F (0, x, θ) + F (-0, -x, -θ) = F (0, 0, θ) + F (-0, -0, -θ)
    rw [hi 0 x 0 θ, hi (-0) (-x) (-0) (-θ)]
  constructor
  · unfold hes11
    have h2 : (fun x => Two.Dsym F 0 (x, 0)) = fun _ => Two.Dsym F 0 (0, 0) :=
      funext fun x => h1 x 0
    rw [h2]
    simp
  · unfold hes12
    have h2 : (fun θ => deriv (fun x => Two.Dsym F 0 (x, θ)) 0) = fun _ => 0 := by
      funext θ
      have h3 : (fun x => Two.Dsym F 0 (x, θ)) = fun _ => Two.Dsym F 0 (0, θ) :=
        funext fun x => h1 x θ
      rw [h3, deriv_const]
    rw [h2, deriv_const]

/-- `3/4 ≤ |e - T| ≤ 5/4` for `|e - 1|, |T| ≤ 1/8`. -/
theorem s7_norm_sub {e T : ℂ} (he : ‖e - 1‖ ≤ 1 / 8) (hT : ‖T‖ ≤ 1 / 8) :
    3 / 4 ≤ ‖e - T‖ ∧ ‖e - T‖ ≤ 5 / 4 := by
  have h1 : ‖(1 : ℂ)‖ ≤ ‖e - T‖ + ‖e - 1‖ + ‖T‖ := by
    have e1 : (1 : ℂ) = (e - T) - (e - 1) + T := by ring
    calc ‖(1 : ℂ)‖ = ‖(e - T) - (e - 1) + T‖ := by rw [← e1]
      _ ≤ ‖(e - T) - (e - 1)‖ + ‖T‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
  have h2 : ‖e - T‖ ≤ ‖e - 1‖ + ‖(1 : ℂ)‖ + ‖T‖ := by
    have e1 : e - T = (e - 1) + 1 - T := by ring
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **The factor `q = (j₂⁰/j₂)²`**, `j₂ = (e - T)/e`: `|q - 1| ≤ 6|T - T₀| + |e - e₀|`. -/
theorem s7_factor {e e₀ T T₀ : ℂ} (he : ‖e - 1‖ ≤ 1 / 8) (he₀ : ‖e₀ - 1‖ ≤ 1 / 8)
    (hT : ‖T‖ ≤ 1 / 8) (hT₀ : ‖T₀‖ ≤ 1 / 8) :
    ‖(e * (e₀ - T₀) / ((e - T) * e₀)) ^ 2 - 1‖ ≤ 6 * ‖T - T₀‖ + ‖e - e₀‖ := by
  obtain ⟨hJ1, -⟩ := s7_norm_sub he hT
  obtain ⟨-, hJ₀2⟩ := s7_norm_sub he₀ hT₀
  have he2 : ‖e‖ ≤ 9 / 8 := by
    have h1 := norm_add_le (e - 1) 1
    rw [sub_add_cancel, norm_one] at h1
    linarith
  have he₀1 : 7 / 8 ≤ ‖e₀‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - e₀)
    rw [sub_sub_cancel, norm_one, norm_sub_rev 1 e₀] at h1
    linarith
  have hJ0 : e - T ≠ 0 := norm_pos_iff.mp (by linarith)
  have he₀0 : e₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = e * (e₀ - T₀) / ((e - T) * e₀) := ⟨_, rfl⟩
  have hden : 21 / 32 ≤ ‖(e - T) * e₀‖ := by
    rw [norm_mul]
    calc (21 / 32 : ℝ) = 3 / 4 * (7 / 8) := by norm_num
      _ ≤ ‖e - T‖ * ‖e₀‖ := mul_le_mul hJ1 he₀1 (by norm_num) (norm_nonneg _)
  have hr1 : ‖r + 1‖ ≤ 4 := by
    have h1 : ‖r‖ ≤ 3 := by
      rw [hr, norm_div, div_le_iff₀ (by linarith), norm_mul]
      calc ‖e‖ * ‖e₀ - T₀‖ ≤ 9 / 8 * (5 / 4) :=
            mul_le_mul he2 hJ₀2 (norm_nonneg _) (by norm_num)
        _ ≤ 3 * (21 / 32) := by norm_num
        _ ≤ 3 * ‖(e - T) * e₀‖ := by linarith
    have h2 := norm_add_le r 1
    rw [norm_one] at h2
    linarith
  have hr2 : ‖r - 1‖ ≤ 4 / 3 * ‖T - T₀‖ + 4 / 21 * ‖e - e₀‖ := by
    have e1 : r - 1 = (T - T₀) / (e - T) + T₀ * (e₀ - e) / ((e - T) * e₀) := by
      rw [hr]
      field_simp
      ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (T - T₀)]
    · rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_sub_rev e₀ e]
      have h1 := norm_nonneg (e - e₀)
      calc ‖T₀‖ * ‖e - e₀‖ ≤ 1 / 8 * ‖e - e₀‖ := mul_le_mul_of_nonneg_right hT₀ h1
        _ = 4 / 21 * ‖e - e₀‖ * (21 / 32) := by ring
        _ ≤ 4 / 21 * ‖e - e₀‖ * ‖(e - T) * e₀‖ :=
            mul_le_mul_of_nonneg_left hden (by positivity)
  rw [← hr, show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, norm_mul]
  have h1 := norm_nonneg (T - T₀)
  have h2 := norm_nonneg (e - e₀)
  calc ‖r - 1‖ * ‖r + 1‖ ≤ (4 / 3 * ‖T - T₀‖ + 4 / 21 * ‖e - e₀‖) * 4 :=
        mul_le_mul hr2 hr1 (norm_nonneg _) (by positivity)
    _ ≤ 6 * ‖T - T₀‖ + ‖e - e₀‖ := by linarith

/-- **The numerical part of the estimate of the determinant.** -/
theorem s7_num {e e₀ T T₀ U V a11 a12 a22 b22 Q Q₀ R X : ℂ} (he : ‖e - 1‖ ≤ 1 / 8)
    (he₀ : ‖e₀ - 1‖ ≤ 1 / 8) (hT : ‖T‖ ≤ 1 / 8) (hU : ‖U‖ ≤ 1 / 8)
    (h1 : (e - T) ^ 2 * (a11 * a22 - a12 ^ 2) = e ^ 2 * a11 * Q - X ^ 2)
    (h2 : (e - T - U) * X = e * ((e - T) * R + V * Q))
    (h3 : e₀ ^ 2 * Q₀ = (e₀ - T₀) ^ 2 * b22) :
    ‖a11 * a22 - a12 ^ 2 - (e * (e₀ - T₀) / ((e - T) * e₀)) ^ 2 * a11 * b22‖
        ≤ 9 / 4 * ‖a11‖ * ‖Q - Q₀‖ + 2 * ‖X‖ ^ 2 ∧
      ‖X‖ ≤ 9 / 5 * (5 / 4 * ‖R‖ + ‖V‖ * ‖Q‖) := by
  obtain ⟨hJ1, hJ2⟩ := s7_norm_sub he hT
  have he2 : ‖e‖ ≤ 9 / 8 := by
    have h1 := norm_add_le (e - 1) 1
    rw [sub_add_cancel, norm_one] at h1
    linarith
  have he₀1 : 7 / 8 ≤ ‖e₀‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - e₀)
    rw [sub_sub_cancel, norm_one, norm_sub_rev 1 e₀] at h1
    linarith
  have hJ0 : e - T ≠ 0 := norm_pos_iff.mp (by linarith)
  have he₀0 : e₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  constructor
  · have e1 : a11 * a22 - a12 ^ 2 - (e * (e₀ - T₀) / ((e - T) * e₀)) ^ 2 * a11 * b22
        = (e / (e - T)) ^ 2 * a11 * (Q - Q₀) - (X / (e - T)) ^ 2 := by
      have e2 : a11 * a22 - a12 ^ 2 = (e ^ 2 * a11 * Q - X ^ 2) / (e - T) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hJ0)]
        linear_combination h1
      have e3 : Q₀ = (e₀ - T₀) ^ 2 * b22 / e₀ ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 he₀0)]
        linear_combination h3
      rw [e2, e3]
      field_simp
      ring
    have h4 : ‖e / (e - T)‖ ≤ 3 / 2 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      linarith
    have h5 : ‖X / (e - T)‖ ≤ 4 / 3 * ‖X‖ := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg X]
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_pow]
      have h6 : ‖e / (e - T)‖ ^ 2 ≤ 9 / 4 := by
        calc ‖e / (e - T)‖ ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
          _ = 9 / 4 := by norm_num
      gcongr
    · rw [norm_pow]
      calc ‖X / (e - T)‖ ^ 2 ≤ (4 / 3 * ‖X‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        _ = 16 / 9 * ‖X‖ ^ 2 := by ring
        _ ≤ 2 * ‖X‖ ^ 2 := by nlinarith [sq_nonneg ‖X‖]
  · have h4 : 5 / 8 ≤ ‖e - T - U‖ := by
      have h5 := norm_sub_norm_le (e - T) U
      linarith
    have h5 := congrArg norm h2
    rw [norm_mul, norm_mul] at h5
    have h6 : ‖(e - T) * R + V * Q‖ ≤ 5 / 4 * ‖R‖ + ‖V‖ * ‖Q‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    have h7 : 5 / 8 * ‖X‖ ≤ 9 / 8 * (5 / 4 * ‖R‖ + ‖V‖ * ‖Q‖) := by
      calc 5 / 8 * ‖X‖ ≤ ‖e - T - U‖ * ‖X‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ = ‖e‖ * ‖(e - T) * R + V * Q‖ := h5
        _ ≤ 9 / 8 * (5 / 4 * ‖R‖ + ‖V‖ * ‖Q‖) :=
            mul_le_mul he2 h6 (norm_nonneg _) (by norm_num)
    linarith

/-- The smallness conditions on `h`. -/
theorem s7_threshold {A C₁ κ : ℝ} (hA : 0 < A) (hC : 0 < C₁) (hκ : 1 ≤ κ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → h ≤ 1 ∧ 3 * κ * h ≤ 1 ∧
      √h ≤ 49 / 100 ∧ A * h ≤ 1 / 8 ∧ A * h * C₁ ≤ 1 / 8 := by
  refine ⟨min (1 / 5) (min (1 / (3 * κ)) (min (1 / (8 * A)) (1 / (8 * (A * C₁))))), by positivity,
    fun h hh hlt => ?_⟩
  have h1 := hlt.trans_le (min_le_left _ _)
  have h2 := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 := hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [lt_div_iff₀ (by positivity)] at h2 h3 h4
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩
  rw [Real.sqrt_le_left (by norm_num)]
  refine h1.le.trans (by norm_num)

/-- `|E(0)| ≤ Ah` and `|E⁰(0)| ≤ Ah` for the input of the method of cylinders. -/
theorem s7_E_zero {A κ s h ν : ℝ} {F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ} (hA : 0 < A) (hκ : 1 ≤ κ)
    (hh : 0 < h) (hκh : 3 * κ * h ≤ 1) (H : CylInput A κ s h ν F F₀) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖Esym (F z) 0‖ ≤ A * h ∧ ‖Esym (F₀ z) 0‖ ≤ A * h := by
  have h0 := (s7_eventually_NR (by linarith) hh hκh).self_of_nhds.1
  have h1 : A * h / dltU 0 ≤ A * h := by
    unfold dltU
    rw [Complex.zero_im, abs_zero, sub_zero]
    exact div_le_self (by positivity) one_le_aSing
  have h2 : (0 : ℂ) ∈ strip (1 / 2) := by
    change |(0 : ℂ).im| < 1 / 2
    simp
  exact ⟨(H.E_le z hz 0 h0 0 0 (by rw [norm_zero]; positivity) h2).trans h1,
    (H.E₀_le z hz 0 h0 0 0 h2).trans h1⟩

/-- **The assembly of the bounds**: from the estimates of `pull_estimates` and `|V| ≤ C₁/h` to the
right-hand side of `det_of_cylInput`. -/
theorem s7_final_bound {C₁ C₂ Cp A a x r q v d zS L E₁ E₂ w : ℝ} {n : ℕ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hCp : 0 < Cp) (hA : 0 < A) (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hzS : 0 ≤ zS)
    (hL : 0 ≤ L) (hE₁ : 0 ≤ E₁) (hE₂ : E₁ ^ 2 = E₂) (hw : 1 ≤ w) (hv0 : 0 ≤ v)
    (hx : x ≤ 9 / 5 * (5 / 4 * r + v * q)) (hr : r ≤ Cp * w ^ n * E₁) (hq : q ≤ Cp * w ^ n * E₁)
    (hv : v ≤ C₁ * w) (hd : d ≤ Cp * zS * L + Cp * w ^ n * E₂) :
    9 / 4 * a * d + 2 * x ^ 2
      ≤ (6 * C₂ + 2 * A + 9 / 4 * Cp + 2 * (9 / 5 * (5 / 4 + C₁) * Cp) ^ 2) * a * zS * L
        + (6 * C₂ + 2 * A + 9 / 4 * Cp + 2 * (9 / 5 * (5 / 4 + C₁) * Cp) ^ 2) * w ^ (2 * n + 2) * E₂
          * (1 + a) := by
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = 9 / 5 * (5 / 4 + C₁) * Cp := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  have hw0 : 0 < w := by linarith
  have hE₂0 : 0 ≤ E₂ := by rw [← hE₂]; positivity
  rw [← hC₃]
  have hx2 : x ≤ C₃ * w ^ (n + 1) * E₁ := by
    have h1 : 5 / 4 * r ≤ 5 / 4 * (Cp * w ^ n * E₁) * w := by
      have h2 : 0 ≤ Cp * w ^ n * E₁ := by positivity
      nlinarith
    have h3 : v * q ≤ C₁ * w * (Cp * w ^ n * E₁) :=
      (mul_le_mul_of_nonneg_left hq hv0).trans (mul_le_mul_of_nonneg_right hv (by positivity))
    calc x ≤ 9 / 5 * (5 / 4 * (Cp * w ^ n * E₁) * w + C₁ * w * (Cp * w ^ n * E₁)) := by linarith
      _ = C₃ * w ^ (n + 1) * E₁ := by rw [hC₃]; ring
  have hx3 : x ^ 2 ≤ C₃ ^ 2 * w ^ (2 * n + 2) * E₂ := by
    calc x ^ 2 ≤ (C₃ * w ^ (n + 1) * E₁) ^ 2 := pow_le_pow_left₀ hx0 hx2 2
      _ = C₃ ^ 2 * w ^ (2 * n + 2) * E₂ := by rw [← hE₂]; ring
  have hwn : w ^ n ≤ w ^ (2 * n + 2) := pow_le_pow_right₀ hw (by omega)
  have hd2 : d ≤ Cp * zS * L + Cp * w ^ (2 * n + 2) * E₂ := by
    refine hd.trans (add_le_add le_rfl ?_)
    gcongr
  obtain ⟨p, hp⟩ : ∃ p, p = w ^ (2 * n + 2) * E₂ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hx4 : x ^ 2 ≤ C₃ ^ 2 * p := by rw [hp]; linarith
  have hd3 : d ≤ Cp * (zS * L) + Cp * p := by rw [hp]; linarith
  have hzL : 0 ≤ zS * L := by positivity
  have h5 : 9 / 4 * a * d ≤ 9 / 4 * a * (Cp * (zS * L) + Cp * p) :=
    mul_le_mul_of_nonneg_left hd3 (by positivity)
  have h6 : 0 ≤ (6 * C₂ + 2 * A + 2 * C₃ ^ 2) * (a * (zS * L)) := by positivity
  have h7 : 0 ≤ (6 * C₂ + 2 * A + 2 * C₃ ^ 2) * (p * a) := by positivity
  have h8 : 0 ≤ (6 * C₂ + 2 * A + 9 / 4 * Cp) * p := by positivity
  calc 9 / 4 * a * d + 2 * x ^ 2
      ≤ 9 / 4 * a * (Cp * (zS * L) + Cp * p) + 2 * (C₃ ^ 2 * p) := by linarith
    _ ≤ (6 * C₂ + 2 * A + 9 / 4 * Cp + 2 * C₃ ^ 2) * (a * (zS * L))
        + (6 * C₂ + 2 * A + 9 / 4 * Cp + 2 * C₃ ^ 2) * p * (1 + a) := by linarith
    _ = _ := by rw [hp]; ring

/-- **The determinant for the solution with two angles through the entry `𝒟_θθ` of the frozen
solution**: `F = q 𝒟_xx 𝒟⁰_θθ + (error)`, `q = 1 + O(s + √h)`. -/
theorem det_of_cylInput {A : ℝ} (hA : 0 < A) :
    ∃ κ₁ : ℝ, 1 ≤ κ₁ ∧ ∀ κ : ℝ, κ₁ ≤ κ → ∃ (C h₁ : ℝ) (N : ℕ), 0 < C ∧ 0 < h₁ ∧
      ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν s : ℝ, |ν| ≤ A * h → 0 ≤ s → s ≤ 1 →
        ∀ F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ, CylInput A κ s h ν F F₀ → ∀ z ∈ ball (0 : ℂ) 1,
          ∃ q : ℂ, ‖q - 1‖ ≤ C * (s + √h) ∧
            ‖hes11 (Two.Dsym (F z) 0) * hes22 (Two.Dsym (F z) 0) - hes12 (Two.Dsym (F z) 0) ^ 2
              - q * hes11 (Two.Dsym (F z) 0) * hes22 (Two.Dsym (F₀ z) 0)‖
              ≤ C * ‖hes11 (Two.Dsym (F z) 0)‖ * ‖z‖ * (s + √h) * Lh h
                + C * (1 / h) ^ N * Real.exp (-(2 * aSing / h))
                  * (1 + ‖hes11 (Two.Dsym (F z) 0)‖) := by
  obtain ⟨k₁, hk₁, hpull⟩ := pull_estimates hA
  obtain ⟨k₂, C₁, hk₂, hC₁, hsec⟩ := s7_section hA
  obtain ⟨k₃, C₂, hk₃, hC₂, hst⟩ := s7_stab hA
  refine ⟨max k₁ (max k₂ (max k₃ (8 * C₁))), hk₁.trans (le_max_left _ _), fun κ hκ => ?_⟩
  have hκ₁ : k₁ ≤ κ := (le_max_left _ _).trans hκ
  have hκ₂ : k₂ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ₃ : k₃ ≤ κ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hκ
  have hκC : 8 * C₁ ≤ κ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hκ
  have hκ1 : 1 ≤ κ := hk₁.trans hκ₁
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Cp, hp, n, hCp, hhp, hP⟩ := hpull κ hκ₁
  obtain ⟨hf, hhf, hfld⟩ := cylField_of_input hA κ hκ1
  obtain ⟨ht, hht, hthr⟩ := s7_threshold hA hC₁ hκ1
  refine ⟨6 * C₂ + 2 * A + 9 / 4 * Cp + 2 * (9 / 5 * (5 / 4 + C₁) * Cp) ^ 2, min hp (min hf ht),
    2 * n + 2, by positivity, by positivity, ?_⟩
  intro h hh hlt ν s hν hs0 hs1 F F₀ H z hz
  obtain ⟨hh1, hκh, hsq, hAh, hAC⟩ :=
    hthr h hh (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hfld' := hfld h hh (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ν s hν hs0
    hs1 F F₀ H z hz
  obtain ⟨hQd, hRb, hQb⟩ := hP h hh (hlt.trans_le (min_le_left _ _)) ν s hν hs0 hs1 F F₀ H z hz
  obtain ⟨K, B, B', hK, hF⟩ := H.sol z hz
  obtain ⟨K₀, B₀, B₀', hK₀, hF₀⟩ := H.sol₀ z hz
  obtain ⟨hG, hG0, hGθ, hGb⟩ := hsec κ h ν hκ₂ hh hh1 hκh hsq (by linarith) hν K B B' (F z) hK hF
    fun b hb => (hfld' b hb).1
  obtain ⟨hG', hG0', hGθ', -⟩ := hsec κ h ν hκ₂ hh hh1 hκh hsq (by linarith) hν K₀ B₀ B₀' (F₀ z)
    hK₀ hF₀ fun b hb => (hfld' b hb).2
  have hs' : 0 < √h := Real.sqrt_pos.mpr hh
  have hb0 : ‖(0 : ℂ)‖ ≤ √h := by rw [norm_zero]; exact hs'.le
  have hstb := hst κ h ν s hκ₃ hh hh1 hκh hs0 F F₀ H z hz (hfld' 0 hb0).1 (hfld' 0 hb0).2
  obtain ⟨hE, hE₀⟩ := s7_E_zero hA hκ1 hh hκh H hz
  -- the notation
  obtain ⟨e, he⟩ : ∃ e, e = 1 + Esym (F z) 0 := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e, e = 1 + Esym (F₀ z) 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ((1 / h : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = deriv (fun θ => gC (F z) κ h ν 0 0 θ) 0 := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = deriv (fun θ => gC (F₀ z) κ h ν 0 0 θ) 0 := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = deriv (fun b => gC (F z) κ h ν b 0 0) 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = deriv (deriv fun θ => pull (F z) κ h ν 0 0 θ) 0 := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q, Q = deriv (deriv fun θ => pull (F₀ z) κ h ν 0 0 θ) 0 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = deriv (fun b => deriv (fun θ => pull (F z) κ h ν b 0 θ) 0) 0 :=
    ⟨_, rfl⟩
  have he1 : ‖e - 1‖ ≤ 1 / 8 := by
    rw [he, add_sub_cancel_left]
    linarith
  have he₀1 : ‖e₀ - 1‖ ≤ 1 / 8 := by
    rw [he₀, add_sub_cancel_left]
    linarith
  have hne : ∀ e : ℂ, ‖e - 1‖ ≤ 1 / 8 → e ≠ 0 := by
    rintro e h1 rfl
    rw [zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  have hkn : ‖k‖ = 1 / h := by
    rw [hk, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨X, hX1, hX2, -⟩ := s7_det_one hh hκ1 hκh hK hF hG hG0 he (hne e he1) hk hg hg' hQ hR
  obtain ⟨X₀, -, -, hX₀⟩ := s7_det_one hh hκ1 hκh hK₀ hF₀ hG' hG0' he₀ (hne e₀ he₀1) hk hg₀ rfl hQ₀
    rfl
  obtain ⟨hz1, hz2⟩ := s7_frozen_entries (H.indep z)
  rw [hz1, hz2, mul_zero, mul_zero, sub_zero, zero_add] at hX₀
  rw [← hg] at hGθ hstb
  rw [← hg₀] at hGθ' hstb
  rw [← hg'] at hGb
  rw [← hQ, ← hQ₀] at hQd
  rw [← hR] at hRb
  rw [← hQ] at hQb
  -- the bounds of `T = kg`, `T₀ = kg₀`, `U = νg'`, `V = kg'`
  have hT : ∀ g : ℂ, ‖g‖ ≤ C₁ * h / κ → ‖k * g‖ ≤ 1 / 8 := by
    intro g h1
    rw [norm_mul, hkn]
    calc 1 / h * ‖g‖ ≤ 1 / h * (C₁ * h / κ) := by gcongr
      _ = C₁ / κ := by field_simp
      _ ≤ 1 / 8 := by
          rw [div_le_iff₀ hκ0]
          linarith
  have hU : ‖(ν : ℂ) * g'‖ ≤ 1 / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ν| * ‖g'‖ ≤ A * h * (C₁ * √h) := by gcongr
      _ ≤ A * h * (C₁ * 1) := by gcongr; linarith
      _ ≤ 1 / 8 := by linarith
  have hV : ‖k * g'‖ ≤ C₁ * (1 / h) := by
    rw [norm_mul, hkn]
    calc 1 / h * ‖g'‖ ≤ 1 / h * (C₁ * 1) := by
          gcongr
          exact hGb.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁.le)
      _ = C₁ * (1 / h) := by ring
  obtain ⟨hdet, hXb⟩ := s7_num (e₀ := e₀) (T₀ := k * g₀) he1 he₀1 (hT g hGθ) hU hX1 hX2 hX₀
  refine ⟨_, (s7_factor he1 he₀1 (hT g hGθ) (hT g₀ hGθ')).trans ?_, hdet.trans ?_⟩
  · have h1 : ‖k * g - k * g₀‖ ≤ C₂ * (s + √h) := by
      rw [← mul_sub, norm_mul, hkn]
      calc 1 / h * ‖g - g₀‖ ≤ 1 / h * (C₂ * h * (s + √h)) := by gcongr
        _ = C₂ * (s + √h) := by field_simp
    have h2 : ‖e - e₀‖ ≤ 2 * A * (s + √h) := by
      have h3 : ‖e - e₀‖ ≤ A * h + A * h := by
        rw [he, he₀, add_sub_add_left_eq_sub]
        exact (norm_sub_le _ _).trans (add_le_add hE hE₀)
      have h4 : h ≤ s + √h := by
        calc h = √h * √h := (Real.mul_self_sqrt hh.le).symm
          _ ≤ √h * 1 := mul_le_mul_of_nonneg_left (by linarith) hs'.le
          _ ≤ s + √h := by linarith
      calc ‖e - e₀‖ ≤ 2 * A * h := h3.trans (le_of_eq (by ring))
        _ ≤ 2 * A * (s + √h) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h3 : 0 ≤ (9 / 4 * Cp + 2 * (9 / 5 * (5 / 4 + C₁) * Cp) ^ 2) * (s + √h) := by positivity
    linarith
  · have hw : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
    have hE2 : Real.exp (-(aSing / h)) ^ 2 = Real.exp (-(2 * aSing / h)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hLh : 0 ≤ Lh h := by
      unfold Lh
      positivity
    have h1 := s7_final_bound (n := n) hC₁ hC₂ hCp hA (norm_nonneg (hes11 (Two.Dsym (F z) 0)))
      (norm_nonneg X) (zS := ‖z‖ * (s + √h)) (by positivity) hLh (Real.exp_pos _).le hE2 hw
      (norm_nonneg _) hXb hRb hQb hV (hQd.trans (le_of_eq (by ring)))
    refine h1.trans (le_of_eq ?_)
    ring

end Separatrix.Dynamics.Cyl
