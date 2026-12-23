module

public import Separatrix.Dynamics.FourierDecay

/-!
# Lemma 9.1: the end of Step 2 and Step 3 in abstract form

The remaining analytic pieces of the proof of Lemma 9.1.

* `integral_antiperiodic_even`, `fcoeff_antiperiodic_even`, `fcoeff2_antiperiodic_even`:
  **if `g(θ + π) = -g(θ)`, the Fourier coefficients of `g` with even index vanish**; for two
  angles, with the shift in the second angle, the coefficients `(j, n)` with even `n` vanish.
  This is the statement of Step 3 that the expansion of `X(y, β)` contains only the modes
  `k = (j, n)` with odd `n` (the shift `θ ↦ θ + π` preserves the background and `W` and changes
  the sign of `φ`).
* `norm_exp_transport_le`: `|e^{-λ(y - iW₀)}| ≤ exp[-Re λ y + |λ||W₀|]` for real `y`.
* `lemma_9_1_step3_bound`: `|λ_k||W₀| ≤ ρ₂|n|/8 + 1` for `λ_k = jν + n/h`, `|j|ν₁ ≤ 1/4`,
  `|ν| ≤ ν₁`, `|W₀| ≤ A_W h/κ₀`, `2A_W/κ₀ ≤ ρ₂/4` and `ρ₂ h ≤ 32`; `lemma_9_1_step3`: the two
  together.
* `lemma_9_1_tildeS_coeff`: **the bound of `S̃_k`** at the end of Step 2: if
  `S̃ = [S/(1 + E)] ∘ a`, where `a` maps the strip `|Im β| < σ'` into the strip `|Im θ| < σ` on
  which `|S| ≤ M` and `|E| ≤ 1/2`, then `|S̃_n| ≤ 2M e^{-σ'|n|}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

/-- If `g(x + π) = -g(x)`, then `∫_0^{2π} g(x) e^{-ikx} dx = 0` for even `k`. -/
theorem integral_antiperiodic_even {g : ℝ → ℂ} (hg : Continuous g)
    (hanti : ∀ x, g (x + π) = -g x) {k : ℤ} (hk : Even k) :
    ∫ x in (0 : ℝ)..(2 * π), g x * cexp (-(I * k * x)) = 0 := by
  obtain ⟨m, hm⟩ := hk
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun x : ℝ => g x * cexp (-(I * k * x))) volume a b :=
    fun a b => (hg.mul (by fun_prop)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π))]
  have h1 : ∫ x in π..(2 * π), g x * cexp (-(I * k * x))
      = ∫ x in (0 : ℝ)..π, -(g x * cexp (-(I * k * x))) := by
    have e := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => g x * cexp (-(I * k * x))) (a := 0) (b := π) π
    simp only [zero_add] at e
    rw [show π + π = 2 * π by ring] at e
    rw [← e]
    congr 1
    funext x
    rw [hanti x]
    have h2 : cexp (-(I * k * ((x + π : ℝ) : ℂ))) = cexp (-(I * k * x)) := by
      have h3 : -(I * (k : ℂ) * ((x + π : ℝ) : ℂ))
          = -(I * k * x) + ((-m : ℤ) : ℂ) * (2 * π * I) := by
        rw [hm]
        push_cast
        ring
      rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2]
    ring
  rw [h1, intervalIntegral.integral_neg]
  ring

/-- **The Fourier coefficients of an antiperiodic function with even index vanish**: if
`F(z + π) = -F(z)` and `F` is continuous on the real line, then `c_k(F) = 0` for even `k`. -/
theorem fcoeff_antiperiodic_even {F : ℂ → ℂ} (hc : Continuous fun x : ℝ => F x)
    (hanti : ∀ z, F (z + π) = -F z) {k : ℤ} (hk : Even k) : fcoeff F k = 0 := by
  unfold fcoeff
  have h := integral_antiperiodic_even hc (fun x => by push_cast; exact hanti x) hk
  rw [h, mul_zero]

/-- **The same for two angles, with the shift in the second angle**: if
`F(x, y + π) = -F(x, y)` on the real torus and `F` is continuous there, then the coefficients
`c_{(j, n)}(F)` with even `n` vanish. -/
theorem fcoeff2_antiperiodic_even {F : ℂ → ℂ → ℂ}
    (hc : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hanti : ∀ x y : ℝ, F x ((y + π : ℝ) : ℂ) = -F x y) {k : ℤ × ℤ} (hk : Even k.2) :
    fcoeff2 F k = 0 := by
  unfold fcoeff2
  have hsplit : ∀ y : ℝ, ∫ x in (0 : ℝ)..(2 * π), F x y * cexp (-(I * (k.1 * x + k.2 * y)))
      = (∫ x in (0 : ℝ)..(2 * π), F x y * cexp (-(I * k.1 * x))) * cexp (-(I * k.2 * y)) := by
    intro y
    rw [← intervalIntegral.integral_mul_const]
    congr 1
    funext x
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hsplit]
  have hG : Continuous fun y : ℝ => ∫ x in (0 : ℝ)..(2 * π), F x y * cexp (-(I * k.1 * x)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x : ℝ => F x y * cexp (-(I * k.1 * x)))
    have h1 : Continuous fun p : ℝ × ℝ => F p.2 p.1 := hc.comp continuous_swap
    change Continuous fun p : ℝ × ℝ => F p.2 p.1 * cexp (-(I * k.1 * p.2))
    exact h1.mul (by fun_prop)
  have hGanti : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..(2 * π), F x ((y + π : ℝ) : ℂ) * cexp (-(I * k.1 * x)))
        = -∫ x in (0 : ℝ)..(2 * π), F x y * cexp (-(I * k.1 * x)) := by
    intro y
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext x
    rw [hanti x y]
    ring
  rw [integral_antiperiodic_even hG hGanti hk, mul_zero]

/-- `|e^{-λ(y - iW₀)}| ≤ exp[-Re λ y + |λ||W₀|]` for real `y`. -/
theorem norm_exp_transport_le (lam W0 : ℂ) (y : ℝ) :
    ‖cexp (-(lam * ((y : ℂ) - I * W0)))‖ ≤ Real.exp (-(lam.re * y) + ‖lam‖ * ‖W0‖) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have e : -(lam * ((y : ℂ) - I * W0)) = -((y : ℂ) * lam) + lam * (I * W0) := by ring
  rw [e, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul]
  have h1 : (lam * (I * W0)).re ≤ ‖lam * (I * W0)‖ := Complex.re_le_norm _
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at h1
  linarith

/-- `|λ_k||W₀| ≤ ρ₂|n|/8 + 1` for `λ_k = jν + n/h` when `|j|ν₁ ≤ 1/4`, `|ν| ≤ ν₁`,
`|W₀| ≤ A_W h/κ₀`, `2A_W/κ₀ ≤ ρ₂/4` and `ρ₂ h ≤ 32`. -/
theorem lemma_9_1_step3_bound {j n : ℤ} {ν W0 : ℂ} {ν₁ h AW κ₀ ρ₂ : ℝ} (hh : 0 < h)
    (hκ : 0 < κ₀) (hj : |(j : ℝ)| * ν₁ ≤ 1 / 4) (hν : ‖ν‖ ≤ ν₁)
    (hW : ‖W0‖ ≤ AW * h / κ₀) (hA : 2 * AW / κ₀ ≤ ρ₂ / 4) (hρh : ρ₂ * h ≤ 32) :
    ‖(j : ℂ) * ν + n / h‖ * ‖W0‖ ≤ ρ₂ * |(n : ℝ)| / 8 + 1 := by
  have h1 : ‖(j : ℂ) * ν + n / h‖ ≤ 1 / 4 + |(n : ℝ)| / h := by
    calc ‖(j : ℂ) * ν + n / h‖ ≤ ‖(j : ℂ) * ν‖ + ‖(n : ℂ) / h‖ := norm_add_le _ _
      _ = |(j : ℝ)| * ‖ν‖ + |(n : ℝ)| / h := by
          rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hh]
      _ ≤ 1 / 4 + |(n : ℝ)| / h := by
          have : |(j : ℝ)| * ‖ν‖ ≤ |(j : ℝ)| * ν₁ := mul_le_mul_of_nonneg_left hν (abs_nonneg _)
          linarith
  have hA' : AW / κ₀ ≤ ρ₂ / 8 := by
    have e : 2 * AW / κ₀ = 2 * (AW / κ₀) := by ring
    linarith
  have hW0 := norm_nonneg W0
  have hn := abs_nonneg (n : ℝ)
  calc ‖(j : ℂ) * ν + n / h‖ * ‖W0‖ ≤ (1 / 4 + |(n : ℝ)| / h) * (AW * h / κ₀) :=
        mul_le_mul h1 hW hW0 (by positivity)
    _ = AW / κ₀ * h / 4 + |(n : ℝ)| * (AW / κ₀) := by field_simp
    _ ≤ ρ₂ / 8 * h / 4 + |(n : ℝ)| * (ρ₂ / 8) := by gcongr
    _ ≤ ρ₂ * |(n : ℝ)| / 8 + 1 := by nlinarith

/-- **Step 3 of the proof of Lemma 9.1**: the transport factor of a mode `k = (j, n)` satisfies
`|e^{-λ_k(y - iW₀)}| ≤ exp[-Re λ_k y + ρ₂|n|/8 + 1]`. -/
theorem lemma_9_1_step3 {j n : ℤ} {ν W0 : ℂ} {ν₁ h AW κ₀ ρ₂ : ℝ} (hh : 0 < h)
    (hκ : 0 < κ₀) (hj : |(j : ℝ)| * ν₁ ≤ 1 / 4) (hν : ‖ν‖ ≤ ν₁)
    (hW : ‖W0‖ ≤ AW * h / κ₀) (hA : 2 * AW / κ₀ ≤ ρ₂ / 4) (hρh : ρ₂ * h ≤ 32) (y : ℝ) :
    ‖cexp (-(((j : ℂ) * ν + n / h) * ((y : ℂ) - I * W0)))‖
      ≤ Real.exp (-(((j : ℂ) * ν + n / h).re * y) + (ρ₂ * |(n : ℝ)| / 8 + 1)) := by
  refine (norm_exp_transport_le _ W0 y).trans (Real.exp_le_exp.mpr ?_)
  have := lemma_9_1_step3_bound (j := j) (n := n) hh hκ hj hν hW hA hρh
  linarith

/-- **The bound of `S̃_k` at the end of Step 2 of Lemma 9.1** (abstract form): if
`S̃ = [S/(1 + E)] ∘ a` on the strip `|Im β| < σ'`, where `a` maps this strip into the strip
`|Im θ| < σ` on which `|S| ≤ M` and `|E| ≤ 1/2`, and `S̃` is analytic and `2π`-periodic there,
then `|S̃_n| ≤ 2M e^{-σ'|n|}`. -/
theorem lemma_9_1_tildeS_coeff {St S E a : ℂ → ℂ} {σ σ' M : ℝ} (hσ' : 0 < σ')
    (hSt : DifferentiableOn ℂ St {w : ℂ | |w.im| < σ'}) (hper : ∀ z, St (z + 2 * π) = St z)
    (hdef : ∀ w : ℂ, |w.im| < σ' → St w = S (a w) / (1 + E (a w)))
    (ha : ∀ w : ℂ, |w.im| < σ' → |(a w).im| < σ)
    (hS : ∀ z : ℂ, |z.im| < σ → ‖S z‖ ≤ M) (hE : ∀ z : ℂ, |z.im| < σ → ‖E z‖ ≤ 1 / 2)
    (n : ℤ) : ‖fcoeff St n‖ ≤ 2 * M * Real.exp (-(σ' * |(n : ℝ)|)) := by
  apply norm_fcoeff_le hσ' hSt hper
  intro w hw
  rw [hdef w hw, norm_div]
  have h1 := hS (a w) (ha w hw)
  have h2 := hE (a w) (ha w hw)
  have h3 : 1 / 2 ≤ ‖1 + E (a w)‖ := by
    have h4 := norm_sub_norm_le (1 : ℂ) (-E (a w))
    rw [norm_neg, sub_neg_eq_add, norm_one] at h4
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hM : 0 ≤ M := le_trans (norm_nonneg _) h1
  nlinarith [mul_nonneg hM (by linarith : (0 : ℝ) ≤ ‖1 + E (a w)‖ - 1 / 2)]

end Separatrix.Dynamics
