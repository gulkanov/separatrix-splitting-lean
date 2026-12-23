module

public import Separatrix.Dynamics.PaperSec132
public import Separatrix.Borel.Lemma124

/-!
# Section 13.3: the averaged system and its singularities

The explanation of the growth of the coefficient in Section 13.3 is heuristic, but the formulas used
in it, (13.6) and (13.7) among them, are exact statements. They are proved here. (Those of
Section 13.2 are in `Dynamics/PaperSec132A.lean` and `Dynamics/PaperSec132.lean`.) Below
`ε = λh`.

* `sec133_change`: the exact system for `v = q' - hμP_M(θ) sin q`.
* `sec133_lambda`, `sec133_lambda_values`: `λ = |μ|⟨P_M²⟩^{1/2}` is `|μ|/√2`, `|μ|/√8`, `|μ|/√32`
  for `cos θ`, `cos 2θ`, `cos 4θ`.
* `Havg`, `sec133_average`: the averaged system is the system with the Hamiltonian (13.6).
* `sec133_separatrix`: **its separatrix**, given by the formula for `cos(q/2)`; `sepAvg_zero`: for
  `ε = 0` it is `q⁰`.
* `sec133_sing`: **the singularities (13.7)**: the zeros of the function under the square root;
  `sec133_sing_strip`: in a period strip there are exactly two; `sec133_sing_simple`: they are
  simple; `sec133_sing_dist`: one of them is nearer to the real axis than `iπ/2`;
  `sec133_sing_asymp`: `(1/σ)(π/2 ∓ arcsin ε) = π/2 ∓ ε + O(ε²)` with the constant `3`.
* `sec133_inner`: in the inner variable `x^{-2}`, that is, `(1 - cos q)/2`, becomes
  `(ξ² - λ²)^{-1}`.
* `sec133_laplace`: `(ξ² - λ²)^{-1}` is the Laplace transform of `Z_b(s) = sinh(λs)/λ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Section 13.3: the change of variables and the averaged system -/

/-- **The change `v = q' - hμP_M(θ) sin q`, `θ = t/h`, of Section 13.3** in the equation
`q'' = (1 + μM(t/h)) sin q`, `P_M' = M`: exactly
`q' = v + hμP_M sin q`, `v' = sin q - hμP_M v cos q - h²μ²P_M² sin q cos q`. -/
theorem sec133_change {M P : ℝ → ℝ} {μ h : ℝ} (hh : h ≠ 0) (hP : ∀ θ, HasDerivAt P (M θ) θ)
    {q p v : ℝ → ℝ} (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p ((1 + μ * M (t / h)) * Real.sin (q t)) t)
    (hv : ∀ t, v t = p t - h * μ * P (t / h) * Real.sin (q t)) (t : ℝ) :
    HasDerivAt q (v t + h * μ * P (t / h) * Real.sin (q t)) t ∧
      HasDerivAt v (Real.sin (q t) - h * μ * P (t / h) * v t * Real.cos (q t)
        - h ^ 2 * μ ^ 2 * P (t / h) ^ 2 * Real.sin (q t) * Real.cos (q t)) t := by
  have e : p t = v t + h * μ * P (t / h) * Real.sin (q t) := by rw [hv]; ring
  refine ⟨e ▸ hq t, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => P (t / h)) (M (t / h) * (1 / h)) t :=
    (hP (t / h)).comp t ((hasDerivAt_id t).div_const h)
  have h2 := (hp t).sub ((h1.const_mul (h * μ)).mul ((hq t).sin))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall hv)
  rw [e]
  field_simp
  ring

/-- **The number `λ = |μ|⟨P_M²⟩^{1/2}` for `M = cos nθ`**: the primitive with zero mean is
`P_M = sin(nθ)/n`, and `λ = |μ|/√(2n²)`. -/
theorem sec133_lambda {n : ℕ} (hn : n ≠ 0) {P : ℝ → ℝ}
    (hP : ∀ θ, HasDerivAt P (Real.cos (n * θ)) θ) (hP0 : ∫ θ in (0 : ℝ)..2 * π, P θ = 0) (μ : ℝ) :
    (∀ θ, P θ = Real.sin (n * θ) / n) ∧
      |μ| * √((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P θ ^ 2) = |μ| / √(2 * n ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnθ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (n : ℝ) * θ) n θ := fun θ => by
    simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
  have hS : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Real.sin (n * θ) / n) (Real.cos (n * θ)) θ := by
    intro θ
    refine ((hnθ θ).sin.div_const (n : ℝ)).congr_deriv ?_
    field_simp
  have hsin2 : Real.sin (n * (2 * π)) = 0 := by
    have := Real.sin_nat_mul_pi (2 * n)
    push_cast at this
    rw [show (n : ℝ) * (2 * π) = 2 * n * π by ring]
    exact this
  have hcos2 : Real.cos (n * (2 * π)) = 1 := Real.cos_nat_mul_two_pi n
  -- the primitive is `sin(nθ)/n + c`
  have hc : ∀ θ, P θ - Real.sin (n * θ) / n = P 0 - Real.sin (n * 0) / n := fun θ =>
    is_const_of_deriv_eq_zero (fun θ => ((hP θ).sub (hS θ)).differentiableAt)
      (fun θ => by
        have h1 := ((hP θ).sub (hS θ)).deriv
        rw [sub_self] at h1
        exact h1) θ 0
  obtain ⟨c, hc0⟩ : ∃ c, c = P 0 - Real.sin (n * 0) / n := ⟨_, rfl⟩
  have hPc : ∀ θ, P θ = Real.sin (n * θ) / n + c := fun θ => by
    have := hc θ
    rw [← hc0] at this
    linarith
  have hC : HasDerivAt (fun θ : ℝ => -(Real.cos (n * θ) / n ^ 2)) (Real.sin (n * 0) / n) 0 := by
    refine (((hnθ 0).cos.div_const ((n : ℝ) ^ 2)).neg).congr_deriv ?_
    field_simp
  have hCs : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => -(Real.cos (n * θ) / n ^ 2) + c * θ)
      (Real.sin (n * θ) / n + c) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => c * θ) c θ := by
      simpa using (hasDerivAt_id θ).const_mul c
    refine ((((hnθ θ).cos.div_const ((n : ℝ) ^ 2)).neg).add h1).congr_deriv ?_
    field_simp
  have hcont : Continuous fun θ : ℝ => Real.sin (n * θ) / n + c := by fun_prop
  have hint : ∫ θ in (0 : ℝ)..2 * π, P θ = c * (2 * π) := by
    simp_rw [hPc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hCs θ)
      (hcont.intervalIntegrable _ _), hcos2, mul_zero, Real.cos_zero]
    ring
  have hc00 : c = 0 := by
    rw [hP0] at hint
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    exact (mul_eq_zero.mp hint.symm).resolve_right hπ
  have hPs : ∀ θ, P θ = Real.sin (n * θ) / n := fun θ => by rw [hPc, hc00, add_zero]
  refine ⟨hPs, ?_⟩
  -- the mean of the square
  have hSq : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ => (θ / 2 - Real.sin (n * θ) * Real.cos (n * θ) / (2 * n)) / n ^ 2)
      ((Real.sin (n * θ) / n) ^ 2) θ := by
    intro θ
    refine ((((hasDerivAt_id θ).div_const 2).sub
      (((hnθ θ).sin.mul (hnθ θ).cos).div_const (2 * (n : ℝ)))).div_const ((n : ℝ) ^ 2)).congr_deriv
      ?_
    have h1 := Real.sin_sq_add_cos_sq (n * θ)
    have h2 : Real.cos (n * θ) ^ 2 = 1 - Real.sin (n * θ) ^ 2 := by linarith
    field_simp
    linear_combination -h2
  have hcont2 : Continuous fun θ : ℝ => (Real.sin (n * θ) / n) ^ 2 := by fun_prop
  have hint2 : ∫ θ in (0 : ℝ)..2 * π, P θ ^ 2 = π / n ^ 2 := by
    simp_rw [hPs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hSq θ)
      (hcont2.intervalIntegrable _ _), hsin2, mul_zero, Real.sin_zero]
    field_simp
    ring
  rw [hint2]
  have e : (2 * π)⁻¹ * (π / (n : ℝ) ^ 2) = (2 * (n : ℝ) ^ 2)⁻¹ := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [e, Real.sqrt_inv, div_eq_mul_inv]

/-- The three values in the text: `|μ|/√2` for `cos θ`, `|μ|/√8` for `cos 2θ` and `|μ|/√32` for
`cos 4θ`; the last two are the numbers `λ`, `λ'` of (13.5). -/
theorem sec133_lambda_values {P₁ P₂ P₄ : ℝ → ℝ} (h1 : ∀ θ, HasDerivAt P₁ (Real.cos θ) θ)
    (h2 : ∀ θ, HasDerivAt P₂ (Real.cos (2 * θ)) θ) (h4 : ∀ θ, HasDerivAt P₄ (Real.cos (4 * θ)) θ)
    (h10 : ∫ θ in (0 : ℝ)..2 * π, P₁ θ = 0) (h20 : ∫ θ in (0 : ℝ)..2 * π, P₂ θ = 0)
    (h40 : ∫ θ in (0 : ℝ)..2 * π, P₄ θ = 0) (μ : ℝ) :
    |μ| * √((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P₁ θ ^ 2) = |μ| / √2 ∧
      |μ| * √((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P₂ θ ^ 2) = |μ| / √8 ∧
      |μ| * √((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P₄ θ ^ 2) = |μ| / √32 := by
  have e1 := (sec133_lambda (n := 1) one_ne_zero (P := P₁) (fun θ => by simpa using h1 θ) h10 μ).2
  have e2 := (sec133_lambda (n := 2) two_ne_zero (P := P₂) (fun θ => by simpa using h2 θ) h20 μ).2
  have e4 := (sec133_lambda (n := 4) four_ne_zero (P := P₄) (fun θ => by simpa using h4 θ) h40 μ).2
  refine ⟨e1.trans ?_, e2.trans ?_, e4.trans ?_⟩ <;> norm_num

/-- The Hamiltonian (13.6) `H(q, v) = v²/2 + (cos q - 1) + ε² sin² q/2`, `ε = λh`. -/
def Havg (ε q v : ℝ) : ℝ := v ^ 2 / 2 + (Real.cos q - 1) + ε ^ 2 * Real.sin q ^ 2 / 2

/-- `∂H/∂v = v`. -/
theorem Havg_dv (ε q v : ℝ) : HasDerivAt (fun v => Havg ε q v) v v := by
  unfold Havg
  refine ((((hasDerivAt_id v).pow 2).div_const 2).add_const _ |>.add_const _).congr_deriv ?_
  simp

/-- `∂H/∂q = -(sin q - ε² sin q cos q)`. -/
theorem Havg_dq (ε q v : ℝ) :
    HasDerivAt (fun q => Havg ε q v) (-(Real.sin q - ε ^ 2 * Real.sin q * Real.cos q)) q := by
  unfold Havg
  refine ((((Real.hasDerivAt_cos q).sub_const 1).const_add (v ^ 2 / 2)).add
    ((((Real.hasDerivAt_sin q).pow 2).const_mul (ε ^ 2)).div_const 2)).congr_deriv ?_
  push_cast
  ring

/-- **The averaged system is the system with the Hamiltonian (13.6)**: the means over the fast
angle of the right-hand sides of the exact system for `(q, v)` are `∂H/∂v` and `-∂H/∂q` for
`λ = |μ|⟨P_M²⟩^{1/2}`, `⟨P_M⟩ = 0`. -/
theorem sec133_average {P : ℝ → ℝ} (hPc : Continuous P) (hP0 : ∫ θ in (0 : ℝ)..2 * π, P θ = 0)
    {lam μ : ℝ} (hlam : lam = |μ| * √((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P θ ^ 2)) (h q v : ℝ) :
    HasDerivAt (fun v => Havg (lam * h) q v)
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (v + h * μ * P θ * Real.sin q)) v ∧
      HasDerivAt (fun q => Havg (lam * h) q v)
        (-((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (Real.sin q - h * μ * P θ * v * Real.cos q
          - h ^ 2 * μ ^ 2 * P θ ^ 2 * Real.sin q * Real.cos q))) q := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hi : IntervalIntegrable P volume 0 (2 * π) := hPc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => P θ ^ 2) volume 0 (2 * π) :=
    (hPc.pow 2).intervalIntegrable _ _
  have hnn : 0 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P θ ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hπ.le fun θ _ => sq_nonneg _)
  have hl2 : lam ^ 2 = μ ^ 2 * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P θ ^ 2) := by
    rw [hlam, mul_pow, sq_abs, Real.sq_sqrt hnn]
  have h1 : ∫ θ in (0 : ℝ)..2 * π, (v + h * μ * P θ * Real.sin q) = 2 * π * v := by
    have e : (fun θ => v + h * μ * P θ * Real.sin q) = fun θ => v + (h * μ * Real.sin q) * P θ :=
      funext fun θ => by ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hP0]
    simp
  have h2 : ∫ θ in (0 : ℝ)..2 * π, (Real.sin q - h * μ * P θ * v * Real.cos q
      - h ^ 2 * μ ^ 2 * P θ ^ 2 * Real.sin q * Real.cos q)
      = 2 * π * Real.sin q - h ^ 2 * μ ^ 2 * Real.sin q * Real.cos q
        * ∫ θ in (0 : ℝ)..2 * π, P θ ^ 2 := by
    have e : (fun θ => Real.sin q - h * μ * P θ * v * Real.cos q
        - h ^ 2 * μ ^ 2 * P θ ^ 2 * Real.sin q * Real.cos q)
        = fun θ => (Real.sin q - (h * μ * v * Real.cos q) * P θ)
          - (h ^ 2 * μ ^ 2 * Real.sin q * Real.cos q) * P θ ^ 2 := funext fun θ => by ring
    rw [e, intervalIntegral.integral_sub (intervalIntegrable_const.sub (hi.const_mul _))
      (hi2.const_mul _), intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hP0]
    simp
  constructor
  · refine (Havg_dv _ q v).congr_deriv ?_
    rw [h1]
    field_simp
  · refine (Havg_dq _ q v).congr_deriv ?_
    rw [h2, mul_pow, hl2]
    field_simp

/-- **The Laplace transform of `Z_b(s) = sinh(λs)/λ` is `(ξ² - λ²)^{-1}`** for `ξ > λ > 0`. -/
theorem sec133_laplace {lam ξ : ℝ} (hl : 0 < lam) (hξ : lam < ξ) :
    IntegrableOn (fun s => Real.exp (-(ξ * s)) * Zb lam s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-(ξ * s)) * Zb lam s = (ξ ^ 2 - lam ^ 2)⁻¹ := by
  have h1 : lam - ξ < 0 := by linarith
  have h2 : -(lam + ξ) < 0 := by linarith
  have e : (fun s => Real.exp (-(ξ * s)) * Zb lam s) = fun s =>
      (2 * lam)⁻¹ * (Real.exp ((lam - ξ) * s) - Real.exp (-(lam + ξ) * s)) := by
    funext s
    have e1 : Real.exp ((lam - ξ) * s) = Real.exp (-(ξ * s)) * Real.exp (lam * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-(lam + ξ) * s) = Real.exp (-(ξ * s)) * Real.exp (-(lam * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, e2, Zb, Real.sinh_eq]
    field_simp
  have i1 := integrableOn_exp_mul_Ioi h1 0
  have i2 := integrableOn_exp_mul_Ioi h2 0
  rw [e]
  refine ⟨(i1.sub i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i1 i2, integral_exp_mul_Ioi h1, integral_exp_mul_Ioi h2]
  have h3 : lam - ξ ≠ 0 := h1.ne
  have h4 : lam + ξ ≠ 0 := by linarith
  have h5 : ξ ^ 2 - lam ^ 2 ≠ 0 := by nlinarith
  simp only [mul_zero, Real.exp_zero]
  have h6 : -(lam + ξ) ≠ 0 := by linarith
  field_simp
  ring

/-! ## Section 13.3: the separatrix of the averaged system -/

/-- `σ_λ = √(1 - λ²h²)`, `ε = λh`. -/
def sigAvg (ε : ℝ) : ℝ := √(1 - ε ^ 2)

/-- The right-hand side `-tanh σt/√(σ² + ε² tanh² σt)` of the formula for `cos(q/2)`, `ε = λh`. -/
def cosHalfAvg (ε t : ℝ) : ℝ :=
  -(Real.tanh (sigAvg ε * t) / √(sigAvg ε ^ 2 + ε ^ 2 * Real.tanh (sigAvg ε * t) ^ 2))

/-- The velocity `v = 2σ² cosh σt/(cosh² σt - ε²)` on the separatrix. -/
def velAvg (ε t : ℝ) : ℝ :=
  2 * sigAvg ε ^ 2 * Real.cosh (sigAvg ε * t) / (Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)

/-- `σ > 0`, `σ² = 1 - ε²`. -/
theorem sigAvg_facts {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    0 < sigAvg ε ∧ sigAvg ε ^ 2 = 1 - ε ^ 2 := by
  have h2 : 0 < 1 - ε ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr h2, Real.sq_sqrt h2.le⟩

/-- `cos(q/2) = -sinh σt/√N`, `N = cosh² σt - ε² > 0`. -/
theorem cosHalfAvg_eq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    0 < Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2 ∧
      cosHalfAvg ε t = -(Real.sinh (sigAvg ε * t) / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)) := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh (sigAvg ε * t) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh (sigAvg ε * t) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ Real.one_le_cosh _
  have hCS : C ^ 2 - S ^ 2 = 1 := by rw [hC, hS]; exact Real.cosh_sq_sub_sinh_sq _
  have hN : 0 < C ^ 2 - ε ^ 2 := by nlinarith
  have hC0 : 0 < C := by linarith
  unfold cosHalfAvg
  rw [Real.tanh_eq_sinh_div_cosh, ← hC, ← hS]
  refine ⟨hN, ?_⟩
  have e : sigAvg ε ^ 2 + ε ^ 2 * (S / C) ^ 2 = (C ^ 2 - ε ^ 2) / C ^ 2 := by
    rw [hσ2, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-ε ^ 2) * hCS
  rw [e, Real.sqrt_div hN.le, Real.sqrt_sq hC0.le]
  have hN' : √(C ^ 2 - ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  field_simp

/-- `-1 < cos(q/2) < 1`, `1 - cos²(q/2) = σ²/N`. -/
theorem cosHalfAvg_facts {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    -1 < cosHalfAvg ε t ∧ cosHalfAvg ε t < 1 ∧
      √(1 - cosHalfAvg ε t ^ 2) = sigAvg ε / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  obtain ⟨hN, hy⟩ := cosHalfAvg_eq h0 h1 t
  have hCS : Real.cosh (sigAvg ε * t) ^ 2 - Real.sinh (sigAvg ε * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  obtain ⟨N, hNe⟩ : ∃ N, N = Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2 := ⟨_, rfl⟩
  rw [← hNe] at hN hy ⊢
  have hs : √N ^ 2 = N := Real.sq_sqrt hN.le
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN
  have e : 1 - cosHalfAvg ε t ^ 2 = (sigAvg ε / √N) ^ 2 := by
    rw [hy, neg_sq, div_pow, div_pow, hs]
    field_simp
    linear_combination hNe + hCS - hσ2
  have hpos : 0 < 1 - cosHalfAvg ε t ^ 2 := by rw [e]; positivity
  have habs : |cosHalfAvg ε t| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    linarith
  exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2, by rw [e, Real.sqrt_sq (by positivity)]⟩

/-- The separatrix `q(t) = 2 arccos(-tanh σt/√(σ² + ε² tanh² σt))`. -/
def sepAvg (ε t : ℝ) : ℝ := 2 * Real.arccos (cosHalfAvg ε t)

/-- `sin(q/2) = σ/√N`. -/
theorem sepAvg_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    sepAvg ε t ∈ Ioo 0 (2 * π) ∧ Real.cos (sepAvg ε t / 2) = cosHalfAvg ε t ∧
      Real.sin (sepAvg ε t / 2) = sigAvg ε / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := by
  obtain ⟨hy1, hy2, hy3⟩ := cosHalfAvg_facts h0 h1 t
  have e : sepAvg ε t / 2 = Real.arccos (cosHalfAvg ε t) := by unfold sepAvg; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := Real.arccos_pos.mpr hy2
    unfold sepAvg
    linarith
  · have h3 : Real.arccos (cosHalfAvg ε t) < π := by
      refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h4 => ?_
      have := Real.arccos_eq_pi.mp h4
      linarith
    unfold sepAvg
    linarith
  · rw [e, Real.cos_arccos hy1.le hy2.le]
  · rw [e, Real.sin_arccos, hy3]

/-- The function with values in `(0, 2π)` is determined by `cos(q/2)`. -/
theorem sepAvg_unique {ε : ℝ} {q : ℝ → ℝ}
    (hq : ∀ t, q t ∈ Ioo 0 (2 * π) ∧ Real.cos (q t / 2) = cosHalfAvg ε t) : q = sepAvg ε := by
  funext t
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq t
  unfold sepAvg
  rw [← h3, Real.arccos_cos (by linarith) (by linarith)]
  ring

/-- For `λh = 0` it is the unperturbed separatrix `q⁰(t) = 4 arctan e^t` (3.1),
`cos(q⁰/2) = -tanh t`. -/
theorem sepAvg_zero : sepAvg 0 = q0 ∧ ∀ t, cosHalfAvg 0 t = -Real.tanh t := by
  have h1 : ∀ t, cosHalfAvg 0 t = -Real.tanh t := fun t => by
    unfold cosHalfAvg sigAvg
    simp
  refine ⟨(sepAvg_unique fun t => ⟨⟨?_, ?_⟩, ?_⟩).symm, h1⟩
  · have := Real.arctan_pos.mpr (Real.exp_pos t)
    unfold q0
    linarith
  · have := Real.arctan_lt_pi_div_two (Real.exp t)
    unfold q0
    linarith
  · have e : q0 t / 2 = 2 * Real.arctan (Real.exp t) := by unfold q0; ring
    have h2 := Real.exp_pos t
    have h3 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    rw [e, cos_two_arctan, h1, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h3]
    field_simp
    ring

/-- The derivative of the inner function: `(sinh σt/√N)' = σ³ cosh σt/(N√N)`. -/
theorem hasDerivAt_cosHalfAvg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    HasDerivAt (cosHalfAvg ε) (-(sigAvg ε ^ 3 * Real.cosh (sigAvg ε * t)
      / ((Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) * √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)))) t := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  obtain ⟨hN, -⟩ := cosHalfAvg_eq h0 h1 t
  have hfun : cosHalfAvg ε
      = fun t => -(Real.sinh (sigAvg ε * t) / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)) :=
    funext fun t => (cosHalfAvg_eq h0 h1 t).2
  have hl : HasDerivAt (fun t : ℝ => sigAvg ε * t) (sigAvg ε) t := by
    simpa using (hasDerivAt_id t).const_mul (sigAvg ε)
  have hNd : HasDerivAt (fun t => Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)
      (2 * Real.cosh (sigAvg ε * t) * (Real.sinh (sigAvg ε * t) * sigAvg ε)) t := by
    refine ((hl.cosh.pow 2).sub_const (ε ^ 2)).congr_deriv ?_
    push_cast
    ring
  have hs0 : 0 < √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := Real.sqrt_pos.mpr hN
  have h2 := (hl.sinh.div (hNd.sqrt hN.ne') hs0.ne').neg
  rw [hfun]
  refine h2.congr_deriv ?_
  have hCS : Real.cosh (sigAvg ε * t) ^ 2 - Real.sinh (sigAvg ε * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh (sigAvg ε * t) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh (sigAvg ε * t) := ⟨_, rfl⟩
  obtain ⟨σ, hσe⟩ : ∃ σ, σ = sigAvg ε := ⟨_, rfl⟩
  rw [← hC, ← hS] at hCS
  rw [← hC] at hN hs0
  rw [← hC, ← hS, ← hσe]
  rw [← hσe] at hσ2
  obtain ⟨R, hR⟩ : ∃ R, R = √(C ^ 2 - ε ^ 2) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = C ^ 2 - ε ^ 2 := by rw [hR]; exact Real.sq_sqrt hN.le
  rw [← hR] at hs0 ⊢
  rw [← hR2]
  have h3 : R ^ 2 - S ^ 2 = σ ^ 2 := by linear_combination hR2 + hCS - hσ2
  have h4 : σ ^ 3 * C / (R ^ 2 * R) = C * σ * (R ^ 2 - S ^ 2) / (R ^ 2 * R) := by
    rw [h3]
    ring
  rw [h4]
  field_simp

/-- `arccos' x = -1/√(1 - x²)` for `-1 < x < 1`. -/
theorem s133_arccos {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt Real.arccos (-(√(1 - x ^ 2)))⁻¹ x := by
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have h3 := Real.hasDerivAt_cos (Real.arccos x)
  rw [Real.sin_arccos] at h3
  refine h3.of_local_left_inverse Real.continuous_arccos.continuousAt (neg_ne_zero.mpr hs.ne') ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact Real.cos_arccos hy.1.le hy.2.le

/-- `q' = v` on the separatrix. -/
theorem hasDerivAt_sepAvg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    HasDerivAt (sepAvg ε) (velAvg ε t) t := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  obtain ⟨hN, -⟩ := cosHalfAvg_eq h0 h1 t
  obtain ⟨hy1, hy2, hy3⟩ := cosHalfAvg_facts h0 h1 t
  have h2 := ((s133_arccos hy1 hy2).comp t (hasDerivAt_cosHalfAvg h0 h1 t)).const_mul 2
  refine h2.congr_deriv ?_
  rw [hy3]
  unfold velAvg
  have hs0 : 0 < √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := Real.sqrt_pos.mpr hN
  have hN0 := hN.ne'
  field_simp

/-- The angles on the separatrix: `sin q = -2σ sinh σt/N`, `cos q = (sinh² σt - σ²)/N`. -/
theorem sepAvg_angles {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    Real.sin (sepAvg ε t) = -(2 * sigAvg ε * Real.sinh (sigAvg ε * t)
        / (Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)) ∧
      Real.cos (sepAvg ε t) = (Real.sinh (sigAvg ε * t) ^ 2 - sigAvg ε ^ 2)
        / (Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := by
  obtain ⟨hN, hy⟩ := cosHalfAvg_eq h0 h1 t
  obtain ⟨-, hc, hs⟩ := sepAvg_half h0 h1 t
  have e : sepAvg ε t = 2 * (sepAvg ε t / 2) := by ring
  have hs0 : 0 < √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := Real.sqrt_pos.mpr hN
  have hs2 : √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) ^ 2 = Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2 :=
    Real.sq_sqrt hN.le
  rw [hy] at hc
  constructor
  · rw [e, Real.sin_two_mul, hc, hs]
    calc _ = -(2 * sigAvg ε * Real.sinh (sigAvg ε * t)
          / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) ^ 2) := by
          field_simp
      _ = _ := by rw [hs2]
  · rw [e, Real.cos_two_mul', hc, hs, neg_sq, div_pow, div_pow, hs2, ← sub_div]

/-- `v' = sin q - ε² sin q cos q` on the separatrix. -/
theorem hasDerivAt_velAvg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    HasDerivAt (velAvg ε) (Real.sin (sepAvg ε t)
      - ε ^ 2 * Real.sin (sepAvg ε t) * Real.cos (sepAvg ε t)) t := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  obtain ⟨hN, -⟩ := cosHalfAvg_eq h0 h1 t
  obtain ⟨hsin, hcos⟩ := sepAvg_angles h0 h1 t
  have hl : HasDerivAt (fun t : ℝ => sigAvg ε * t) (sigAvg ε) t := by
    simpa using (hasDerivAt_id t).const_mul (sigAvg ε)
  have hNd : HasDerivAt (fun t => Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)
      (2 * Real.cosh (sigAvg ε * t) * (Real.sinh (sigAvg ε * t) * sigAvg ε)) t := by
    refine ((hl.cosh.pow 2).sub_const (ε ^ 2)).congr_deriv ?_
    push_cast
    ring
  have h2 := (hl.cosh.const_mul (2 * sigAvg ε ^ 2)).div hNd hN.ne'
  unfold velAvg
  refine h2.congr_deriv ?_
  rw [hsin, hcos]
  have hCS : Real.cosh (sigAvg ε * t) ^ 2 - Real.sinh (sigAvg ε * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh (sigAvg ε * t) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh (sigAvg ε * t) := ⟨_, rfl⟩
  obtain ⟨σ, hσe⟩ : ∃ σ, σ = sigAvg ε := ⟨_, rfl⟩
  rw [← hC, ← hS] at hCS
  rw [← hC] at hN
  rw [← hC, ← hS, ← hσe]
  rw [← hσe] at hσ2
  have hN0 := hN.ne'
  have e1 : -(2 * σ * S / (C ^ 2 - ε ^ 2)) - ε ^ 2 * -(2 * σ * S / (C ^ 2 - ε ^ 2))
      * ((S ^ 2 - σ ^ 2) / (C ^ 2 - ε ^ 2))
      = -(2 * σ * S * ((C ^ 2 - ε ^ 2) - ε ^ 2 * (S ^ 2 - σ ^ 2))) / (C ^ 2 - ε ^ 2) ^ 2 := by
    field_simp
    ring
  rw [e1]
  congr 1
  linear_combination (-2 * σ * S * C ^ 2) * hσ2 + (2 * σ * S * ε ^ 2) * hCS

/-- **The separatrix of the averaged system** (Section 13.3). For `0 ≤ λh < 1`,
`σ_λ = √(1 - λ²h²)`, `ε = λh`, there is exactly one function `q` with values in `(0, 2π)` and
`cos(q/2) = -tanh σt/√(σ² + ε² tanh² σt)`. It solves the averaged system `q' = v`,
`v' = sin q - ε² sin q cos q`, `v > 0`, its energy (13.6) is zero, and `(q, v)` tends to `(0, 0)`
as `t → -∞` and to `(2π, 0)` as `t → +∞`. -/
theorem sec133_separatrix {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ∃ q v : ℝ → ℝ, (∀ t, q t ∈ Ioo 0 (2 * π) ∧ Real.cos (q t / 2) = cosHalfAvg ε t) ∧
      (∀ q' : ℝ → ℝ, (∀ t, q' t ∈ Ioo 0 (2 * π) ∧ Real.cos (q' t / 2) = cosHalfAvg ε t) →
        q' = q) ∧
      (∀ t, HasDerivAt q (v t) t ∧
        HasDerivAt v (Real.sin (q t) - ε ^ 2 * Real.sin (q t) * Real.cos (q t)) t) ∧
      (∀ t, 0 < v t ∧ Havg ε (q t) (v t) = 0) ∧
      Tendsto q atBot (𝓝 0) ∧ Tendsto q atTop (𝓝 (2 * π)) ∧
      Tendsto v atBot (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  have hcoshT : Tendsto (fun t => Real.cosh (sigAvg ε * t)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun t => Real.exp (sigAvg ε * t) / 2) ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      change Real.exp (sigAvg ε * t) / 2 ≤ Real.cosh (sigAvg ε * t)
      rw [Real.cosh_eq]
      have := Real.exp_pos (-(sigAvg ε * t))
      linarith
    · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hσ)).atTop_div_const
        two_pos
  have hcoshB : Tendsto (fun t => Real.cosh (sigAvg ε * t)) atBot atTop := by
    have h2 := hcoshT.comp tendsto_neg_atBot_atTop
    refine h2.congr fun t => ?_
    rw [Function.comp_apply, mul_neg, Real.cosh_neg]
  -- `σ²/N → 0`, hence `cos²(q/2) → 1`
  have hNinf : ∀ l : Filter ℝ, Tendsto (fun t => Real.cosh (sigAvg ε * t)) l atTop →
      Tendsto (fun t => sigAvg ε / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)) l (𝓝 0) ∧
        Tendsto (velAvg ε) l (𝓝 0) := by
    intro l hl
    have hinv : Tendsto (fun t => 2 / Real.cosh (sigAvg ε * t)) l (𝓝 0) := hl.const_div_atTop 2
    have hle : ∀ t, sigAvg ε / √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)
        ≤ 2 / Real.cosh (sigAvg ε * t) ∧ velAvg ε t ≤ 2 / Real.cosh (sigAvg ε * t) := by
      intro t
      obtain ⟨hN, -⟩ := cosHalfAvg_eq h0 h1 t
      have hC1 : 1 ≤ Real.cosh (sigAvg ε * t) := Real.one_le_cosh _
      -- `N ≥ σ² C²`
      have hNC : sigAvg ε ^ 2 * Real.cosh (sigAvg ε * t) ^ 2
          ≤ Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2 := by
        rw [hσ2]
        have h3 : 1 ≤ Real.cosh (sigAvg ε * t) ^ 2 := one_le_pow₀ hC1
        nlinarith [sq_nonneg ε]
      constructor
      · have h3 : sigAvg ε * Real.cosh (sigAvg ε * t)
            ≤ √(Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := by
          rw [Real.le_sqrt (by positivity) hN.le, mul_pow]
          exact hNC
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN) (by linarith)]
        have h4 := Real.sqrt_nonneg (Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2)
        linarith
      · unfold velAvg
        rw [div_le_div_iff₀ hN (by linarith)]
        nlinarith
    refine ⟨squeeze_zero (fun t => by positivity) (fun t => (hle t).1) hinv,
      squeeze_zero (fun t => ?_) (fun t => (hle t).2) hinv⟩
    obtain ⟨hN, -⟩ := cosHalfAvg_eq h0 h1 t
    unfold velAvg
    positivity
  -- the limits of `q`: `sin(q/2) → 0` and the sign of `cos(q/2)`
  have hpi := Real.pi_pos
  have hBot : Tendsto (sepAvg ε) atBot (𝓝 0) := by
    have h2 := (Real.continuous_arcsin.tendsto 0).comp (hNinf atBot hcoshB).1
    rw [Real.arcsin_zero] at h2
    have h3 := h2.const_mul 2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    obtain ⟨⟨hq1, hq2⟩, hc, hs⟩ := sepAvg_half h0 h1 t
    have hy : 0 ≤ cosHalfAvg ε t := by
      obtain ⟨hN, hy⟩ := cosHalfAvg_eq h0 h1 t
      rw [hy, ← neg_div]
      have h4 : Real.sinh (sigAvg ε * t) ≤ 0 :=
        Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hσ.le ht)
      exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hle : sepAvg ε t / 2 ≤ π / 2 := by
      by_contra hcon
      have h5 := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.mp hcon) (by linarith)
      rw [hc] at h5
      linarith
    rw [Function.comp_apply, ← hs, Real.arcsin_sin (by linarith) hle]
    ring
  have hTop : Tendsto (sepAvg ε) atTop (𝓝 (2 * π)) := by
    have h2 := (Real.continuous_arcsin.tendsto 0).comp (hNinf atTop hcoshT).1
    rw [Real.arcsin_zero] at h2
    have h3 := (h2.const_sub π).const_mul 2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨⟨hq1, hq2⟩, hc, hs⟩ := sepAvg_half h0 h1 t
    have hy : cosHalfAvg ε t ≤ 0 := by
      obtain ⟨hN, hy⟩ := cosHalfAvg_eq h0 h1 t
      rw [hy]
      have h4 : 0 ≤ Real.sinh (sigAvg ε * t) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hσ.le ht)
      have := div_nonneg h4 (Real.sqrt_nonneg (Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2))
      linarith
    have hle : π / 2 ≤ sepAvg ε t / 2 := by
      by_contra hcon
      have h5 := Real.cos_pos_of_mem_Ioo ⟨by linarith, not_le.mp hcon⟩
      rw [hc] at h5
      linarith
    rw [Function.comp_apply, ← hs, ← Real.sin_pi_sub, Real.arcsin_sin (by linarith) (by linarith)]
    ring
  refine ⟨sepAvg ε, velAvg ε, fun t => ⟨(sepAvg_half h0 h1 t).1, (sepAvg_half h0 h1 t).2.1⟩,
    fun q' hq' => sepAvg_unique hq', fun t => ⟨hasDerivAt_sepAvg h0 h1 t,
      hasDerivAt_velAvg h0 h1 t⟩, fun t => ?_, hBot, hTop, (hNinf atBot hcoshB).2,
    (hNinf atTop hcoshT).2⟩
  obtain ⟨hN, -⟩ := cosHalfAvg_eq h0 h1 t
  obtain ⟨hsin, hcos⟩ := sepAvg_angles h0 h1 t
  have hC1 : 1 ≤ Real.cosh (sigAvg ε * t) := Real.one_le_cosh _
  constructor
  · unfold velAvg
    positivity
  · unfold Havg
    rw [hsin, hcos]
    unfold velAvg
    have hCS : Real.cosh (sigAvg ε * t) ^ 2 - Real.sinh (sigAvg ε * t) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hS2 : Real.sinh (sigAvg ε * t) ^ 2 = Real.cosh (sigAvg ε * t) ^ 2 - 1 := by linarith
    have hN0 := hN.ne'
    have hσ4 : sigAvg ε ^ 4 = (1 - ε ^ 2) ^ 2 := by rw [← hσ2]; ring
    field_simp
    rw [hS2, hσ4, hσ2]
    ring

/-! ## Section 13.3: the complex singularities (13.7) -/

/-- **The singularities (13.7)**: the zeros of the function under the square root in the formula
for `cos(q/2)`, `0 < ε = λh < 1`. The denominator vanishes exactly at the points
`t = (i/σ)(π/2 ∓ arcsin ε + kπ)`, `k ∈ ℤ`; formula (13.7) gives those with `k = 0`. (At the poles of
`tanh σt`, where `Complex.tanh` is zero in Lean, the left-hand side is `σ² ≠ 0`.) -/
theorem sec133_sing {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (t : ℂ) :
    (sigAvg ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * Complex.tanh (sigAvg ε * t) ^ 2 = 0 ↔
      ∃ k : ℤ, t = I / sigAvg ε * (π / 2 - Real.arcsin ε + k * π) ∨
        t = I / sigAvg ε * (π / 2 + Real.arcsin ε + k * π) := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0.le h1
  have hσC : (sigAvg ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hσ2C : (sigAvg ε : ℂ) ^ 2 = 1 - (ε : ℂ) ^ 2 := by exact_mod_cast hσ2
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.arcsin ε := ⟨_, rfl⟩
  have hsin : Complex.sin β = ε := by
    rw [hβ, ← Complex.ofReal_sin, Real.sin_arcsin (by linarith) h1.le]
  -- `z = -iσt`, `cosh σt = cos z`
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = -(I * (sigAvg ε * t)) := ⟨_, rfl⟩
  have hzt : (sigAvg ε : ℂ) * t = z * I := by
    rw [hz]
    linear_combination (sigAvg ε * t : ℂ) * I_mul_I
  have htz : ∀ w : ℂ, t = I / sigAvg ε * w ↔ z = w := by
    intro w
    constructor
    · intro h2
      rw [hz, h2]
      field_simp
      linear_combination (-w) * I_sq
    · intro h2
      rw [← h2]
      have h3 : t = z * I / sigAvg ε := by
        rw [eq_div_iff hσC, ← hzt]
        ring
      rw [h3]
      ring
  -- the equation is `cos² z = ε²`
  have hmain : (sigAvg ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * Complex.tanh (sigAvg ε * t) ^ 2 = 0 ↔
      Complex.cos z ^ 2 = ε ^ 2 := by
    rw [hzt, Complex.tanh_eq_sinh_div_cosh, Complex.cosh_mul_I, Complex.sinh_mul_I]
    have hcs := Complex.sin_sq_add_cos_sq z
    by_cases hc : Complex.cos z = 0
    · rw [hc, div_zero]
      constructor
      · intro h2
        exfalso
        apply hσC
        have h3 : (sigAvg ε : ℂ) ^ 2 = 0 := by linear_combination h2
        exact pow_eq_zero_iff two_ne_zero |>.mp h3
      · intro h2
        exfalso
        apply hεC
        have h3 : (ε : ℂ) ^ 2 = 0 := by rw [← h2]; ring
        exact pow_eq_zero_iff two_ne_zero |>.mp h3
    · have e : (sigAvg ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (Complex.sin z * I / Complex.cos z) ^ 2
          = (Complex.cos z ^ 2 - ε ^ 2) / Complex.cos z ^ 2 := by
        rw [hσ2C, eq_div_iff (pow_ne_zero 2 hc)]
        have e1 : (1 - (ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (Complex.sin z * I / Complex.cos z) ^ 2)
            * Complex.cos z ^ 2 = (1 - (ε : ℂ) ^ 2) * Complex.cos z ^ 2
              + (ε : ℂ) ^ 2 * (Complex.sin z ^ 2 * I ^ 2) := by
          field_simp
        rw [e1]
        linear_combination (ε : ℂ) ^ 2 * Complex.sin z ^ 2 * I_sq - (ε : ℂ) ^ 2 * hcs
      rw [e, div_eq_zero_iff, sub_eq_zero]
      exact ⟨fun h2 => h2.resolve_right (pow_ne_zero 2 hc), Or.inl⟩
  -- `cos 2z = cos 2(π/2 - β)`
  have hdouble : Complex.cos z ^ 2 = ε ^ 2 ↔
      Complex.cos (2 * z) = Complex.cos (2 * (π / 2 - β)) := by
    have h2 : Complex.cos (π / 2 - β) = ε := by rw [Complex.cos_pi_div_two_sub, hsin]
    rw [Complex.cos_two_mul, Complex.cos_two_mul, h2]
    constructor
    · intro h3
      rw [h3]
    · intro h3
      linear_combination (1 / 2 : ℂ) * h3
  rw [hmain, hdouble, Complex.cos_eq_cos_iff, ← hβ]
  constructor
  · rintro ⟨k, h2 | h2⟩
    · refine ⟨-k, Or.inl ((htz _).mpr ?_)⟩
      push_cast
      linear_combination (-1 / 2 : ℂ) * h2
    · refine ⟨k - 1, Or.inr ((htz _).mpr ?_)⟩
      push_cast
      linear_combination (1 / 2 : ℂ) * h2
  · rintro ⟨k, h2 | h2⟩
    · refine ⟨-k, Or.inl ?_⟩
      rw [(htz _).mp h2]
      push_cast
      ring
    · refine ⟨k + 1, Or.inr ?_⟩
      rw [(htz _).mp h2]
      push_cast
      ring

/-- In the period strip `0 < Im σt < π` the zeros are exactly the two points (13.7). -/
theorem sec133_sing_strip {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {t : ℂ} (ht0 : 0 < sigAvg ε * t.im)
    (ht1 : sigAvg ε * t.im < π) :
    (sigAvg ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * Complex.tanh (sigAvg ε * t) ^ 2 = 0 ↔
      t = I / sigAvg ε * (π / 2 - Real.arcsin ε) ∨ t = I / sigAvg ε * (π / 2 + Real.arcsin ε) := by
  obtain ⟨hσ, -⟩ := sigAvg_facts h0.le h1
  have hβ0 : 0 < Real.arcsin ε := Real.arcsin_pos.mpr h0
  have hβ1 : Real.arcsin ε < π / 2 := by
    refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) fun h2 => ?_
    have h3 := Real.sin_arcsin (by linarith : -1 ≤ ε) h1.le
    rw [h2, Real.sin_pi_div_two] at h3
    linarith
  have hπ := Real.pi_pos
  have him : ∀ x : ℝ, t = I / sigAvg ε * (x : ℂ) → sigAvg ε * t.im = x := by
    intro x h2
    have h3 : t = ((x / sigAvg ε : ℝ) : ℂ) * I := by
      rw [h2]
      push_cast
      ring
    rw [h3, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    field_simp
  have hk0 : ∀ (k : ℤ) (x : ℝ), 0 < x → x < π → 0 < x + k * π → x + k * π < π → k = 0 := by
    intro k x hx0 hx1 h2 h3
    have h4 : (-1 : ℝ) < k := by
      by_contra hcon
      have h5 := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hπ.le
      linarith
    have h5 : (k : ℝ) < 1 := by
      by_contra hcon
      have h6 := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hπ.le
      linarith
    have h6 : (-1 : ℤ) < k := by exact_mod_cast h4
    have h7 : k < (1 : ℤ) := by exact_mod_cast h5
    omega
  rw [sec133_sing h0 h1]
  constructor
  · rintro ⟨k, h2 | h2⟩
    · have h3 := him (π / 2 - Real.arcsin ε + k * π) (by rw [h2]; push_cast; ring)
      have hk := hk0 k (π / 2 - Real.arcsin ε) (by linarith) (by linarith) (by linarith)
        (by linarith)
      left
      rw [h2, hk]
      push_cast
      ring
    · have h3 := him (π / 2 + Real.arcsin ε + k * π) (by rw [h2]; push_cast; ring)
      have hk := hk0 k (π / 2 + Real.arcsin ε) (by linarith) (by linarith) (by linarith)
        (by linarith)
      right
      rw [h2, hk]
      push_cast
      ring
  · rintro (h2 | h2)
    · exact ⟨0, Or.inl (by rw [h2]; push_cast; ring)⟩
    · exact ⟨0, Or.inr (by rw [h2]; push_cast; ring)⟩

/-- **The zeros are simple**, so `cos(q/2)`, and with it `q`, has branch points there: at a zero of
`σ² + ε² tanh² σt` its derivative `2ε²σ tanh σt/cosh² σt` does not vanish. -/
theorem sec133_sing_simple {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {t : ℂ}
    (ht : (sigAvg ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * Complex.tanh (sigAvg ε * t) ^ 2 = 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt
      (fun t : ℂ => (sigAvg ε : ℂ) ^ 2 + (ε : ℂ) ^ 2 * Complex.tanh (sigAvg ε * t) ^ 2) d t := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0.le h1
  have hσC : (sigAvg ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hT : Complex.tanh (sigAvg ε * t) ≠ 0 := by
    intro h2
    rw [h2] at ht
    apply hσC
    have h3 : (sigAvg ε : ℂ) ^ 2 = 0 := by linear_combination ht
    exact pow_eq_zero_iff two_ne_zero |>.mp h3
  have hC : Complex.cosh (sigAvg ε * t) ≠ 0 := by
    intro h2
    apply hT
    rw [Complex.tanh_eq_sinh_div_cosh, h2, div_zero]
  have hl : HasDerivAt (fun t : ℂ => (sigAvg ε : ℂ) * t) (sigAvg ε : ℂ) t := by
    simpa using (hasDerivAt_id t).const_mul (sigAvg ε : ℂ)
  have hcs := Complex.cosh_sq_sub_sinh_sq (sigAvg ε * t)
  have htanh : HasDerivAt (fun t : ℂ => Complex.tanh (sigAvg ε * t))
      ((sigAvg ε : ℂ) / Complex.cosh (sigAvg ε * t) ^ 2) t := by
    have h2 := hl.csinh.div hl.ccosh hC
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · congr 1
      linear_combination (sigAvg ε : ℂ) * hcs
    · exact Complex.tanh_eq_sinh_div_cosh _
  refine ⟨_, ?_, ((htanh.pow 2).const_mul ((ε : ℂ) ^ 2)).const_add ((sigAvg ε : ℂ) ^ 2)⟩
  refine mul_ne_zero (pow_ne_zero 2 hεC) (mul_ne_zero (mul_ne_zero (by norm_num) ?_)
    (div_ne_zero hσC (pow_ne_zero 2 hC)))
  exact pow_ne_zero _ hT

/-- **The distances from the real axis**: of the two points (13.7) one is nearer to the real axis
than the pole `iπ/2` of the unperturbed separatrix and the other is farther. -/
theorem sec133_sing_dist {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < 1 / sigAvg ε * (π / 2 - Real.arcsin ε) ∧
      1 / sigAvg ε * (π / 2 - Real.arcsin ε) < π / 2 ∧
      π / 2 < 1 / sigAvg ε * (π / 2 + Real.arcsin ε) := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0.le h1
  have hσ1 : sigAvg ε < 1 := by nlinarith [mul_pos h0 h0]
  have hβ0 : 0 < Real.arcsin ε := Real.arcsin_pos.mpr h0
  have hβ1 : Real.arcsin ε < π / 2 := by
    refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) fun h2 => ?_
    have h3 := Real.sin_arcsin (by linarith : -1 ≤ ε) h1.le
    rw [h2, Real.sin_pi_div_two] at h3
    linarith
  have hπ := Real.pi_pos
  have hc : Real.sin (π / 2 - Real.arcsin ε) = sigAvg ε := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    rfl
  refine ⟨mul_pos (by positivity) (by linarith), ?_, ?_⟩
  · have h2 := Real.mul_lt_sin (x := π / 2 - Real.arcsin ε) (by linarith) (by linarith)
    rw [hc] at h2
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hσ]
    have h3 : 2 / π * (π / 2 - Real.arcsin ε) * (π / 2) = π / 2 - Real.arcsin ε := by
      field_simp
    have h4 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < π / 2)
    rw [h3] at h4
    linarith
  · rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hσ]
    have h4 := mul_lt_mul_of_pos_left hσ1 (by positivity : 0 < π / 2)
    linarith

/-- **The expansion in (13.7)**: `(1/σ)(π/2 ∓ arcsin λh) = π/2 ∓ λh + O(λ²h²)`, with the constant
`3` for `0 ≤ λh ≤ 1/2`. -/
theorem sec133_sing_asymp {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    |1 / sigAvg ε * (π / 2 - Real.arcsin ε) - (π / 2 - ε)| ≤ 3 * ε ^ 2 ∧
      |1 / sigAvg ε * (π / 2 + Real.arcsin ε) - (π / 2 + ε)| ≤ 3 * ε ^ 2 := by
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 (by linarith)
  have hπ3 := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  have hσ1 : sigAvg ε ≤ 1 := by nlinarith [sq_nonneg ε]
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  -- `1 ≤ 1/σ ≤ 1 + ε²`
  have hi1 : 1 ≤ 1 / sigAvg ε := by rw [le_div_iff₀ hσ]; linarith
  have hi2 : 1 / sigAvg ε ≤ 1 + ε ^ 2 := by
    rw [div_le_iff₀ hσ]
    have h2 : 1 ≤ ((1 + ε ^ 2) * sigAvg ε) ^ 2 := by
      rw [mul_pow, hσ2]
      obtain ⟨x, hx⟩ : ∃ x, x = ε ^ 2 := ⟨_, rfl⟩
      rw [← hx] at hε2 ⊢
      have hx0 : 0 ≤ x := by rw [hx]; positivity
      have h3 : 0 ≤ 1 - x - x ^ 2 := by nlinarith
      nlinarith [mul_nonneg hx0 h3]
    have h3 : 0 ≤ (1 + ε ^ 2) * sigAvg ε := by positivity
    nlinarith
  -- `ε ≤ arcsin ε ≤ ε + ε²/2`
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.arcsin ε := ⟨_, rfl⟩
  have hsin : Real.sin β = ε := by rw [hβ, Real.sin_arcsin (by linarith) (by linarith)]
  have hβ0 : 0 ≤ β := hβ ▸ Real.arcsin_nonneg.mpr h0
  have hβ1 : β ≤ π / 2 := hβ ▸ Real.arcsin_le_pi_div_two _
  have hβε : ε ≤ β := by
    have := Real.sin_le hβ0
    linarith
  have hβ2 : β ≤ 8 / 5 * ε := by
    have h2 := Real.mul_le_sin hβ0 hβ1
    rw [hsin, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h2
    have h3 := mul_le_mul_of_nonneg_left hπ4.le h0
    linarith
  have hβ3 : β - ε ≤ ε ^ 2 / 2 := by
    rcases hβ0.eq_or_lt with h2 | h2
    · rw [← h2]
      linarith [sq_nonneg ε]
    · have h3 := Real.sin_gt_sub_cube h2
      rw [hsin] at h3
      have h4 : β ^ 3 ≤ (8 / 5 * ε) ^ 3 := pow_le_pow_left₀ hβ0 hβ2 3
      have h5 : (8 / 5 * ε) ^ 3 = 512 / 125 * ε * ε ^ 2 := by ring
      have h6 : 512 / 125 * ε * ε ^ 2 ≤ 512 / 125 * (1 / 2) * ε ^ 2 := by gcongr
      nlinarith [sq_nonneg ε]
  rw [← hβ]
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / sigAvg ε := ⟨_, rfl⟩
  rw [← hi] at hi1 hi2 ⊢
  have hβ4 : β ≤ 4 / 5 := by linarith
  have hsq := sq_nonneg ε
  constructor
  · have e : i * (π / 2 - β) - (π / 2 - ε) = (i - 1) * (π / 2 - β) - (β - ε) := by ring
    have h2 : 0 ≤ (i - 1) * (π / 2 - β) := mul_nonneg (by linarith) (by linarith)
    have h3 : (i - 1) * (π / 2 - β) ≤ ε ^ 2 * 2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hsq
    rw [e, abs_le]
    constructor <;> linarith
  · have e : i * (π / 2 + β) - (π / 2 + ε) = (i - 1) * (π / 2 + β) + (β - ε) := by ring
    have h2 : 0 ≤ (i - 1) * (π / 2 + β) := mul_nonneg (by linarith) (by linarith)
    have h3 : (i - 1) * (π / 2 + β) ≤ ε ^ 2 * (5 / 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hsq
    rw [e, abs_le]
    constructor <;> linarith

/-! ## The inner variable -/

/-- `(1 - cos q)/2 = sin²(q/2)`, half the kernel of the first variation (6.3), on the separatrix of
the averaged system as a function of complex time: `σ²/(cosh² σt - ε²)`; for `ε = 0` it is
`cosh^{-2} t`. -/
def sinHalfSq (ε : ℝ) (t : ℂ) : ℂ :=
  (sigAvg ε : ℂ) ^ 2 / (Complex.cosh (sigAvg ε * t) ^ 2 - (ε : ℂ) ^ 2)

/-- For real `t` it is `1 - cos²(q/2)`. -/
theorem sinHalfSq_ofReal {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℝ) :
    sinHalfSq ε t = ((1 - cosHalfAvg ε t ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hN, hy⟩ := cosHalfAvg_eq h0 h1 t
  obtain ⟨hσ, hσ2⟩ := sigAvg_facts h0 h1
  have hCS : Real.cosh (sigAvg ε * t) ^ 2 - Real.sinh (sigAvg ε * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have e : 1 - cosHalfAvg ε t ^ 2
      = sigAvg ε ^ 2 / (Real.cosh (sigAvg ε * t) ^ 2 - ε ^ 2) := by
    rw [hy, neg_sq, div_pow, Real.sq_sqrt hN.le, eq_div_iff hN.ne', sub_mul,
      div_mul_cancel₀ _ hN.ne', hσ2]
    linarith
  rw [e]
  unfold sinHalfSq
  push_cast
  rfl

/-- **The inner variable** (Section 13.3): at the distance `hξ` from `iπ/2`, that is, for
`t = i(π/2 - hξ)`, the function `x^{-2} = lim h² cosh^{-2} t` becomes `(ξ² - λ²)^{-1}`:
`h² (1 - cos q)/2 → (ξ² - λ²)^{-1}` as `h → 0` for the averaged system with `ε = λh`,
`ξ > λ ≥ 0`. Its Borel transform is `Z_b(s) = sinh(λs)/λ` (`sec133_laplace`). -/
theorem sec133_inner {lam ξ : ℝ} (hl : 0 ≤ lam) (hξ : lam < ξ) :
    Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * sinHalfSq (lam * h) (I * ((π / 2 - h * ξ : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (((ξ ^ 2 - lam ^ 2)⁻¹ : ℝ) : ℂ)) := by
  -- `φ(h) = cos(σ(π/2 - hξ))`, `φ(0) = 0`, `φ'(0) = ξ`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun h => Real.cos (sigAvg (lam * h) * (π / 2 - h * ξ)) :=
    ⟨_, rfl⟩
  have hs0 : sigAvg 0 = 1 := by unfold sigAvg; simp
  have hφ0 : φ 0 = 0 := by rw [hφ]; simp [hs0]
  have hσd : HasDerivAt (fun h : ℝ => sigAvg (lam * h)) 0 0 := by
    unfold sigAvg
    have h1 : HasDerivAt (fun h : ℝ => 1 - (lam * h) ^ 2) 0 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul lam).pow 2).const_sub 1
      refine h2.congr_deriv ?_
      simp
    have h3 := h1.sqrt (by simp)
    simpa using h3
  have hφd : HasDerivAt φ ξ 0 := by
    have h1 : HasDerivAt (fun h : ℝ => π / 2 - h * ξ) (-ξ) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const ξ).const_sub (π / 2)
      simpa using h2
    have h3 := (hσd.mul h1).cos
    rw [hφ]
    refine h3.congr_deriv ?_
    simp [hs0]
  have hlim : Tendsto (fun h : ℝ => φ h / h) (𝓝[>] 0) (𝓝 ξ) := by
    have h1 := hφd.tendsto_slope_zero_right
    refine h1.congr fun h => ?_
    rw [zero_add, hφ0, sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hσlim : Tendsto (fun h : ℝ => sigAvg (lam * h)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := hσd.continuousAt.tendsto
    rw [mul_zero, hs0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hne : ξ ^ 2 - lam ^ 2 ≠ 0 := by nlinarith
  have hmain : Tendsto (fun h : ℝ => sigAvg (lam * h) ^ 2 / ((φ h / h) ^ 2 - lam ^ 2)) (𝓝[>] 0)
      (𝓝 (ξ ^ 2 - lam ^ 2)⁻¹) := by
    have h1 := (hσlim.pow 2).div ((hlim.pow 2).sub_const (lam ^ 2)) hne
    rwa [one_pow, one_div] at h1
  refine ((Complex.continuous_ofReal.tendsto _).comp hmain).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℝ) ≠ 0 := ne_of_gt hh
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
  have e1 : Complex.cosh ((sigAvg (lam * h) : ℂ) * (I * ((π / 2 - h * ξ : ℝ) : ℂ)))
      = (φ h : ℂ) := by
    rw [hφ, show (sigAvg (lam * h) : ℂ) * (I * ((π / 2 - h * ξ : ℝ) : ℂ))
      = ((sigAvg (lam * h) * (π / 2 - h * ξ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cosh_mul_I, Complex.ofReal_cos]
  rw [Function.comp_apply]
  unfold sinHalfSq
  rw [e1]
  push_cast
  have e2 : ((φ h : ℂ) / h) ^ 2 - (lam : ℂ) ^ 2 = ((φ h : ℂ) ^ 2 - (lam * h : ℂ) ^ 2) / h ^ 2 := by
    field_simp
  rw [e2, div_div_eq_mul_div]
  ring

end Separatrix.Dynamics
