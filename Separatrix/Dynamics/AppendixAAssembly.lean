module

public import Separatrix.Dynamics.FourierSum
public import Separatrix.Dynamics.AppendixAWeight

/-!
# Appendix A.7: from the modes to the Hamilton–Jacobi equation

The last algebraic steps of the direct proof of (E1).

* `hasDerivAt_T0`: `T₀ = 4 tanh u` has `∂_u T₀ = ψ₀²`.
* `HJ_of_reduction`: **the reduction (A.13)**: for `T = T₀ + T₁` with `∂_u T = ψ₀² + ∂_u T₁` and
  `∂_θ T = ∂_θ T₁`, equation (3.5) follows from `L T₁ = A - N(∂_u T₁)`, `A = ½ z g ψ₀²`,
  `N(w) = w²/(2ψ₀²)`.
* `fourier_mode_assembly`: **the modes assembled**: if `∂_u T₁,k = W_k` and
  `W_k + (ik/h) T₁,k = R_k` on an open set `U`, and the modes are bounded by `b_k` with
  `Σ_k b_k e^{|k|σ} < ∞`, then `T₁(u, θ) = Σ_k T₁,k(u) e^{ikθ}` satisfies
  `∂_u T₁ = Σ_k W_k e^{ikθ}` and `(1/h) ∂_θ T₁ + ∂_u T₁ = Σ_k R_k e^{ikθ}` for `|Im θ| < σ`.
* `fourier_square`: `(Σ_k W_k e^{ikθ})² = Σ_k (Σ_l W_l W_{k-l}) e^{ikθ}` for absolutely summable
  modes (the Cauchy product), so the modes of `N(w)` are those of `w²/(2ψ₀²)`.
* `evalC_eq_tsum`: `g(θ) = Σ_k g_k e^{ikθ}` for a trigonometric polynomial.
* `T_periodic`: `T = 4 tanh u + Σ_k T₁,k(u) e^{ikθ}` is `2π`-periodic in `θ`.
* `HJ_of_modes`: **the Hamilton–Jacobi equation (3.5) from the mode equations**: if
  `∂_u T₁,k = W_k` and `W_k + (ik/h) T₁,k = z g_k ψ₀²/2 - Σ_l W_l W_{k-l}/(2ψ₀²)` (equation (A.13)
  mode by mode) with summable bounds, then `T = 4 tanh u + Σ_k T₁,k e^{ikθ}` solves (3.5).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex Filter Topology

/-- `T₀ = 4 tanh u` has `∂_u T₀ = ψ₀²` where `cosh u ≠ 0`. -/
theorem hasDerivAt_T0 {u : ℂ} (hu : Complex.cosh u ≠ 0) :
    HasDerivAt (fun v => 4 * Complex.tanh v) (psi0 u ^ 2) u := by
  have e : (fun v => 4 * Complex.tanh v) = fun v => 4 * (Complex.sinh v / Complex.cosh v) :=
    funext fun v => by rw [Complex.tanh]
  rw [e]
  have h1 := ((Complex.hasDerivAt_sinh u).div (Complex.hasDerivAt_cosh u) hu).const_mul 4
  convert h1 using 1
  rw [psi0]
  have h2 := Complex.cosh_sq_sub_sinh_sq u
  field_simp
  linear_combination (-4) * h2

/-- **The reduction (A.13)** of equation (3.5): if `∂_θ T = T_θ`, `∂_u T = ψ₀² + T_u` and
`(1/h) T_θ + T_u = z g(θ) ψ₀²/2 - T_u²/(2ψ₀²)`, then `T` solves (3.5) at `(u, θ, z)`. -/
theorem HJ_of_reduction {g : Separatrix.Borel.TrigPoly} {h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    {u θ z Tθ Tu : ℂ} (hψ : psi0 u ≠ 0) (hθ : deriv (fun θ' => T u θ' z) θ = Tθ)
    (hu : deriv (fun u' => T u' θ z) u = psi0 u ^ 2 + Tu)
    (hred : (1 / (h : ℂ)) * Tθ + Tu = z * g.evalC θ * psi0 u ^ 2 / 2 - Tu ^ 2 / (2 * psi0 u ^ 2)) :
    HJ g h T u θ z := by
  unfold HJ
  rw [hθ, hu]
  have e : (psi0 u ^ 2 + Tu) ^ 2 / (2 * psi0 u ^ 2)
      = psi0 u ^ 2 / 2 + Tu + Tu ^ 2 / (2 * psi0 u ^ 2) := by
    field_simp
    ring
  rw [e]
  linear_combination hred

theorem norm_cexp_mode_le {k : ℤ} {θ : ℂ} {σ : ℝ} (hθ : |θ.im| < σ) :
    ‖cexp (k * θ * I)‖ ≤ Real.exp (|(k : ℝ)| * σ) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have e : ((k : ℂ) * θ * I).re = -((k : ℝ) * θ.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e]
  have h1 : -((k : ℝ) * θ.im) ≤ |(k : ℝ)| * |θ.im| := by
    rw [← abs_mul]
    exact neg_le_abs _
  have h2 : |(k : ℝ)| * |θ.im| ≤ |(k : ℝ)| * σ :=
    mul_le_mul_of_nonneg_left hθ.le (abs_nonneg _)
  linarith

/-- **The modes assembled**: if `∂_u T₁,k = W_k` and `W_k + (ik/h) T₁,k = R_k` on an open set
`U`, and `|T₁,k|, |W_k| ≤ b_k` there with `Σ_k b_k e^{|k|σ} < ∞`, then for `u ∈ U`, `|Im θ| < σ`
the function `T₁(u, θ) = Σ_k T₁,k(u) e^{ikθ}` satisfies `∂_u T₁ = Σ_k W_k(u) e^{ikθ}`,
`∂_θ T₁ = Σ_k ik T₁,k(u) e^{ikθ}` and `(1/h) ∂_θ T₁ + ∂_u T₁ = Σ_k R_k(u) e^{ikθ}`. -/
theorem fourier_mode_assembly {U : Set ℂ} (hU : IsOpen U) {T1 W R : ℤ → ℂ → ℂ} {b : ℤ → ℝ}
    {σ h : ℝ} (hb : Summable fun k => b k * Real.exp (|(k : ℝ)| * σ))
    (hT : ∀ k, ∀ u ∈ U, HasDerivAt (T1 k) (W k u) u)
    (hmode : ∀ k, ∀ u ∈ U, W k u + I * k / h * T1 k u = R k u)
    (hTb : ∀ k, ∀ u ∈ U, ‖T1 k u‖ ≤ b k) (hWb : ∀ k, ∀ u ∈ U, ‖W k u‖ ≤ b k)
    {u θ : ℂ} (hu : u ∈ U) (hθ : |θ.im| < σ) :
    HasDerivAt (fun u' => ∑' k, T1 k u' * cexp (k * θ * I)) (∑' k, W k u * cexp (k * θ * I)) u ∧
      HasDerivAt (fun θ' => ∑' k, T1 k u * cexp (k * θ' * I))
        (∑' k, T1 k u * (k * I * cexp (k * θ * I))) θ ∧
      (1 / (h : ℂ)) * (∑' k, T1 k u * (k * I * cexp (k * θ * I)))
        + ∑' k, W k u * cexp (k * θ * I) = ∑' k, R k u * cexp (k * θ * I) := by
  have hE : ∀ k : ℤ, ∀ θ' : ℂ, |θ'.im| < σ → ‖cexp (k * θ' * I)‖ ≤ Real.exp (|(k : ℝ)| * σ) :=
    fun k θ' h => norm_cexp_mode_le h
  have hb0 : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hTb k u hu)
  -- the derivative in `u`
  have hdu : HasDerivAt (fun u' => ∑' k, T1 k u' * cexp (k * θ * I))
      (∑' k, W k u * cexp (k * θ * I)) u := by
    refine hasDerivAt_tsum_of_bound hU hb (fun k x hx => (hT k x hx).mul_const _)
      (fun k x hx => ?_) hu
    rw [norm_mul]
    exact mul_le_mul (hTb k x hx) (hE k θ hθ) (norm_nonneg _) (hb0 k)
  -- the derivative in `θ`
  have hS : IsOpen {θ' : ℂ | |θ'.im| < σ} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hderθ : ∀ k, ∀ x ∈ {θ' : ℂ | |θ'.im| < σ}, HasDerivAt (fun θ' => T1 k u * cexp (k * θ' * I))
      (T1 k u * (k * I * cexp (k * x * I))) x := by
    intro k x _
    have h1 : HasDerivAt (fun θ' : ℂ => (k : ℂ) * θ' * I) (k * I) x := by
      simpa using ((hasDerivAt_id x).const_mul (k : ℂ)).mul_const I
    have h3 := h1.cexp.const_mul (T1 k u)
    convert h3 using 1
    ring
  have hbndθ : ∀ k, ∀ x ∈ {θ' : ℂ | |θ'.im| < σ},
      ‖T1 k u * cexp (k * x * I)‖ ≤ b k * Real.exp (|(k : ℝ)| * σ) := by
    intro k x hx
    rw [norm_mul]
    exact mul_le_mul (hTb k u hu) (hE k x hx) (norm_nonneg _) (hb0 k)
  have hdθ : HasDerivAt (fun θ' => ∑' k, T1 k u * cexp (k * θ' * I))
      (∑' k, T1 k u * (k * I * cexp (k * θ * I))) θ :=
    hasDerivAt_tsum_of_bound hS hb hderθ hbndθ hθ
  refine ⟨hdu, hdθ, ?_⟩
  -- the combination
  have hsT : Summable fun k => T1 k u * (k * I * cexp (k * θ * I)) :=
    summable_deriv_of_bound hS hb hderθ hbndθ hθ
  have hsW : Summable fun k => W k u * cexp (k * θ * I) :=
    Summable.of_norm_bounded hb fun k => by
      rw [norm_mul]
      exact mul_le_mul (hWb k u hu) (hE k θ hθ) (norm_nonneg _) (hb0 k)
  have e1 : ∀ k, R k u * cexp (k * θ * I)
      = W k u * cexp (k * θ * I) + (1 / (h : ℂ)) * (T1 k u * (k * I * cexp (k * θ * I))) := by
    intro k
    rw [← hmode k u hu]
    ring
  rw [tsum_congr e1, hsW.tsum_add (hsT.mul_left _), tsum_mul_left]
  ring


/-- **The Cauchy product of Fourier series**:
`(Σ_k W_k e^{ikθ})² = Σ_k (Σ_l W_l W_{k-l}) e^{ikθ}` for absolutely summable terms. -/
theorem fourier_square {W : ℤ → ℂ} {θ : ℂ} (hW : Summable fun k => ‖W k * cexp (k * θ * I)‖) :
    (∑' k, W k * cexp (k * θ * I)) ^ 2
      = ∑' k, (∑' l, W l * W (k - l)) * cexp (k * θ * I) := by
  rw [sq, tsum_mul_tsum_int hW hW]
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A trigonometric polynomial as a series: `g(θ) = Σ_k g_k e^{ikθ}`. -/
theorem evalC_eq_tsum (g : Separatrix.Borel.TrigPoly) (θ : ℂ) :
    g.evalC θ = ∑' k : ℤ, (g.coeff k : ℂ) * cexp (k * θ * I) := by
  unfold Separatrix.Borel.TrigPoly.evalC
  rw [tsum_eq_sum (s := Finset.Icc (-(g.deg : ℤ)) g.deg)]
  intro k hk
  have hlt : (g.deg : ℤ) < |k| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      exact hk
  rw [g.coeff_eq_zero k hlt]
  simp

/-- **The Hamilton–Jacobi equation (3.5) from the mode equations**: on an open set `U` where
`cosh ≠ 0`, if `∂_u T₁,k = W_k`, `W_k + (ik/h) T₁,k = z g_k ψ₀²/2 - Σ_l W_l W_{k-l}/(2ψ₀²)` and
`|T₁,k|, |W_k| ≤ b_k` with `Σ_k b_k e^{|k|σ} < ∞`, then `T = 4 tanh u + Σ_k T₁,k(u) e^{ikθ}`
solves (3.5) at every `u ∈ U`, `|Im θ| < σ`. -/
theorem HJ_of_modes {g : Separatrix.Borel.TrigPoly} {h σ : ℝ} {U : Set ℂ} (hU : IsOpen U)
    {T1 W : ℤ → ℂ → ℂ} {b : ℤ → ℝ} {z : ℂ}
    (hb : Summable fun k => b k * Real.exp (|(k : ℝ)| * σ))
    (hT : ∀ k, ∀ u ∈ U, HasDerivAt (T1 k) (W k u) u)
    (hmode : ∀ k, ∀ u ∈ U, W k u + I * k / h * T1 k u
      = z * g.coeff k * psi0 u ^ 2 / 2 - (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2))
    (hTb : ∀ k, ∀ u ∈ U, ‖T1 k u‖ ≤ b k) (hWb : ∀ k, ∀ u ∈ U, ‖W k u‖ ≤ b k)
    (hcosh : ∀ u ∈ U, Complex.cosh u ≠ 0) {u θ : ℂ} (hu : u ∈ U) (hθ : |θ.im| < σ) :
    HJ g h (fun u θ _ => 4 * Complex.tanh u + ∑' k, T1 k u * cexp (k * θ * I)) u θ z := by
  obtain ⟨hdu, hdθ, hcomb⟩ := fourier_mode_assembly hU hb hT hmode hTb hWb hu hθ
  have hψ : psi0 u ≠ 0 := by
    rw [psi0]
    exact div_ne_zero two_ne_zero (hcosh u hu)
  have hb0 : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hTb k u hu)
  have hWn : Summable fun k => ‖W k u * cexp (k * θ * I)‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hb
    rw [norm_mul]
    exact mul_le_mul (hWb k u hu) (norm_cexp_mode_le hθ) (norm_nonneg _) (hb0 k)
  -- the modes of the right-hand side
  have hA : Summable fun k => z * g.coeff k * psi0 u ^ 2 / 2 * cexp (k * θ * I) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
    intro k hk
    have hlt : (g.deg : ℤ) < |k| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk
      · rw [abs_of_neg (by omega)]
        omega
      · rw [abs_of_pos (by omega)]
        exact hk
    rw [g.coeff_eq_zero k hlt]
    simp
  have hsW : Summable fun k => W k u * cexp (k * θ * I) := hWn.of_norm
  have hsT : Summable fun k => T1 k u * (k * I * cexp (k * θ * I)) := by
    have hS : IsOpen {θ' : ℂ | |θ'.im| < σ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    refine summable_deriv_of_bound hS hb (F := fun k θ' => T1 k u * cexp (k * θ' * I))
      (G := fun k θ' => T1 k u * (k * I * cexp (k * θ' * I))) (fun k x _ => ?_)
      (fun k x hx => ?_) hθ
    · have h1 : HasDerivAt (fun θ' : ℂ => (k : ℂ) * θ' * I) (k * I) x := by
        simpa using ((hasDerivAt_id x).const_mul (k : ℂ)).mul_const I
      have h3 := h1.cexp.const_mul (T1 k u)
      convert h3 using 1
      ring
    · rw [norm_mul]
      exact mul_le_mul (hTb k u hu) (norm_cexp_mode_le hx) (norm_nonneg _) (hb0 k)
  have hR : Summable fun k => (z * g.coeff k * psi0 u ^ 2 / 2
      - (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2)) * cexp (k * θ * I) := by
    refine ((hsW.add (hsT.mul_left (1 / (h : ℂ))))).congr fun k => ?_
    rw [← hmode k u hu]
    ring
  have hN : Summable fun k =>
      (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I) := by
    refine (hA.sub hR).congr fun k => ?_
    ring
  apply HJ_of_reduction hψ (hdθ.const_add (4 * Complex.tanh u)).deriv
    (((hasDerivAt_T0 (hcosh u hu)).add hdu).deriv)
  rw [hcomb]
  have e1 : ∀ k, (z * g.coeff k * psi0 u ^ 2 / 2
      - (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2)) * cexp (k * θ * I)
      = z * g.coeff k * psi0 u ^ 2 / 2 * cexp (k * θ * I)
        - (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I) := fun k => by ring
  rw [tsum_congr e1, hA.tsum_sub hN, evalC_eq_tsum, fourier_square hWn]
  have e2 : ∑' k, z * g.coeff k * psi0 u ^ 2 / 2 * cexp (k * θ * I)
      = z * (∑' k : ℤ, (g.coeff k : ℂ) * cexp (k * θ * I)) * psi0 u ^ 2 / 2 := by
    rw [show (fun k : ℤ => z * g.coeff k * psi0 u ^ 2 / 2 * cexp (k * θ * I))
      = fun k => (z * psi0 u ^ 2 / 2) * ((g.coeff k : ℂ) * cexp (k * θ * I)) from
      funext fun k => by ring, tsum_mul_left]
    ring
  have e3 : ∑' k, (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I)
      = (∑' k, (∑' l, W l u * W (k - l) u) * cexp (k * θ * I)) / (2 * psi0 u ^ 2) := by
    rw [show (fun k : ℤ => (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I))
      = fun k => (2 * psi0 u ^ 2)⁻¹ * ((∑' l, W l u * W (k - l) u) * cexp (k * θ * I)) from
      funext fun k => by ring, tsum_mul_left]
    ring
  rw [e2, e3]


/-- `T = 4 tanh u + Σ_k T₁,k(u) e^{ikθ}` is `2π`-periodic in `θ`. -/
theorem T_periodic (T1 : ℤ → ℂ → ℂ) (u θ z : ℂ) :
    (fun u θ (_ : ℂ) => 4 * Complex.tanh u + ∑' k, T1 k u * cexp (k * θ * I)) u
      (θ + 2 * (Real.pi : ℂ)) z
      = (fun u θ (_ : ℂ) => 4 * Complex.tanh u + ∑' k, T1 k u * cexp (k * θ * I)) u θ z := by
  simp only []
  congr 1
  refine tsum_congr fun k => ?_
  have e : (k : ℂ) * (θ + 2 * (Real.pi : ℂ)) * I = k * θ * I + (k : ℂ) * (2 * Real.pi * I) := by
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Separatrix.Dynamics
