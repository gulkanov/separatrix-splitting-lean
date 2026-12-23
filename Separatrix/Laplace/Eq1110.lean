module

public import Separatrix.Laplace.Spectrum

/-!
# Equation (11.10) for the series `B` (Section 11.1)

`Sol.eq_11_10`: for real `x` beyond a threshold `X` (the real points beyond `X` lie in the domains
of the nodes) and real `θ`, the coefficient of `z^{k-1}` in `[(1 - v) ∂ₓ - i∂_θ] B = -2p/x²`:
`∂ₓB_k - Σ_{a+b=k} v_a ∂ₓB_b - i ∂_θB_k = -2p δ_{k1}/x²`.

As in the paper, the derivative in `x` of the difference of the two sides vanishes by (11.9), and
both sides tend to zero as `x → +∞`. The derivative `∂_θB_k` is taken through the finite Fourier
expansion of `B_k(x, ·)`: its modes outside `[-kN, kN]` do not depend on `x` (those of `w_k`
vanish, `Spectrum.lean`) and tend to zero, so they vanish (`Sol.specLE_B`). Here `M`, `p` are
trigonometric polynomials of degree at most `N`, as in the paper.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## Auxiliary facts -/

theorem tendsto_zero_of_norm_le_div {f : ℝ → ℂ} {C X : ℝ}
    (h : ∀ y : ℝ, X < y → ‖f y‖ ≤ C / y) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' ((eventually_gt_atTop X).mono h)
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => C) atTop (𝓝 C)).div_atTop tendsto_id)

theorem hasDerivAt_inv_sq {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) ^ 2)⁻¹) (-2 / (y : ℂ) ^ 3) y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (y : ℂ)) (y : ℂ) := by
    simpa using hasDerivAt_pow 2 (y : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => (z ^ 2)⁻¹) (-2 / (y : ℂ) ^ 3) (y : ℂ) := by
    refine (h1.inv (pow_ne_zero 2 hy0)).congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hy0)) (pow_ne_zero 3 hy0)]
    ring
  exact h2.comp_ofReal

theorem tendsto_inv_sq : Tendsto (fun y : ℝ => ((y : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
  refine tendsto_zero_of_norm_le_div (C := 1) (X := 1) fun y hy => ?_
  have hy0 : 0 < y := by linarith
  rw [norm_inv, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hy0, inv_eq_one_div]
  exact one_div_le_one_div_of_le hy0 (by nlinarith)

theorem hasDerivAt_cexp_int (m : ℤ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => cexp ((m : ℂ) * θ * I))
      (cexp ((m : ℂ) * θ * I) * ((m : ℂ) * I)) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp.const_mul (m : ℂ)).mul_const I).cexp
  simpa using h

/-- `∂_θ` of the finite Fourier sum. -/
def dθFourierSum (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
    (2 * π : ℂ)⁻¹ * mode m f * (cexp ((m : ℂ) * θ * I) * ((m : ℂ) * I))

theorem hasDerivAt_fourierSum (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) :
    HasDerivAt (fourierSum N f) (dθFourierSum N f θ) θ := by
  have h := HasDerivAt.fun_sum (u := Finset.Icc (-(N : ℤ)) N)
    (A := fun m (θ : ℝ) => (2 * π : ℂ)⁻¹ * mode m f * cexp ((m : ℂ) * θ * I))
    (x := θ) fun m _ => (hasDerivAt_cexp_int m θ).const_mul ((2 * π : ℂ)⁻¹ * mode m f)
  exact h

namespace Sol

variable {M p : ℂ → ℂ} (S : Sol M p) {k N : ℕ} {X : ℝ}

/-! ## The Fourier expansion of `B_k` in `θ` -/

theorem B_add_two_pi (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ} (hx : X < x) (θ : ℝ) :
    S.B k x (θ + 2 * π) = S.B k x θ := by
  simp only [B]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [bInt]
  rw [(S.reg_w k).per y (hX y (lt_trans hx hy)) θ]

/-- The modes of `B_k(x, ·)` tend to zero as `x → +∞`. -/
theorem tendsto_mode_B (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) (n : ℤ) :
    Tendsto (fun y : ℝ => mode n fun θ => S.B k y θ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Sol.norm_B_le hX0 hX
  refine squeeze_zero_norm' (a := fun y : ℝ => C / y ^ 2 * (2 * π)) ?_ ?_
  · filter_upwards [eventually_gt_atTop X] with y hy
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * S.B k y θ) (C := C / y ^ 2) (a := 0)
      (b := 2 * π) fun θ _ => by
        rw [norm_mul, norm_cexp_mode, one_mul]
        exact hC y hy θ
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    exact h1
  · have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => C) atTop (𝓝 C)).div_atTop
      (tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0))).mul_const (2 * π)
    rw [zero_mul] at h
    exact h

/-- **The modes of `B_k(x, ·)` outside `[-kN, kN]` vanish.** -/
theorem specLE_B (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ)
    (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ} (hx : X < x) :
    SpecLE (k * N) fun θ => S.B k x θ := by
  intro n hn
  -- `y ↦ mode n (B_k(y, ·))` has zero derivative on `(X, ∞)`
  have hd : ∀ y : ℝ, X < y → HasDerivAt (fun y => mode n fun θ => S.B k y θ) 0 y := by
    intro y hy
    have h := Sol.hasDerivAt_mode_B hX0 hX n hy
    have h0 : (mode n fun θ => S.bInt k θ y) = 0 := by
      have e : (fun θ => S.bInt k θ y) = fun θ => (4 / (y : ℂ) ^ 2) * S.w k y θ := by
        funext θ
        simp only [bInt]
        ring
      rw [e, mode_const_mul, S.specLE_w hM hp hMc hpc k (hX y hy) n hn, mul_zero]
    rwa [h0] at h
  -- hence it is constant there, and it tends to zero
  have hconst : ∀ y : ℝ, X < y → (mode n fun θ => S.B k y θ) = mode n fun θ => S.B k x θ :=
    fun y hy => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  have hev : (fun _ : ℝ => mode n fun θ => S.B k x θ) =ᶠ[atTop]
      fun y => mode n fun θ => S.B k y θ :=
    (eventually_gt_atTop X).mono fun y hy => (hconst y hy).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) (S.tendsto_mode_B hX0 hX n)

theorem B_eq_fourierSum (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ)
    (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ} (hx : X < x) (θ : ℝ) :
    S.B k x θ = fourierSum (k * N) (fun θ => S.B k x θ) θ :=
  eq_fourierSum (S.specLE_B hM hp hMc hpc hX0 hX hx) (Sol.continuous_B hX0 hX hx)
    (S.B_add_two_pi hX hx) θ

/-- **`∂_θB_k`**, through the Fourier expansion. -/
theorem hasDerivAt_B_θ (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ)
    (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ} (hx : X < x) (θ : ℝ) :
    HasDerivAt (fun θ' => S.B k x θ') (dθFourierSum (k * N) (fun θ => S.B k x θ) θ) θ :=
  (hasDerivAt_fourierSum (k * N) (fun θ => S.B k x θ) θ).congr_of_eventuallyEq
    (Eventually.of_forall fun θ' => S.B_eq_fourierSum hM hp hMc hpc hX0 hX hx θ')

/-- `∂_θw_k`, through the Fourier expansion. -/
theorem hasDerivAt_w_θ (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ) {x : ℂ}
    (hx : x ∈ S.Dom k) (θ : ℝ) :
    HasDerivAt (fun θ' => S.w k x θ') (dθFourierSum (k * N) (S.w k x) θ) θ :=
  (hasDerivAt_fourierSum (k * N) (S.w k x) θ).congr_of_eventuallyEq
    (Eventually.of_forall fun θ' => eq_fourierSum (S.specLE_w hM hp hMc hpc k hx)
      ((S.reg_w k).continuous_θ hx) ((S.reg_w k).per x hx) θ')

/-- **`∂ₓ∂_θB_k = 4 ∂_θw_k/x²`.** -/
theorem hasDerivAt_dθB (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ}
    (hx : X < x) (θ : ℝ) :
    HasDerivAt (fun y : ℝ => dθFourierSum (k * N) (fun θ => S.B k y θ) θ)
      (4 / (x : ℂ) ^ 2 * dθFourierSum (k * N) (S.w k x) θ) x := by
  have h := HasDerivAt.fun_sum (u := Finset.Icc (-((k * N : ℕ) : ℤ)) ((k * N : ℕ) : ℤ))
    (A := fun m (y : ℝ) => (2 * π : ℂ)⁻¹ * mode m (fun θ => S.B k y θ)
      * (cexp ((m : ℂ) * θ * I) * ((m : ℂ) * I)))
    (x := x) fun m _ =>
      ((Sol.hasDerivAt_mode_B hX0 hX m hx).const_mul ((2 * π : ℂ)⁻¹)).mul_const _
  refine h.congr_deriv ?_
  simp only [dθFourierSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : (fun θ => S.bInt k θ x) = fun θ => (4 / (x : ℂ) ^ 2) * S.w k x θ := by
    funext θ
    simp only [bInt]
    ring
  rw [e, mode_const_mul]
  ring

/-! ## Equation (11.10) -/

/-- **Equation (11.10)**, in order `k`: for real `x > X` and real `θ`,
`∂ₓB_k - Σ_{a+b=k} v_a ∂ₓB_b - i∂_θB_k = -2p δ_{k1}/x²`, the coefficient of `z^{k-1}` in
`[(1 - v) ∂ₓ - i∂_θ] B = -2p/x²`. -/
theorem eq_11_10 (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ)
    (hX0 : 0 ≤ X) (hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom k) {x : ℝ} (hx : X < x) (θ : ℝ) :
    deriv (fun y => S.B k y θ) x
      - ∑ kl ∈ Finset.antidiagonal k, S.v kl.1 x θ * deriv (fun y => S.B kl.2 y θ) x
      - I * deriv (fun θ' => S.B k x θ') θ
      = if k = 1 then -2 * p θ / (x : ℂ) ^ 2 else 0 := by
  -- the domains
  have hXb : ∀ b ≤ k, ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom b := fun b hb y hy =>
    S.Dom_mono hb (hX y hy)
  have hX0D : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.D 0 := fun y hy => by
    simpa using S.mem_D_of_mem_Dom (Nat.zero_le k) (hX y hy)
  have hpos : ∀ y : ℝ, X < y → 0 < y := fun y hy => lt_of_le_of_lt hX0 hy
  set pδ : ℂ := if k = 1 then p θ else 0 with hpδ
  -- the function `G` = left side minus right side, for real `y > X`
  set G : ℝ → ℂ := fun y => 4 * ((y : ℂ) ^ 2)⁻¹ * S.w k y θ
      - 4 * ((y : ℂ) ^ 2)⁻¹ * ∑ kl ∈ Finset.antidiagonal k, S.v kl.1 y θ * S.w kl.2 y θ
      - I * dθFourierSum (k * N) (fun θ => S.B k y θ) θ - (-2 * pδ) * ((y : ℂ) ^ 2)⁻¹ with hG
  have hval : ∀ y : ℝ, X < y →
      deriv (fun y' => S.B k y' θ) y
        - ∑ kl ∈ Finset.antidiagonal k, S.v kl.1 y θ * deriv (fun y' => S.B kl.2 y' θ) y
        - I * deriv (fun θ' => S.B k y θ') θ - (if k = 1 then -2 * p θ / (y : ℂ) ^ 2 else 0)
      = G y := by
    intro y hy
    have hdB : ∀ kl ∈ Finset.antidiagonal k, S.v kl.1 y θ * deriv (fun y' => S.B kl.2 y' θ) y
        = 4 * ((y : ℂ) ^ 2)⁻¹ * (S.v kl.1 y θ * S.w kl.2 y θ) := by
      intro kl hkl
      have hb : kl.2 ≤ k := by
        have := Finset.mem_antidiagonal.mp hkl
        omega
      rw [(Sol.hasDerivAt_B hX0 (hXb kl.2 hb) hy θ).deriv, bInt]
      ring
    rw [(Sol.hasDerivAt_B hX0 hX hy θ).deriv, Finset.sum_congr rfl hdB, ← Finset.mul_sum,
      (S.hasDerivAt_B_θ hM hp hMc hpc hX0 hX hy θ).deriv, bInt]
    simp only [hG, hpδ]
    split_ifs <;> ring
  -- `G` has zero derivative on `(X, ∞)`
  have hGd : ∀ y : ℝ, X < y → HasDerivAt G 0 y := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hpos y hy).ne'
    have hyD := hX y hy
    have hy0D := hX0D y hy
    -- derivatives of the pieces
    have hW : ∀ b ≤ k, HasDerivAt (fun y : ℝ => S.w b y θ) (deriv (fun z => S.w b z θ) y) y :=
      fun b hb => (((S.reg_w b).diff_x _ (hXb b hb y hy) θ).hasDerivAt).comp_ofReal
    have hV : ∀ a, HasDerivAt (fun y : ℝ => S.v a y θ) (deriv (fun z => S.v a z θ) y) y :=
      fun a => (((S.reg_v a).diff_x _ hy0D θ).hasDerivAt).comp_ofReal
    have hinv := hasDerivAt_inv_sq (hpos y hy).ne'
    have hS : HasDerivAt (fun y : ℝ => ∑ kl ∈ Finset.antidiagonal k,
          S.v kl.1 y θ * S.w kl.2 y θ)
        (∑ kl ∈ Finset.antidiagonal k, (deriv (fun z => S.v kl.1 z θ) y * S.w kl.2 y θ
          + S.v kl.1 y θ * deriv (fun z => S.w kl.2 z θ) y)) y := by
      refine HasDerivAt.fun_sum fun kl hkl => ?_
      have hb : kl.2 ≤ k := by
        have := Finset.mem_antidiagonal.mp hkl
        omega
      exact (hV kl.1).mul (hW kl.2 hb)
    have h1 := ((hinv.const_mul 4).mul (hW k le_rfl))
    have h2 := ((hinv.const_mul 4).mul hS)
    have h3 := (S.hasDerivAt_dθB (N := N) hX0 hX hy θ).const_mul I
    have h4 := hinv.const_mul (-2 * pδ)
    have hall := ((h1.sub h2).sub h3).sub h4
    refine hall.congr_deriv ?_
    -- equation (11.9) at `y`, with the sums symmetrized
    have h119 := S.eq_11_9 k hyD θ
    simp only [L] at h119
    have sw1 : ∑ kl ∈ Finset.antidiagonal k, (S.w kl.1 y θ * deriv (fun z => S.v kl.2 z θ) y
          + S.v kl.1 y θ * deriv (fun z => S.w kl.2 z θ) y)
        = ∑ kl ∈ Finset.antidiagonal k, (deriv (fun z => S.v kl.1 z θ) y * S.w kl.2 y θ
          + S.v kl.1 y θ * deriv (fun z => S.w kl.2 z θ) y) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun kl _ => ?_
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have sw2 : ∑ kl ∈ Finset.antidiagonal k, (S.w kl.1 y θ * S.v kl.2 y θ
          + S.v kl.1 y θ * S.w kl.2 y θ)
        = 2 * ∑ kl ∈ Finset.antidiagonal k, S.v kl.1 y θ * S.w kl.2 y θ := by
      rw [Finset.sum_add_distrib, two_mul]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun kl _ => ?_
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    rw [sw1, sw2] at h119
    rw [(S.hasDerivAt_w_θ hM hp hMc hpc hyD θ).deriv] at h119
    have hpδ' : (if k = 1 then p θ else 0) = pδ := rfl
    rw [hpδ'] at h119
    linear_combination (norm := skip) (4 / (y : ℂ) ^ 3) * h119
    field_simp
    ring
  -- `G` tends to zero
  have hGt : Tendsto G atTop (𝓝 0) := by
    obtain ⟨Cw, hCw⟩ := S.bound_w k
    have hW0 : ∀ b ≤ k, Tendsto (fun y : ℝ => S.w b y θ) atTop (𝓝 0) := by
      intro b hb
      obtain ⟨C, hC⟩ := S.bound_w b
      refine tendsto_zero_of_norm_le_div (C := C) (X := X) fun y hy => ?_
      have h := hC y (hXb b hb y hy) θ
      rwa [norm_real, Real.norm_eq_abs, abs_of_pos (hpos y hy)] at h
    have hV0 : ∀ a, Tendsto (fun y : ℝ => S.v a y θ) atTop (𝓝 0) := by
      intro a
      obtain ⟨C, hC⟩ := S.bound 0 a
      refine tendsto_zero_of_norm_le_div (C := C) (X := X) fun y hy => ?_
      have h := hC y (hX0D y hy) θ
      rwa [norm_real, Real.norm_eq_abs, abs_of_pos (hpos y hy)] at h
    have hS0 : Tendsto (fun y : ℝ => ∑ kl ∈ Finset.antidiagonal k,
        S.v kl.1 y θ * S.w kl.2 y θ) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.antidiagonal k) fun kl hkl =>
        (hV0 kl.1).mul (hW0 kl.2 (by have := Finset.mem_antidiagonal.mp hkl; omega))
      simpa using h
    have hB0 : Tendsto (fun y : ℝ => dθFourierSum (k * N) (fun θ => S.B k y θ) θ) atTop
        (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.Icc (-((k * N : ℕ) : ℤ)) ((k * N : ℕ) : ℤ))
        fun m _ => (((S.tendsto_mode_B hX0 hX m).const_mul ((2 * π : ℂ)⁻¹)).mul_const
          (cexp ((m : ℂ) * θ * I) * ((m : ℂ) * I)))
      simpa [dθFourierSum] using h
    have h := (((tendsto_inv_sq.const_mul 4).mul (hW0 k le_rfl)).sub
      ((tendsto_inv_sq.const_mul 4).mul hS0)).sub (hB0.const_mul I) |>.sub
      (tendsto_inv_sq.const_mul (-2 * pδ))
    simp only [mul_zero, sub_zero] at h
    exact h
  -- hence `G = 0`
  have hconst : G x = 0 := by
    have hc : ∀ y : ℝ, X < y → G y = G x := fun y hy =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun z hz => (hGd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hGd z hz).deriv) hy hx
    have hev : (fun _ : ℝ => G x) =ᶠ[atTop] G :=
      (eventually_gt_atTop X).mono fun y hy => (hc y hy).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hGt
  have h := hval x hx
  rw [hconst] at h
  exact sub_eq_zero.mp h

end Sol

/-! ## The families `γ^u`, `γ^s` for trigonometric polynomial profiles -/

section Family

variable {Mt pt : Separatrix.Borel.TrigPoly}
  (H : ∀ t : ℝ, H1 (fun θ => Mt.evalC θ + t * pt.evalC θ))

theorem specLE_profiles :
    SpecLE (max Mt.deg pt.deg) (fun θ : ℝ => Mt.evalC θ)
      ∧ SpecLE (max Mt.deg pt.deg) (fun θ : ℝ => pt.evalC θ) :=
  ⟨(specLE_evalC Mt).mono (le_max_left _ _), (specLE_evalC pt).mono (le_max_right _ _)⟩

/-- **The coefficients `γ^u_j(t)` are trigonometric polynomials in `θ`** of degree at most
`j · max(deg M, deg p)`. -/
theorem trigPoly_gU (t : ℝ) (j : ℕ) {x : ℂ} (hx : x ∈ (H t).domU) (θ : ℝ) :
    (H t).gU j x θ = fourierSum (j * max Mt.deg pt.deg) ((H t).gU j x) θ :=
  (solU H).trigPoly_γ (specLE_profiles (Mt := Mt) (pt := pt)).1
    (specLE_profiles (Mt := Mt) (pt := pt)).2 (continuous_evalC Mt) (continuous_evalC pt) t j hx θ

/-- **The coefficients `γ^s_j(t)` are trigonometric polynomials in `θ`.** -/
theorem trigPoly_gS (t : ℝ) (j : ℕ) {x : ℂ} (hx : x ∈ (H t).domS) (θ : ℝ) :
    (H t).gS j x θ = fourierSum (j * max Mt.deg pt.deg) ((H t).gS j x) θ :=
  (solS H).trigPoly_γ (specLE_profiles (Mt := Mt) (pt := pt)).1
    (specLE_profiles (Mt := Mt) (pt := pt)).2 (continuous_evalC Mt) (continuous_evalC pt) t j hx θ

theorem exists_threshold (k : ℕ) : ∃ X : ℝ, 0 ≤ X ∧ ∀ y : ℝ, X < y →
    (y : ℂ) ∈ (solU H).Dom k ∧ (y : ℂ) ∈ (solS H).Dom k := by
  obtain ⟨x₀, _, -, -, hT⟩ := exists_common H
    ((Finset.range (k + 1)).image fun l : ℕ => (l : ℝ))
  refine ⟨max x₀ 0, le_max_right _ _, fun y hy => ⟨fun l hl => ?_, fun l hl => ?_⟩⟩
  · exact (H l).ofReal_mem_domU (((hT l (Finset.mem_image_of_mem _ hl)).1).trans
      (lt_of_le_of_lt (le_max_left _ _) hy))
  · exact (H l).ofReal_mem_domS (((hT l (Finset.mem_image_of_mem _ hl)).1).trans
      (lt_of_le_of_lt (le_max_left _ _) hy))

/-- **Equation (11.10)** for `B^u` and `B^s`, in order `k`, for large real `x`. -/
theorem eq_11_10_family (k : ℕ) : ∃ X : ℝ, ∀ x : ℝ, X < x → ∀ θ : ℝ,
    (deriv (fun y => (solU H).B k y θ) x
      - ∑ kl ∈ Finset.antidiagonal k, (solU H).v kl.1 x θ * deriv (fun y => (solU H).B kl.2 y θ) x
      - I * deriv (fun θ' => (solU H).B k x θ') θ
      = if k = 1 then -2 * pt.evalC θ / (x : ℂ) ^ 2 else 0)
    ∧ (deriv (fun y => (solS H).B k y θ) x
      - ∑ kl ∈ Finset.antidiagonal k, (solS H).v kl.1 x θ * deriv (fun y => (solS H).B kl.2 y θ) x
      - I * deriv (fun θ' => (solS H).B k x θ') θ
      = if k = 1 then -2 * pt.evalC θ / (x : ℂ) ^ 2 else 0) := by
  obtain ⟨X, hX0, hX⟩ := exists_threshold H k
  have hsp := specLE_profiles (Mt := Mt) (pt := pt)
  refine ⟨X, fun x hx θ => ⟨?_, ?_⟩⟩
  · exact (solU H).eq_11_10 hsp.1 hsp.2 (continuous_evalC Mt) (continuous_evalC pt) hX0
      (fun y hy => (hX y hy).1) hx θ
  · exact (solS H).eq_11_10 hsp.1 hsp.2 (continuous_evalC Mt) (continuous_evalC pt) hX0
      (fun y hy => (hX y hy).2) hx θ

end Family

end Separatrix.Laplace
