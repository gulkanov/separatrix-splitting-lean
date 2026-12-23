module

public import Separatrix.Laplace.Lemma114

/-!
# The coefficients `γ_j` are trigonometric polynomials in `θ` (Section 11.1)

* `mode_cexp`: `∫₀^{2π} e^{-inθ} e^{imθ} dθ = 2π δ_{nm}`.
* `SpecLE N f`: the Fourier modes of `f` outside `[-N, N]` vanish. A continuous `2π`-periodic `f`
  with `SpecLE N f` is the trigonometric polynomial
  `fourierSum N f = Σ_{|m| ≤ N} (2π)⁻¹ f̂_m e^{imθ}` (`eq_fourierSum`), and products add the
  degrees (`SpecLE.mul`).
* `mode_L`: the mode `n` of `x (∂ₓ - i∂_θ) d - 2d` is `x (dₙ' + n dₙ) - 2dₙ`.
* `Sol.specLE_γ`: **if `M`, `p` are trigonometric polynomials of degree at most `N`, then
  `γ_j(t)(x, ·)` is a trigonometric polynomial of degree at most `jN`** (`Sol.trigPoly_γ`), as
  in the paper: by induction on `j` the modes of the right-hand side of (11.7) outside
  `[-jN, jN]` vanish, so these modes of `γ_j` solve the homogeneous equation of a mode and vanish
  by the argument of Lemma 11.3 (`eq_zero_of_ode`). The same holds for `v_j` and `w_j`.
* `specLE_evalC`: a `TrigPoly` profile `M` has `SpecLE M.deg`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## Modes of exponentials and finite Fourier sums -/

theorem continuous_cexp_int (m : ℤ) : Continuous fun θ : ℝ => cexp ((m : ℂ) * θ * I) := by
  fun_prop

theorem cexp_int_add_two_pi (m : ℤ) (θ : ℝ) :
    cexp ((m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I) = cexp ((m : ℂ) * θ * I) := by
  rw [show (m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = (m : ℂ) * θ * I + m * (2 * π * I) by
      push_cast; ring,
    Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- `∫₀^{2π} e^{-inθ} e^{imθ} dθ = 2π δ_{nm}`. -/
theorem mode_cexp (n m : ℤ) :
    mode n (fun θ : ℝ => cexp ((m : ℂ) * θ * I)) = if n = m then (2 * π : ℂ) else 0 := by
  simp only [mode]
  have e : ∀ θ : ℝ, cexp (-((n : ℂ) * θ * I)) * cexp ((m : ℂ) * θ * I)
      = cexp (((m - n : ℤ) : ℂ) * I * θ) := by
    intro θ
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [e]
  split_ifs with h
  · subst h
    simp
  · have hc : ((m - n : ℤ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (((m - n : ℤ) : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show ((m - n : ℤ) : ℂ) * I * ((2 * π : ℝ) : ℂ) = ((m - n : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring]
      exact exp_int_mul_two_pi_mul_I _
    rw [h1, ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem mode_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    mode n (fun θ => f θ + g θ) = mode n f + mode n g := by
  have hi₁ : IntervalIntegrable (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * f θ) volume 0 (2 * π) :=
    ((continuous_cexp_mode n).mul hf).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * g θ) volume 0 (2 * π) :=
    ((continuous_cexp_mode n).mul hg).intervalIntegrable _ _
  simp only [mode]
  rw [← intervalIntegral.integral_add hi₁ hi₂]
  congr 1
  funext θ
  ring

/-- The finite Fourier sum `Σ_{|m| ≤ N} (2π)⁻¹ f̂_m e^{imθ}`. -/
def fourierSum (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (2 * π : ℂ)⁻¹ * mode m f * cexp ((m : ℂ) * θ * I)

theorem continuous_fourierSum (N : ℕ) (f : ℝ → ℂ) : Continuous (fourierSum N f) :=
  continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_cexp_int m)

theorem fourierSum_add_two_pi (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) :
    fourierSum N f (θ + 2 * π) = fourierSum N f θ := by
  simp only [fourierSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cexp_int_add_two_pi]

theorem mode_fourierSum (N : ℕ) (f : ℝ → ℂ) (n : ℤ) :
    mode n (fourierSum N f) = if n ∈ Finset.Icc (-(N : ℤ)) N then mode n f else 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := mode_finsetSum (Finset.Icc (-(N : ℤ)) N)
    (f := fun m θ => (2 * π : ℂ)⁻¹ * mode m f * cexp ((m : ℂ) * θ * I))
    (fun m _ => continuous_const.mul (continuous_cexp_int m)) n
  change mode n (fun θ => ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
    (2 * π : ℂ)⁻¹ * mode m f * cexp ((m : ℂ) * θ * I)) = _
  rw [h]
  have e : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
      mode n (fun θ => (2 * π : ℂ)⁻¹ * mode m f * cexp ((m : ℂ) * θ * I))
        = if n = m then mode m f else 0 := by
    intro m _
    rw [mode_const_mul, mode_cexp]
    split_ifs
    · field_simp
    · rw [mul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]

/-! ## Bounded spectrum -/

/-- The Fourier modes of `f` outside `[-N, N]` vanish. -/
def SpecLE (N : ℕ) (f : ℝ → ℂ) : Prop := ∀ n : ℤ, n < -(N : ℤ) ∨ (N : ℤ) < n → mode n f = 0

/-- **A continuous periodic function with bounded spectrum is a trigonometric polynomial.** -/
theorem eq_fourierSum {N : ℕ} {f : ℝ → ℂ} (hf : SpecLE N f) (hc : Continuous f)
    (hp : ∀ θ : ℝ, f (θ + 2 * π) = f θ) (θ : ℝ) : f θ = fourierSum N f θ := by
  have hTc := continuous_fourierSum N f
  have hd : ∀ n : ℤ, mode n (fun θ => f θ - fourierSum N f θ) = 0 := by
    intro n
    rw [mode_sub hc hTc, mode_fourierSum]
    split_ifs with h
    · exact sub_self _
    · rw [hf n (by rw [Finset.mem_Icc] at h; omega), sub_zero]
  have hgc : Continuous fun θ => f θ - fourierSum N f θ := hc.sub hTc
  have h0 := eq_zero_of_mode_eq_zero hgc
    (fun θ => by
      show f (θ + 2 * π) - fourierSum N f (θ + 2 * π) = f θ - fourierSum N f θ
      rw [hp θ, fourierSum_add_two_pi]) hd θ
  exact sub_eq_zero.mp h0

namespace SpecLE

variable {A B N : ℕ} {f g : ℝ → ℂ}

theorem mono (h : SpecLE A f) (hAN : A ≤ N) : SpecLE N f := fun n hn =>
  h n (by omega)

theorem zero (N : ℕ) : SpecLE N fun _ => 0 := fun n _ => by simp [mode]

theorem const_mul (h : SpecLE N f) (c : ℂ) : SpecLE N fun θ => c * f θ := fun n hn => by
  rw [mode_const_mul, h n hn, mul_zero]

theorem add (hf : SpecLE N f) (hg : SpecLE N g) (hfc : Continuous f) (hgc : Continuous g) :
    SpecLE N fun θ => f θ + g θ := fun n hn => by
  rw [mode_add hfc hgc, hf n hn, hg n hn, add_zero]

theorem sub (hf : SpecLE N f) (hg : SpecLE N g) (hfc : Continuous f) (hgc : Continuous g) :
    SpecLE N fun θ => f θ - g θ := fun n hn => by
  rw [mode_sub hfc hgc, hf n hn, hg n hn, sub_zero]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, SpecLE N (F i))
    (hc : ∀ i ∈ s, Continuous (F i)) : SpecLE N fun θ => ∑ i ∈ s, F i θ := fun n hn => by
  rw [mode_finsetSum s hc]
  exact Finset.sum_eq_zero fun i hi => h i hi n hn

/-- **Products add the degrees.** -/
theorem mul (hf : SpecLE A f) (hg : SpecLE B g) (hfc : Continuous f) (hgc : Continuous g)
    (hfp : ∀ θ : ℝ, f (θ + 2 * π) = f θ) (hgp : ∀ θ : ℝ, g (θ + 2 * π) = g θ) :
    SpecLE (A + B) fun θ => f θ * g θ := by
  intro n hn
  have e : (fun θ => f θ * g θ) = fun θ : ℝ => ∑ m ∈ Finset.Icc (-(A : ℤ)) A,
      ∑ m' ∈ Finset.Icc (-(B : ℤ)) B, ((2 * π : ℂ)⁻¹ * mode m f) * ((2 * π : ℂ)⁻¹ * mode m' g)
        * cexp (((m + m' : ℤ) : ℂ) * θ * I) := by
    funext θ
    rw [eq_fourierSum hf hfc hfp θ, eq_fourierSum hg hgc hgp θ, fourierSum, fourierSum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [show ((m + m' : ℤ) : ℂ) * θ * I = (m : ℂ) * θ * I + (m' : ℂ) * θ * I by push_cast; ring,
      Complex.exp_add]
    ring
  rw [e]
  have hsum : ∀ m ∈ Finset.Icc (-(A : ℤ)) A, mode n (fun θ : ℝ => ∑ m' ∈ Finset.Icc (-(B : ℤ)) B,
      ((2 * π : ℂ)⁻¹ * mode m f) * ((2 * π : ℂ)⁻¹ * mode m' g)
        * cexp (((m + m' : ℤ) : ℂ) * θ * I)) = 0 := by
    intro m hm
    rw [mode_finsetSum (Finset.Icc (-(B : ℤ)) B)
      (f := fun m' (θ : ℝ) => ((2 * π : ℂ)⁻¹ * mode m f) * ((2 * π : ℂ)⁻¹ * mode m' g)
        * cexp (((m + m' : ℤ) : ℂ) * θ * I))
      (fun m' _ => continuous_const.mul (continuous_cexp_int _))]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [mode_const_mul, mode_cexp, ite_eq_right, mul_zero]
    rw [Finset.mem_Icc] at hm hm'
    omega
  rw [mode_finsetSum (Finset.Icc (-(A : ℤ)) A)
    (f := fun m (θ : ℝ) => ∑ m' ∈ Finset.Icc (-(B : ℤ)) B,
      ((2 * π : ℂ)⁻¹ * mode m f) * ((2 * π : ℂ)⁻¹ * mode m' g)
        * cexp (((m + m' : ℤ) : ℂ) * θ * I))
    (fun m _ => continuous_finsetSum _ fun m' _ => continuous_const.mul (continuous_cexp_int _))]
  exact Finset.sum_eq_zero hsum

end SpecLE

/-- A `TrigPoly` profile `M` has `SpecLE M.deg`. -/
theorem specLE_evalC (P : Separatrix.Borel.TrigPoly) :
    SpecLE P.deg fun θ : ℝ => P.evalC θ := by
  intro n hn
  have h := mode_finsetSum (Finset.Icc (-(P.deg : ℤ)) P.deg)
    (f := fun m θ => (P.coeff m : ℂ) * cexp ((m : ℂ) * θ * I))
    (fun m _ => continuous_const.mul (continuous_cexp_int m)) n
  change mode n (fun θ => ∑ m ∈ Finset.Icc (-(P.deg : ℤ)) P.deg,
    (P.coeff m : ℂ) * cexp ((m : ℂ) * θ * I)) = 0
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [mode_const_mul, mode_cexp, ite_eq_right, mul_zero]
  rw [Finset.mem_Icc] at hm
  omega

theorem continuous_evalC (P : Separatrix.Borel.TrigPoly) :
    Continuous fun θ : ℝ => P.evalC θ :=
  continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_cexp_int m)

/-! ## The mode of the operator `L` -/

/-- **The mode `n` of `x (∂ₓ - i∂_θ) d - 2d`** is `x (dₙ' + n dₙ) - 2dₙ`. -/
theorem mode_L {d dx dθ : ℂ → ℝ → ℂ} {x : ℂ} (hx0 : x ≠ 0)
    (hdθ : ∀ θ : ℝ, HasDerivAt (d x) (dθ x θ) θ) (hper : d x (2 * π) = d x 0)
    (hcd : Continuous (d x)) (hcdx : Continuous (dx x)) {f : ℝ → ℂ} (hf : Continuous f)
    (heq : ∀ θ : ℝ, x * (dx x θ - I * dθ x θ) - 2 * d x θ = f θ) (n : ℤ) :
    x * (mode n (dx x) + n * mode n (d x)) - 2 * mode n (d x) = mode n f := by
  have hxI : x * I ≠ 0 := mul_ne_zero hx0 I_ne_zero
  have hθ_eq : dθ x = fun θ => (x * dx x θ - 2 * d x θ - f θ) / (x * I) := by
    funext θ
    rw [eq_div_iff hxI]
    linear_combination -(heq θ)
  have hcθ : Continuous (dθ x) := by
    rw [hθ_eq]
    fun_prop
  have hparts := mode_deriv hdθ hcθ hper n
  have hs1 : mode n (fun θ => x * (dx x θ - I * dθ x θ) - 2 * d x θ)
      = mode n (fun θ => x * (dx x θ - I * dθ x θ)) - mode n (fun θ => 2 * d x θ) :=
    mode_sub (by fun_prop) (by fun_prop) n
  have hs2 : mode n (fun θ => dx x θ - I * dθ x θ)
      = mode n (dx x) - mode n (fun θ => I * dθ x θ) :=
    mode_sub hcdx (by fun_prop) n
  have hf' : mode n (fun θ => x * (dx x θ - I * dθ x θ) - 2 * d x θ) = mode n f := by
    congr 1
    funext θ
    exact heq θ
  rw [hs1, mode_const_mul x (fun θ => dx x θ - I * dθ x θ) n, hs2, mode_const_mul I (dθ x) n,
    mode_const_mul 2 (d x) n, hparts] at hf'
  linear_combination hf' + (x * n * mode n (d x)) * I_mul_I

/-! ## Regular functions -/

namespace Reg

variable {S : Set ℂ} {d : ℂ → ℝ → ℂ}

theorem continuous_x (h : Reg S d) {x : ℂ} (hx : x ∈ S) :
    Continuous fun θ => deriv (fun y => d y θ) x :=
  h.cont_x.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hx, mem_univ _⟩

theorem periodic_x (h : Reg S d) (hS : IsOpen S) {x : ℂ} (hx : x ∈ S) (θ : ℝ) :
    deriv (fun y => d y (θ + 2 * π)) x = deriv (fun y => d y θ) x := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hS.mem_nhds hx] with y hy
  exact h.per y hy θ

theorem hasDerivAt_mode (h : Reg S d) (hS : IsOpen S) (n : ℤ) {x : ℂ} (hx : x ∈ S) :
    HasDerivAt (fun y => mode n (d y)) (mode n fun θ => deriv (fun y => d y θ) x) x :=
  Separatrix.Laplace.hasDerivAt_mode hS (fun y hy θ => (h.diff_x y hy θ).hasDerivAt) h.cont
    h.cont_x n hx

/-- The `x`-derivative keeps the spectrum. -/
theorem specLE_deriv_x (h : Reg S d) (hS : IsOpen S) {N : ℕ} (hspec : ∀ y ∈ S, SpecLE N (d y))
    {x : ℂ} (hx : x ∈ S) : SpecLE N fun θ => deriv (fun y => d y θ) x := by
  intro n hn
  have h0 : (fun y => mode n (d y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact hspec y hy n hn
  rw [← (h.hasDerivAt_mode hS n hx).deriv, h0.deriv_eq, deriv_const]

end Reg

/-! ## The coefficients `γ_j` are trigonometric polynomials -/

namespace Sol

variable {M p : ℂ → ℂ} (S : Sol M p)

/-- **`γ_j(t)(x, ·)` has degree at most `jN`** if `M`, `p` have degree at most `N`. -/
theorem specLE_γ {N : ℕ} (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ) (t : ℝ) (j : ℕ) :
    ∀ x ∈ S.D t, SpecLE (j * N) (S.γ t j x) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x hx
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have e : S.γ t 0 x = fun _ => 0 := funext (S.zero t x hx)
    rw [e]
    exact SpecLE.zero _
  have hSo := S.isOpen t
  have hreg : ∀ a, Reg (S.D t) (S.γ t a) := fun a => S.reg t a
  -- the right-hand side of (11.7) has degree at most `jN`
  have hR : ∀ y ∈ S.D t,
      SpecLE (j * N) fun θ => rhs (S.γ t) j (M θ + t * p θ) y θ := by
    intro y hy
    have hterm1 : ∀ kl ∈ Finset.antidiagonal j, SpecLE (j * N)
        fun θ => S.γ t kl.1 y θ * deriv (fun y' => S.γ t kl.2 y' θ) y := by
      intro kl hkl
      have hs := Finset.mem_antidiagonal.mp hkl
      rcases Nat.eq_zero_or_pos kl.1 with h0 | h0
      · have e : (fun θ => S.γ t kl.1 y θ * deriv (fun y' => S.γ t kl.2 y' θ) y)
            = fun _ => 0 := by
          funext θ
          rw [h0, S.zero t y hy θ, zero_mul]
        rw [e]
        exact SpecLE.zero _
      rcases Nat.eq_zero_or_pos kl.2 with h0' | h0'
      · have e : (fun θ => S.γ t kl.1 y θ * deriv (fun y' => S.γ t kl.2 y' θ) y)
            = fun _ => 0 := by
          funext θ
          rw [h0', S.deriv_γ_zero t hy θ, mul_zero]
        rw [e]
        exact SpecLE.zero _
      have h1 := ih kl.1 (by omega) y hy
      have h2 := (hreg kl.2).specLE_deriv_x hSo (ih kl.2 (by omega)) hy
      have h3 := h1.mul h2 ((hreg kl.1).continuous_θ hy) ((hreg kl.2).continuous_x hy)
        ((hreg kl.1).per y hy) ((hreg kl.2).periodic_x hSo hy)
      refine h3.mono ?_
      rw [← add_mul, hs]
    have hterm2 : ∀ kl ∈ Finset.antidiagonal j, SpecLE (j * N)
        fun θ => S.γ t kl.1 y θ * S.γ t kl.2 y θ := by
      intro kl hkl
      have hs := Finset.mem_antidiagonal.mp hkl
      rcases Nat.eq_zero_or_pos kl.1 with h0 | h0
      · have e : (fun θ => S.γ t kl.1 y θ * S.γ t kl.2 y θ) = fun _ => 0 := by
          funext θ
          rw [h0, S.zero t y hy θ, zero_mul]
        rw [e]
        exact SpecLE.zero _
      rcases Nat.eq_zero_or_pos kl.2 with h0' | h0'
      · have e : (fun θ => S.γ t kl.1 y θ * S.γ t kl.2 y θ) = fun _ => 0 := by
          funext θ
          rw [h0', S.zero t y hy θ, mul_zero]
        rw [e]
        exact SpecLE.zero _
      have h3 := (ih kl.1 (by omega) y hy).mul (ih kl.2 (by omega) y hy)
        ((hreg kl.1).continuous_θ hy) ((hreg kl.2).continuous_θ hy)
        ((hreg kl.1).per y hy) ((hreg kl.2).per y hy)
      refine h3.mono ?_
      rw [← add_mul, hs]
    have hc1 : ∀ kl ∈ Finset.antidiagonal j,
        Continuous fun θ => S.γ t kl.1 y θ * deriv (fun y' => S.γ t kl.2 y' θ) y :=
      fun kl _ => ((hreg kl.1).continuous_θ hy).mul ((hreg kl.2).continuous_x hy)
    have hc2 : ∀ kl ∈ Finset.antidiagonal j,
        Continuous fun θ => S.γ t kl.1 y θ * S.γ t kl.2 y θ :=
      fun kl _ => ((hreg kl.1).continuous_θ hy).mul ((hreg kl.2).continuous_θ hy)
    have hq : SpecLE (j * N) fun θ : ℝ => if j = 1 then M θ + t * p θ else 0 := by
      by_cases hj1 : j = 1
      · simp only [hj1, ↓reduceIte, one_mul]
        exact hM.add (hp.const_mul _) hMc (continuous_const.mul hpc)
      · simp only [hj1, ↓reduceIte]
        exact SpecLE.zero _
    have hqc : Continuous fun θ : ℝ => if j = 1 then M θ + t * p θ else 0 := by
      by_cases hj1 : j = 1
      · simp only [hj1, ↓reduceIte]
        exact hMc.add (continuous_const.mul hpc)
      · simp only [hj1, ↓reduceIte]
        exact continuous_const
    have hs1 := SpecLE.sum _ hterm1 hc1
    have hs2 := SpecLE.sum _ hterm2 hc2
    exact ((hs1.const_mul y).sub hs2 (continuous_const.mul (continuous_finsetSum _ hc1))
      (continuous_finsetSum _ hc2)).add hq
      ((continuous_const.mul (continuous_finsetSum _ hc1)).sub (continuous_finsetSum _ hc2))
      hqc
  -- the right-hand side is continuous in `θ`
  have hfc : ∀ y ∈ S.D t, Continuous fun θ : ℝ => rhs (S.γ t) j (M θ + t * p θ) y θ := by
    intro y hy
    have hc1 : Continuous fun θ => ∑ kl ∈ Finset.antidiagonal j,
        S.γ t kl.1 y θ * deriv (fun y' => S.γ t kl.2 y' θ) y :=
      continuous_finsetSum _ fun kl _ =>
        ((hreg kl.1).continuous_θ hy).mul ((hreg kl.2).continuous_x hy)
    have hc2 : Continuous fun θ => ∑ kl ∈ Finset.antidiagonal j, S.γ t kl.1 y θ * S.γ t kl.2 y θ :=
      continuous_finsetSum _ fun kl _ =>
        ((hreg kl.1).continuous_θ hy).mul ((hreg kl.2).continuous_θ hy)
    have hqc : Continuous fun θ : ℝ => if j = 1 then M θ + t * p θ else 0 := by
      by_cases hj1 : j = 1
      · simp only [hj1, ↓reduceIte]
        exact hMc.add (continuous_const.mul hpc)
      · simp only [hj1, ↓reduceIte]
        exact continuous_const
    exact ((continuous_const.mul hc1).sub hc2).add hqc
  -- the modes outside `[-jN, jN]` solve the homogeneous equation and vanish
  intro n hn
  obtain ⟨x₀, α, hα, hrays⟩ := S.rays {t}
  obtain ⟨C, hC⟩ := S.bound t j
  have hzero := eq_zero_of_ode hSo (S.convex t).isPreconnected
    (fun s hs => (hrays t (Finset.mem_singleton_self t) s hs).1) hα
    (fun s hs => (hrays t (Finset.mem_singleton_self t) s hs).2)
    (D := fun y => mode n (S.γ t j y))
    (D' := fun y => mode n fun θ => deriv (fun y' => S.γ t j y' θ) y)
    (fun y hy => (hreg j).hasDerivAt_mode hSo n hy) n
    (fun y hy hy0 => by
      have hL := mode_L (d := S.γ t j) (dx := fun y θ => deriv (fun y' => S.γ t j y' θ) y)
        (dθ := fun y θ => deriv (fun θ' => S.γ t j y θ') θ) hy0
        (fun θ => ((hreg j).diff_θ y hy θ).hasDerivAt) (by simpa using (hreg j).per y hy 0)
        ((hreg j).continuous_θ hy) ((hreg j).continuous_x hy)
        (f := fun θ : ℝ => rhs (S.γ t) j (M θ + t * p θ) y θ) (hfc y hy)
        (fun θ => S.eq' t hy θ j) n
      rw [hR y hy n hn] at hL
      linear_combination hL)
    (K := 2 * π * C) (fun y hy hy1 => by
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hy1
        linarith
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun θ : ℝ => cexp (-((n : ℂ) * θ * I)) * S.γ t j y θ) (C := C / ‖y‖) (a := 0)
        (b := 2 * π) fun θ _ => by
          rw [norm_mul, norm_cexp_mode, one_mul]
          exact hC y hy θ
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
      calc ‖mode n (S.γ t j y)‖ ≤ C / ‖y‖ * (2 * π) := h1
        _ = 2 * π * C / ‖y‖ := by ring)
  exact hzero x hx

/-- **`γ_j(t)(x, ·)` is a trigonometric polynomial of degree at most `jN`.** -/
theorem trigPoly_γ {N : ℕ} (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ) (t : ℝ) (j : ℕ)
    {x : ℂ} (hx : x ∈ S.D t) (θ : ℝ) :
    S.γ t j x θ = fourierSum (j * N) (S.γ t j x) θ :=
  eq_fourierSum (S.specLE_γ hM hp hMc hpc t j x hx) ((S.reg t j).continuous_θ hx)
    ((S.reg t j).per x hx) θ

/-- `w_j(x, ·)` has degree at most `jN`. -/
theorem specLE_w {N : ℕ} (hM : SpecLE N fun θ : ℝ => M θ) (hp : SpecLE N fun θ : ℝ => p θ)
    (hMc : Continuous fun θ : ℝ => M θ) (hpc : Continuous fun θ : ℝ => p θ) (j : ℕ) {x : ℂ}
    (hx : x ∈ S.Dom j) : SpecLE (j * N) (S.w j x) := by
  refine SpecLE.sum _ (fun l hl => (S.specLE_γ hM hp hMc hpc l j x (hx l hl)).const_mul _)
    fun l hl => continuous_const.mul ((S.reg l j).continuous_θ (hx l hl))

end Sol

end Separatrix.Laplace
