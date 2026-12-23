module

public import Separatrix.Dynamics.PaperSec89
public import Separatrix.Dynamics.PaperRemark118

/-!
# Remark 11.7: the sign check by an independent computation of the first order

The paper, Remark 11.7 (label `rem:sign-check`): in the first order equation (11.10) reads
`(∂ₓ - i∂_θ) B₁ = -2p/x²`; the Borel transform of the mode `n` is `-2p̂_n s/(n - s)`; the unstable
branch is the integral along the characteristic from `t = -∞`; the substitution
`(x + it)^{-2} = ∫_0^∞ s e^{-s(x + it)} ds` gives the pole `s = n - i0`, that is, the ray above the
real axis; so the unstable branch corresponds to `𝓛⁺` and the stable one to `𝓛⁻`,
`[B₁^u - B₁^s]^{[1]} = -4πi p̂₁ e^{-x}`, and Lemma 11.4 gives `[t¹][z¹] χ = 4π p̂₁`.

* `charU`, `charS`: the two branches, the integrals along the characteristic `(x + it, θ + t)` from
  `t = -∞` and from `t = +∞`. They solve the equation on `ℂ ∖ i[0, ∞)`, resp. `ℂ ∖ (-i)[0, ∞)`
  (`charU_eq`, `charS_eq`), and every solution that tends to zero along the characteristic is equal
  to them (`charU_unique`, `charS_unique`). Reversibility: `charS_eq_neg`.
* `b1hat`: `-2p̂_n s/(n - s)`; `r117_mode_eq`: the equation of the mode `n`.
* `inv_sq_eq_laplace`: the substitution; `unstable_pole`, `stable_pole`: **the poles `s = n ∓ i0`**.
* `charU_eq_Lplus`, `charS_eq_Lminus`: **the two branches are the Laplace integrals `𝓛^±`** (by
  Fubini's theorem, `r117_fubini`).
* `charU_sub_charS`: `B₁^u - B₁^s = -4πi Σ_{n ≥ 1} n p̂_n e^{-nx + inθ}` for `x > 0`, by the residue
  formula (11.12); `charU_sub_charS_mode`: the first harmonic, `-4πi p̂₁ e^{-x}`.
* `r117_family`: **the functions `B₁^u`, `B₁^s` of Section 11.1**, built from the functions
  `φ^u`, `φ^s` of Lemma 11.2, **are these two branches** for large real `x`.
* `remark_11_7_sign_check`: **`[t¹][z¹] χ[z(M + tp)] = 4π p̂₁`** by Lemma 11.4. Proposition 11.1 and
  the equality (11.19) are not used.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Nat ComplexConjugate

/-! ## The substitution `(x + it)^{-m-1} = ∫ (s^m/m!) e^{-s(x + it)} ds` -/

/-- Powers of `s` are admissible on every closed sector. -/
theorem r117_lapAdm_pow (m : ℕ) (a b : ℝ) : LapAdm (fun s : ℂ => s ^ m / (m ! : ℂ)) a b := by
  have hd : Differentiable ℂ fun s : ℂ => s ^ m / (m ! : ℂ) := (differentiable_pow m).div_const _
  have hb : ∀ (k : ℕ) (s : ℂ), k ≤ m → ‖s ^ k / (k ! : ℂ)‖ ≤ 1 * (1 + ‖s‖) ^ m := by
    intro k s hk
    have h1 : (1 : ℝ) ≤ k ! := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 := norm_nonneg s
    rw [norm_div, norm_pow, Complex.norm_natCast, one_mul]
    calc ‖s‖ ^ k / (k ! : ℝ) ≤ ‖s‖ ^ k := div_le_self (by positivity) h1
      _ ≤ (1 + ‖s‖) ^ k := by gcongr; linarith
      _ ≤ (1 + ‖s‖) ^ m := pow_le_pow_right₀ (by linarith) hk
  refine ⟨⟨univ, isOpen_univ, subset_univ _, hd.differentiableOn⟩, 1, m, fun s _ =>
    ⟨hb m s le_rfl, ?_⟩⟩
  cases m with
  | zero =>
    have e : (fun s : ℂ => s ^ 0 / ((0 ! : ℕ) : ℂ)) = fun _ => 1 := by
      funext s
      simp
    rw [e, deriv_const, norm_zero]
    simp
  | succ k =>
    rw [deriv_pow_div]
    exact hb k s (Nat.le_succ k)

/-- Along every ray with `Re(x e^{iϑ}) > 0`: `∫ e^{-sx} s^m/m! ds = x^{-m-1}`. -/
theorem r117_rayL_pow (m : ℕ) {ϑ : ℝ} {x : ℂ} (hx : 0 < (cexp (ϑ * I) * x).re) :
    rayL ϑ (fun s : ℂ => s ^ m / (m ! : ℂ)) x = x⁻¹ ^ (m + 1) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  induction m with
  | zero =>
    have he : (fun s : ℂ => s ^ 0 / ((0 ! : ℕ) : ℂ)) = fun _ => 1 := by
      funext s
      simp
    rw [he, rayL_one hx, zero_add, pow_one]
  | succ m ih =>
    have h := rayL_mul_x (r117_lapAdm_pow (m + 1) ϑ ϑ) (left_mem_Icc.mpr le_rfl) hx
    rw [deriv_pow_div, ih] at h
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, zero_add] at h
    calc rayL ϑ (fun s : ℂ => s ^ (m + 1) / ((m + 1) ! : ℂ)) x
        = x⁻¹ * (x * rayL ϑ (fun s : ℂ => s ^ (m + 1) / ((m + 1) ! : ℂ)) x) := by
          field_simp
      _ = x⁻¹ ^ (m + 1 + 1) := by
          rw [h]
          ring

/-- **The substitution of Remark 11.7**: `(x + it)^{-2} = ∫_0^∞ s e^{-s(x + it)} ds` for `x > 0` and
real `t`. -/
theorem inv_sq_eq_laplace {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((x : ℂ) + I * t)⁻¹ ^ 2 = ∫ s in Ioi (0 : ℝ), (s : ℂ) * cexp (-(s * (x + I * t))) := by
  have h := r117_rayL_pow 1 (ϑ := 0) (x := (x : ℂ) + I * t) (by simpa using hx)
  rw [← h, rayL]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [ray, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  ring

/-- `Re(e^{iϑ}(x + it)) = Re(e^{iϑ} x) - t sin ϑ`. -/
theorem r117_re_char (ϑ : ℝ) (x : ℂ) (t : ℝ) :
    (cexp (ϑ * I) * (x + I * t)).re = (cexp (ϑ * I) * x).re - t * Real.sin ϑ := by
  rw [mul_add, add_re]
  have h : (cexp (ϑ * I) * (I * t)).re = -(t * Real.sin ϑ) := by
    have e : cexp (ϑ * I) * (I * t) = ((t : ℝ) : ℂ) * (I * cexp (ϑ * I)) := by ring
    rw [e, re_ofReal_mul]
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, exp_ofReal_mul_I_im]
    ring
  rw [h]
  ring

/-! ## The integral over the characteristic and the Laplace integral: Fubini's theorem -/

/-- The integrand of the double integral: `e^{(in + ε)t} (s^m/m!) e^{-s(x + it)}` on the ray
`s = r e^{iϑ}`. -/
def dblF (n : ℤ) (m : ℕ) (ϑ ε : ℝ) (x : ℂ) (t r : ℝ) : ℂ :=
  cexp ((I * n + ε) * t)
    * (cexp (-(ray ϑ r * (x + I * t))) * (ray ϑ r ^ m / (m ! : ℂ)) * cexp (ϑ * I))

theorem r117_norm_dblF (n : ℤ) (m : ℕ) (ϑ ε : ℝ) (x : ℂ) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖dblF n m ϑ ε x t r‖ = Real.exp ((ε + r * Real.sin ϑ) * t)
      * (Real.exp (-((cexp (ϑ * I) * x).re * r)) * (r ^ m / m !)) := by
  unfold dblF
  have h1 : ‖cexp ((I * n + ε) * t)‖ = Real.exp (ε * t) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have h2 : ‖ray ϑ r ^ m / (m ! : ℂ)‖ = r ^ m / m ! := by
    rw [norm_div, norm_pow, norm_ray hr, Complex.norm_natCast]
  rw [norm_mul, norm_mul, norm_mul, h1, h2, norm_cexp_neg_ray_mul, r117_re_char,
    norm_exp_ofReal_mul_I, mul_one, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem r117_continuous_dblF (n : ℤ) (m : ℕ) (ϑ ε : ℝ) (x : ℂ) :
    Continuous fun p : ℝ × ℝ => dblF n m ϑ ε x p.1 p.2 := by
  unfold dblF ray
  fun_prop

/-- The double integral converges absolutely. -/
theorem r117_integrable_dblF (n : ℤ) {m : ℕ} (hm : 1 ≤ m) {ϑ ε : ℝ} {x : ℂ}
    (hx : 0 < (cexp (ϑ * I) * x).re) (hs : 0 ≤ Real.sin ϑ) (hε : 0 ≤ ε)
    (hpos : 0 < ε ∨ 0 < Real.sin ϑ) :
    Integrable (fun p : ℝ × ℝ => dblF n m ϑ ε x p.1 p.2)
      ((volume.restrict (Iic 0)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (cexp (ϑ * I) * x).re := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ hx
  have hA : ∀ r : ℝ, 0 < r → 0 < ε + r * Real.sin ϑ := by
    intro r hr
    rcases hpos with h | h
    · have := mul_nonneg hr.le hs
      linarith
    · have := mul_pos hr h
      linarith
  have hmeas := (r117_continuous_dblF n m ϑ ε x).aestronglyMeasurable
    (μ := (volume.restrict (Iic 0)).prod (volume.restrict (Ioi 0)))
  -- the integral in `t`
  have hint : ∀ r : ℝ, 0 < r → ∫ t in Iic (0 : ℝ), ‖dblF n m ϑ ε x t r‖
      = Real.exp (-(c * r)) * (r ^ m / m !) / (ε + r * Real.sin ϑ) := by
    intro r hr
    simp_rw [r117_norm_dblF n m ϑ ε x _ hr.le, ← hc]
    rw [integral_mul_const, integral_exp_mul_Iic (hA r hr), mul_zero, Real.exp_zero]
    ring
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r →
      r ^ m / m ! / (ε + r * Real.sin ϑ) ≤ K * (1 + r) ^ m := by
    have h1 : ∀ r : ℝ, 0 < r → r ^ m / (m ! : ℝ) ≤ r ^ m := fun r hr =>
      div_le_self (by positivity)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))
    rcases hpos with h | h
    · refine ⟨1 / ε, by positivity, fun r hr => ?_⟩
      calc r ^ m / m ! / (ε + r * Real.sin ϑ) ≤ r ^ m / ε := by
            have := mul_nonneg hr.le hs
            exact div_le_div₀ (by positivity) (h1 r hr) h (by linarith)
        _ ≤ (1 + r) ^ m / ε := by gcongr; linarith
        _ = 1 / ε * (1 + r) ^ m := by ring
    · refine ⟨1 / Real.sin ϑ, by positivity, fun r hr => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      calc r ^ (k + 1) / (k + 1) ! / (ε + r * Real.sin ϑ) ≤ r ^ (k + 1) / (r * Real.sin ϑ) :=
            div_le_div₀ (by positivity) (h1 r hr) (mul_pos hr h) (by linarith)
        _ = r ^ k / Real.sin ϑ := by
            rw [pow_succ']
            field_simp
        _ ≤ (1 + r) ^ (k + 1) / Real.sin ϑ := by
            gcongr
            calc r ^ k ≤ (1 + r) ^ k := by gcongr; linarith
              _ ≤ (1 + r) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
        _ = 1 / Real.sin ϑ * (1 + r) ^ (k + 1) := by ring
  refine (integrable_prod_iff' hmeas).mpr ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hcr : Continuous fun t : ℝ => dblF n m ϑ ε x t r :=
      (r117_continuous_dblF n m ϑ ε x).comp (continuous_id.prodMk continuous_const)
    refine Integrable.mono' ((integrableOn_exp_mul_Iic (hA r hr0) 0).mul_const
      (Real.exp (-(c * r)) * (r ^ m / m !))) hcr.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [r117_norm_dblF n m ϑ ε x t hr0.le, hc]
  · refine Integrable.mono' ((integrableOn_one_add_pow_mul_exp hc0 m).const_mul K) ?_ ?_
    · exact hmeas.norm.prod_swap.integral_prod_right'
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
      have hr0 : 0 < r := hr
      have h1 := hK r hr0
      have h2 := hA r hr0
      rw [hint r hr0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc Real.exp (-(c * r)) * (r ^ m / m !) / (ε + r * Real.sin ϑ)
          = r ^ m / m ! / (ε + r * Real.sin ϑ) * Real.exp (-(c * r)) := by ring
        _ ≤ K * (1 + r) ^ m * Real.exp (-(c * r)) := by gcongr
        _ = K * ((1 + r) ^ m * Real.exp (-(c * r))) := by ring

/-- **Fubini's theorem for the characteristic integral**: for `m ≥ 1`, `Re(e^{iϑ} x) > 0`,
`sin ϑ ≥ 0`, `ε ≥ 0` and `ε > 0` or `sin ϑ > 0`
`∫_{-∞}^0 e^{(in + ε)t} (x + it)^{-m-1} dt = ∫ e^{-sx} (s^m/m!)/(i(n - s) + ε) ds` over the ray
`s = r e^{iϑ}`. -/
theorem r117_fubini (n : ℤ) {m : ℕ} (hm : 1 ≤ m) {ϑ ε : ℝ} {x : ℂ}
    (hx : 0 < (cexp (ϑ * I) * x).re) (hs : 0 ≤ Real.sin ϑ) (hε : 0 ≤ ε)
    (hpos : 0 < ε ∨ 0 < Real.sin ϑ) :
    IntegrableOn (fun t : ℝ => cexp ((I * n + ε) * t) * (x + I * t)⁻¹ ^ (m + 1)) (Iic 0) ∧
      ∫ t in Iic (0 : ℝ), cexp ((I * n + ε) * t) * (x + I * t)⁻¹ ^ (m + 1)
        = ∫ r in Ioi (0 : ℝ), cexp (-(ray ϑ r * x))
          * (ray ϑ r ^ m / (m ! : ℂ) / (I * (n - ray ϑ r) + ε)) * cexp (ϑ * I) := by
  have hF := r117_integrable_dblF n hm hx hs hε hpos
  -- the integral in `r`
  have hr : ∀ t ∈ Iic (0 : ℝ), ∫ r in Ioi (0 : ℝ), dblF n m ϑ ε x t r
      = cexp ((I * n + ε) * t) * (x + I * t)⁻¹ ^ (m + 1) := by
    intro t ht
    have ht0 : t ≤ 0 := ht
    have h1 : 0 < (cexp (ϑ * I) * (x + I * t)).re := by
      rw [r117_re_char]
      have := mul_nonneg_of_nonpos_of_nonpos ht0 (neg_nonpos.mpr hs)
      linarith
    rw [← r117_rayL_pow m h1, rayL, ← integral_const_mul]
    rfl
  -- the integral in `t`
  have ht : ∀ r ∈ Ioi (0 : ℝ), ∫ t in Iic (0 : ℝ), dblF n m ϑ ε x t r
      = cexp (-(ray ϑ r * x)) * (ray ϑ r ^ m / (m ! : ℂ) / (I * (n - ray ϑ r) + ε))
        * cexp (ϑ * I) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hre : 0 < (I * (n - ray ϑ r) + ε : ℂ).re := by
      have h1 : (I * (n - ray ϑ r) + ε : ℂ).re = ε + r * Real.sin ϑ := by
        simp only [add_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_im, ofReal_re,
          im_ray, intCast_im]
        ring
      rw [h1]
      rcases hpos with h | h
      · have := mul_nonneg hr0.le hs
        linarith
      · have := mul_pos hr0 h
        linarith
    have e : ∀ t : ℝ, dblF n m ϑ ε x t r = cexp ((I * (n - ray ϑ r) + ε) * t)
        * (cexp (-(ray ϑ r * x)) * (ray ϑ r ^ m / (m ! : ℂ)) * cexp (ϑ * I)) := by
      intro t
      unfold dblF
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 3
      ring
    simp_rw [e]
    rw [integral_mul_const, integral_exp_mul_complex_Iic hre, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    ring
  constructor
  · exact hF.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Iic).mpr
      (Eventually.of_forall hr))
  · rw [← setIntegral_congr_fun measurableSet_Iic hr, ← setIntegral_congr_fun measurableSet_Ioi ht]
    exact integral_integral_swap hF

/-! ## The two branches of the first order -/

/-- **The unstable branch of the first order**: the integral of the equation
`(∂ₓ - i∂_θ) B₁ = -2p(θ)/x²` along the characteristic `(x + it, θ + t)` from `t = -∞`, where
`d/dt B₁(x + it, θ + t) = i (∂ₓ - i∂_θ) B₁ = -2i p(θ + t)/(x + it)²`:
`B₁^u(x, θ) = -2i ∫_{-∞}^0 p(θ + t)/(x + it)² dt`. -/
def charU (p : TrigPoly) (x θ : ℂ) : ℂ :=
  -2 * I * ∫ t in Iic (0 : ℝ), p.evalC (θ + t) / (x + I * t) ^ 2

/-- **The stable branch of the first order**: the integral along the same characteristic from
`t = +∞`, `B₁^s(x, θ) = 2i ∫_0^∞ p(θ + t)/(x + it)² dt`. -/
def charS (p : TrigPoly) (x θ : ℂ) : ℂ :=
  2 * I * ∫ t in Ioi (0 : ℝ), p.evalC (θ + t) / (x + I * t) ^ 2

/-- **The Borel transform of the mode `n` of the first order**: `-2 p̂_n s/(n - s)`. -/
def b1hat (p : TrigPoly) (n : ℤ) (s : ℂ) : ℂ := -2 * p.coeff n * s / (n - s)

/-! ## The modes -/

/-- The functions `c s^k/(n - s)`, `n ≠ 0`, are admissible in both half-planes. -/
theorem r117_adm (c : ℂ) (k : ℕ) {n : ℤ} (h : n ≠ 0 ∨ c = 0) :
    UpperAdm (fun s => c * s ^ k / (n - s)) ∧ LowerAdm (fun s => c * s ^ k / (n - s)) := by
  have hg : ClassA 2 fun s : ℂ => c * s ^ k := (ClassA.pow k).const_mul c
  by_cases hn : n = 0
  · have hc : c = 0 := h.resolve_left (fun h1 => h1 hn)
    have e : (fun s : ℂ => c * s ^ k / (n - s)) = fun s => c * s ^ k := by
      funext s
      rw [hc]
      simp
    rw [e]
    exact ⟨hg.upperAdm two_pos, hg.lowerAdm two_pos⟩
  · have hn' : ((n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn
    have h1 := hg.upperAdm_div_sub two_pos hn'
    have h2 := hg.lowerAdm_div_sub two_pos hn'
    rw [Complex.ofReal_intCast] at h1 h2
    exact ⟨h1, h2⟩

theorem r117_Lplus_const_mul (c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    Lplus (fun s => c * f s) x = c * Lplus f x := rayL_const_mul _ c f x

/-- **One harmonic of the integral along the characteristic**: for `x ∈ ℂ ∖ i[0, ∞)`, `m ≥ 1`
`∫_{-∞}^0 e^{int} (x + it)^{-m-1} dt = -i 𝓛⁺[(s^m/m!)/(n - s)](x)`. -/
theorem r117_mode_int {x : ℂ} (hx : x ∈ Dplus) (n : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => cexp (I * n * t) * (x + I * t)⁻¹ ^ (m + 1)) (Iic 0) ∧
      ∫ t in Iic (0 : ℝ), cexp (I * n * t) * (x + I * t)⁻¹ ^ (m + 1)
        = -I * Lplus (fun s => s ^ m / (m ! : ℂ) / (n - s)) x := by
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hx
  have hs : 0 < Real.sin (thetaPlus x) := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h := r117_fubini n hm (re_cexp_thetaPlus_pos hx) hs.le le_rfl (Or.inr hs)
  simp only [Complex.ofReal_zero, add_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Lplus, rayL, ← integral_const_mul]
  congr 1
  funext r
  have e : ∀ a b : ℂ, a / (I * b) = -I * (a / b) := fun a b => by
    rw [div_mul_eq_div_div, div_I]
    ring
  rw [e]
  ring

/-- **The integral along the characteristic**: for `x ∈ ℂ ∖ i[0, ∞)`, complex `θ` and `m ≥ 1`. -/
theorem r117_char_int (p : TrigPoly) {x : ℂ} (hx : x ∈ Dplus) (θ : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => p.evalC (θ + t) / (x + I * t) ^ (m + 1)) (Iic 0) ∧
      ∫ t in Iic (0 : ℝ), p.evalC (θ + t) / (x + I * t) ^ (m + 1)
        = ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, (p.coeff n : ℂ) * cexp (n * θ * I)
          * (-I * Lplus (fun s => s ^ m / (m ! : ℂ) / (n - s)) x) := by
  have e : ∀ t : ℝ, p.evalC (θ + t) / (x + I * t) ^ (m + 1)
      = ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, (p.coeff n : ℂ) * cexp (n * θ * I)
        * (cexp (I * n * t) * (x + I * t)⁻¹ ^ (m + 1)) := by
    intro t
    unfold TrigPoly.evalC
    rw [div_eq_mul_inv, ← inv_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (n : ℂ) * (θ + t) * I = n * θ * I + I * n * t by ring, Complex.exp_add]
    ring
  simp_rw [e]
  have hi : ∀ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, Integrable (fun t : ℝ =>
      (p.coeff n : ℂ) * cexp (n * θ * I) * (cexp (I * n * t) * (x + I * t)⁻¹ ^ (m + 1)))
      (volume.restrict (Iic 0)) := fun n _ => (r117_mode_int hx n hm).1.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, (r117_mode_int hx n hm).2]

/-- **The equation of the mode `n`**: `b_n = 𝓛⁺[-2p̂_n s/(n - s)]` satisfies
`b_n' + n b_n = -2p̂_n/x²`. -/
theorem r117_mode_eq {p : TrigPoly} (hp0 : p.MeanZero) (n : ℤ) {x : ℂ} (hx : x ∈ Dplus) :
    HasDerivAt (Lplus (b1hat p n)) (Lplus (fun s => -s * b1hat p n s) x) x ∧
      Lplus (fun s => -s * b1hat p n s) x + n * Lplus (b1hat p n) x = -2 * p.coeff n / x ^ 2 := by
  have h0 : ∀ c : ℂ, n ≠ 0 ∨ c * p.coeff n = 0 := fun c => by
    by_cases hn : n = 0
    · right
      have : p.coeff 0 = 0 := hp0
      rw [hn, this]
      simp
    · exact Or.inl hn
  have e1 : b1hat p n = fun s : ℂ => -2 * (p.coeff n : ℂ) * s ^ 1 / (n - s) := by
    funext s
    unfold b1hat
    ring
  have e2 : (fun s => -s * b1hat p n s) = fun s : ℂ => 2 * (p.coeff n : ℂ) * s ^ 2 / (n - s) := by
    funext s
    unfold b1hat
    ring
  have a1 : UpperAdm (b1hat p n) := by
    rw [e1]
    exact (r117_adm _ 1 (h0 (-2))).1
  have a2 : UpperAdm fun s => -s * b1hat p n s := by
    rw [e2]
    exact (r117_adm _ 2 (h0 2)).1
  have a3 : UpperAdm fun s => (n : ℂ) * b1hat p n s := by
    have e3 : (fun s => (n : ℂ) * b1hat p n s)
        = fun s : ℂ => (n * -2) * (p.coeff n : ℂ) * s ^ 1 / (n - s) := by
      funext s
      unfold b1hat
      ring
    rw [e3]
    exact (r117_adm _ 1 (h0 (n * -2))).1
  refine ⟨hasDerivAt_Lplus a1 hx, ?_⟩
  rw [← r117_Lplus_const_mul, ← Lplus_add a2 a3 hx]
  have hs : Real.sin (thetaPlus x) ≠ 0 := by
    obtain ⟨h1, h2⟩ := thetaPlus_mem hx
    exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  have h1 : Lplus (fun s => -s * b1hat p n s + n * b1hat p n s) x
      = Lplus (fun s : ℂ => -2 * (p.coeff n : ℂ) * (s ^ 1 / ((1 ! : ℕ) : ℂ))) x := by
    refine rayL_congr hs (fun s hs => ?_) x
    have h2 : (n : ℂ) - s ≠ 0 := by
      intro h3
      apply hs
      rw [← sub_eq_zero.mp h3]
      simp
    unfold b1hat
    rw [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    field_simp
    ring
  rw [h1, r117_Lplus_const_mul, Lplus_pow_div 1 hx, inv_pow, div_eq_mul_inv]

/-- **The unstable branch corresponds to `𝓛⁺`**: for `x ∈ ℂ ∖ i[0, ∞)`
`B₁^u(x, θ) = Σ_n e^{inθ} 𝓛⁺[-2p̂_n s/(n - s)](x)`. -/
theorem charU_eq_Lplus (p : TrigPoly) {x : ℂ} (hx : x ∈ Dplus) (θ : ℂ) :
    charU p x θ = ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
      cexp (n * θ * I) * Lplus (b1hat p n) x := by
  have h := (r117_char_int p hx θ (m := 1) le_rfl).2
  unfold charU
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : b1hat p n = fun s : ℂ => -2 * (p.coeff n : ℂ) * (s ^ 1 / ((1 ! : ℕ) : ℂ) / (n - s)) := by
    funext s
    unfold b1hat
    rw [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    ring
  rw [e, r117_Lplus_const_mul]
  linear_combination (2 * (p.coeff n : ℂ) * cexp (n * θ * I)
    * Lplus (fun s : ℂ => s ^ 1 / ((1 ! : ℕ) : ℂ) / (n - s)) x) * I_mul_I

/-- The derivative of the unstable branch in `x`, in two forms. -/
theorem r117_charU_deriv_x {p : TrigPoly} (hp0 : p.MeanZero) {x : ℂ} (hx : x ∈ Dplus) (θ : ℂ) :
    HasDerivAt (fun y => charU p y θ) (∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        cexp (n * θ * I) * Lplus (fun s => -s * b1hat p n s) x) x ∧
      ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
          cexp (n * θ * I) * Lplus (fun s => -s * b1hat p n s) x
        = 4 * I * ∫ t in Iic (0 : ℝ), p.evalC (θ + t) / (x + I * t) ^ 3 := by
  constructor
  · have h : HasDerivAt (fun y => ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        cexp (n * θ * I) * Lplus (b1hat p n) y) (∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        cexp (n * θ * I) * Lplus (fun s => -s * b1hat p n s) x) x :=
      HasDerivAt.fun_sum fun n _ => (r117_mode_eq hp0 n hx).1.const_mul _
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Dplus.mem_nhds hx] with y hy
    exact charU_eq_Lplus p hy θ
  · rw [(r117_char_int p hx θ (m := 2) one_le_two).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (fun s => -s * b1hat p n s)
        = fun s : ℂ => 4 * (p.coeff n : ℂ) * (s ^ 2 / ((2 ! : ℕ) : ℂ) / (n - s)) := by
      funext s
      unfold b1hat
      rw [Nat.factorial_two]
      push_cast
      ring
    rw [e, r117_Lplus_const_mul]
    linear_combination (4 * (p.coeff n : ℂ) * cexp (n * θ * I)
      * Lplus (fun s : ℂ => s ^ 2 / ((2 ! : ℕ) : ℂ) / (n - s)) x) * I_mul_I

/-- **The unstable branch solves the equation of the first order** `(∂ₓ - i∂_θ) B₁ = -2p(θ)/x²`
(equation (11.10) in the first order) on `ℂ ∖ i[0, ∞)`; the integral converges absolutely. -/
theorem charU_eq {p : TrigPoly} (hp0 : p.MeanZero) {x : ℂ} (hx : x ∈ Dplus) (θ : ℂ) :
    IntegrableOn (fun t : ℝ => p.evalC (θ + t) / (x + I * t) ^ 2) (Iic 0) ∧
      ∃ Dx Dθ : ℂ, HasDerivAt (fun y => charU p y θ) Dx x ∧
        HasDerivAt (fun θ' => charU p x θ') Dθ θ ∧ Dx - I * Dθ = -2 * p.evalC θ / x ^ 2 := by
  refine ⟨(r117_char_int p hx θ (m := 1) le_rfl).1, _, ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
    n * I * cexp (n * θ * I) * Lplus (b1hat p n) x, (r117_charU_deriv_x hp0 hx θ).1, ?_, ?_⟩
  · have h : HasDerivAt (fun θ' => ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        cexp (n * θ' * I) * Lplus (b1hat p n) x) (∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        n * I * cexp (n * θ * I) * Lplus (b1hat p n) x) θ := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      have h1 : HasDerivAt (fun θ' : ℂ => (n : ℂ) * θ' * I) ((n : ℂ) * I) θ := by
        have := ((hasDerivAt_id θ).const_mul (n : ℂ)).mul_const I
        simpa using this
      refine (h1.cexp.mul_const _).congr_deriv ?_
      ring
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun θ' => charU_eq_Lplus p hx θ')
  · unfold TrigPoly.evalC
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := (r117_mode_eq hp0 n hx).2
    linear_combination cexp (n * θ * I) * h
      - (n * cexp (n * θ * I) * Lplus (b1hat p n) x) * I_mul_I

/-! ## The stable branch -/

theorem r117_integrableOn_comp_neg {F : ℝ → ℂ} (h : IntegrableOn F (Iic 0)) :
    IntegrableOn (fun t => F (-t)) (Ioi 0) := by
  have h1 := ((integrable_indicator_iff measurableSet_Iic).mpr h).comp_neg
  have h2 : IntegrableOn (fun t => (Iic (0 : ℝ)).indicator F (-t)) (Ioi 0) := h1.integrableOn
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have h3 : -t ∈ Iic (0 : ℝ) := by
    change -t ≤ 0
    linarith [mem_Ioi.mp ht]
  exact indicator_of_mem h3 F

/-- `𝓛⁻ f(x) = -𝓛⁺[f(-s)](-x)`. -/
theorem r117_Lminus_eq (f : ℂ → ℂ) (x : ℂ) : Lminus f x = -Lplus (fun s => f (-s)) (-x) := by
  have he : cexp (thetaMinus x * I) = -cexp (thetaPlus (-x) * I) := by
    rw [thetaMinus, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  have hr : ∀ r : ℝ, ray (thetaMinus x) r = -ray (thetaPlus (-x)) r := by
    intro r
    unfold ray
    rw [he]
    ring
  rw [Lminus, Lplus, rayL, rayL, ← integral_neg]
  congr 1
  funext r
  rw [hr, he]
  ring_nf

/-- **Reversibility of the two branches**: `B₁^s(x, θ) = -B₁^u(-x, -θ)` for an even `p`. -/
theorem charS_eq_neg (p : TrigPoly) (x θ : ℂ) : charS p x θ = -charU p (-x) (-θ) := by
  unfold charS charU
  have h := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ => p.evalC (θ + t) / (x + I * t) ^ 2)
  rw [neg_zero] at h
  have e : ∀ t : ℝ, p.evalC (θ + ((-t : ℝ) : ℂ)) / (x + I * ((-t : ℝ) : ℂ)) ^ 2
      = p.evalC (-θ + t) / (-x + I * t) ^ 2 := by
    intro t
    have e1 : θ + ((-t : ℝ) : ℂ) = -(-θ + t) := by push_cast; ring
    have e2 : x + I * ((-t : ℝ) : ℂ) = -(-x + I * t) := by push_cast; ring
    rw [e1, evalC_neg, e2, neg_sq]
  rw [← h]
  simp_rw [e]
  ring

/-- **The stable branch corresponds to `𝓛⁻`**: for `x ∈ ℂ ∖ (-i)[0, ∞)`
`B₁^s(x, θ) = Σ_n e^{inθ} 𝓛⁻[-2p̂_n s/(n - s)](x)`. -/
theorem charS_eq_Lminus (p : TrigPoly) {x : ℂ} (hx : x ∈ Dminus) (θ : ℂ) :
    charS p x θ = ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
      cexp (n * θ * I) * Lminus (b1hat p n) x := by
  rw [charS_eq_neg, charU_eq_Lplus p hx, ← Finset.sum_neg_distrib]
  have hI : ∀ a ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, -a ∈ Finset.Icc (-(p.deg : ℤ)) p.deg := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun n _ => ?_
  have e : (fun s => b1hat p (-n) (-s)) = b1hat p n := by
    funext s
    unfold b1hat
    rw [p.coeff_neg]
    push_cast
    rw [show -(n : ℂ) - -s = -(n - s) by ring, div_neg]
    ring
  rw [r117_Lminus_eq, e, show ((-n : ℤ) : ℂ) * θ * I = n * -θ * I by push_cast; ring]
  ring

/-- **The stable branch solves the equation of the first order** on `ℂ ∖ (-i)[0, ∞)`. -/
theorem charS_eq {p : TrigPoly} (hp0 : p.MeanZero) {x : ℂ} (hx : x ∈ Dminus) (θ : ℂ) :
    IntegrableOn (fun t : ℝ => p.evalC (θ + t) / (x + I * t) ^ 2) (Ioi 0) ∧
      ∃ Dx Dθ : ℂ, HasDerivAt (fun y => charS p y θ) Dx x ∧
        HasDerivAt (fun θ' => charS p x θ') Dθ θ ∧ Dx - I * Dθ = -2 * p.evalC θ / x ^ 2 := by
  obtain ⟨h1, Dx, Dθ, h2, h3, h4⟩ := charU_eq hp0 (x := -x) hx (-θ)
  refine ⟨?_, Dx, Dθ, ?_, ?_, ?_⟩
  · refine (r117_integrableOn_comp_neg h1).congr_fun (fun t _ => ?_) measurableSet_Ioi
    have e1 : -θ + ((-t : ℝ) : ℂ) = -(θ + t) := by push_cast; ring
    have e2 : -x + I * ((-t : ℝ) : ℂ) = -(x + I * t) := by push_cast; ring
    simp only
    rw [e1, evalC_neg, e2, neg_sq]
  · have h5 := (h2.comp x (hasDerivAt_neg x)).neg
    have e : (fun y => charS p y θ) = -((fun y => charU p y (-θ)) ∘ Neg.neg) := by
      funext y
      exact charS_eq_neg p y θ
    rw [e]
    refine h5.congr_deriv (by ring)
  · have h5 := (h3.comp θ (hasDerivAt_neg θ)).neg
    have e : (fun θ' => charS p x θ') = -((fun θ' => charU p (-x) θ') ∘ Neg.neg) := by
      funext y
      exact charS_eq_neg p x y
    rw [e]
    refine h5.congr_deriv (by ring)
  · rw [h4, evalC_neg, neg_sq]

/-! ## The pole `s = n - i0` -/

/-- **The pole `s = n - i0` of the unstable branch**: with the convergence factor `e^{εt}`, `ε > 0`,
the substitution `(x + it)^{-2} = ∫_0^∞ s e^{-s(x + it)} ds` gives for the harmonic `n`
`-2i p̂_n ∫_{-∞}^0 e^{(in + ε)t} (x + it)^{-2} dt = ∫_0^∞ e^{-sx} (-2p̂_n s)/((n - iε) - s) ds`:
an integral over the real half-axis, below which lies the pole `s = n - iε`. As `ε → 0+` it tends
to `𝓛⁺[-2p̂_n s/(n - s)](x)`, the integral over the ray above the real axis. -/
theorem unstable_pole (p : TrigPoly) (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (∀ ε : ℝ, 0 < ε →
      -2 * I * p.coeff n * ∫ t in Iic (0 : ℝ), cexp ((I * n + ε) * t) / (x + I * t) ^ 2
        = ∫ s in Ioi (0 : ℝ), cexp (-(s * x)) * (-2 * p.coeff n * s / ((n - I * ε) - s))) ∧
      Tendsto (fun ε : ℝ => ∫ s in Ioi (0 : ℝ),
          cexp (-(s * x)) * (-2 * p.coeff n * s / ((n - I * ε) - s)))
        (𝓝[>] 0) (𝓝 (Lplus (b1hat p n) x)) := by
  have hdiv : ∀ (a : ℂ) (t : ℝ), a / ((x : ℂ) + I * t) ^ 2 = a * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1) :=
    fun a t => by rw [div_eq_mul_inv, inv_pow]
  have h1 : ∀ ε : ℝ, 0 < ε →
      -2 * I * p.coeff n * ∫ t in Iic (0 : ℝ), cexp ((I * n + ε) * t) / ((x : ℂ) + I * t) ^ 2
        = ∫ s in Ioi (0 : ℝ), cexp (-(s * x)) * (-2 * p.coeff n * s / ((n - I * ε) - s)) := by
    intro ε hε
    have h := (r117_fubini n (m := 1) le_rfl (ϑ := 0) (ε := ε) (x := x) (by simpa using hx)
      (by simp) hε.le (Or.inl hε)).2
    simp_rw [hdiv]
    rw [h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [ray, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have e : I * (n - (s : ℂ)) + ε = I * ((n - I * ε) - s) := by
      linear_combination (ε : ℂ) * I_mul_I
    rw [e, div_mul_eq_div_div, div_I]
    linear_combination (2 * (p.coeff n : ℂ) * cexp (-(s * x)) * (s / ((n - I * ε) - s))) * I_mul_I
  refine ⟨h1, ?_⟩
  -- the limit of the left-hand side
  obtain ⟨hi, hv⟩ := r117_mode_int (ofReal_mem_Dplus hx) n (m := 1) le_rfl
  have hlim : Tendsto (fun ε : ℝ => ∫ t in Iic (0 : ℝ),
      cexp ((I * n + ε) * t) * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1)) (𝓝[>] 0)
      (𝓝 (∫ t in Iic (0 : ℝ), cexp (I * n * t) * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => ‖cexp (I * n * t) * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1)‖) ?_ ?_ hi.norm ?_
    · refine Eventually.of_forall fun ε => ?_
      have hc : Continuous fun t : ℝ => cexp ((I * n + ε) * t) * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1) := by
        refine (by fun_prop : Continuous fun t : ℝ => cexp ((I * n + ε) * t)).mul
          (Continuous.pow (Continuous.inv₀ (by fun_prop) fun t h => ?_) _)
        have := congrArg Complex.re h
        simp at this
        linarith
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : t ≤ 0 := ht
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_exp, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      simp only [mul_re, add_re, I_re, I_im, ofReal_re, ofReal_im, intCast_re, intCast_im, add_im,
        mul_im]
      nlinarith
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous fun ε : ℝ => cexp ((I * n + ε) * t) * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1) := by
        fun_prop
      have h2 := hc.tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have h2 := hlim.const_mul (-2 * I * (p.coeff n : ℂ))
  have e2 : -2 * I * (p.coeff n : ℂ) * ∫ t in Iic (0 : ℝ),
      cexp (I * n * t) * ((x : ℂ) + I * t)⁻¹ ^ (1 + 1) = Lplus (b1hat p n) x := by
    have e : b1hat p n
        = fun s : ℂ => -2 * (p.coeff n : ℂ) * (s ^ 1 / ((1 ! : ℕ) : ℂ) / (n - s)) := by
      funext s
      unfold b1hat
      rw [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
      ring
    rw [hv, e, r117_Lplus_const_mul]
    linear_combination (2 * (p.coeff n : ℂ)
      * Lplus (fun s : ℂ => s ^ 1 / ((1 ! : ℕ) : ℂ) / (n - s)) x) * I_mul_I
  rw [e2] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← h1 ε hε]
  simp_rw [hdiv]

/-- For real `x > 0` the two transforms of `-2p̂_n s/(n - s)` are complex conjugate. -/
theorem r117_Lminus_conj (p : TrigPoly) (n : ℤ) {x : ℝ} (hx : 0 < x) :
    Lminus (b1hat p n) x = conj (Lplus (b1hat p n) x) := by
  rw [Lplus_ofReal _ hx, Lminus_ofReal _ hx, rayL, rayL, ← integral_conj]
  congr 1
  funext r
  have he : conj (cexp (((π / 4 : ℝ) : ℂ) * I)) = cexp (((-(π / 4) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hr : conj (ray (π / 4) r) = ray (-(π / 4)) r := by
    unfold ray
    rw [map_mul, Complex.conj_ofReal, he]
  have hb : ∀ s : ℂ, conj (b1hat p n s) = b1hat p n (conj s) := by
    intro s
    unfold b1hat
    simp only [map_mul, map_div₀, map_sub, map_neg, Complex.conj_ofReal, map_intCast, map_ofNat]
  rw [map_mul, map_mul, he, hb, hr, ← Complex.exp_conj, map_neg, map_mul, hr, Complex.conj_ofReal]

/-- **The pole `s = n + i0` of the stable branch**: with the factor `e^{-εt}`, `t ≥ 0`, the pole
`s = n + iε` lies above the real half-axis, and as `ε → 0+` the integral tends to
`𝓛⁻[-2p̂_n s/(n - s)](x)`, the integral over the ray below the real axis. -/
theorem stable_pole (p : TrigPoly) (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (∀ ε : ℝ, 0 < ε →
      2 * I * p.coeff n * ∫ t in Ioi (0 : ℝ), cexp ((I * n - ε) * t) / (x + I * t) ^ 2
        = ∫ s in Ioi (0 : ℝ), cexp (-(s * x)) * (-2 * p.coeff n * s / ((n + I * ε) - s))) ∧
      Tendsto (fun ε : ℝ => ∫ s in Ioi (0 : ℝ),
          cexp (-(s * x)) * (-2 * p.coeff n * s / ((n + I * ε) - s)))
        (𝓝[>] 0) (𝓝 (Lminus (b1hat p n) x)) := by
  obtain ⟨h1, h2⟩ := unstable_pole p n hx
  have hR : ∀ ε : ℝ, conj (∫ s in Ioi (0 : ℝ),
      cexp (-(s * x)) * (-2 * p.coeff n * s / ((n - I * ε) - s)))
      = ∫ s in Ioi (0 : ℝ), cexp (-(s * x)) * (-2 * p.coeff n * s / ((n + I * ε) - s)) := by
    intro ε
    rw [← integral_conj]
    congr 1
    funext s
    simp only [map_mul, map_div₀, map_sub, map_neg, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, map_ofNat]
    have e : (n : ℂ) - -I * ε = n + I * ε := by ring
    rw [e]
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [← hR ε, ← h1 ε hε, map_mul, ← integral_conj]
    have h3 := integral_comp_neg_Iic (0 : ℝ)
      (fun t : ℝ => cexp ((I * n - ε) * t) / ((x : ℂ) + I * t) ^ 2)
    rw [neg_zero] at h3
    rw [← h3]
    have e1 : conj (-2 * I * (p.coeff n : ℂ)) = 2 * I * p.coeff n := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, map_ofNat, Complex.conj_I]
      ring
    rw [e1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    simp only [map_div₀, map_pow, map_add, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, map_intCast]
    push_cast
    congr 2 <;> ring
  · have h3 := (Complex.continuous_conj.tendsto _).comp h2
    rw [← r117_Lminus_conj p n hx] at h3
    refine h3.congr fun ε => ?_
    exact hR ε

/-! ## The difference of the two branches -/

theorem r117_b1hat_neg (p : TrigPoly) (n : ℤ) (s : ℂ) : b1hat p n (-s) = b1hat p (-n) s := by
  unfold b1hat
  rw [p.coeff_neg]
  push_cast
  rw [show -(n : ℂ) - s = -(n - -s) by ring, div_neg]
  ring

/-- The equation of the mode `n` for `𝓛⁻`. -/
theorem r117_mode_eq_minus {p : TrigPoly} (hp0 : p.MeanZero) (n : ℤ) {x : ℂ} (hx : x ∈ Dminus) :
    ∃ d : ℂ, HasDerivAt (Lminus (b1hat p n)) d x ∧
      d + n * Lminus (b1hat p n) x = -2 * p.coeff n / x ^ 2 := by
  have e : ∀ y : ℂ, Lminus (b1hat p n) y = -Lplus (b1hat p (-n)) (-y) := by
    intro y
    rw [r117_Lminus_eq]
    simp_rw [r117_b1hat_neg]
  obtain ⟨h1, h2⟩ := r117_mode_eq hp0 (-n) (x := -x) hx
  refine ⟨Lplus (fun s => -s * b1hat p (-n) s) (-x), ?_, ?_⟩
  · have h3 := (h1.comp x (hasDerivAt_neg x)).neg
    have e' : Lminus (b1hat p n) = -(Lplus (b1hat p (-n)) ∘ Neg.neg) := by
      funext y
      exact e y
    rw [e']
    exact h3.congr_deriv (by ring)
  · rw [e]
    rw [p.coeff_neg, neg_sq] at h2
    push_cast at h2
    linear_combination h2

/-- **The jump of the mode `n`**: for `x > 0`
`(𝓛⁺ - 𝓛⁻)[-2p̂_n s/(n - s)](x) = -4πi n p̂_n e^{-nx}` for `n > 0` and `0` for `n ≤ 0`. The
exponential comes from the equation of the mode, the coefficient from the residue formula
(11.12). -/
theorem r117_jump {p : TrigPoly} (hp0 : p.MeanZero) (n : ℤ) {x : ℝ} (hx : 0 < x) :
    Lplus (b1hat p n) x - Lminus (b1hat p n) x
      = if 0 < n then -4 * π * I * n * p.coeff n * cexp (-(n * x)) else 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ,
      D = fun y : ℝ => Lplus (b1hat p n) y - Lminus (b1hat p n) y := ⟨_, rfl⟩
  -- `D(y) e^{ny}` is constant
  have hder : ∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => D y * cexp (n * y)) 0 y := by
    intro y hy
    obtain ⟨h1, h2⟩ := r117_mode_eq hp0 n (ofReal_mem_Dplus hy)
    obtain ⟨d, h3, h4⟩ := r117_mode_eq_minus hp0 n (ofReal_mem_Dminus hy)
    have h5 : HasDerivAt D (Lplus (fun s => -s * b1hat p n s) y - d) y := by
      rw [hD]
      exact h1.comp_ofReal.sub h3.comp_ofReal
    have h6 : HasDerivAt (fun y : ℝ => cexp (n * y)) (cexp (n * y) * n) y := by
      have := (((hasDerivAt_id y).ofReal_comp).const_mul (n : ℂ)).cexp
      simpa using this
    refine (h5.mul h6).congr_deriv ?_
    have h7 : D y = Lplus (b1hat p n) y - Lminus (b1hat p n) y := by rw [hD]
    rw [h7]
    linear_combination cexp (n * y) * (h2 - h4)
  have hconst : ∀ y : ℝ, 0 < y → D y * cexp (n * y) = D x * cexp (n * x) := fun y hy =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hder z hz).deriv) hy hx
  obtain ⟨c, hc⟩ : ∃ c, c = D x * cexp (n * x) := ⟨_, rfl⟩
  have hDc : ∀ y : ℝ, 0 < y → D y = c * cexp (-(n * y)) := by
    intro y hy
    rw [hc, ← hconst y hy, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnE : ∀ y : ℝ, ‖cexp (-(n * y))‖ = Real.exp (-(n * y)) := by
    intro y
    rw [Complex.norm_exp]
    congr 1
    simp
  -- the value of the constant
  have hval : c = if 0 < n then -4 * π * I * n * p.coeff n else 0 := by
    have hlim : ∀ {a : ℂ} {C : ℝ}, (∀ y : ℝ, 1 ≤ y → ‖c - a‖ ≤ C * Real.exp (-y)) → c = a := by
      intro a C h
      have h1 : Tendsto (fun y : ℝ => C * Real.exp (-y)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
        rwa [mul_zero] at this
      have h2 := ge_of_tendsto h1 ((eventually_ge_atTop 1).mono h)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [ite_eq_right (by omega)]
      have hn' : ((n : ℤ) : ℝ) < 0 := by exact_mod_cast hn
      have hg : ClassA 2 fun s : ℂ => -2 * (p.coeff n : ℂ) * s ^ 1 := (ClassA.pow 1).const_mul _
      obtain ⟨C, hC⟩ := lemma_11_6_3_div_sub two_pos hn' hg (δ := 1) one_pos
      refine hlim (C := C) fun y hy => ?_
      have hy0 : 0 < y := by linarith
      have h1 := hC y hy
      rw [Complex.ofReal_intCast] at h1
      have e1 : (fun s : ℂ => -2 * (p.coeff n : ℂ) * s ^ 1 / (n - s)) = b1hat p n := by
        funext s
        unfold b1hat
        rw [pow_one]
      rw [e1] at h1
      have h2 : ‖D y‖ ≤ C * Real.exp (-((2 - 1) * y)) := by rw [hD]; exact h1
      rw [hDc y hy0, norm_mul, hnE] at h2
      rw [sub_zero]
      have h3 : (1 : ℝ) ≤ Real.exp (-(n * y)) := Real.one_le_exp (by nlinarith)
      calc ‖c‖ ≤ ‖c‖ * Real.exp (-(n * y)) := le_mul_of_one_le_right (norm_nonneg _) h3
        _ ≤ C * Real.exp (-((2 - 1) * y)) := h2
        _ = C * Real.exp (-y) := by norm_num
    · subst hn
      rw [ite_eq_right (lt_irrefl _), hc]
      have h1 : b1hat p 0 = fun _ => 0 := by
        funext s
        unfold b1hat
        have : p.coeff 0 = 0 := hp0
        rw [this]
        simp
      have h2 : D x = 0 := by
        rw [hD, h1]
        simp [Lplus, Lminus, rayL]
      rw [h2, zero_mul]
    · rw [ite_eq_left hn]
      have hn' : 0 < ((n : ℤ) : ℝ) := by exact_mod_cast hn
      have hg : ClassA ((n : ℝ) + 2) fun s : ℂ => -2 * (p.coeff n : ℂ) * s ^ 1 :=
        (ClassA.pow 1).const_mul _
      obtain ⟨C, hC⟩ := lemma_11_6_4 (by linarith) hn' (by linarith) hg (δ := 1) one_pos
      refine hlim (C := C) fun y hy => ?_
      have hy0 : 0 < y := by linarith
      have h1 := hC y hy
      rw [Complex.ofReal_intCast] at h1
      have e1 : (fun s : ℂ => -2 * (p.coeff n : ℂ) * s ^ 1 / (n - s)) = b1hat p n := by
        funext s
        unfold b1hat
        rw [pow_one]
      rw [e1] at h1
      have h2 : Lplus (b1hat p n) y - Lminus (b1hat p n) y = c * cexp (-(n * y)) := by
        rw [← hDc y hy0, hD]
      have e2 : c * cexp (-(n * y)) - 2 * π * I * (-2 * (p.coeff n : ℂ) * (n : ℂ) ^ 1)
          * cexp (-(n * y)) = (c - -4 * π * I * n * p.coeff n) * cexp (-(n * y)) := by ring
      rw [h2, e2, norm_mul, hnE] at h1
      have h3 : Real.exp (-(((n : ℝ) + 2 - 1) * y)) = Real.exp (-y) * Real.exp (-(n * y)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h3, ← mul_assoc] at h1
      exact le_of_mul_le_mul_right h1 (Real.exp_pos _)
  have h1 := hDc x hx
  rw [hval] at h1
  have h2 : D x = Lplus (b1hat p n) x - Lminus (b1hat p n) x := by rw [hD]
  rw [← h2, h1]
  split_ifs
  · rfl
  · rw [zero_mul]

/-- **The difference of the two branches of the first order**: for `x > 0`
`B₁^u(x, θ) - B₁^s(x, θ) = -4πi Σ_{n ≥ 1} n p̂_n e^{-nx + inθ}`. -/
theorem charU_sub_charS {p : TrigPoly} (hp0 : p.MeanZero) {x : ℝ} (hx : 0 < x) (θ : ℂ) :
    charU p x θ - charS p x θ = ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
      (if 0 < n then -4 * π * I * n * p.coeff n * cexp (-(n * x)) else 0) * cexp (n * θ * I) := by
  rw [charU_eq_Lplus p (ofReal_mem_Dplus hx), charS_eq_Lminus p (ofReal_mem_Dminus hx),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← r117_jump hp0 n hx]
  ring

/-- **The first harmonic of the difference**: `[B₁^u - B₁^s]^{[1]}(x) = -4πi p̂₁ e^{-x}`. -/
theorem charU_sub_charS_mode {p : TrigPoly} (hp0 : p.MeanZero) {x : ℝ} (hx : 0 < x) :
    (2 * π : ℂ)⁻¹ * mode 1 (fun θ => charU p x θ - charS p x θ)
      = -4 * π * I * p.coeff 1 * Real.exp (-x) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : (fun θ : ℝ => charU p x θ - charS p x θ) = fun θ : ℝ =>
      ∑ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (if 0 < n then -4 * π * I * n * p.coeff n * cexp (-(n * x)) else 0)
          * cexp (n * θ * I) := funext fun θ => charU_sub_charS hp0 hx θ
  rw [e, mode_finsetSum (Finset.Icc (-(p.deg : ℤ)) p.deg)
    (f := fun n (θ : ℝ) => (if 0 < n then -4 * π * I * n * p.coeff n * cexp (-(n * x)) else 0)
      * cexp (n * θ * I)) (fun n _ => continuous_const.mul (continuous_cexp_int n))]
  have e1 : ∀ n ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, mode 1 (fun θ : ℝ =>
      (if 0 < n then -4 * π * I * n * p.coeff n * cexp (-(n * x)) else 0) * cexp (n * θ * I))
      = if n = 1 then (2 * π) * (-4 * π * I * p.coeff 1 * Real.exp (-x)) else 0 := by
    intro n _
    rw [mode_const_mul, mode_cexp]
    by_cases h : n = 1
    · subst h
      simp only [ite_true, zero_lt_one]
      push_cast
      rw [one_mul]
      ring
    · have h1 : ¬(1 : ℤ) = n := fun h1 => h h1.symm
      rw [ite_eq_right h1, ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_ite_eq']
  by_cases hd : (1 : ℤ) ∈ Finset.Icc (-(p.deg : ℤ)) p.deg
  · rw [ite_eq_left hd]
    field_simp
  · have h1 : p.coeff 1 = 0 := by
      refine p.coeff_eq_zero 1 ?_
      rw [Finset.mem_Icc, not_and_or] at hd
      rw [abs_one]
      have : (0 : ℤ) ≤ p.deg := Int.natCast_nonneg _
      rcases hd with h | h <;> omega
    rw [ite_eq_right hd, h1]
    simp

/-! ## The first-order equation along the characteristics -/

/-- **Uniqueness along the characteristic, the unstable branch**: if along the characteristic
`(x + it, θ + t)`, `t ≤ 0`, a function `B` satisfies `d/dt B = -2i p(θ + t)/(x + it)²`, which is the
equation `(∂ₓ - i∂_θ)B = -2p/x²` there, and `B → 0` as `t → -∞`, then `B(x, θ) = B₁^u(x, θ)`. -/
theorem charU_unique {p : TrigPoly} {x : ℂ} (hx : x ∈ Dplus) {θ : ℂ} {B : ℂ → ℂ → ℂ}
    (hB : ∀ t : ℝ, t ≤ 0 → HasDerivAt (fun t : ℝ => B (x + I * t) (θ + t))
      (-2 * I * (p.evalC (θ + t) / (x + I * t) ^ 2)) t)
    (h0 : Tendsto (fun t : ℝ => B (x + I * t) (θ + t)) atBot (𝓝 0)) : B x θ = charU p x θ := by
  have hi := (r117_char_int p hx θ (m := 1) le_rfl).1
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (fun t ht => hB t ht) (hi.const_mul (-2 * I)) h0
  rw [integral_const_mul] at h
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero] at h
  exact h.symm

/-- **Uniqueness along the characteristic, the stable branch** (`t ≥ 0`, `B → 0` as `t → +∞`). -/
theorem charS_unique {p : TrigPoly} (hp0 : p.MeanZero) {x : ℂ} (hx : x ∈ Dminus) {θ : ℂ}
    {B : ℂ → ℂ → ℂ}
    (hB : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ => B (x + I * t) (θ + t))
      (-2 * I * (p.evalC (θ + t) / (x + I * t) ^ 2)) t)
    (h0 : Tendsto (fun t : ℝ => B (x + I * t) (θ + t)) atTop (𝓝 0)) : B x θ = charS p x θ := by
  have hi := (charS_eq hp0 hx θ).1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hB t ht) (hi.const_mul (-2 * I)) h0
  rw [integral_const_mul] at h
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_sub] at h
  unfold charS
  linear_combination h

/-! ## The function `w₁` of (11.9) along the characteristics -/

variable {M p : TrigPoly}

/-- `S : Sol M p` for trigonometric polynomials. -/
abbrev SolT (M p : TrigPoly) := Sol M.evalC p.evalC

/-- **Equation (11.9) in the first order**: `x (∂ₓ - i∂_θ) w₁ - 2w₁ = p`. -/
theorem r117_w1_eq (S : SolT M p) {x : ℂ} (hx : x ∈ S.Dom 1) (θ : ℝ) :
    x * (deriv (fun y => S.w 1 y θ) x - I * deriv (fun θ' => S.w 1 x θ') θ) - 2 * S.w 1 x θ
      = p.evalC θ := by
  have hx0 : x ∈ S.D 0 := by simpa using S.mem_D_of_mem_Dom (Nat.zero_le 1) hx
  have hx0' : x ∈ S.Dom 0 := S.Dom_mono (Nat.zero_le 1) hx
  have hw0 : ∀ y ∈ S.D 0, ∀ θ : ℝ, S.w 0 y θ = 0 := by
    intro y hy θ
    simp only [Sol.w, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
    rw [S.zero 0 y hy θ, mul_zero]
  have hv0 : ∀ y ∈ S.D 0, ∀ θ : ℝ, S.v 0 y θ = 0 := fun y hy θ => S.zero 0 y hy θ
  have dw0 : deriv (fun y => S.w 0 y θ) x = 0 := by
    have h : (fun y => S.w 0 y θ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(S.isOpen 0).mem_nhds hx0] with y hy
      exact hw0 y hy θ
    rw [h.deriv_eq, deriv_const]
  have dv0 : deriv (fun y => S.v 0 y θ) x = 0 := by
    have h : (fun y => S.v 0 y θ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(S.isOpen 0).mem_nhds hx0] with y hy
      exact hv0 y hy θ
    rw [h.deriv_eq, deriv_const]
  have h := Sol.eq_11_9 S 1 hx θ
  have ha : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), ((1 : ℕ), (0 : ℕ))} := by decide
  rw [ha, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h
  simp only [Sol.L, hw0 x hx0, hv0 x hx0, dw0, dv0, ite_true] at h
  rw [h]
  ring

/-- **The derivative of `w₁/x²` along the characteristic** `(x + it, θ + t)` is
`i p(θ + t)/(x + it)³`. -/
theorem r117_hasDerivAt_w1 (S : SolT M p) {x : ℂ} {θ : ℝ} {t : ℝ} (hx0 : x + I * t ≠ 0)
    (hx : x + I * t ∈ S.Dom 1) :
    HasDerivAt (fun t : ℝ => S.w 1 (x + I * t) (θ + t) / (x + I * t) ^ 2)
      (I * (p.evalC ((θ + t : ℝ) : ℂ) / (x + I * t) ^ 3)) t := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max M.deg p.deg := ⟨_, rfl⟩
  have hM : SpecLE N fun θ : ℝ => M.evalC θ := (specLE_evalC M).mono (hN ▸ le_max_left _ _)
  have hp : SpecLE N fun θ : ℝ => p.evalC θ := (specLE_evalC p).mono (hN ▸ le_max_right _ _)
  have hMc := continuous_evalC M
  have hpc := continuous_evalC p
  have hreg := S.reg_w 1
  -- the modes
  obtain ⟨d, hd⟩ : ∃ d : ℤ → ℂ → ℂ, d = fun n y => mode n (S.w 1 y) := ⟨_, rfl⟩
  have hF : ∀ y ∈ S.Dom 1, ∀ u : ℝ, S.w 1 y u = ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (2 * π : ℂ)⁻¹ * d n y * cexp ((n : ℂ) * u * I) := by
    intro y hy u
    have h1 := S.specLE_w hM hp hMc hpc 1 hy
    rw [one_mul] at h1
    rw [eq_fourierSum h1 (hreg.continuous_θ hy) (hreg.per y hy) u, hd]
    rfl
  have hdd : ∀ n, ∃ d' : ℂ, HasDerivAt (d n) d' (x + I * t) ∧
      (x + I * t) * (d' + n * d n (x + I * t)) - 2 * d n (x + I * t)
        = mode n fun u : ℝ => p.evalC u := by
    intro n
    refine ⟨mode n fun u => deriv (fun y => S.w 1 y u) (x + I * t), ?_, ?_⟩
    · rw [hd]
      exact hreg.hasDerivAt_mode (S.isOpen_Dom 1) n hx
    · rw [hd]
      refine mode_L (d := S.w 1) (dx := fun y u => deriv (fun y => S.w 1 y u) y)
        (dθ := fun y u => deriv (fun u' => S.w 1 y u') u) hx0
        (fun u => (hreg.diff_θ _ hx u).hasDerivAt) ?_ (hreg.continuous_θ hx)
        (hreg.continuous_x hx) hpc (fun u => r117_w1_eq S hx u) n
      have := hreg.per _ hx 0
      rwa [zero_add] at this
  choose d' hd1 hd2 using hdd
  -- the path
  have hX : HasDerivAt (fun t : ℝ => x + I * t) I t := by
    have := ((hasDerivAt_id t).ofReal_comp.const_mul I).const_add x
    simpa using this
  have hXc : ContinuousAt (fun t : ℝ => x + I * t) t := hX.continuousAt
  have hsq : HasDerivAt (fun t : ℝ => ((x + I * t) ^ 2)⁻¹) (-2 * I / (x + I * t) ^ 3) t := by
    refine ((hX.pow 2).inv (pow_ne_zero 2 hx0)).congr_deriv ?_
    field_simp
    norm_num
    ring
  have hE : ∀ n : ℤ, HasDerivAt (fun t : ℝ => cexp ((n : ℂ) * ((θ + t : ℝ) : ℂ) * I))
      (cexp ((n : ℂ) * ((θ + t : ℝ) : ℂ) * I) * (n * I)) t := by
    intro n
    have h1 : HasDerivAt (fun t : ℝ => (n : ℂ) * ((θ + t : ℝ) : ℂ) * I) ((n : ℂ) * I) t := by
      have := ((((hasDerivAt_id t).const_add θ).ofReal_comp).const_mul (n : ℂ)).mul_const I
      simpa using this
    exact h1.cexp
  have hsum : HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (2 * π : ℂ)⁻¹ * d n (x + I * t) * cexp ((n : ℂ) * ((θ + t : ℝ) : ℂ) * I)
        * ((x + I * t) ^ 2)⁻¹)
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, I / (x + I * t) ^ 3 * ((2 * π : ℂ)⁻¹
        * (mode n fun u : ℝ => p.evalC u) * cexp ((n : ℂ) * ((θ + t : ℝ) : ℂ) * I))) t := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => d n (x + I * t)) (d' n * I) t :=
      (hd1 n).comp_of_eq t hX rfl
    refine (((h1.const_mul ((2 * π : ℂ)⁻¹)).mul (hE n)).mul hsq).congr_deriv ?_
    rw [← hd2 n]
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hval : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, I / (x + I * t) ^ 3 * ((2 * π : ℂ)⁻¹
        * (mode n fun u : ℝ => p.evalC u) * cexp ((n : ℂ) * ((θ + t : ℝ) : ℂ) * I))
      = I * (p.evalC ((θ + t : ℝ) : ℂ) / (x + I * t) ^ 3) := by
    have hper : ∀ u : ℝ, p.evalC ((u + 2 * π : ℝ) : ℂ) = p.evalC (u : ℂ) := by
      intro u
      unfold TrigPoly.evalC
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [cexp_int_add_two_pi]
    have h1 := eq_fourierSum hp hpc hper (θ + t)
    rw [← Finset.mul_sum]
    have h2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (2 * π : ℂ)⁻¹
        * (mode n fun u : ℝ => p.evalC u) * cexp ((n : ℂ) * ((θ + t : ℝ) : ℂ) * I)
        = p.evalC ((θ + t : ℝ) : ℂ) := h1.symm
    rw [h2]
    ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hXc.preimage_mem_nhds ((S.isOpen_Dom 1).mem_nhds hx)] with s hs
  rw [hF _ hs, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [div_eq_mul_inv]

/-- `|t| ≤ |x + it|` for real `x`. -/
theorem r117_abs_le_norm (x t : ℝ) : |t| ≤ ‖(x : ℂ) + I * t‖ := by
  have h := Complex.abs_im_le_norm ((x : ℂ) + I * t)
  have e : ((x : ℂ) + I * t).im = t := by simp
  rwa [e] at h

/-- `w₁/x² → 0` along the characteristic. -/
theorem r117_w1_tendsto (S : SolT M p) (x θ : ℝ) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) (hD : ∀ᶠ t : ℝ in l, (x : ℂ) + I * t ∈ S.Dom 1) :
    Tendsto (fun t : ℝ => S.w 1 (x + I * t) (θ + t) / ((x : ℂ) + I * t) ^ 2) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := S.bound_w 1
  have h1 : Tendsto (fun t : ℝ => |C| * |t|⁻¹) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hl).const_mul |C|
    rw [mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hD, hl.eventually_ge_atTop 1] with t ht h1t
  have h2 := hC _ ht (θ + t)
  have h3 := r117_abs_le_norm x t
  have h4 : (1 : ℝ) ≤ ‖(x : ℂ) + I * t‖ := h1t.trans h3
  have h5 : 0 < ‖(x : ℂ) + I * t‖ := by linarith
  rw [norm_div, norm_pow]
  calc ‖S.w 1 (x + I * t) (θ + t)‖ / ‖(x : ℂ) + I * t‖ ^ 2
      ≤ (|C| / ‖(x : ℂ) + I * t‖) / ‖(x : ℂ) + I * t‖ ^ 2 := by
        gcongr
        exact h2.trans (by gcongr; exact le_abs_self C)
    _ ≤ (|C| / ‖(x : ℂ) + I * t‖) / 1 := by
        gcongr
        exact one_le_pow₀ h4
    _ = |C| * ‖(x : ℂ) + I * t‖⁻¹ := by rw [div_one, div_eq_mul_inv]
    _ ≤ |C| * |t|⁻¹ := by
        have : 0 < |t| := by linarith
        gcongr

/-- The integral with the third power over `t ≥ 0`, by the reflection `t ↦ -t`. -/
theorem r117_char_int_S (p : TrigPoly) {x : ℂ} (hx : x ∈ Dminus) (θ : ℂ) :
    IntegrableOn (fun t : ℝ => p.evalC (θ + t) / (x + I * t) ^ 3) (Ioi 0) ∧
      ∫ t in Iic (0 : ℝ), p.evalC (-θ + t) / (-x + I * t) ^ 3
        = -∫ t in Ioi (0 : ℝ), p.evalC (θ + t) / (x + I * t) ^ 3 := by
  have h1 : IntegrableOn (fun t : ℝ => p.evalC (-θ + t) / (-x + I * t) ^ 3) (Iic 0) :=
    (r117_char_int p (x := -x) hx (-θ) (m := 2) one_le_two).1
  have e : ∀ t : ℝ, p.evalC (-θ + ((-t : ℝ) : ℂ)) / (-x + I * ((-t : ℝ) : ℂ)) ^ 3
      = -(p.evalC (θ + t) / (x + I * t) ^ 3) := by
    intro t
    have e1 : -θ + ((-t : ℝ) : ℂ) = -(θ + t) := by push_cast; ring
    have e2 : -x + I * ((-t : ℝ) : ℂ) = -(x + I * t) := by push_cast; ring
    rw [e1, evalC_neg, e2, Odd.neg_pow (by decide), div_neg]
  constructor
  · refine (r117_integrableOn_comp_neg h1).neg.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.neg_apply]
    rw [e, neg_neg]
  · have h2 := integral_comp_neg_Ioi (0 : ℝ)
      (fun t : ℝ => p.evalC (-θ + t) / (-x + I * t) ^ 3)
    rw [neg_zero] at h2
    rw [← h2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    exact e t

/-- **`w₁` through the characteristic, the unstable branch**: `4w₁(x, θ)/x² = ∂ₓB₁^u(x, θ)`, if the
half-line `x + it`, `t ≤ 0`, lies in the domain. -/
theorem r117_w1_U (S : SolT M p) {x : ℝ} (hx : 0 < x) (θ : ℝ)
    (hD : ∀ t : ℝ, t ≤ 0 → (x : ℂ) + I * t ∈ S.Dom 1) :
    4 * S.w 1 x θ / (x : ℂ) ^ 2
      = 4 * I * ∫ t in Iic (0 : ℝ), p.evalC (θ + t) / ((x : ℂ) + I * t) ^ 3 := by
  have hne : ∀ t : ℝ, (x : ℂ) + I * t ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hi : IntegrableOn (fun t : ℝ => p.evalC ((θ : ℂ) + t) / ((x : ℂ) + I * t) ^ 3) (Iic 0) :=
    (r117_char_int p (ofReal_mem_Dplus hx) θ (m := 2) one_le_two).1
  have hcast : ∀ t : ℝ, ((θ + t : ℝ) : ℂ) = (θ : ℂ) + t := fun t => by push_cast; rfl
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun t : ℝ => S.w 1 (x + I * t) (θ + t) / ((x : ℂ) + I * t) ^ 2)
    (f' := fun t : ℝ => I * (p.evalC ((θ : ℂ) + t) / ((x : ℂ) + I * t) ^ 3)) (m := 0)
    (fun t ht => by
      have h1 := r117_hasDerivAt_w1 S (θ := θ) (hne t) (hD t ht)
      rwa [hcast] at h1) (hi.const_mul I)
    (r117_w1_tendsto S x θ tendsto_abs_atBot_atTop
      ((eventually_le_atBot 0).mono fun t ht => hD t ht))
  rw [integral_const_mul] at h
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero] at h
  rw [mul_div_assoc, ← h]
  ring

/-- **`w₁` through the characteristic, the stable branch.** -/
theorem r117_w1_S (S : SolT M p) {x : ℝ} (hx : 0 < x) (θ : ℝ)
    (hD : ∀ t : ℝ, 0 ≤ t → (x : ℂ) + I * t ∈ S.Dom 1) :
    4 * S.w 1 x θ / (x : ℂ) ^ 2
      = 4 * I * ∫ t in Iic (0 : ℝ), p.evalC (-(θ : ℂ) + t) / (-(x : ℂ) + I * t) ^ 3 := by
  have hne : ∀ t : ℝ, (x : ℂ) + I * t ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  obtain ⟨hi, hr⟩ := r117_char_int_S p (ofReal_mem_Dminus hx) (θ : ℂ)
  have hcast : ∀ t : ℝ, ((θ + t : ℝ) : ℂ) = (θ : ℂ) + t := fun t => by push_cast; rfl
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun t : ℝ => S.w 1 (x + I * t) (θ + t) / ((x : ℂ) + I * t) ^ 2)
    (f' := fun t : ℝ => I * (p.evalC ((θ : ℂ) + t) / ((x : ℂ) + I * t) ^ 3)) (m := 0)
    (fun t ht => by
      have h1 := r117_hasDerivAt_w1 S (θ := θ) (hne t) (hD t ht)
      rwa [hcast] at h1) (hi.const_mul I)
    (r117_w1_tendsto S x θ tendsto_abs_atTop_atTop
      ((eventually_ge_atTop 0).mono fun t ht => hD t ht))
  rw [integral_const_mul] at h
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_sub] at h
  rw [hr, mul_div_assoc]
  linear_combination 4 * h

/-- The two branches tend to zero as `x → +∞`. -/
theorem r117_charU_tendsto (p : TrigPoly) (θ : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    Tendsto (fun x : ℝ => charU p ((s * x : ℝ) : ℂ) θ) atTop (𝓝 0) := by
  unfold charU
  have hpc : Continuous fun t : ℝ => p.evalC ((θ : ℂ) + t) := by
    have h1 := (continuous_evalC p).comp (continuous_const.add continuous_id : Continuous
      fun t : ℝ => θ + t)
    refine h1.congr fun t => ?_
    simp
  have hP : ∀ t : ℝ, ‖p.evalC ((θ : ℂ) + t)‖ ≤ gNorm p 1 := fun t =>
    norm_evalC_le p (by simp)
  have hns : ∀ x t : ℝ, ‖(((s * x : ℝ) : ℂ) + I * t) ^ 2‖ = x ^ 2 + t ^ 2 := by
    intro x t
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im]
    linear_combination x ^ 2 * hs
  suffices h : Tendsto (fun x : ℝ => ∫ t in Iic (0 : ℝ), p.evalC ((θ : ℂ) + t)
      / (((s * x : ℝ) : ℂ) + I * t) ^ 2) atTop (𝓝 (∫ _ in Iic (0 : ℝ), (0 : ℂ))) by
    have h2 := h.const_mul (-2 * I)
    rwa [integral_zero, mul_zero] at h2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => gNorm p 1 * (1 + t ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine (hpc.div (by fun_prop) fun t h0 => ?_).aestronglyMeasurable
    have h1 := hns x t
    rw [h0, norm_zero] at h1
    nlinarith [sq_nonneg t, pow_pos hx 2]
  · filter_upwards [eventually_ge_atTop 1] with x hx
    refine Eventually.of_forall fun t => ?_
    rw [norm_div, hns, ← div_eq_mul_inv]
    have h1 : 1 + t ^ 2 ≤ x ^ 2 + t ^ 2 := by nlinarith
    exact div_le_div₀ ((norm_nonneg _).trans (hP t)) (hP t) (by positivity) h1
  · exact (integrable_inv_one_add_sq.const_mul _).integrableOn
  · refine Eventually.of_forall fun t => ?_
    have h1 : Tendsto (fun x : ℝ => gNorm p 1 * (x ^ 2)⁻¹) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul (gNorm p 1)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_div, hns, ← div_eq_mul_inv]
    exact div_le_div₀ ((norm_nonneg _).trans (hP t)) (hP t) (by positivity)
      (by linarith [sq_nonneg t])

/-- **The function `B₁` of Section 11.1 for the unstable solutions is the unstable branch**, for
real `x > X`, if the half-lines `y + it`, `t ≤ 0`, `y > X`, lie in the domain. -/
theorem r117_B_eq_charU (hp0 : p.MeanZero) (S : SolT M p) {X : ℝ} (hX0 : 0 ≤ X)
    (hD : ∀ y : ℝ, X < y → ∀ t : ℝ, t ≤ 0 → (y : ℂ) + I * t ∈ S.Dom 1) {x : ℝ} (hx : X < x)
    (θ : ℝ) : S.B 1 x θ = charU p x θ := by
  have hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom 1 := fun y hy => by simpa using hD y hy 0 le_rfl
  have hder : ∀ y : ℝ, X < y → HasDerivAt (fun y : ℝ => S.B 1 y θ - charU p y θ) 0 y := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt hX0 hy
    have h1 := Sol.hasDerivAt_B hX0 hX hy θ
    obtain ⟨h2, h3⟩ := r117_charU_deriv_x hp0 (ofReal_mem_Dplus hy0) (θ : ℂ)
    rw [h3] at h2
    refine (h1.sub h2.comp_ofReal).congr_deriv ?_
    rw [Sol.bInt, r117_w1_U S hy0 θ (hD y hy), sub_self]
  have hconst : ∀ y : ℝ, X < y → S.B 1 y θ - charU p y θ = S.B 1 x θ - charU p x θ :=
    fun y hy => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hder z hz).deriv) hy hx
  obtain ⟨C, hC⟩ := Sol.norm_B_le (k := 1) hX0 hX
  have hB : Tendsto (fun y : ℝ => S.B 1 y θ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => C * (y ^ 2)⁻¹) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul C
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop X] with y hy
    rw [← div_eq_mul_inv]
    exact hC y hy θ
  have hU : Tendsto (fun y : ℝ => charU p y θ) atTop (𝓝 0) := by
    have := r117_charU_tendsto p θ (s := 1) (by norm_num)
    simpa using this
  have h4 := hB.sub hU
  rw [sub_zero] at h4
  have h5 : S.B 1 x θ - charU p x θ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop X).mono fun y hy =>
      (hconst y hy).symm)) h4
  exact sub_eq_zero.mp h5

/-- **The function `B₁` for the stable solutions is the stable branch.** -/
theorem r117_B_eq_charS (hp0 : p.MeanZero) (S : SolT M p) {X : ℝ} (hX0 : 0 ≤ X)
    (hD : ∀ y : ℝ, X < y → ∀ t : ℝ, 0 ≤ t → (y : ℂ) + I * t ∈ S.Dom 1) {x : ℝ} (hx : X < x)
    (θ : ℝ) : S.B 1 x θ = charS p x θ := by
  have hX : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom 1 := fun y hy => by simpa using hD y hy 0 le_rfl
  have hder : ∀ y : ℝ, X < y → HasDerivAt (fun y : ℝ => S.B 1 y θ - charS p y θ) 0 y := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt hX0 hy
    have h1 := Sol.hasDerivAt_B hX0 hX hy θ
    obtain ⟨h2, h3⟩ := r117_charU_deriv_x hp0 (x := -(y : ℂ)) (ofReal_mem_Dminus hy0) (-(θ : ℂ))
    rw [h3] at h2
    have h4 := ((h2.comp (y : ℂ) (hasDerivAt_neg (y : ℂ))).neg).comp_ofReal
    have h5 : HasDerivAt (fun y : ℝ => charS p y θ) (4 * I * ∫ t in Iic (0 : ℝ),
        p.evalC (-(θ : ℂ) + t) / (-(y : ℂ) + I * t) ^ 3) y := by
      have e : (fun y : ℝ => charS p y θ)
          = fun y : ℝ => (-((fun y => charU p y (-(θ : ℂ))) ∘ Neg.neg)) (y : ℂ) := by
        funext y
        exact charS_eq_neg p y θ
      rw [e]
      exact h4.congr_deriv (by ring)
    refine (h1.sub h5).congr_deriv ?_
    rw [Sol.bInt, r117_w1_S S hy0 θ (hD y hy), sub_self]
  have hconst : ∀ y : ℝ, X < y → S.B 1 y θ - charS p y θ = S.B 1 x θ - charS p x θ :=
    fun y hy => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hder z hz).deriv) hy hx
  obtain ⟨C, hC⟩ := Sol.norm_B_le (k := 1) hX0 hX
  have hB : Tendsto (fun y : ℝ => S.B 1 y θ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => C * (y ^ 2)⁻¹) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul C
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop X] with y hy
    rw [← div_eq_mul_inv]
    exact hC y hy θ
  have hS : Tendsto (fun y : ℝ => charS p y θ) atTop (𝓝 0) := by
    have h1 := (r117_charU_tendsto p (-θ) (s := -1) (by norm_num)).neg
    rw [neg_zero] at h1
    refine h1.congr fun y => ?_
    rw [charS_eq_neg]
    push_cast
    rw [neg_one_mul]
  have h4 := hB.sub hS
  rw [sub_zero] at h4
  have h5 : S.B 1 x θ - charS p x θ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop X).mono fun y hy =>
      (hconst y hy).symm)) h4
  exact sub_eq_zero.mp h5

/-! ## Remark 11.7 -/

/-- The half-line `x + it`, `t ≤ 0`, lies in the `x`-domain of the unstable solution. -/
theorem r117_vertical_U {g : ℂ → ℂ} (H : H1 g) {x t : ℝ} (hx : H.κ < x) (ht : t ≤ 0) :
    (x : ℂ) + I * t ∈ H.domU := by
  have hβ₀ := H.hβ₀
  have hβ₂ := H.hβ₂
  have hπ := Real.pi_pos
  have h0 : 0 < Real.tan H.β₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hβ₀.1 (by linarith)
  have h2 : 0 < Real.tan H.β₂ := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) hβ₂.2
  change -(I * ((x : ℂ) + I * t)) ∈ sectorU H.κ H.β₀ H.β₂
  have hre : (-(I * ((x : ℂ) + I * t))).re = t := by simp
  have him : (-(I * ((x : ℂ) + I * t))).im = -x := by simp
  constructor
  · rw [hre, him]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ht (neg_nonpos.mpr h2.le)]
  · rw [hre, him]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ht (neg_nonpos.mpr h0.le)]

/-- The half-line `x + it`, `t ≥ 0`, lies in the `x`-domain of the stable solution. -/
theorem r117_vertical_S {g : ℂ → ℂ} (H : H1 g) {x t : ℝ} (hx : H.κ < x) (ht : 0 ≤ t) :
    (x : ℂ) + I * t ∈ H.domS := by
  rw [H.mem_domS_iff]
  have e : (starRingEnd ℂ) ((x : ℂ) + I * t) = (x : ℂ) + I * ((-t : ℝ) : ℂ) := by
    simp
  rw [e]
  exact r117_vertical_U H hx (by linarith)

/-- **Remark 11.7: the functions of Lemma 11.4 in the first order.** Let `φ^u`, `φ^s` be the
functions of Lemma 11.2 for the profiles `M + tp` (they are collected in `H`), and let `B^u`, `B^s`
be the series of (11.10) built from them. For real `x > X`:
* `(∂ₓ - i∂_θ) B₁ = -2p/x²` for both functions;
* `B₁^u`, `B₁^s` are the integrals along the characteristics from `t = -∞` and `t = +∞`;
* `[B₁^u - B₁^s]^{[1]}(x) = -4πi p̂₁ e^{-x}`. -/
theorem r117_family {M p : TrigPoly} (hp0 : p.MeanZero)
    (H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ)) :
    ∃ X : ℝ, 0 < X ∧ ∀ x : ℝ, X < x →
      (∀ θ : ℝ,
        (deriv (fun y : ℝ => (solU H).B 1 y θ) x - I * deriv (fun θ' : ℝ => (solU H).B 1 x θ') θ
            = -2 * p.evalC θ / (x : ℂ) ^ 2 ∧
          deriv (fun y : ℝ => (solS H).B 1 y θ) x - I * deriv (fun θ' : ℝ => (solS H).B 1 x θ') θ
            = -2 * p.evalC θ / (x : ℂ) ^ 2) ∧
        (solU H).B 1 x θ = charU p x θ ∧ (solS H).B 1 x θ = charS p x θ) ∧
      (2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).B 1 x θ - (solS H).B 1 x θ)
        = -4 * π * I * p.coeff 1 * Real.exp (-x) := by
  obtain ⟨X, hX⟩ : ∃ X, X = max (H 0).κ (H 1).κ := ⟨_, rfl⟩
  have hX0 : 0 < X := lt_of_lt_of_le (H 0).hκ (hX ▸ le_max_left _ _)
  have hκ : ∀ l ∈ Finset.range (1 + 1), (H ((l : ℕ) : ℝ)).κ ≤ X := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [hX]
    interval_cases l
    · rw [Nat.cast_zero]
      exact le_max_left _ _
    · rw [Nat.cast_one]
      exact le_max_right _ _
  have hDU : ∀ y : ℝ, X < y → ∀ t : ℝ, t ≤ 0 → (y : ℂ) + I * t ∈ (solU H).Dom 1 :=
    fun y hy t ht l hl => r117_vertical_U (H l) (lt_of_le_of_lt (hκ l hl) hy) ht
  have hDS : ∀ y : ℝ, X < y → ∀ t : ℝ, 0 ≤ t → (y : ℂ) + I * t ∈ (solS H).Dom 1 :=
    fun y hy t ht l hl => r117_vertical_S (H l) (lt_of_le_of_lt (hκ l hl) hy) ht
  have hBU : ∀ y : ℝ, X < y → ∀ θ : ℝ, (solU H).B 1 y θ = charU p y θ := fun y hy θ =>
    r117_B_eq_charU hp0 (solU H) hX0.le hDU hy θ
  have hBS : ∀ y : ℝ, X < y → ∀ θ : ℝ, (solS H).B 1 y θ = charS p y θ := fun y hy θ =>
    r117_B_eq_charS hp0 (solS H) hX0.le hDS hy θ
  refine ⟨X, hX0, fun x hx => ⟨fun θ => ⟨⟨?_, ?_⟩, hBU x hx θ, hBS x hx θ⟩, ?_⟩⟩
  · obtain ⟨-, Dx, Dθ, h1, h2, h3⟩ := charU_eq hp0 (ofReal_mem_Dplus (hX0.trans hx)) (θ : ℂ)
    have e1 : (fun y : ℝ => (solU H).B 1 y θ) =ᶠ[𝓝 x] fun y : ℝ => charU p y θ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hBU y hy θ
    have e2 : (fun θ' : ℝ => (solU H).B 1 x θ') = fun θ' : ℝ => charU p x θ' :=
      funext fun θ' => hBU x hx θ'
    rw [e1.deriv_eq, e2, h1.comp_ofReal.deriv, h2.comp_ofReal.deriv, h3]
  · obtain ⟨-, Dx, Dθ, h1, h2, h3⟩ := charS_eq hp0 (ofReal_mem_Dminus (hX0.trans hx)) (θ : ℂ)
    have e1 : (fun y : ℝ => (solS H).B 1 y θ) =ᶠ[𝓝 x] fun y : ℝ => charS p y θ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hBS y hy θ
    have e2 : (fun θ' : ℝ => (solS H).B 1 x θ') = fun θ' : ℝ => charS p x θ' :=
      funext fun θ' => hBS x hx θ'
    rw [e1.deriv_eq, e2, h1.comp_ofReal.deriv, h2.comp_ofReal.deriv, h3]
  · have e : (fun θ => (solU H).B 1 x θ - (solS H).B 1 x θ)
        = fun θ : ℝ => charU p x θ - charS p x θ := funext fun θ => by rw [hBU x hx, hBS x hx]
    rw [e, charU_sub_charS_mode hp0 (hX0.trans hx)]

/-- **Remark 11.7, the sign check**: Lemma 11.4 and the explicit first order give
`[t¹][z¹] χ[z(M + tp)] = 4π p̂₁`, without Proposition 11.1, in agreement with Proposition 8.6:
`[z¹] χ[z(M + tp)] = 4π (M̂₁ + t p̂₁)`. -/
theorem remark_11_7_sign_check {M p : TrigPoly} (hM0 : M.MeanZero) (hp0 : p.MeanZero) :
    ∃ H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ),
      (∀ t : ℝ, (H t).R₀ = 1 ∧ (H t).χ = chiStokes (M.line p t) ∧
        (∀ ζ ∈ sectorU (H t).κ (H t).β₀ (H t).β₂, ∀ θ ∈ strip (H t).σ, ∀ z ∈ ball (0 : ℂ) 1,
          Tendsto (fun h : ℝ => (h : ℂ) ^ 2
            * deriv (fun u => TSol (M.line p t) h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
            (𝓝 (-4 / ζ ^ 2 + (H t).φu ζ θ z))) ∧
        ∀ ζ θ z : ℂ, (H t).φs ζ θ z = conj ((H t).φu (-conj ζ) (-conj θ) (conj z))) ∧
      (∃ X : ℝ, 0 < X ∧ ∀ x : ℝ, X < x →
        (∀ θ : ℝ,
          (deriv (fun y : ℝ => (solU H).B 1 y θ) x
              - I * deriv (fun θ' : ℝ => (solU H).B 1 x θ') θ = -2 * p.evalC θ / (x : ℂ) ^ 2 ∧
            deriv (fun y : ℝ => (solS H).B 1 y θ) x
              - I * deriv (fun θ' : ℝ => (solS H).B 1 x θ') θ = -2 * p.evalC θ / (x : ℂ) ^ 2) ∧
          (solU H).B 1 x θ = charU p x θ ∧ (solS H).B 1 x θ = charS p x θ) ∧
        (2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).B 1 x θ - (solS H).B 1 x θ)
          = -4 * π * I * p.coeff 1 * Real.exp (-x)) ∧
      ∃ P : Polynomial ℂ, P.natDegree ≤ 1 ∧
        (∀ t : ℝ, deriv (chiStokes (M.line p t)) 0 = P.eval (t : ℂ)) ∧
        P.coeff 1 = 4 * π * (p.coeff 1 : ℂ) ∧
        ∀ t : ℝ, P.eval (t : ℂ) = 4 * π * (M.coeff 1 + t * p.coeff 1 : ℂ) := by
  obtain ⟨H, hH, h114⟩ := Separatrix.Main.lemma_11_4 hM0 hp0
  have hfam := r117_family hp0 H
  refine ⟨H, hH, hfam, ?_⟩
  obtain ⟨X, hX0, hX⟩ := hfam
  obtain ⟨P, hdeg, hval, hlim⟩ := h114 1
  have hval' : ∀ t : ℝ, deriv (chiStokes (M.line p t)) 0 = P.eval (t : ℂ) := by
    intro t
    have h2 := hval t
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h2
    exact h2
  refine ⟨P, hdeg, hval', ?_, fun t => ?_⟩
  · -- the function under the limit of Lemma 11.4 is constant for `x > X`
    have hev : (fun x : ℝ => -I * Real.exp x * deriv (fun y : ℝ =>
        (2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).B 1 y θ - (solS H).B 1 y θ)) x)
        =ᶠ[atTop] fun _ => 4 * π * (p.coeff 1 : ℂ) := by
      filter_upwards [eventually_gt_atTop X] with x hx
      have e1 : (fun y : ℝ => (2 * π : ℂ)⁻¹
          * mode 1 (fun θ => (solU H).B 1 y θ - (solS H).B 1 y θ))
          =ᶠ[𝓝 x] fun y => -4 * π * I * p.coeff 1 * ((Real.exp (-y) : ℝ) : ℂ) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (hX y hy).2
      have h1 : HasDerivAt (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ))
          (((Real.exp (-x) * -1 : ℝ)) : ℂ) x := ((hasDerivAt_neg x).exp).ofReal_comp
      rw [e1.deriv_eq, (h1.const_mul (-4 * π * I * p.coeff 1 : ℂ)).deriv]
      have h2 : ((Real.exp x : ℝ) : ℂ) * ((Real.exp (-x) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      push_cast at h2 ⊢
      linear_combination (-4 * π * (p.coeff 1 : ℂ) * I ^ 2) * h2 - 4 * π * (p.coeff 1 : ℂ) * I_sq
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  · rw [← hval' t, Separatrix.Main.prop_8_6 (meanZero_line hM0 hp0 t)]
    change ((4 * π * (M.coeff 1 + t * p.coeff 1) : ℝ) : ℂ) = _
    push_cast
    ring

end Separatrix.Dynamics
