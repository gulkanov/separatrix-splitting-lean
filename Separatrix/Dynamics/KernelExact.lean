module

public import Separatrix.Dynamics.KernelFourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The Fourier transform of `2 cosh^{-2} t` in closed form

The paper, proof of Proposition 8.6: `K̂(s) = ∫ 2 cos(st)/cosh² t dt = 2πs/sinh(πs/2)`. Until now
the Lean proof of Proposition 8.6 used this formula without proof (`prop_8_6_harmonic_one`,
`prop_8_6_assembly`). Here it is proved through the Beta function, without residues:
the substitution `x = 1/(1 + e^{-2t})` gives `dx = (1/4) · 2 cosh^{-2} t dt` and
`e^{ist} = x^{is/2} (1 - x)^{-is/2}`, so `K̂(s) = 4 B(1 + is/2, 1 - is/2)`, and
`Γ(1 + w) Γ(1 - w) = w Γ(w) Γ(1 - w) = πw/sin(πw)` with `sin(π is/2) = i sinh(πs/2)`.

* `xsig`: `x(t) = 1/(1 + e^{-2t})`, a strictly increasing map of `ℝ` onto `(0, 1)` with
  `x'(t) = k(t)/4`, `k(t) = 2 cosh^{-2} t`.
* `cpow_xsig`: `x^{w} (1 - x)^{-w} = e^{2wt}` at `x = x(t)`.
* `Khat_eq_beta`: `K̂(s) = 4 B(1 + is/2, 1 - is/2)`.
* `Khat_eq`: **`K̂(s) = 2πs/sinh(πs/2)`** for `s ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory

/-! ## The substitution `x = 1/(1 + e^{-2t})` -/

/-- `x(t) = 1/(1 + e^{-2t})`. -/
def xsig (t : ℝ) : ℝ := 1 / (1 + Real.exp (-2 * t))

theorem xsig_pos (t : ℝ) : 0 < xsig t := by
  unfold xsig
  positivity

theorem xsig_lt_one (t : ℝ) : xsig t < 1 := by
  unfold xsig
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-2 * t)]

theorem one_sub_xsig (t : ℝ) : 1 - xsig t = Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) := by
  unfold xsig
  have : 0 < 1 + Real.exp (-2 * t) := by positivity
  field_simp
  ring

theorem hasDerivAt_xsig (t : ℝ) :
    HasDerivAt xsig (2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hpos : 0 < 1 + Real.exp (-2 * t) := by positivity
  have h2 := (hasDerivAt_const t (1 : ℝ)).div (h1.const_add 1) hpos.ne'
  unfold xsig
  refine h2.congr_deriv ?_
  ring

/-- `x'(t) = k(t)/4`. -/
theorem xsig_deriv_eq (t : ℝ) :
    2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2 = 2 / Real.cosh t ^ 2 / 4 := by
  have hE : 0 < Real.exp t := Real.exp_pos t
  have he : Real.exp (-2 * t) = (Real.exp t)⁻¹ ^ 2 := by
    rw [show -2 * t = -t + -t by ring, Real.exp_add, Real.exp_neg]
    ring
  rw [he, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

theorem strictMono_xsig : StrictMono xsig := by
  intro a b hab
  unfold xsig
  have h1 : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
  have ha : 0 < 1 + Real.exp (-2 * a) := by positivity
  have hb : 0 < 1 + Real.exp (-2 * b) := by positivity
  rw [div_lt_div_iff₀ ha hb]
  linarith

/-- `x(ℝ) = (0, 1)`. -/
theorem image_xsig : xsig '' univ = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨xsig_pos t, xsig_lt_one t⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨Real.log (y / (1 - y)) / 2, mem_univ _, ?_⟩
    have h1y : 0 < 1 - y := by linarith
    have hq : 0 < y / (1 - y) := by positivity
    unfold xsig
    rw [show -2 * (Real.log (y / (1 - y)) / 2) = -Real.log (y / (1 - y)) by ring,
      Real.exp_neg, Real.exp_log hq]
    field_simp
    ring

/-- `x^{w} (1 - x)^{-w} = e^{2wt}` at `x = x(t)`. -/
theorem cpow_xsig (t : ℝ) (w : ℂ) :
    ((xsig t : ℝ) : ℂ) ^ w * (1 - ((xsig t : ℝ) : ℂ)) ^ (-w) = cexp (2 * t * w) := by
  have hx : 0 < xsig t := xsig_pos t
  have h1x : 0 < 1 - xsig t := by linarith [xsig_lt_one t]
  have hlog : Real.log (xsig t) - Real.log (1 - xsig t) = 2 * t := by
    rw [← Real.log_div hx.ne' h1x.ne', one_sub_xsig]
    unfold xsig
    have hpos : 0 < 1 + Real.exp (-2 * t) := by positivity
    rw [show 1 / (1 + Real.exp (-2 * t)) / (Real.exp (-2 * t) / (1 + Real.exp (-2 * t)))
        = Real.exp (2 * t) by
      rw [show (2 : ℝ) * t = -(-2 * t) by ring, Real.exp_neg]
      field_simp]
    exact Real.log_exp _
  have e1 : ((xsig t : ℝ) : ℂ) ^ w = cexp ((Real.log (xsig t) : ℂ) * w) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le]
  have e2 : (1 - ((xsig t : ℝ) : ℂ)) ^ (-w)
      = cexp ((Real.log (1 - xsig t) : ℂ) * (-w)) := by
    have : (1 - ((xsig t : ℝ) : ℂ)) = ((1 - xsig t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1x.ne'),
      Complex.ofReal_log h1x.le]
  rw [e1, e2, ← Complex.exp_add]
  congr 1
  have hc : ((Real.log (xsig t) : ℝ) : ℂ) - ((Real.log (1 - xsig t) : ℝ) : ℂ) = 2 * t := by
    rw [← Complex.ofReal_sub, hlog]
    push_cast
    ring
  linear_combination w * hc

/-! ## `K̂` through the Beta function -/

/-- **`K̂(s) = 4 B(1 + is/2, 1 - is/2)`**. -/
theorem Khat_eq_beta (s : ℝ) :
    Khat s = 4 * betaIntegral (1 + I * s / 2) (1 - I * s / 2) := by
  set w : ℂ := I * s / 2 with hw
  set G : ℝ → ℂ := fun y => (y : ℂ) ^ w * (1 - (y : ℂ)) ^ (-w) with hG
  -- the change of variables
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := xsig)
    (f' := fun t => 2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2) MeasurableSet.univ
    (fun t _ => (hasDerivAt_xsig t).hasDerivWithinAt) (strictMono_xsig.injective.injOn) G
  rw [image_xsig, Measure.restrict_univ] at hcv
  -- the integrand after the substitution
  have hint : ∀ t : ℝ, |2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2| • G (xsig t)
      = (1 / 4 : ℂ) * (cexp (I * s * t) * kerC t) := by
    intro t
    rw [abs_of_pos (by positivity), xsig_deriv_eq, hG]
    simp only
    rw [cpow_xsig, kerC_eq, Complex.real_smul]
    rw [show 2 * (t : ℂ) * w = I * s * t by rw [hw]; ring]
    push_cast
    ring
  simp_rw [hint] at hcv
  rw [integral_const_mul] at hcv
  -- the Beta integral
  have hbeta : betaIntegral (1 + w) (1 - w) = ∫ y in Ioo (0 : ℝ) 1, G y := by
    unfold betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    rw [hG]
    simp only
    congr 2 <;> ring
  rw [hbeta, hcv]
  unfold Khat
  ring

/-- **The Fourier transform of `2 cosh^{-2} t`**: `K̂(s) = 2πs/sinh(πs/2)` for `s ≠ 0`. -/
theorem Khat_eq (s : ℝ) (hs : s ≠ 0) :
    Khat s = ((2 * Real.pi * s / Real.sinh (Real.pi * s / 2) : ℝ) : ℂ) := by
  set w : ℂ := I * s / 2 with hw
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact div_ne_zero (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hs)) two_ne_zero
  have hre1 : 0 < (1 + w).re := by simp [hw]
  have hre2 : 0 < (1 - w).re := by simp [hw]
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral hre1 hre2
  rw [show (1 + w) + (1 - w) = (1 : ℂ) + 1 by ring, Complex.Gamma_add_one 1 one_ne_zero,
    Complex.Gamma_one, mul_one, one_mul] at hB
  rw [show (1 : ℂ) + w = w + 1 by ring, Complex.Gamma_add_one w hw0, mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub] at hB
  have hsin : Complex.sin (↑Real.pi * w) = (Real.sinh (Real.pi * s / 2) : ℂ) * I := by
    rw [show (↑Real.pi : ℂ) * w = ((Real.pi * s / 2 : ℝ) : ℂ) * I by rw [hw]; push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsh : Real.sinh (Real.pi * s / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    have := Real.pi_pos
    intro h0
    rcases lt_or_gt_of_ne hs with h | h
    · nlinarith
    · nlinarith
  rw [Khat_eq_beta s, show (1 : ℂ) + I * s / 2 = w + 1 by rw [hw]; ring,
    show (1 : ℂ) - I * s / 2 = 1 - w by rw [hw], ← hB, hsin, hw]
  have hsh' : (Real.sinh (Real.pi * s / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  ring

end Separatrix.Dynamics
