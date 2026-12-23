module

public import Separatrix.Dynamics.SeparatrixC

/-!
# The separatrix on the strip `|Im u| < a`

The labels of Lemma 5.1 and Lemma 5.3 lie in the strip
`|Im u| < a = π/2`, where `Re e^u > 0`. The paper (proof of Lemma 5.3): "the injectivity of `q⁰` in
the strip `|Im u| < a`. Indeed, there `Re e^u > 0`, and the function `w ↦ 4 arctan w` is injective
in the right half-plane."

* `ArctanGood x`: `1 ± ix ≠ 0` and `(1 + ix)/(1 - ix)` lies in the slit plane; it holds for
  `|x| < 1` (`arctanGood_of_norm_lt`) and for `Re x > 0` (`arctanGood_of_re_pos`).
* `hasDerivAt_arctan_good`, `cos_two_arctan_good`, `sin_two_arctan_good`: the formulas of
  `SeparatrixC.lean` under this condition.
* `hasDerivAt_q0C_strip`, `sin_q0C_strip`, `cos_q0C_strip`: **the identities (3.2) on the strip**
  `|Im u| < π/2`.
* `q0C_injOn_strip`: **`q⁰` is injective on the strip**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology
open scoped Real

/-- The points where `arctan z = -(i/2) log((1 + iz)/(1 - iz))` is analytic. -/
structure ArctanGood (x : ℂ) : Prop where
  ne_add : 1 + x * I ≠ 0
  ne_sub : 1 - x * I ≠ 0
  mem : (1 + x * I) / (1 - x * I) ∈ Complex.slitPlane

theorem arctanGood_of_norm_lt {x : ℂ} (hx : ‖x‖ < 1) : ArctanGood x := by
  have h1 : ‖x * I‖ < 1 := by rwa [norm_mul, Complex.norm_I, mul_one]
  exact ⟨one_add_mul_I_ne_zero hx, one_sub_mul_I_ne_zero hx, Or.inl (cayley_re_pos h1)⟩

theorem arctanGood_of_re_pos {x : ℂ} (hx : 0 < x.re) : ArctanGood x := by
  have hA : 1 + x * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hB : 1 - x * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  refine ⟨hA, hB, Or.inr ?_⟩
  have hns : 0 < Complex.normSq (1 - x * I) := Complex.normSq_pos.mpr hB
  have key : (1 + x * I).im * (1 - x * I).re - (1 + x * I).re * (1 - x * I).im = 2 * x.re := by
    simp only [Complex.add_im, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.div_im, ← sub_div, key]
  exact (div_pos (by linarith) hns).ne'

theorem one_add_sq_ne_zero_good {x : ℂ} (hx : ArctanGood x) : 1 + x ^ 2 ≠ 0 := by
  have h : (1 + x * I) * (1 - x * I) = 1 + x ^ 2 := by
    linear_combination (-x ^ 2) * Complex.I_sq
  rw [← h]
  exact mul_ne_zero hx.ne_add hx.ne_sub

/-- `arctan' z = 1/(1 + z²)` where the logarithm is differentiable. -/
theorem hasDerivAt_arctan_good {x : ℂ} (hx : ArctanGood x) :
    HasDerivAt Complex.arctan (1 / (1 + x ^ 2)) x := by
  have hA := hx.ne_add
  have hB := hx.ne_sub
  have ha : HasDerivAt (fun y : ℂ => 1 + y * I) I x := by
    simpa using ((hasDerivAt_id x).mul_const I).const_add 1
  have hb : HasDerivAt (fun y : ℂ => 1 - y * I) (-I) x := by
    simpa using ((hasDerivAt_id x).mul_const I).const_sub 1
  have hd : HasDerivAt (fun y : ℂ => (1 + y * I) / (1 - y * I))
      ((I * (1 - x * I) - (1 + x * I) * -I) / (1 - x * I) ^ 2) x := by
    convert ha.div hb hB using 1
  have harc : HasDerivAt (fun y : ℂ => -I / 2 * Complex.log ((1 + y * I) / (1 - y * I)))
      (-I / 2 * (((I * (1 - x * I) - (1 + x * I) * -I) / (1 - x * I) ^ 2)
        / ((1 + x * I) / (1 - x * I)))) x := (hd.clog hx.mem).const_mul (-I / 2)
  have hAB : (1 + x * I) * (1 - x * I) = 1 + x ^ 2 := by
    linear_combination (-x ^ 2) * Complex.I_sq
  have hval : -I / 2 * (((I * (1 - x * I) - (1 + x * I) * -I) / (1 - x * I) ^ 2)
      / ((1 + x * I) / (1 - x * I))) = 1 / (1 + x ^ 2) := by
    have hnum : I * (1 - x * I) - (1 + x * I) * -I = 2 * I := by ring
    have e1 : 2 * I / (1 - x * I) ^ 2 / ((1 + x * I) / (1 - x * I))
        = 2 * I / ((1 + x * I) * (1 - x * I)) := by
      field_simp
    rw [hnum, e1, hAB, show -I / 2 * (2 * I / (1 + x ^ 2)) = -(I * I) / (1 + x ^ 2) by ring,
      Complex.I_mul_I, neg_neg]
  have hfun : Complex.arctan = fun y : ℂ => -I / 2 * Complex.log ((1 + y * I) / (1 - y * I)) := by
    funext y
    rw [Complex.arctan]
  rw [hfun, ← hval]
  exact harc

theorem exp_two_arctan_good {x : ℂ} (hx : ArctanGood x) :
    Complex.exp (2 * Complex.arctan x * I) = (1 + x * I) / (1 - x * I) := by
  have hne : (1 + x * I) / (1 - x * I) ≠ 0 := div_ne_zero hx.ne_add hx.ne_sub
  have e : 2 * Complex.arctan x * I = Complex.log ((1 + x * I) / (1 - x * I)) := by
    rw [Complex.arctan]
    linear_combination (-Complex.log ((1 + x * I) / (1 - x * I))) * Complex.I_sq
  rw [e, Complex.exp_log hne]

theorem cos_two_arctan_good {x : ℂ} (hx : ArctanGood x) :
    Complex.cos (2 * Complex.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have hA := hx.ne_add
  have hB := hx.ne_sub
  have h1 := exp_two_arctan_good hx
  have h2 : Complex.exp (-(2 * Complex.arctan x) * I) = (1 - x * I) / (1 + x * I) := by
    rw [neg_mul, Complex.exp_neg, h1, inv_div]
  have hc := Complex.two_cos (2 * Complex.arctan x)
  rw [h1, h2, div_add_div _ _ hB hA] at hc
  have hnum : (1 + x * I) * (1 + x * I) + (1 - x * I) * (1 - x * I) = 2 * (1 - x ^ 2) := by
    linear_combination 2 * x ^ 2 * Complex.I_sq
  have hden : (1 - x * I) * (1 + x * I) = 1 + x ^ 2 := by
    linear_combination (-x ^ 2) * Complex.I_sq
  rw [hnum, hden] at hc
  linear_combination hc / 2

theorem sin_two_arctan_good {x : ℂ} (hx : ArctanGood x) :
    Complex.sin (2 * Complex.arctan x) = 2 * x / (1 + x ^ 2) := by
  have hA := hx.ne_add
  have hB := hx.ne_sub
  have h1 := exp_two_arctan_good hx
  have h2 : Complex.exp (-(2 * Complex.arctan x) * I) = (1 - x * I) / (1 + x * I) := by
    rw [neg_mul, Complex.exp_neg, h1, inv_div]
  have hs := Complex.two_sin (2 * Complex.arctan x)
  rw [h1, h2, div_sub_div _ _ hA hB] at hs
  have hnum : (1 - x * I) * (1 - x * I) - (1 + x * I) * (1 + x * I) = -4 * x * I := by ring
  have hden : (1 + x * I) * (1 - x * I) = 1 + x ^ 2 := by
    linear_combination (-x ^ 2) * Complex.I_sq
  rw [hnum, hden] at hs
  have hs' : 2 * Complex.sin (2 * Complex.arctan x) = 4 * x / (1 + x ^ 2) := by
    rw [hs, show -4 * x * I / (1 + x ^ 2) * I = -4 * x * (I * I) / (1 + x ^ 2) by ring,
      Complex.I_mul_I]
    ring
  linear_combination hs' / 2

/-! ## `q⁰` on the strip -/

/-- On the strip `|Im u| < π/2`: `Re e^u > 0`. -/
theorem exp_re_pos_of_abs_im_lt {u : ℂ} (hu : |u.im| < π / 2) : 0 < (Complex.exp u).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le u.im],
    by linarith [le_abs_self u.im]⟩)

theorem arctanGood_exp {u : ℂ} (hu : |u.im| < π / 2) : ArctanGood (Complex.exp u) :=
  arctanGood_of_re_pos (exp_re_pos_of_abs_im_lt hu)

/-- **`(q⁰)' = ψ₀`** (formula (3.2)) where `e^u` is a good point of `arctan` (for instance on the
strip `|Im u| < π/2` or for `Re u < 0`). -/
theorem hasDerivAt_q0C_good {u : ℂ} (hu : ArctanGood (Complex.exp u)) :
    HasDerivAt q0C (psi0 u) u := by
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hs0 := one_add_sq_ne_zero_good hu
  have h := ((hasDerivAt_arctan_good hu).comp u (Complex.hasDerivAt_exp u)).const_mul 4
  have hval : 4 * (1 / (1 + Complex.exp u ^ 2) * Complex.exp u) = psi0 u := by
    rw [psi0, cosh_eq_exp_div]
    field_simp
    ring
  rw [← hval]
  exact h

/-- **`sin q⁰ = -2 sinh u/cosh² u`** (formula (3.2)) where `e^u` is a good point. -/
theorem sin_q0C_good {u : ℂ} (hu : ArctanGood (Complex.exp u)) :
    Complex.sin (q0C u) = sinq0 u := by
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hs0 := one_add_sq_ne_zero_good hu
  have e : q0C u = 2 * (2 * Complex.arctan (Complex.exp u)) := by rw [q0C]; ring
  rw [e, Complex.sin_two_mul, sin_two_arctan_good hu, cos_two_arctan_good hu, sinq0,
    sinh_eq_exp_div, cosh_eq_exp_div]
  field_simp
  ring

/-- **`cos q⁰ = 1 - ψ₀²/2`** (formula (3.2)) where `e^u` is a good point. -/
theorem cos_q0C_good {u : ℂ} (hu : ArctanGood (Complex.exp u)) :
    Complex.cos (q0C u) = cosq0 u := by
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hs0 := one_add_sq_ne_zero_good hu
  have e : q0C u = 2 * (2 * Complex.arctan (Complex.exp u)) := by rw [q0C]; ring
  rw [e, Complex.cos_two_mul, cos_two_arctan_good hu, cosq0, psi0, cosh_eq_exp_div]
  field_simp
  ring

theorem hasDerivAt_q0C_strip {u : ℂ} (hu : |u.im| < π / 2) : HasDerivAt q0C (psi0 u) u :=
  hasDerivAt_q0C_good (arctanGood_exp hu)

theorem sin_q0C_strip {u : ℂ} (hu : |u.im| < π / 2) : Complex.sin (q0C u) = sinq0 u :=
  sin_q0C_good (arctanGood_exp hu)

theorem cos_q0C_strip {u : ℂ} (hu : |u.im| < π / 2) : Complex.cos (q0C u) = cosq0 u :=
  cos_q0C_good (arctanGood_exp hu)

/-- **`q⁰` is injective on the strip `|Im u| < π/2`** (proof of Lemma 5.3, item 2). -/
theorem q0C_injOn_strip : InjOn q0C {u : ℂ | |u.im| < π / 2} := by
  intro u hu v hv huv
  have hgu := arctanGood_exp hu
  have hgv := arctanGood_exp hv
  -- `arctan e^u = arctan e^v`
  have h1 : Complex.arctan (Complex.exp u) = Complex.arctan (Complex.exp v) := by
    have := huv
    simp only [q0C] at this
    linear_combination this / 4
  -- the Cayley transforms agree, hence `e^u = e^v`
  have h2 : (1 + Complex.exp u * I) / (1 - Complex.exp u * I)
      = (1 + Complex.exp v * I) / (1 - Complex.exp v * I) := by
    rw [← exp_two_arctan_good hgu, ← exp_two_arctan_good hgv, h1]
  have h3 : Complex.exp u = Complex.exp v := by
    rw [div_eq_div_iff hgu.ne_sub hgv.ne_sub] at h2
    have h4 : 2 * I * (Complex.exp u - Complex.exp v) = 0 := by linear_combination h2
    have h5 : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have := (mul_eq_zero.mp h4).resolve_left h5
    linear_combination this
  -- the strip has width less than `2π`
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
  have him : u.im = v.im + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hu' : |u.im| < π / 2 := hu
  have hv' : |v.im| < π / 2 := hv
  have hn0 : n = 0 := by
    have h6 : |(n : ℝ) * (2 * π)| < π := by
      rw [show (n : ℝ) * (2 * π) = u.im - v.im by linarith]
      calc |u.im - v.im| ≤ |u.im| + |v.im| := abs_sub _ _
        _ < π := by linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h6
    have h7 : |(n : ℝ)| < 1 := by
      by_contra hc
      push Not at hc
      nlinarith [Real.pi_pos]
    have : |n| < 1 := by exact_mod_cast h7
    exact Int.abs_lt_one_iff.mp this
  rw [hn, hn0]
  simp

end Separatrix.Dynamics
