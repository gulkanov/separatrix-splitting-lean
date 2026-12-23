module

public import Separatrix.Dynamics.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The separatrix at complex labels

Item 4 of Lemma 5.2 uses `q⁰(U)` at complex labels `U` with
`Re U < 0`. We set `q⁰(u) = 4 arctan e^u` with Mathlib's complex `arctan`
(`arctan z = -(i/2) log((1 + iz)/(1 - iz))`).

* `hasDerivAt_arctanC`: `arctan' z = 1/(1 + z²)` for `|z| < 1` (the Cayley transform maps the unit
  disc into the right half-plane, `cayley_re_pos`, so the logarithm is differentiable).
* `cos_two_arctanC`, `sin_two_arctanC`: `cos 2 arctan z = (1 - z²)/(1 + z²)`,
  `sin 2 arctan z = 2z/(1 + z²)` for `|z| < 1`.
* `q0C`, `q0C_ofReal`: `q⁰(u) = 4 arctan e^u`; it extends the real `q0`.
* `hasDerivAt_q0C`, `sin_q0C`, `cos_q0C`, `hasDerivAt_psi0`: **the identities (3.2) at complex
  labels**, `(q⁰)' = ψ₀`, `sin q⁰ = -2 sinh u/cosh² u`, `cos q⁰ = 1 - ψ₀²/2`, `ψ₀' = sin q⁰`, for
  `Re u < 0`.
* `norm_q0C_le`, `norm_psi0_le`: **the bounds of the proof of Lemma 5.2, item 4**:
  `|q⁰(u)| ≤ 4.1 e^{Re u}` and `|ψ₀(u)| ≤ 4.1 e^{Re u}` for `Re u ≤ -2`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- The Cayley transform maps the unit disc into the right half-plane. -/
theorem cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((1 + w) / (1 - w)).re := by
  have hne : (1 : ℂ) - w ≠ 0 := by
    intro h
    have h1 : w = 1 := by linear_combination -h
    rw [h1, norm_one] at hw
    exact lt_irrefl _ hw
  have hns : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have key : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - Complex.normSq w := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.normSq_apply]
    ring
  have hw2 : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  rw [Complex.div_re, ← add_div, key]
  exact div_pos (by linarith) hns

theorem one_add_sq_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : 1 + x ^ 2 ≠ 0 := by
  intro h
  have h1 : x ^ 2 = -1 := by linear_combination h
  have h2 : ‖x ^ 2‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_pow] at h2
  nlinarith [norm_nonneg x]

theorem one_add_mul_I_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : 1 + x * I ≠ 0 := by
  intro h
  have h1 : x * I = -1 := by linear_combination h
  have h2 : ‖x * I‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_I, mul_one] at h2
  linarith

theorem one_sub_mul_I_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : 1 - x * I ≠ 0 := by
  intro h
  have h1 : x * I = 1 := by linear_combination -h
  have h2 : ‖x * I‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_I, mul_one] at h2
  linarith

/-- **The derivative of the complex arctangent** on the unit disc: `arctan' z = 1/(1 + z²)`. -/
theorem hasDerivAt_arctanC {x : ℂ} (hx : ‖x‖ < 1) :
    HasDerivAt Complex.arctan (1 / (1 + x ^ 2)) x := by
  have h1 : ‖x * I‖ < 1 := by rwa [norm_mul, Complex.norm_I, mul_one]
  have hmem : (1 + x * I) / (1 - x * I) ∈ Complex.slitPlane := Or.inl (cayley_re_pos h1)
  have hA := one_add_mul_I_ne_zero hx
  have hB := one_sub_mul_I_ne_zero hx
  have ha : HasDerivAt (fun y : ℂ => 1 + y * I) I x := by
    simpa using ((hasDerivAt_id x).mul_const I).const_add 1
  have hb : HasDerivAt (fun y : ℂ => 1 - y * I) (-I) x := by
    simpa using ((hasDerivAt_id x).mul_const I).const_sub 1
  have hd : HasDerivAt (fun y : ℂ => (1 + y * I) / (1 - y * I))
      ((I * (1 - x * I) - (1 + x * I) * -I) / (1 - x * I) ^ 2) x := by
    convert ha.div hb hB using 1
  have harc : HasDerivAt (fun y : ℂ => -I / 2 * Complex.log ((1 + y * I) / (1 - y * I)))
      (-I / 2 * (((I * (1 - x * I) - (1 + x * I) * -I) / (1 - x * I) ^ 2)
        / ((1 + x * I) / (1 - x * I)))) x := (hd.clog hmem).const_mul (-I / 2)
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

/-- `e^{2i arctan z} = (1 + iz)/(1 - iz)`. -/
theorem exp_two_arctanC_mul_I {x : ℂ} (hx : ‖x‖ < 1) :
    Complex.exp (2 * Complex.arctan x * I) = (1 + x * I) / (1 - x * I) := by
  have hne : (1 + x * I) / (1 - x * I) ≠ 0 :=
    div_ne_zero (one_add_mul_I_ne_zero hx) (one_sub_mul_I_ne_zero hx)
  have e : 2 * Complex.arctan x * I = Complex.log ((1 + x * I) / (1 - x * I)) := by
    rw [Complex.arctan]
    linear_combination (-Complex.log ((1 + x * I) / (1 - x * I))) * Complex.I_sq
  rw [e, Complex.exp_log hne]

/-- `cos 2 arctan z = (1 - z²)/(1 + z²)` for `|z| < 1`. -/
theorem cos_two_arctanC {x : ℂ} (hx : ‖x‖ < 1) :
    Complex.cos (2 * Complex.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have hA := one_add_mul_I_ne_zero hx
  have hB := one_sub_mul_I_ne_zero hx
  have h1 := exp_two_arctanC_mul_I hx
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

/-- `sin 2 arctan z = 2z/(1 + z²)` for `|z| < 1`. -/
theorem sin_two_arctanC {x : ℂ} (hx : ‖x‖ < 1) :
    Complex.sin (2 * Complex.arctan x) = 2 * x / (1 + x ^ 2) := by
  have hA := one_add_mul_I_ne_zero hx
  have hB := one_sub_mul_I_ne_zero hx
  have hs0 := one_add_sq_ne_zero hx
  have h1 := exp_two_arctanC_mul_I hx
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

/-! ## `q⁰` at complex labels -/

/-- **`q⁰(u) = 4 arctan e^u`** (formula (3.1)) at complex labels. -/
def q0C (u : ℂ) : ℂ := 4 * Complex.arctan (Complex.exp u)

/-- `q0C` extends the real `q0`. -/
theorem q0C_ofReal (u : ℝ) : q0C u = q0 u := by
  simp only [q0C, q0, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_arctan,
    Complex.ofReal_exp]

theorem norm_exp_lt_one {u : ℂ} (hu : u.re < 0) : ‖Complex.exp u‖ < 1 := by
  rw [Complex.norm_exp]
  have h := Real.exp_lt_exp.mpr hu
  rwa [Real.exp_zero] at h

/-- `cosh u = (1 + x²)/x/2` with `x = e^u`. -/
theorem cosh_eq_exp_div (u : ℂ) :
    Complex.cosh u = (1 + Complex.exp u ^ 2) / Complex.exp u / 2 := by
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have h := Complex.two_cosh u
  rw [Complex.exp_neg] at h
  have h2 : Complex.exp u + (Complex.exp u)⁻¹ = (1 + Complex.exp u ^ 2) / Complex.exp u := by
    rw [eq_div_iff hx0, add_mul, inv_mul_cancel₀ hx0]
    ring
  rw [h2] at h
  linear_combination h / 2

/-- `sinh u = (x² - 1)/x/2` with `x = e^u`. -/
theorem sinh_eq_exp_div (u : ℂ) :
    Complex.sinh u = (Complex.exp u ^ 2 - 1) / Complex.exp u / 2 := by
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have h := Complex.two_sinh u
  rw [Complex.exp_neg] at h
  have h2 : Complex.exp u - (Complex.exp u)⁻¹ = (Complex.exp u ^ 2 - 1) / Complex.exp u := by
    rw [eq_div_iff hx0, sub_mul, inv_mul_cancel₀ hx0]
    ring
  rw [h2] at h
  linear_combination h / 2

/-- `2 cosh u = e^u + e^{-u}` written with `x = e^u`. -/
theorem cosh_eq_exp_inv (u : ℂ) :
    Complex.cosh u = (Complex.exp u + (Complex.exp u)⁻¹) / 2 := by
  have h := Complex.two_cosh u
  rw [Complex.exp_neg] at h
  linear_combination h / 2

theorem sinh_eq_exp_inv (u : ℂ) :
    Complex.sinh u = (Complex.exp u - (Complex.exp u)⁻¹) / 2 := by
  have h := Complex.two_sinh u
  rw [Complex.exp_neg] at h
  linear_combination h / 2

/-- **`(q⁰)' = ψ₀`** (formula (3.2)) at complex labels with `Re u < 0`. -/
theorem hasDerivAt_q0C {u : ℂ} (hu : u.re < 0) : HasDerivAt q0C (psi0 u) u := by
  have hx := norm_exp_lt_one hu
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hs0 := one_add_sq_ne_zero hx
  have h := ((hasDerivAt_arctanC hx).comp u (Complex.hasDerivAt_exp u)).const_mul 4
  have hval : 4 * (1 / (1 + Complex.exp u ^ 2) * Complex.exp u) = psi0 u := by
    rw [psi0, cosh_eq_exp_div]
    field_simp
    ring
  rw [← hval]
  exact h

/-- **`ψ₀' = sin q⁰`**: `(2/cosh u)' = -2 sinh u/cosh² u`. -/
theorem hasDerivAt_psi0 {u : ℂ} (hu : Complex.cosh u ≠ 0) : HasDerivAt psi0 (sinq0 u) u := by
  have h := (hasDerivAt_const u (2 : ℂ)).div (Complex.hasDerivAt_cosh u) hu
  have hfun : psi0 = (fun _ : ℂ => (2 : ℂ)) / Complex.cosh := by
    funext v
    simp only [psi0, Pi.div_apply]
  rw [hfun]
  convert h using 1
  rw [sinq0]
  ring

/-- **`sin q⁰ = -2 sinh u/cosh² u`** (formula (3.2)) at complex labels with `Re u < 0`. -/
theorem sin_q0C {u : ℂ} (hu : u.re < 0) : Complex.sin (q0C u) = sinq0 u := by
  have hx := norm_exp_lt_one hu
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hs0 := one_add_sq_ne_zero hx
  have e : q0C u = 2 * (2 * Complex.arctan (Complex.exp u)) := by rw [q0C]; ring
  rw [e, Complex.sin_two_mul, sin_two_arctanC hx, cos_two_arctanC hx, sinq0, sinh_eq_exp_div,
    cosh_eq_exp_div]
  field_simp
  ring

/-- **`cos q⁰ = 1 - ψ₀²/2`** (formula (3.2)) at complex labels with `Re u < 0`. -/
theorem cos_q0C {u : ℂ} (hu : u.re < 0) : Complex.cos (q0C u) = cosq0 u := by
  have hx := norm_exp_lt_one hu
  have hx0 : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hs0 := one_add_sq_ne_zero hx
  have e : q0C u = 2 * (2 * Complex.arctan (Complex.exp u)) := by rw [q0C]; ring
  rw [e, Complex.cos_two_mul, cos_two_arctanC hx, cosq0, psi0, cosh_eq_exp_div]
  field_simp
  ring

/-! ## The bounds for `Re u ≤ -2` -/

theorem exp_neg_four_le : Real.exp (-4) ≤ 1 / 41 := by
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  have h2 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
  have h3 : (41 : ℝ) ≤ Real.exp 4 := by
    rw [h1]
    norm_num at h2 ⊢
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
  simpa using h3

theorem exp_two_mul_le {a : ℝ} (ha : a ≤ -2) : Real.exp (2 * a) ≤ 1 / 41 :=
  (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_four_le

/-- `|arctan z| ≤ |z|/(1 - |z|²)` for `|z| < 1`. -/
theorem norm_arctanC_le {x : ℂ} (hx : ‖x‖ < 1) :
    ‖Complex.arctan x‖ ≤ ‖x‖ * (1 - ‖x‖ ^ 2)⁻¹ := by
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hg : HasSum (fun n : ℕ => ‖x‖ * (‖x‖ ^ 2) ^ n) (‖x‖ * (1 - ‖x‖ ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left ‖x‖
  refine (Complex.hasSum_arctan hx).norm_le_of_bounded hg fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hn : (1 : ℝ) ≤ ‖((2 * n + 1 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  calc ‖x‖ ^ (2 * n + 1) / ‖((2 * n + 1 : ℕ) : ℂ)‖ ≤ ‖x‖ ^ (2 * n + 1) / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hn
    _ = ‖x‖ * (‖x‖ ^ 2) ^ n := by rw [div_one, ← pow_mul, pow_succ]; ring

/-- **`|q⁰(u)| ≤ 4.1 e^{Re u}` for `Re u ≤ -2`** (proof of Lemma 5.2, item 4). -/
theorem norm_q0C_le {u : ℂ} (hu : u.re ≤ -2) : ‖q0C u‖ ≤ 41 / 10 * Real.exp u.re := by
  have hx := norm_exp_lt_one (show u.re < 0 by linarith)
  have hnx : ‖Complex.exp u‖ = Real.exp u.re := Complex.norm_exp u
  have h1 := norm_arctanC_le hx
  rw [hnx] at h1
  have h2 : Real.exp u.re ^ 2 ≤ 1 / 41 := by
    rw [sq, ← Real.exp_add, ← two_mul]
    exact exp_two_mul_le hu
  have he := Real.exp_pos u.re
  have h3 : (1 - Real.exp u.re ^ 2)⁻¹ ≤ 41 / 40 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [q0C, norm_mul, Complex.norm_ofNat]
  calc 4 * ‖Complex.arctan (Complex.exp u)‖ ≤ 4 * (Real.exp u.re * (1 - Real.exp u.re ^ 2)⁻¹) :=
        by gcongr
    _ ≤ 4 * (Real.exp u.re * (41 / 40)) := by gcongr
    _ = 41 / 10 * Real.exp u.re := by ring

/-- **`|ψ₀(u)| ≤ 4.1 e^{Re u}` for `Re u ≤ -2`** (proof of Lemma 5.2, item 4). -/
theorem norm_psi0_le {u : ℂ} (hu : u.re ≤ -2) : ‖psi0 u‖ ≤ 41 / 10 * Real.exp u.re := by
  have he := Real.exp_pos u.re
  have hen := Real.exp_pos (-u.re)
  have h2 : Real.exp (2 * u.re) ≤ 1 / 41 := exp_two_mul_le hu
  have hprod : Real.exp (-u.re) * Real.exp u.re = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- `|2 cosh u| ≥ e^{-Re u} - e^{Re u}`
  have hc : Real.exp (-u.re) - Real.exp u.re ≤ ‖2 * Complex.cosh u‖ := by
    rw [Complex.two_cosh]
    have h := norm_sub_norm_le (Complex.exp (-u)) (-Complex.exp u)
    rw [norm_neg, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, sub_neg_eq_add,
      add_comm] at h
    exact h
  rw [norm_mul, Complex.norm_ofNat] at hc
  have hlow : 40 / 41 * Real.exp (-u.re) ≤ Real.exp (-u.re) - Real.exp u.re := by
    have : Real.exp u.re = Real.exp (2 * u.re) * Real.exp (-u.re) := by
      rw [← Real.exp_add]
      ring_nf
    rw [this]
    nlinarith
  have hcosh_pos : 0 < ‖Complex.cosh u‖ := by nlinarith
  rw [psi0, norm_div, Complex.norm_ofNat, div_le_iff₀ hcosh_pos]
  have key : 41 / 10 * Real.exp u.re * ‖Complex.cosh u‖
      ≥ 41 / 10 * Real.exp u.re * (20 / 41 * Real.exp (-u.re)) := by
    gcongr
    linarith
  have e2 : 41 / 10 * Real.exp u.re * (20 / 41 * Real.exp (-u.re)) = 2 := by
    rw [show 41 / 10 * Real.exp u.re * (20 / 41 * Real.exp (-u.re))
      = 2 * (Real.exp (-u.re) * Real.exp u.re) by ring, hprod, mul_one]
  linarith

end Separatrix.Dynamics
