module

public import Separatrix.Dynamics.AppendixA
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Appendix A.7: the weight `m = |ψ₀|²(1 + |tanh u|)`

Elementary facts about `cosh` and `sinh` used for the properties (m1),
(m2) of the weight `m(u) = |ψ₀(u)|²(1 + |tanh u|)` of Section A.7.

* `norm_cosh_sq`, `norm_sinh_sq`: `|cosh(x + iy)|² = sinh²x + cos²y`,
  `|sinh(x + iy)|² = sinh²x + sin²y`.
* `cosh_add_aI`, `cosh_sub_aI`, `sinh_add_aI`, `sinh_sub_aI`: near the poles `±ia` of `ψ₀`,
  `cosh(w ± ia) = ±i sinh w`, `sinh(w ± ia) = ±i cosh w`.
* `norm_sinh_near`, `norm_cosh_near`: for `|w| ≤ 1/2`, `|w|/2 ≤ |sinh w| ≤ 3|w|/2` and
  `cos(1/2) ≤ |cosh w| ≤ cosh(1/2)`.
* `weight_ge_exp`: **(m2), second part, with `μ₁ = 4`**: `m(u) ≥ 4 e^{2 Re u}` for `Re u < 0`.
* `weight_le_exp`: **(m1), second part**: for `Re u ≤ -ϱ₁ < 0`,
  `m(u) ≤ M₁ e^{2 Re u}` with `M₁ = 16(2 + 1/sinh ϱ₁)/(1 - e^{-2ϱ₁})²`.
* `weight_near_pole`: near a pole, with `|cosh u| = |sinh w|`, `|sinh u| = |cosh w|`,
  `0 < |w| ≤ 1/2`: `(32 cos(1/2)/27)|w|⁻³ ≤ m(u) ≤ 16(1/2 + 2 cosh(1/2))|w|⁻³`;
  `weight_near_ia`, `weight_near_neg_ia`: the same with `w = u ∓ ia`.
* `Kset`, `isCompact_Kset`, `cosh_ne_zero_of_Kset`: the rest of `D^out` lies in the compact set
  obtained from the closure of the wedge with `κh = 0` by removing the discs of radius `1/2`
  around `±ia`, and `cosh` does not vanish there.
* `weight_Dout_bounds`: `μ max(1, r⁻³) ≤ m ≤ M max(1, r⁻³)` on `D^out`, with `M, μ` depending
  only on `ϱ₂`.
* `weight_m1_m2`: **properties (m1), (m2) of the weight**, with `M₁, μ₁` depending only on
  `ϱ₁, ϱ₂`.
* `lemma_A_3_weight`, `lemma_A_4_item1_weight`: **Lemmas A.3 and A.4 (item 1) for this weight**,
  the hypotheses (m1), (m2) of the abstract versions being discharged.
* `weight_m3`: **property (m3), second part**: `1 + |tanh u| ≤ C₃/(κh)` on `D` for `0 < κh ≤ 1`
  (the first part is `norm_sub_pole_ge`).
* `lemma_A_4_item1_coeff`: the rest of item 1 of Lemma A.4 for one coefficient:
  `|(ik/h) G[f]_k| ≤ C_P m S` and `|B[f]_k| ≤ (1 + C_P) m S`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex

/-- The weight `m(u) = |ψ₀(u)|² (1 + |tanh u|)` of Section A.7. -/
def mWeight (u : ℂ) : ℝ := ‖psi0 u‖ ^ 2 * (1 + ‖Complex.tanh u‖)

theorem norm_cosh_sq (x y : ℝ) :
    ‖Complex.cosh (x + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.cosh_add, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h := Real.cosh_sq x
  nlinarith [Real.sin_sq_add_cos_sq y]

theorem norm_sinh_sq (x y : ℝ) :
    ‖Complex.sinh (x + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sinh_add, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h := Real.cosh_sq x
  nlinarith [Real.sin_sq_add_cos_sq y]

theorem cos_aSing : Real.cos aSing = 0 := by unfold aSing; exact Real.cos_pi_div_two

theorem sin_aSing : Real.sin aSing = 1 := by unfold aSing; exact Real.sin_pi_div_two

theorem cosh_add_aI (w : ℂ) : Complex.cosh (w + (aSing : ℂ) * I) = I * Complex.sinh w := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_aSing, sin_aSing]
  push_cast
  ring

theorem cosh_sub_aI (w : ℂ) : Complex.cosh (w - (aSing : ℂ) * I) = -(I * Complex.sinh w) := by
  rw [Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_aSing, sin_aSing]
  push_cast
  ring

theorem sinh_add_aI (w : ℂ) : Complex.sinh (w + (aSing : ℂ) * I) = I * Complex.cosh w := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_aSing, sin_aSing]
  push_cast
  ring

theorem sinh_sub_aI (w : ℂ) : Complex.sinh (w - (aSing : ℂ) * I) = -(I * Complex.cosh w) := by
  rw [Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_aSing, sin_aSing]
  push_cast
  ring

/-- `|sinh w - w| ≤ |w|²` for `|w| ≤ 1`. -/
theorem norm_sinh_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.sinh w - w‖ ≤ ‖w‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hw
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have e : Complex.sinh w - w
      = ((Complex.exp w - 1 - w) - (Complex.exp (-w) - 1 - -w)) / 2 := by
    rw [Complex.sinh]
    ring
  rw [e, norm_div, Complex.norm_ofNat]
  have h3 := norm_sub_le (Complex.exp w - 1 - w) (Complex.exp (-w) - 1 - -w)
  linarith

/-- For `|w| ≤ 1/2`: `|w|/2 ≤ |sinh w| ≤ 3|w|/2`. -/
theorem norm_sinh_near {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖w‖ / 2 ≤ ‖Complex.sinh w‖ ∧ ‖Complex.sinh w‖ ≤ 3 / 2 * ‖w‖ := by
  have h := norm_sinh_sub_self_le (w := w) (by linarith)
  have hn := norm_nonneg w
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ / 2 := by nlinarith
  constructor
  · have := norm_sub_norm_le w (Complex.sinh w)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_norm_le (Complex.sinh w) w
    linarith

/-- For `|w| ≤ 1/2`: `cos(1/2) ≤ |cosh w| ≤ cosh(1/2)`. -/
theorem norm_cosh_near {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Real.cos (1 / 2) ≤ ‖Complex.cosh w‖ ∧ ‖Complex.cosh w‖ ≤ Real.cosh (1 / 2) := by
  have hw' : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  have hsq := norm_cosh_sq w.re w.im
  rw [← hw'] at hsq
  have hre : |w.re| ≤ 1 / 2 := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ 1 / 2 := (Complex.abs_im_le_norm w).trans hw
  have hpi := Real.two_le_pi
  have hc0 : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : Real.cos (1 / 2) ≤ Real.cos w.im := by
    rw [← Real.cos_abs w.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) him
  have hcosh : Real.cosh w.re ≤ Real.cosh (1 / 2) := by
    have h12 : |w.re| ≤ |(1 / 2 : ℝ)| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hre
    exact Real.cosh_le_cosh.mpr h12
  have hsh := Real.cosh_sq w.re
  have hcos1 := Real.cos_sq_le_one w.im
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsq]
    nlinarith [sq_nonneg (Real.sinh w.re)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hsq]
    have h1 : Real.cosh w.re ^ 2 ≤ Real.cosh (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hcosh 2
    nlinarith

/-- **(m2), second part, with `μ₁ = 4`**: for `Re u < 0`, `m(u) ≥ 4 e^{2 Re u}`. -/
theorem weight_ge_exp {u : ℂ} (hu : u.re < 0) : 4 * Real.exp (2 * u.re) ≤ mWeight u := by
  have hu' : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
  have hsq := norm_cosh_sq u.re u.im
  rw [← hu'] at hsq
  have hc : ‖Complex.cosh u‖ ^ 2 ≤ Real.exp (-u.re) ^ 2 := by
    rw [hsq]
    have h1 := Real.cosh_sq u.re
    have h2 : Real.cosh u.re ≤ Real.exp (-u.re) := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.mpr (by linarith : u.re ≤ -u.re)
      linarith
    have h3 : Real.cosh u.re ^ 2 ≤ Real.exp (-u.re) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le h2 2
    nlinarith [Real.cos_sq_le_one u.im]
  have hpos : 0 < ‖Complex.cosh u‖ := by
    have hs : Real.sinh u.re < 0 := Real.sinh_neg_iff.mpr hu
    have h4 : 0 < ‖Complex.cosh u‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (Real.cos u.im)]
    by_contra hneg
    have h0 : ‖Complex.cosh u‖ = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
    rw [h0] at h4
    norm_num at h4
  have hpsi : ‖psi0 u‖ ^ 2 = 4 / ‖Complex.cosh u‖ ^ 2 := by
    rw [psi0, norm_div, Complex.norm_ofNat, div_pow]
    norm_num
  have hexp : Real.exp (2 * u.re) = 1 / Real.exp (-u.re) ^ 2 := by
    rw [← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  unfold mWeight
  rw [hpsi, hexp]
  have h1 : 4 / Real.exp (-u.re) ^ 2 ≤ 4 / ‖Complex.cosh u‖ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hc
  have h2 : 4 / ‖Complex.cosh u‖ ^ 2 ≤ 4 / ‖Complex.cosh u‖ ^ 2 * (1 + ‖Complex.tanh u‖) := by
    have : 0 ≤ 4 / ‖Complex.cosh u‖ ^ 2 := by positivity
    have h3 := norm_nonneg (Complex.tanh u)
    nlinarith
  calc 4 * (1 / Real.exp (-u.re) ^ 2) = 4 / Real.exp (-u.re) ^ 2 := by ring
    _ ≤ _ := h1.trans h2


/-- `sinh t ≥ (1 - e^{-2ϱ}) e^t / 2` for `t ≥ ϱ`. -/
theorem sinh_ge_of_ge {t ϱ : ℝ} (h : ϱ ≤ t) :
    (1 - Real.exp (-(2 * ϱ))) * Real.exp t / 2 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-(2 * t)) ≤ Real.exp (-(2 * ϱ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-t) = Real.exp t * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  have h3 := Real.exp_pos t
  nlinarith

/-- **(m1), second part**: for `Re u ≤ -ϱ₁ < 0`, `m(u) ≤ M₁ e^{2 Re u}` with
`M₁ = 16(2 + 1/sinh ϱ₁)/(1 - e^{-2ϱ₁})²`. -/
theorem weight_le_exp {ϱ₁ : ℝ} (hϱ : 0 < ϱ₁) {u : ℂ} (hu : u.re ≤ -ϱ₁) :
    mWeight u ≤ 16 * (2 + 1 / Real.sinh ϱ₁) / (1 - Real.exp (-(2 * ϱ₁))) ^ 2
      * Real.exp (2 * u.re) := by
  have hu' : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
  have hcsq := norm_cosh_sq u.re u.im
  have hssq := norm_sinh_sq u.re u.im
  rw [← hu'] at hcsq hssq
  set t := -u.re with ht
  have htϱ : ϱ₁ ≤ t := by linarith
  have hS0 : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ
  set S := Real.sinh t with hSdef
  have hSϱ : Real.sinh ϱ₁ ≤ S := Real.sinh_le_sinh.mpr htϱ
  have hSpos : 0 < S := lt_of_lt_of_le hS0 hSϱ
  have hsx : Real.sinh u.re ^ 2 = S ^ 2 := by
    rw [hSdef, ht, Real.sinh_neg]
    ring
  have hc : (1 - Real.exp (-(2 * ϱ₁))) * Real.exp t / 2 ≤ S := sinh_ge_of_ge htϱ
  have hc0 : 0 < 1 - Real.exp (-(2 * ϱ₁)) := by
    have : Real.exp (-(2 * ϱ₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  -- `|cosh u| ≥ S` and `|sinh u| ≤ S + 1`
  have hcosh : S ≤ ‖Complex.cosh u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hcsq, hsx]
    nlinarith [sq_nonneg (Real.cos u.im)]
  have hsinh : ‖Complex.sinh u‖ ≤ S + 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hssq, hsx]
    nlinarith [Real.sin_sq_le_one u.im]
  have hcpos : 0 < ‖Complex.cosh u‖ := lt_of_lt_of_le hSpos hcosh
  -- `1 + |tanh u| ≤ 2 + 1/sinh ϱ₁`
  have htanh : 1 + ‖Complex.tanh u‖ ≤ 2 + 1 / Real.sinh ϱ₁ := by
    rw [Complex.tanh, norm_div]
    have h1 : ‖Complex.sinh u‖ / ‖Complex.cosh u‖ ≤ (S + 1) / S :=
      div_le_div₀ (by positivity) hsinh hSpos hcosh
    have h2 : (S + 1) / S = 1 + 1 / S := by field_simp
    have h3 : 1 / S ≤ 1 / Real.sinh ϱ₁ := one_div_le_one_div_of_le hS0 hSϱ
    linarith
  -- `|ψ₀|² ≤ 4/S² ≤ (16/c²) e^{2 Re u}`
  have hpsi : ‖psi0 u‖ ^ 2 ≤ 16 / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 * Real.exp (2 * u.re) := by
    rw [psi0, norm_div, Complex.norm_ofNat, div_pow]
    have hS2 : ((1 - Real.exp (-(2 * ϱ₁))) * Real.exp t / 2) ^ 2 ≤ ‖Complex.cosh u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hc.trans hcosh) 2
    have hexp : Real.exp (2 * u.re) * Real.exp t ^ 2 = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ht]
      norm_num
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ 2 = 16 / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 * Real.exp (2 * u.re)
          * ((1 - Real.exp (-(2 * ϱ₁))) * Real.exp t / 2) ^ 2 := by
          field_simp
          nlinarith [hexp]
      _ ≤ 16 / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 * Real.exp (2 * u.re) * ‖Complex.cosh u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
  unfold mWeight
  calc ‖psi0 u‖ ^ 2 * (1 + ‖Complex.tanh u‖)
      ≤ 16 / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 * Real.exp (2 * u.re) * (2 + 1 / Real.sinh ϱ₁) :=
        mul_le_mul hpsi htanh (by positivity) (by positivity)
    _ = 16 * (2 + 1 / Real.sinh ϱ₁) / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 * Real.exp (2 * u.re) := by
        ring


/-- The weight near a pole: if `|cosh u| = |sinh w|`, `|sinh u| = |cosh w|` and `0 < |w| ≤ 1/2`,
then `(32 cos(1/2)/27)|w|⁻³ ≤ m(u) ≤ 16(1/2 + 2 cosh(1/2))|w|⁻³`. -/
theorem weight_near_pole {u w : ℂ} (hw0 : 0 < ‖w‖) (hw : ‖w‖ ≤ 1 / 2)
    (hc : ‖Complex.cosh u‖ = ‖Complex.sinh w‖) (hs : ‖Complex.sinh u‖ = ‖Complex.cosh w‖) :
    32 * Real.cos (1 / 2) / 27 * ‖w‖⁻¹ ^ 3 ≤ mWeight u ∧
      mWeight u ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * ‖w‖⁻¹ ^ 3 := by
  obtain ⟨hs1, hs2⟩ := norm_sinh_near hw
  obtain ⟨hc1, hc2⟩ := norm_cosh_near hw
  have hpi := Real.two_le_pi
  have hcos0 : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hch0 : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
  have hS : 0 < ‖Complex.sinh w‖ := lt_of_lt_of_le (by positivity) hs1
  set r := ‖w‖ with hr
  set S := ‖Complex.sinh w‖ with hSdef
  set Cw := ‖Complex.cosh w‖ with hCw
  have hpsi : ‖psi0 u‖ ^ 2 = 4 / S ^ 2 := by
    rw [psi0, norm_div, Complex.norm_ofNat, div_pow, hc]
    norm_num
  have htanh : ‖Complex.tanh u‖ = Cw / S := by
    rw [Complex.tanh, norm_div, hs, hc]
  unfold mWeight
  rw [hpsi, htanh]
  have hri : r⁻¹ ^ 3 = 1 / r ^ 3 := by rw [inv_pow, one_div]
  rw [hri]
  constructor
  · -- the lower bound: `m ≥ (4/S²)(Cw/S) ≥ (16/(9r²))(2cos(1/2)/(3r))`
    have h1 : 4 / S ^ 2 * (Cw / S) ≤ 4 / S ^ 2 * (1 + Cw / S) := by
      have : 0 ≤ 4 / S ^ 2 := by positivity
      nlinarith
    refine le_trans ?_ h1
    have e1 : 4 / S ^ 2 * (Cw / S) = 4 * Cw / S ^ 3 := by
      rw [div_mul_div_comm]
      ring
    have e2 : 32 * Real.cos (1 / 2) / 27 * (1 / r ^ 3) = 32 * Real.cos (1 / 2) / (27 * r ^ 3) := by
      rw [div_mul_div_comm]
      ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hS3 : S ^ 3 ≤ (3 / 2 * r) ^ 3 := pow_le_pow_left₀ hS.le hs2 3
    have hcr : Real.cos (1 / 2) * S ^ 3 ≤ Cw * (3 / 2 * r) ^ 3 :=
      mul_le_mul hc1 hS3 (by positivity) (by positivity)
    nlinarith [hcr]
  · -- the upper bound: `m ≤ (16/r²)(1 + 2cosh(1/2)/r) ≤ 16(1/2 + 2cosh(1/2))/r³`
    have hS2 : r / 2 ≤ S := hs1
    have h1 : 4 / S ^ 2 ≤ 16 / r ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hS2 2]
    have h2 : 1 + Cw / S ≤ (1 / 2 + 2 * Real.cosh (1 / 2)) / r := by
      have h3 : Cw / S ≤ 2 * Real.cosh (1 / 2) / r := by
        rw [div_le_div_iff₀ hS hw0]
        nlinarith
      have h4 : (1 : ℝ) ≤ 1 / 2 / r := by
        rw [le_div_iff₀ hw0]
        linarith
      have e : (1 / 2 + 2 * Real.cosh (1 / 2)) / r = 1 / 2 / r + 2 * Real.cosh (1 / 2) / r := by
        ring
      rw [e]
      linarith
    calc 4 / S ^ 2 * (1 + Cw / S) ≤ 16 / r ^ 2 * ((1 / 2 + 2 * Real.cosh (1 / 2)) / r) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * (1 / r ^ 3) := by
          field_simp

theorem weight_near_ia {u : ℂ} (hu0 : 0 < ‖u - (aSing : ℂ) * I‖)
    (hu : ‖u - (aSing : ℂ) * I‖ ≤ 1 / 2) :
    32 * Real.cos (1 / 2) / 27 * ‖u - (aSing : ℂ) * I‖⁻¹ ^ 3 ≤ mWeight u ∧
      mWeight u ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * ‖u - (aSing : ℂ) * I‖⁻¹ ^ 3 := by
  have e : u = (u - (aSing : ℂ) * I) + (aSing : ℂ) * I := by ring
  refine weight_near_pole hu0 hu ?_ ?_
  · rw [e, cosh_add_aI, norm_mul, Complex.norm_I, one_mul]
    simp
  · rw [e, sinh_add_aI, norm_mul, Complex.norm_I, one_mul]
    simp

theorem weight_near_neg_ia {u : ℂ} (hu0 : 0 < ‖u + (aSing : ℂ) * I‖)
    (hu : ‖u + (aSing : ℂ) * I‖ ≤ 1 / 2) :
    32 * Real.cos (1 / 2) / 27 * ‖u + (aSing : ℂ) * I‖⁻¹ ^ 3 ≤ mWeight u ∧
      mWeight u ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * ‖u + (aSing : ℂ) * I‖⁻¹ ^ 3 := by
  have e : u = (u + (aSing : ℂ) * I) - (aSing : ℂ) * I := by ring
  refine weight_near_pole hu0 hu ?_ ?_
  · rw [e, cosh_sub_aI, norm_neg, norm_mul, Complex.norm_I, one_mul]
    simp
  · rw [e, sinh_sub_aI, norm_neg, norm_mul, Complex.norm_I, one_mul]
    simp


/-- `2a ≤ |s - ia| + |s + ia|`. -/
theorem norm_pole_add_sub (s : ℂ) :
    2 * aSing ≤ ‖s - (aSing : ℂ) * I‖ + ‖s + (aSing : ℂ) * I‖ := by
  have ha : 0 < aSing := by unfold aSing; positivity
  have e : (s + (aSing : ℂ) * I) - (s - (aSing : ℂ) * I) = ((2 * aSing : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h := norm_sub_le (s + (aSing : ℂ) * I) (s - (aSing : ℂ) * I)
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  linarith

theorem rSing_eq_left {s : ℂ} (h : ‖s - (aSing : ℂ) * I‖ < 1 / 2) :
    rSing s = ‖s - (aSing : ℂ) * I‖ := by
  have h2 := norm_pole_add_sub s
  have hpi := Real.two_le_pi
  have ha : 1 ≤ aSing := by unfold aSing; linarith
  unfold rSing
  exact min_eq_left (by linarith)

theorem rSing_eq_right {s : ℂ} (h : ‖s + (aSing : ℂ) * I‖ < 1 / 2) :
    rSing s = ‖s + (aSing : ℂ) * I‖ := by
  have h2 := norm_pole_add_sub s
  have hpi := Real.two_le_pi
  have ha : 1 ≤ aSing := by unfold aSing; linarith
  unfold rSing
  exact min_eq_right (by linarith)

/-- The poles `±ia` do not belong to `D^out` when `κh ≥ 0`. -/
theorem ne_poles_of_Dout {ϱ₂ κ h : ℝ} (hκh : 0 ≤ κ * h) {s : ℂ} (hs : s ∈ Dout ϱ₂ κ h) :
    0 < ‖s - (aSing : ℂ) * I‖ ∧ 0 < ‖s + (aSing : ℂ) * I‖ := by
  have h1 : |s.im| < aSing - κ * h - s.re := hs.1
  have ha : 0 < aSing := by unfold aSing; positivity
  constructor
  · rw [norm_pos_iff]
    intro h0
    have hre : s.re = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    have him : s.im = aSing := by
      have := congrArg Complex.im h0
      simp at this
      linarith
    have habs : |s.im| = aSing := by rw [him]; exact abs_of_pos ha
    linarith
  · rw [norm_pos_iff]
    intro h0
    have hre : s.re = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    have him : s.im = -aSing := by
      have := congrArg Complex.im h0
      simp at this
      linarith
    have habs : |s.im| = aSing := by rw [him, abs_neg]; exact abs_of_pos ha
    linarith

/-- The compact part of `D^out`: the closure of the wedge with `κh = 0` without the discs of
radius `1/2` around `±ia`. -/
def Kset (ϱ₂ : ℝ) : Set ℂ :=
  {u | -ϱ₂ ≤ u.re} ∩ {u | |u.im| ≤ aSing - u.re} ∩ {u | 1 / 2 ≤ ‖u - (aSing : ℂ) * I‖} ∩
    {u | 1 / 2 ≤ ‖u + (aSing : ℂ) * I‖}

theorem isCompact_Kset {ϱ₂ : ℝ} (hϱ : 0 ≤ ϱ₂) : IsCompact (Kset ϱ₂) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {u : ℂ | -ϱ₂ ≤ u.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {u : ℂ | |u.im| ≤ aSing - u.re} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im)
        (continuous_const.sub Complex.continuous_re)
    have h3 : IsClosed {u : ℂ | 1 / 2 ≤ ‖u - (aSing : ℂ) * I‖} :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have h4 : IsClosed {u : ℂ | 1 / 2 ≤ ‖u + (aSing : ℂ) * I‖} :=
      isClosed_le continuous_const (continuous_id.add continuous_const).norm
    exact ((h1.inter h2).inter h3).inter h4
  · apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 * (aSing + ϱ₂))).subset
    intro u hu
    have h1 : -ϱ₂ ≤ u.re := hu.1.1.1
    have h2 : |u.im| ≤ aSing - u.re := hu.1.1.2
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha : 0 < aSing := by unfold aSing; positivity
    have hre1 : u.re ≤ aSing := by linarith [abs_nonneg u.im]
    have hre : |u.re| ≤ aSing + ϱ₂ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hi : |u.im| ≤ aSing + ϱ₂ := by linarith
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ ≤ 2 * (aSing + ϱ₂) := by linarith

theorem cosh_ne_zero_of_Kset {ϱ₂ : ℝ} {u : ℂ} (hu : u ∈ Kset ϱ₂) : Complex.cosh u ≠ 0 := by
  have h2 : |u.im| ≤ aSing - u.re := hu.1.1.2
  have h3 : 1 / 2 ≤ ‖u - (aSing : ℂ) * I‖ := hu.1.2
  have h4 : 1 / 2 ≤ ‖u + (aSing : ℂ) * I‖ := hu.2
  have ha : 0 < aSing := by unfold aSing; positivity
  intro h0
  have hu' : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
  have hsq := norm_cosh_sq u.re u.im
  rw [← hu', h0, norm_zero] at hsq
  have hs2 : Real.sinh u.re ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sinh u.re), sq_nonneg (Real.cos u.im)]
  have hc2 : Real.cos u.im ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sinh u.re), sq_nonneg (Real.cos u.im)]
  have hs : Real.sinh u.re = 0 := (pow_eq_zero_iff two_ne_zero).mp hs2
  have hc : Real.cos u.im = 0 := (pow_eq_zero_iff two_ne_zero).mp hc2
  have hre : u.re = 0 := by
    rcases lt_trichotomy u.re 0 with h | h | h
    · exact absurd hs (Real.sinh_neg_iff.mpr h).ne
    · exact h
    · exact absurd hs (Real.sinh_pos_iff.mpr h).ne'
  have him : |u.im| = aSing := by
    rw [hre, sub_zero] at h2
    rcases h2.lt_or_eq with hlt | heq
    · exfalso
      unfold aSing at hlt
      have := Real.cos_pos_of_mem_Ioo (x := u.im)
        ⟨by linarith [neg_abs_le u.im], by linarith [le_abs_self u.im]⟩
      linarith
    · exact heq
  rcases (abs_eq ha.le).mp him with hi | hi
  · have e : u - (aSing : ℂ) * I = 0 := by
      apply Complex.ext <;> simp [hre, hi]
    rw [e, norm_zero] at h3
    norm_num at h3
  · have e : u + (aSing : ℂ) * I = 0 := by
      apply Complex.ext <;> simp [hre, hi]
    rw [e, norm_zero] at h4
    norm_num at h4

/-- `m = (2|1/cosh u|)² (1 + |sinh u| |1/cosh u|)`. -/
theorem mWeight_eq (u : ℂ) : mWeight u = (2 * ‖(Complex.cosh u)⁻¹‖) ^ 2
    * (1 + ‖Complex.sinh u‖ * ‖(Complex.cosh u)⁻¹‖) := by
  unfold mWeight
  rw [psi0, Complex.tanh, div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_ofNat]

/-- **The weight on `D^out`**: `μ max(1, r⁻³) ≤ m ≤ M max(1, r⁻³)` with `M, μ` depending only on
`ϱ₂` (near the poles by `weight_near_ia`, `weight_near_neg_ia`, on the rest by compactness). -/
theorem weight_Dout_bounds {ϱ₂ : ℝ} (hϱ₂ : 0 ≤ ϱ₂) :
    ∃ M μ : ℝ, 0 < μ ∧ 0 ≤ M ∧ ∀ κ h : ℝ, 0 ≤ κ * h → ∀ u ∈ Dout ϱ₂ κ h,
      μ * max 1 ((rSing u)⁻¹ ^ 3) ≤ mWeight u ∧ mWeight u ≤ M * max 1 ((rSing u)⁻¹ ^ 3) := by
  have hK := isCompact_Kset hϱ₂
  obtain ⟨Ci, hCi⟩ := hK.exists_bound_of_continuousOn (f := fun u => (Complex.cosh u)⁻¹)
    (fun u hu => (Complex.continuous_cosh.continuousAt.inv₀
      (cosh_ne_zero_of_Kset hu)).continuousWithinAt)
  obtain ⟨Cs, hCs⟩ := hK.exists_bound_of_continuousOn Complex.continuous_sinh.continuousOn
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn Complex.continuous_cosh.continuousOn
  have hpi := Real.two_le_pi
  have hcos0 : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hch0 : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
  obtain ⟨Cc', hCc'⟩ : ∃ Cc' : ℝ, Cc' = max Cc 1 := ⟨_, rfl⟩
  have hCc'1 : 1 ≤ Cc' := hCc' ▸ le_max_right _ _
  have hCcle : Cc ≤ Cc' := hCc' ▸ le_max_left _ _
  have hcn : 0 < 32 * Real.cos (1 / 2) / 27 := by linarith
  have hCn : 0 < 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) := by linarith
  refine ⟨max (16 * (1 / 2 + 2 * Real.cosh (1 / 2))) ((2 * Ci) ^ 2 * (1 + Cs * Ci)),
    min (32 * Real.cos (1 / 2) / 27) (1 / (2 * Cc' ^ 2)), lt_min hcn (by positivity),
    le_max_of_le_left hCn.le, ?_⟩
  intro κ h hκh u hu
  obtain ⟨hp1, hp2⟩ := ne_poles_of_Dout hκh hu
  have hr0 : 0 < rSing u := lt_min hp1 hp2
  have hr3 : 0 ≤ (rSing u)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hr0.le) 3
  by_cases hn1 : ‖u - (aSing : ℂ) * I‖ < 1 / 2
  · obtain ⟨hlo, hup⟩ := weight_near_ia hp1 hn1.le
    rw [← rSing_eq_left hn1] at hlo hup
    have hr1 : 1 ≤ (rSing u)⁻¹ ^ 3 := by
      have : 2 ≤ (rSing u)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hr0, rSing_eq_left hn1]
        linarith
      exact one_le_pow₀ (by linarith)
    rw [max_eq_right hr1]
    constructor
    · calc min (32 * Real.cos (1 / 2) / 27) (1 / (2 * Cc' ^ 2)) * (rSing u)⁻¹ ^ 3
          ≤ 32 * Real.cos (1 / 2) / 27 * (rSing u)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hr3
        _ ≤ mWeight u := hlo
    · calc mWeight u ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * (rSing u)⁻¹ ^ 3 := hup
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr3
  by_cases hn2 : ‖u + (aSing : ℂ) * I‖ < 1 / 2
  · obtain ⟨hlo, hup⟩ := weight_near_neg_ia hp2 hn2.le
    rw [← rSing_eq_right hn2] at hlo hup
    have hr1 : 1 ≤ (rSing u)⁻¹ ^ 3 := by
      have : 2 ≤ (rSing u)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hr0, rSing_eq_right hn2]
        linarith
      exact one_le_pow₀ (by linarith)
    rw [max_eq_right hr1]
    constructor
    · calc min (32 * Real.cos (1 / 2) / 27) (1 / (2 * Cc' ^ 2)) * (rSing u)⁻¹ ^ 3
          ≤ 32 * Real.cos (1 / 2) / 27 * (rSing u)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hr3
        _ ≤ mWeight u := hlo
    · calc mWeight u ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * (rSing u)⁻¹ ^ 3 := hup
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr3
  -- the compact part
  have hn1' : 1 / 2 ≤ ‖u - (aSing : ℂ) * I‖ := not_lt.mp hn1
  have hn2' : 1 / 2 ≤ ‖u + (aSing : ℂ) * I‖ := not_lt.mp hn2
  have hk1 : -ϱ₂ ≤ u.re := hu.2.le
  have hk2 : |u.im| ≤ aSing - u.re := by have := hu.1; linarith
  have huK : u ∈ Kset ϱ₂ := ⟨⟨⟨hk1, hk2⟩, hn1'⟩, hn2'⟩
  have hx : ‖(Complex.cosh u)⁻¹‖ ≤ Ci := hCi u huK
  have hy : ‖Complex.sinh u‖ ≤ Cs := hCs u huK
  have hc : ‖Complex.cosh u‖ ≤ Cc := hCc u huK
  have hcpos : 0 < ‖Complex.cosh u‖ := norm_pos_iff.mpr (cosh_ne_zero_of_Kset huK)
  have hx0 := norm_nonneg ((Complex.cosh u)⁻¹)
  have hy0 := norm_nonneg (Complex.sinh u)
  have hrK : 1 / 2 ≤ rSing u := le_min hn1' hn2'
  have hr2 : max 1 ((rSing u)⁻¹ ^ 3) ≤ 8 := by
    have h1 : (rSing u)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hr0 (by norm_num)]
      linarith
    have h2 : (rSing u)⁻¹ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) h1 3
    exact max_le (by norm_num) (by linarith)
  have hr1 : 1 ≤ max 1 ((rSing u)⁻¹ ^ 3) := le_max_left _ _
  rw [mWeight_eq]
  constructor
  · have h1 : 1 / Cc' ≤ ‖(Complex.cosh u)⁻¹‖ := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hcpos (hc.trans hCcle)
    have h3 : (2 * (1 / Cc')) ^ 2 ≤ (2 * ‖(Complex.cosh u)⁻¹‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : 0 ≤ ‖Complex.sinh u‖ * ‖(Complex.cosh u)⁻¹‖ := by positivity
    have h5 : (2 * (1 / Cc')) ^ 2 = 4 / Cc' ^ 2 := by ring
    have h6 : 1 / (2 * Cc' ^ 2) * 8 = 4 / Cc' ^ 2 := by ring
    calc min (32 * Real.cos (1 / 2) / 27) (1 / (2 * Cc' ^ 2)) * max 1 ((rSing u)⁻¹ ^ 3)
        ≤ 1 / (2 * Cc' ^ 2) * 8 :=
          mul_le_mul (min_le_right _ _) hr2 (le_trans zero_le_one hr1) (by positivity)
      _ ≤ (2 * ‖(Complex.cosh u)⁻¹‖) ^ 2 * (1 + ‖Complex.sinh u‖ * ‖(Complex.cosh u)⁻¹‖) := by
          nlinarith [mul_nonneg (sq_nonneg (2 * ‖(Complex.cosh u)⁻¹‖)) h4]
  · have h1 : (2 * ‖(Complex.cosh u)⁻¹‖) ^ 2 ≤ (2 * Ci) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : 1 + ‖Complex.sinh u‖ * ‖(Complex.cosh u)⁻¹‖ ≤ 1 + Cs * Ci := by
      have := mul_le_mul hy hx hx0 (hy0.trans hy)
      linarith
    calc (2 * ‖(Complex.cosh u)⁻¹‖) ^ 2 * (1 + ‖Complex.sinh u‖ * ‖(Complex.cosh u)⁻¹‖)
        ≤ (2 * Ci) ^ 2 * (1 + Cs * Ci) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ max (16 * (1 / 2 + 2 * Real.cosh (1 / 2))) ((2 * Ci) ^ 2 * (1 + Cs * Ci)) :=
          le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (le_max_of_le_left hCn.le) hr1

/-- **Properties (m1), (m2) of the weight** `m = |ψ₀|²(1 + |tanh u|)` of Section A.7, with
constants `M₁, μ₁` depending only on `ϱ₁, ϱ₂`, in the form of the hypotheses of `lemma_A_3`. -/
theorem weight_m1_m2 {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ M₁ μ₁ : ℝ, 0 < μ₁ ∧ 0 ≤ M₁ ∧ ∀ κ h : ℝ, 0 ≤ κ * h →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight s ≤ M₁ * max 1 ((rSing s)⁻¹ ^ 3)) ∧
      (∀ s : ℂ, s.re ≤ -ϱ₁ → mWeight s ≤ M₁ * Real.exp (2 * s.re)) ∧
      (∀ u ∈ Dout ϱ₂ κ h, μ₁ * max 1 ((rSing u)⁻¹ ^ 3) ≤ mWeight u) ∧
      (∀ u : ℂ, u.re ≤ -ϱ₁ → μ₁ * Real.exp (2 * u.re) ≤ mWeight u) := by
  obtain ⟨M, μ, hμ, hM, hD⟩ := weight_Dout_bounds (ϱ₂ := ϱ₂) (by linarith)
  have hsh : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ1
  obtain ⟨Me, hMe⟩ : ∃ Me : ℝ,
      Me = 16 * (2 + 1 / Real.sinh ϱ₁) / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 := ⟨_, rfl⟩
  have hMe0 : 0 ≤ Me := by
    have : 0 < 1 / Real.sinh ϱ₁ := one_div_pos.mpr hsh
    rw [hMe]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hle : ∀ s : ℂ, s.re ≤ -ϱ₁ → mWeight s ≤ Me * Real.exp (2 * s.re) := by
    intro s hs
    rw [hMe]
    exact weight_le_exp hϱ1 hs
  refine ⟨max M Me, min μ 4, lt_min hμ (by norm_num), le_max_of_le_left hM, ?_⟩
  intro κ h hκh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases hs with hloc | hout
    · have hre : s.re < -ϱ₁ := hloc
      have h2 : Real.exp (2 * s.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc mWeight s ≤ Me * Real.exp (2 * s.re) := hle s hre.le
        _ ≤ Me * 1 := mul_le_mul_of_nonneg_left h2 hMe0
        _ ≤ max M Me * max 1 ((rSing s)⁻¹ ^ 3) :=
          mul_le_mul (le_max_right _ _) (le_max_left _ _) zero_le_one (le_max_of_le_left hM)
    · calc mWeight s ≤ M * max 1 ((rSing s)⁻¹ ^ 3) := (hD κ h hκh s hout).2
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (le_trans zero_le_one (le_max_left _ _))
  · intro s hs
    calc mWeight s ≤ Me * Real.exp (2 * s.re) := hle s hs
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · intro u hu
    calc min μ 4 * max 1 ((rSing u)⁻¹ ^ 3) ≤ μ * max 1 ((rSing u)⁻¹ ^ 3) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (le_trans zero_le_one (le_max_left _ _))
      _ ≤ mWeight u := (hD κ h hκh u hu).1
  · intro u hu
    calc min μ 4 * Real.exp (2 * u.re) ≤ 4 * Real.exp (2 * u.re) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ mWeight u := weight_ge_exp (by linarith)

/-- **Lemma A.3 for the weight of Section A.7**: there is `C₁`, depending only on `ϱ₁, ϱ₂`, such
that for `κ ≥ 1`, `h > 0`, `u ∈ D`, `k ≠ 0`, `t ≥ 0`: `m(u - d_k t) ≤ C₁ m(u) e^{t/(2√2h)}`. -/
theorem lemma_A_3_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ κ h : ℝ, 0 < h → 1 ≤ κ → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ k : ℤ,
      k ≠ 0 → ∀ t : ℝ, 0 ≤ t →
        mWeight (u - rayDir k * t) ≤ C₁ * mWeight u * Real.exp (t / (2 * Real.sqrt 2 * h)) := by
  obtain ⟨M₁, μ₁, hμ, hM, hw⟩ := weight_m1_m2 hϱ1 hϱ
  refine ⟨M₁ / μ₁ * (10 + 2 * Real.sqrt 2 * (27 * (4 * Real.sqrt 2) ^ 3)),
    mul_nonneg (div_nonneg hM hμ.le) (by positivity), ?_⟩
  intro κ h hh hκ u hu k hk t ht
  have hκh : 0 ≤ κ * h := mul_nonneg (by linarith) hh.le
  obtain ⟨h1, h1', h2, h2'⟩ := hw κ h hκh
  exact lemma_A_3 hϱ hh hκ hμ hM h1 h1' h2 h2' hu hk ht

/-- **Lemma A.4, item 1, for the weight of Section A.7**: there is `C_P`, depending only on
`ϱ₁, ϱ₂`, such that if `|f| ≤ S m` along the ray `γ_k(u)`, then
`|G[f]_k(u)| ≤ C_P (h/|k|) m(u) S` for `κ ≥ 1`, `h > 0`, `u ∈ D`, `k ≠ 0`. -/
theorem lemma_A_4_item1_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ κ h : ℝ, 0 < h → 1 ≤ κ → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ k : ℤ,
      k ≠ 0 → ∀ (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
        (∀ t : ℝ, 0 ≤ t → ‖f (u - rayDir k * t)‖ ≤ S * mWeight (u - rayDir k * t)) →
        ‖rayDir k * ∫ t in Ioi (0 : ℝ),
            Complex.exp (-(I * k * rayDir k * t / h)) * f (u - rayDir k * t)‖
          ≤ CP * (h / |(k : ℝ)|) * mWeight u * S := by
  obtain ⟨C₁, hC₁, hA3⟩ := lemma_A_3_weight hϱ1 hϱ
  refine ⟨2 * Real.sqrt 2 * C₁, by positivity, ?_⟩
  intro κ h hh hκ u hu k hk f S hS hf
  have hmu : 0 ≤ mWeight u := by unfold mWeight; positivity
  exact lemma_A_4_item1 hk hh hS hC₁ hmu hf (hA3 κ h hh hκ u hu k hk)


theorem norm_cosh_eq_ia (u : ℂ) : ‖Complex.cosh u‖ = ‖Complex.sinh (u - (aSing : ℂ) * I)‖ := by
  have h := cosh_add_aI (u - (aSing : ℂ) * I)
  rw [sub_add_cancel] at h
  rw [h, norm_mul, Complex.norm_I, one_mul]

theorem norm_sinh_eq_ia (u : ℂ) : ‖Complex.sinh u‖ = ‖Complex.cosh (u - (aSing : ℂ) * I)‖ := by
  have h := sinh_add_aI (u - (aSing : ℂ) * I)
  rw [sub_add_cancel] at h
  rw [h, norm_mul, Complex.norm_I, one_mul]

theorem norm_cosh_eq_neg_ia (u : ℂ) :
    ‖Complex.cosh u‖ = ‖Complex.sinh (u + (aSing : ℂ) * I)‖ := by
  have h := cosh_sub_aI (u + (aSing : ℂ) * I)
  rw [add_sub_cancel_right] at h
  rw [h, norm_neg, norm_mul, Complex.norm_I, one_mul]

theorem norm_sinh_eq_neg_ia (u : ℂ) :
    ‖Complex.sinh u‖ = ‖Complex.cosh (u + (aSing : ℂ) * I)‖ := by
  have h := sinh_sub_aI (u + (aSing : ℂ) * I)
  rw [add_sub_cancel_right] at h
  rw [h, norm_neg, norm_mul, Complex.norm_I, one_mul]

/-- Near a pole: `|tanh u| ≤ 2 cosh(1/2)/|w|`. -/
theorem tanh_near_pole {u w : ℂ} (hw0 : 0 < ‖w‖) (hw : ‖w‖ ≤ 1 / 2)
    (hc : ‖Complex.cosh u‖ = ‖Complex.sinh w‖) (hs : ‖Complex.sinh u‖ = ‖Complex.cosh w‖) :
    ‖Complex.tanh u‖ ≤ 2 * Real.cosh (1 / 2) / ‖w‖ := by
  obtain ⟨hs1, _⟩ := norm_sinh_near hw
  obtain ⟨_, hc2⟩ := norm_cosh_near hw
  have hS : 0 < ‖Complex.sinh w‖ := lt_of_lt_of_le (by positivity) hs1
  rw [Complex.tanh, norm_div, hs, hc, div_le_div_iff₀ hS hw0]
  have h1 := mul_le_mul hc2 (by linarith : ‖w‖ ≤ 2 * ‖Complex.sinh w‖) hw0.le
    (Real.cosh_pos _).le
  linarith

/-- `1 + |tanh u| ≤ 2 + 1/sinh ϱ₁` for `Re u ≤ -ϱ₁ < 0`. -/
theorem tanh_le_of_re_le {ϱ₁ : ℝ} (hϱ : 0 < ϱ₁) {u : ℂ} (hu : u.re ≤ -ϱ₁) :
    1 + ‖Complex.tanh u‖ ≤ 2 + 1 / Real.sinh ϱ₁ := by
  have hu' : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
  have hcsq := norm_cosh_sq u.re u.im
  have hssq := norm_sinh_sq u.re u.im
  rw [← hu'] at hcsq hssq
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sinh (-u.re) := ⟨_, rfl⟩
  have hS0 : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ
  have hSϱ : Real.sinh ϱ₁ ≤ S := by rw [hS]; exact Real.sinh_le_sinh.mpr (by linarith)
  have hSpos : 0 < S := lt_of_lt_of_le hS0 hSϱ
  have hsx : Real.sinh u.re ^ 2 = S ^ 2 := by rw [hS, Real.sinh_neg]; ring
  have hcosh : S ≤ ‖Complex.cosh u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hcsq, hsx]
    nlinarith [sq_nonneg (Real.cos u.im)]
  have hsinh : ‖Complex.sinh u‖ ≤ S + 1 := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [hssq, hsx]
    nlinarith [Real.sin_sq_le_one u.im]
  rw [Complex.tanh, norm_div]
  have h1 : ‖Complex.sinh u‖ / ‖Complex.cosh u‖ ≤ (S + 1) / S :=
    div_le_div₀ (by linarith) hsinh hSpos hcosh
  have h2 : (S + 1) / S = 1 + 1 / S := by rw [add_div, div_self hSpos.ne']
  have h3 : 1 / S ≤ 1 / Real.sinh ϱ₁ := one_div_le_one_div_of_le hS0 hSϱ
  linarith

/-- **Property (m3), second part**: `1 + |tanh u| ≤ C₃/(κh)` on `D = D^loc ∪ D^out` for
`0 < κh ≤ 1`, with `C₃` depending only on `ϱ₁, ϱ₂` (the first part, `r(u) ≥ κh/√2` on `D^out`,
is `norm_sub_pole_ge`). -/
theorem weight_m3 {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ h : ℝ, 0 < κ * h → κ * h ≤ 1 →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 1 + ‖Complex.tanh u‖ ≤ C₃ / (κ * h) := by
  have hK := isCompact_Kset (ϱ₂ := ϱ₂) (by linarith)
  obtain ⟨Ci, hCi⟩ := hK.exists_bound_of_continuousOn (f := fun u => (Complex.cosh u)⁻¹)
    (fun u hu => (Complex.continuous_cosh.continuousAt.inv₀
      (cosh_ne_zero_of_Kset hu)).continuousWithinAt)
  obtain ⟨Cs, hCs⟩ := hK.exists_bound_of_continuousOn Complex.continuous_sinh.continuousOn
  have hsh : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ1
  have hsh' : 0 < 1 / Real.sinh ϱ₁ := one_div_pos.mpr hsh
  have hch0 : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hP3 : 0 < 2 * Real.sqrt 2 * Real.cosh (1 / 2) := by positivity
  have hCabs := abs_nonneg (Cs * Ci)
  refine ⟨(2 + 1 / Real.sinh ϱ₁) + (1 + |Cs * Ci|) + (1 + 2 * Real.sqrt 2 * Real.cosh (1 / 2)),
    by linarith, ?_⟩
  intro κ h hκh hκh1 u hu
  rw [le_div_iff₀ hκh]
  have ht0 := norm_nonneg (Complex.tanh u)
  have key : ∀ w : ℂ, 0 < ‖w‖ → κ * h / Real.sqrt 2 ≤ ‖w‖ →
      ‖Complex.tanh u‖ ≤ 2 * Real.cosh (1 / 2) / ‖w‖ →
      (1 + ‖Complex.tanh u‖) * (κ * h) ≤ 1 + 2 * Real.sqrt 2 * Real.cosh (1 / 2) := by
    intro w hw0 hκw ht
    have htw : ‖Complex.tanh u‖ * ‖w‖ ≤ 2 * Real.cosh (1 / 2) := (le_div_iff₀ hw0).mp ht
    have hκw' : κ * h ≤ Real.sqrt 2 * ‖w‖ := by
      rw [div_le_iff₀ hsq] at hκw
      linarith
    have h1 : ‖Complex.tanh u‖ * (κ * h) ≤ ‖Complex.tanh u‖ * (Real.sqrt 2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left hκw' ht0
    have h2 : Real.sqrt 2 * (‖Complex.tanh u‖ * ‖w‖) ≤ Real.sqrt 2 * (2 * Real.cosh (1 / 2)) :=
      mul_le_mul_of_nonneg_left htw hsq.le
    nlinarith
  rcases hu with hloc | hout
  · have hre : u.re < -ϱ₁ := hloc
    have h1 := tanh_le_of_re_le hϱ1 hre.le
    have h2 : (1 + ‖Complex.tanh u‖) * (κ * h) ≤ 1 + ‖Complex.tanh u‖ :=
      mul_le_of_le_one_right (by linarith) hκh1
    linarith
  · obtain ⟨hp1, hp2⟩ := ne_poles_of_Dout hκh.le hout
    obtain ⟨hd1, hd2⟩ := norm_sub_pole_ge hout
    by_cases hn1 : ‖u - (aSing : ℂ) * I‖ < 1 / 2
    · have ht := tanh_near_pole hp1 hn1.le (norm_cosh_eq_ia u) (norm_sinh_eq_ia u)
      have := key _ hp1 hd1 ht
      linarith
    by_cases hn2 : ‖u + (aSing : ℂ) * I‖ < 1 / 2
    · have ht := tanh_near_pole hp2 hn2.le (norm_cosh_eq_neg_ia u) (norm_sinh_eq_neg_ia u)
      have := key _ hp2 hd2 ht
      linarith
    have hk2 : |u.im| ≤ aSing - u.re := by have := hout.1; linarith
    have huK : u ∈ Kset ϱ₂ := ⟨⟨⟨hout.2.le, hk2⟩, not_lt.mp hn1⟩, not_lt.mp hn2⟩
    have htK : ‖Complex.tanh u‖ ≤ |Cs * Ci| := by
      rw [Complex.tanh, div_eq_mul_inv, norm_mul]
      have hx : ‖(Complex.cosh u)⁻¹‖ ≤ Ci := hCi u huK
      have hy : ‖Complex.sinh u‖ ≤ Cs := hCs u huK
      exact (mul_le_mul hy hx (norm_nonneg _) ((norm_nonneg _).trans hy)).trans (le_abs_self _)
    have h2 : (1 + ‖Complex.tanh u‖) * (κ * h) ≤ 1 + ‖Complex.tanh u‖ :=
      mul_le_of_le_one_right (by linarith) hκh1
    linarith

/-- **Lemma A.4, item 1, the rest, for one coefficient**: if `|G[f]_k(u)| ≤ C_P (h/|k|) m S` and
`|f_k(u)| ≤ m S`, then `|(ik/h) G[f]_k(u)| ≤ C_P m S` and
`|B[f]_k(u)| = |f_k(u) - (ik/h) G[f]_k(u)| ≤ (1 + C_P) m S`; with the weights `e^{|k|σ}` this
gives `‖h^{-1} ∂_θ G[f]‖ ≤ C_P ‖f‖` and `‖B[f]‖ ≤ (1 + C_P)‖f‖`. -/
theorem lemma_A_4_item1_coeff {G F : ℂ} {k : ℤ} {h m S CP : ℝ} (hk : k ≠ 0) (hh : 0 < h)
    (hG : ‖G‖ ≤ CP * (h / |(k : ℝ)|) * m * S) (hF : ‖F‖ ≤ m * S) :
    ‖I * k / h * G‖ ≤ CP * m * S ∧ ‖F - I * k / h * G‖ ≤ (1 + CP) * m * S := by
  have hk0 : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hn : ‖I * k / h * G‖ = |(k : ℝ)| / h * ‖G‖ := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have h1 : ‖I * k / h * G‖ ≤ CP * m * S := by
    rw [hn]
    calc |(k : ℝ)| / h * ‖G‖ ≤ |(k : ℝ)| / h * (CP * (h / |(k : ℝ)|) * m * S) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = CP * m * S := by field_simp
  refine ⟨h1, ?_⟩
  calc ‖F - I * k / h * G‖ ≤ ‖F‖ + ‖I * k / h * G‖ := norm_sub_le _ _
    _ ≤ m * S + CP * m * S := add_le_add hF h1
    _ = (1 + CP) * m * S := by ring

end Separatrix.Dynamics
