module

public import Separatrix.Dynamics.OneAngle
public import Separatrix.Dynamics.FourierTransport
public import Separatrix.Dynamics.Section9
public import Separatrix.Dynamics.Lemma91Step3

/-!
# Lemma 9.1, Steps 3–5, for a function on the straightened segment

In the paper Step 3 applies formula (7.8) to
`X(y, β) = R_φ(iy, 𝔞_y(β))`, `R_φ = e^{ijx} R(u, θ)`, with the complex frequency `ν`. Here the first
angle is removed: `R` satisfies, with `c = ijν`,
`(1 + E) ∂_u R + h^{-1} ∂_θ R + c R = S`, and since `(1 + E) ∂_u τ + h^{-1} ∂_θ τ = 1` for
`τ = u + W` (equation (7.4)), the function `e^{cτ} R` satisfies the same equation without the term
`c R` and with the source `e^{cτ} S`. On the segment
`τ(iy, a(y, b)) = iy + W₀(y) + h (a(y, b) - b)`, because `b = θ - h^{-1}(W - W₀)`. Thus Lemma 7.2 is
used for one angle only, and `ν` enters through the bounded factor `e^{cτ}`, `|cτ| ≤ 1`.

* `tauA`, `YA`, `srcA`, `SA`: `τ`, `Y = e^{cτ} R`, `S` and `S̃ = e^{cτ} S/(1 + E)` at
  `(iy, a(y, b))`.
* `YA_deriv`: `∂_y Y = -i (1 + H₀) h^{-1} ∂_b Y + i S̃`.
* `VarInput`: the properties of `R` used in Steps 3–5: `R` is analytic near the segment,
  `R(iy, θ + π) = -R(iy, θ)`, `|R| ≤ M_R/δ` and `|S| ≤ M_S h^{-2} e^{-2δ/h}` for `|Im θ| < r/2`.
* `hasDerivAt_fcoeff_YA`, `fcoeff_YA_zero`: equations (7.7) and (7.8) for `Y`; `fcoeff_YA_even`:
  only the odd modes occur (Step 3).
* `norm_fcoeff_YA_zero_le`: **Step 4**, estimate (9.7) (the end point is `±(y_* - h)`).
* `lemma_9_1_core`: **Step 5**: `|R(0, θ)| ≤ C₉ L_h` for `|Im θ| < r/8`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `τ(y, b) = iy + W₀(y) + h (a(y, b) - b)`: the value of `u + W` at `(iy, a(y, b))`. -/
def tauA (h : ℝ) (a : ℝ → ℂ → ℂ) (W₀ : ℝ → ℂ) (y : ℝ) (b : ℂ) : ℂ :=
  (y : ℂ) * I + W₀ y + h * (a y b - b)

/-- `Y(y, b) = e^{cτ(y, b)} R(iy, a(y, b))`. -/
def YA (h : ℝ) (a : ℝ → ℂ → ℂ) (W₀ : ℝ → ℂ) (c : ℂ) (R : ℂ × ℂ → ℂ) (y : ℝ) (b : ℂ) : ℂ :=
  cexp (c * tauA h a W₀ y b) * R ((y : ℂ) * I, a y b)

/-- `S(y, θ) = [(1 + E) ∂_u R + h^{-1} ∂_θ R + c R](iy, θ)`. -/
def srcA (g : TrigPoly) (h : ℝ) (z c : ℂ) (R : ℂ × ℂ → ℂ) (y : ℝ) (θ : ℂ) : ℂ :=
  (1 + Ebar (TSol g h) z ((y : ℂ) * I) θ) * partU R ((y : ℂ) * I, θ)
    + (1 / h : ℂ) * partTh R ((y : ℂ) * I, θ) + c * R ((y : ℂ) * I, θ)

/-- `S̃(y, b) = e^{cτ(y, b)} [S/(1 + E)](iy, a(y, b))`. -/
def SA (g : TrigPoly) (h : ℝ) (z : ℂ) (a : ℝ → ℂ → ℂ) (W₀ : ℝ → ℂ) (c : ℂ) (R : ℂ × ℂ → ℂ)
    (y : ℝ) (b : ℂ) : ℂ :=
  cexp (c * tauA h a W₀ y b)
    * (srcA g h z c R y (a y b) / (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)))

/-- **The input of Steps 3–5 of Lemma 9.1** for `R(u, θ)` on the segment `u = iy`, `|y| < y_*`. -/
structure VarInput (g : TrigPoly) (h : ℝ) (z : ℂ) (yS r r' : ℝ) (c : ℂ) (MR MS : ℝ)
    (R : ℂ × ℂ → ℂ) : Prop where
  an : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' → AnalyticAt ℂ R ((y : ℂ) * I, θ)
  anti : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
    R ((y : ℂ) * I, θ + π) = -R ((y : ℂ) * I, θ)
  bound : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' → ‖R ((y : ℂ) * I, θ)‖ ≤ MR / dlt aSing y
  source : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r / 2 →
    ‖srcA g h z c R y θ‖ ≤ MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h))

section

variable {g : TrigPoly} {h : ℝ} {z : ℂ} {yS r r' K : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}

/-- `|c τ| ≤ 1` for `|c| ≤ 1/4`, `r h ≤ 1`. -/
theorem norm_c_mul_tauA_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h)
    (hyS : yS ≤ aSing) (hrh : r * h ≤ 1) {c : ℂ} (hc : ‖c‖ ≤ 1 / 4) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) {b : ℂ} (hb : |b.im| < r) : ‖c * tauA h a W₀ y b‖ ≤ 1 := by
  have h1 := hA.W0_bound y hy
  have h2 := hA.near y hy b hb
  have hyabs : |y| ≤ yS := abs_le.mpr ⟨hy.1, hy.2⟩
  have ha2 : aSing ≤ 2 := by
    have : aSing = π / 2 := rfl
    linarith [Real.pi_le_four]
  have h3 : ‖tauA h a W₀ y b‖ ≤ 4 := by
    unfold tauA
    calc ‖(y : ℂ) * I + W₀ y + h * (a y b - b)‖
        ≤ ‖(y : ℂ) * I‖ + ‖W₀ y‖ + ‖(h : ℂ) * (a y b - b)‖ := norm_add₃_le
      _ ≤ |y| + r / 8 * h + h * (r / 8) := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh]
          gcongr
      _ ≤ 4 := by linarith
  rw [norm_mul]
  calc ‖c‖ * ‖tauA h a W₀ y b‖ ≤ 1 / 4 * 4 :=
        mul_le_mul hc h3 (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- `|e^{cτ}| ≤ e` and `|e^{-cτ}| ≤ e`. -/
theorem norm_cexp_tauA_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h)
    (hyS : yS ≤ aSing) (hrh : r * h ≤ 1) {c : ℂ} (hc : ‖c‖ ≤ 1 / 4) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    ‖cexp (c * tauA h a W₀ y b)‖ ≤ Real.exp 1 ∧
      ‖cexp (-(c * tauA h a W₀ y b))‖ ≤ Real.exp 1 := by
  have h1 := norm_c_mul_tauA_le hA hh hyS hrh hc hy hb
  refine ⟨(Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr h1), ?_⟩
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rwa [norm_neg]

/-- **The transport equation for `Y = e^{cτ} R`**: `∂_y Y = -i (1 + H₀) h^{-1} ∂_b Y + i S̃`, and
`Y(y, ·)` is holomorphic on the strip `|Im b| < r`. -/
theorem YA_deriv (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) {R : ℂ × ℂ → ℂ} {c : ℂ}
    (hRd : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' → DifferentiableAt ℂ R ((y : ℂ) * I, θ))
    {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    HasDerivAt (fun y' : ℝ => YA h a W₀ c R y' b)
      (-I * (1 + H₀ y) * (1 / h : ℂ) * deriv (YA h a W₀ c R y) b
        + I * SA g h z a W₀ c R y b) y ∧
    DifferentiableAt ℂ (YA h a W₀ c R y) b := by
  obtain ⟨Xy, Xb, hXy, hXb, heq⟩ := hA.transport R
    (fun y θ => srcA g h z c R y θ - c * R ((y : ℂ) * I, θ))
    (fun y hy θ hθ => ⟨hRd y hy θ hθ, by unfold srcA; ring⟩) y hy b hb
  obtain ⟨ay, ab, hay, hab, heqa⟩ := hA.transport (fun p => p.2) (fun _ _ => (1 / h : ℂ))
    (fun y _ θ _ => ⟨differentiableAt_snd, by
      have h1 : fderiv ℂ (fun p : ℂ × ℂ => p.2) ((y : ℂ) * I, θ) = ContinuousLinearMap.snd ℂ ℂ ℂ :=
        fderiv_snd
      unfold partU partTh
      rw [h1]
      simp⟩) y hy b hb
  -- the derivatives of `τ`
  have hτy : HasDerivAt (fun y' : ℝ => tauA h a W₀ y' b) (I + I * H₀ y + h * ay) y := by
    have h1 : HasDerivAt (fun y' : ℝ => (y' : ℂ) * I) (1 * I) y :=
      ((hasDerivAt_id y).ofReal_comp).mul_const I
    have h2 := (h1.add (hA.W0_deriv y hy)).add ((hay.sub_const b).const_mul (h : ℂ))
    rw [one_mul] at h2
    exact h2
  have hτb : HasDerivAt (tauA h a W₀ y) (h * (ab - 1)) b := by
    have h1 : HasDerivAt (fun b' : ℂ => a y b' - b') (ab - 1) b := hab.sub (hasDerivAt_id b)
    have h2 := (h1.const_mul (h : ℂ)).const_add ((y : ℂ) * I + W₀ y)
    exact h2
  have hYy := ((hτy.const_mul c).cexp).mul hXy
  have hYb : HasDerivAt (YA h a W₀ c R y)
      (cexp (c * tauA h a W₀ y b) * (c * (h * (ab - 1))) * R ((y : ℂ) * I, a y b)
        + cexp (c * tauA h a W₀ y b) * Xb) b := ((hτb.const_mul c).cexp).mul hXb
  refine ⟨?_, hYb.differentiableAt⟩
  rw [hYb.deriv]
  have hhi : (h : ℂ) * (1 / h : ℂ) = 1 :=
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hh.ne')
  have hI : I * I = -1 := I_mul_I
  have hXy' : Xy = I * ((srcA g h z c R y (a y b) - c * R ((y : ℂ) * I, a y b))
      / (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)) - (1 + H₀ y) * ((1 / h : ℂ) * Xb)) := by
    linear_combination I * heq + Xy * hI
  have hay' : ay = I * ((1 / h : ℂ) / (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b))
      - (1 + H₀ y) * ((1 / h : ℂ) * ab)) := by
    linear_combination I * heqa + ay * hI
  refine hYy.congr_deriv ?_
  unfold SA
  rw [hXy', hay']
  linear_combination (cexp (c * tauA h a W₀ y b) * c * R ((y : ℂ) * I, a y b) * I
    * (1 / (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)) - (1 + H₀ y))) * hhi

variable {c : ℂ} {MR MS : ℝ} {R : ℂ × ℂ → ℂ}

/-- `Y(y, b + π) = -Y(y, b)` for a background of period `π`. -/
theorem YA_anti (hA : OneAngle g h z yS r r' K a W₀ H₀) (hg2 : g.PeriodN 2)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ}
    (hb : |b.im| < r) : YA h a W₀ c R y (b + π) = -YA h a W₀ c R y b := by
  have hyI := Ioo_subset_Icc_self hy
  have h1 := hA.shift 2 two_pos hg2 y hyI b hb
  have e : 2 * (π : ℂ) / ((2 : ℕ) : ℂ) = π := by
    push_cast
    ring
  rw [e] at h1
  unfold YA tauA
  rw [h1, hV.anti y hy _ (hA.mem y hyI b hb)]
  have e2 : (y : ℂ) * I + W₀ y + h * (a y b + π - (b + π))
      = (y : ℂ) * I + W₀ y + h * (a y b - b) := by ring
  rw [e2]
  ring

/-- `Y(y, b + 2π) = Y(y, b)`. -/
theorem YA_per (hA : OneAngle g h z yS r r' K a W₀ H₀) (hg2 : g.PeriodN 2)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ}
    (hb : |b.im| < r) : YA h a W₀ c R y (b + 2 * π) = YA h a W₀ c R y b := by
  have e : b + 2 * (π : ℂ) = (b + π) + π := by ring
  have him : |(b + π).im| < r := by simpa using hb
  rw [e, YA_anti hA hg2 hV hy him, YA_anti hA hg2 hV hy hb, neg_neg]

/-- `|Y(y, b)| ≤ e M_R/δ(y)`. -/
theorem norm_YA_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) (hyS : yS < aSing)
    (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4) (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ}
    (hy : y ∈ Ioo (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    ‖YA h a W₀ c R y b‖ ≤ Real.exp 1 * (MR / dlt aSing y) := by
  have hyI := Ioo_subset_Icc_self hy
  unfold YA
  rw [norm_mul]
  exact mul_le_mul (norm_cexp_tauA_le hA hh hyS.le hrh hc hyI hb).1
    (hV.bound y hy _ (hA.mem y hyI b hb)) (norm_nonneg _) (Real.exp_pos _).le

/-- `S̃(y, ·)` is holomorphic on the strip `|Im b| < r`. -/
theorem SA_holo (hA : OneAngle g h z yS r r' K a W₀ H₀)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) :
    DifferentiableOn ℂ (SA g h z a W₀ c R y) {b : ℂ | |b.im| < r} := by
  intro b hb
  have hyI := Ioo_subset_Icc_self hy
  have hθ := hA.mem y hyI b hb
  have hab : DifferentiableAt ℂ (a y) b :=
    (hA.holo y hyI).differentiableAt ((isOpen_imStrip r).mem_nhds hb)
  have hin : DifferentiableAt ℂ (fun t : ℂ => (((y : ℂ) * I, t) : ℂ × ℂ)) (a y b) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hE : DifferentiableAt ℂ (Ebar (TSol g h) z ((y : ℂ) * I)) (a y b) :=
    (hA.E_holo y hyI).differentiableAt ((isOpen_imStrip r').mem_nhds hθ)
  have hR := hV.an y hy _ hθ
  have hU : DifferentiableAt ℂ (fun t : ℂ => partU R ((y : ℂ) * I, t)) (a y b) :=
    DifferentiableAt.comp (g := partU R) (f := fun t : ℂ => (((y : ℂ) * I, t) : ℂ × ℂ)) (a y b)
      (hR.fderiv.differentiableAt.clm_apply (differentiableAt_const _)) hin
  have hTh : DifferentiableAt ℂ (fun t : ℂ => partTh R ((y : ℂ) * I, t)) (a y b) :=
    DifferentiableAt.comp (g := partTh R) (f := fun t : ℂ => (((y : ℂ) * I, t) : ℂ × ℂ)) (a y b)
      (hR.fderiv.differentiableAt.clm_apply (differentiableAt_const _)) hin
  have hR' : DifferentiableAt ℂ (fun t : ℂ => R ((y : ℂ) * I, t)) (a y b) :=
    DifferentiableAt.comp (g := R) (f := fun t : ℂ => (((y : ℂ) * I, t) : ℂ × ℂ)) (a y b)
      hR.differentiableAt hin
  have hsrc : DifferentiableAt ℂ (srcA g h z c R y) (a y b) :=
    (((hE.const_add 1).mul hU).add (hTh.const_mul _)).add (hR'.const_mul c)
  have h1E : 1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b) ≠ 0 := by
    intro h0
    have h1 := hA.E_bound y hyI _ hθ
    have h2 : Ebar (TSol g h) z ((y : ℂ) * I) (a y b) = -1 := by linear_combination h0
    rw [h2, norm_neg, norm_one] at h1
    norm_num at h1
  have hq : DifferentiableAt ℂ (fun t : ℂ => srcA g h z c R y t
      / (1 + Ebar (TSol g h) z ((y : ℂ) * I) t)) (a y b) := hsrc.div (hE.const_add 1) h1E
  have hq' : DifferentiableAt ℂ (fun t : ℂ => srcA g h z c R y (a y t)
      / (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y t))) b :=
    DifferentiableAt.comp (g := fun t : ℂ => srcA g h z c R y t
      / (1 + Ebar (TSol g h) z ((y : ℂ) * I) t)) (f := a y) b hq hab
  have hτ : DifferentiableAt ℂ (tauA h a W₀ y) b :=
    ((hab.sub differentiableAt_id).const_mul (h : ℂ)).const_add _
  exact ((hτ.const_mul c).cexp.mul hq').differentiableWithinAt

/-- `S̃(y, b + 2π) = S̃(y, b)` (from the transport equation and the periodicity of `Y`). -/
theorem SA_per (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) (hg2 : g.PeriodN 2)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ}
    (hb : |b.im| < r) : SA g h z a W₀ c R y (b + 2 * π) = SA g h z a W₀ c R y b := by
  have hRd : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ R ((y : ℂ) * I, θ) := fun y hy θ hθ => (hV.an y hy θ hθ).differentiableAt
  have hb' : |(b + 2 * (π : ℂ)).im| < r := by simpa using hb
  have h1 := (YA_deriv (c := c) hA hh hRd hy hb).1
  have h2 := (YA_deriv (c := c) hA hh hRd hy hb').1
  have hev : (fun y' : ℝ => YA h a W₀ c R y' b)
      =ᶠ[𝓝 y] fun y' : ℝ => YA h a W₀ c R y' (b + 2 * π) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
    exact (YA_per hA hg2 hV hy' hb).symm
  have h3 := h1.unique (h2.congr_of_eventuallyEq hev)
  rw [deriv_add_two_pi_strip (fun w hw => YA_per hA hg2 hV hy hw) hb] at h3
  have h4 := add_left_cancel h3
  exact (mul_left_cancel₀ I_ne_zero h4).symm

/-- `|S̃(y, b)| ≤ 2e M_S h^{-2} e^{-2δ(y)/h}` for `|Im b| < r/3`. -/
theorem norm_SA_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) (hyS : yS < aSing)
    (hr : 0 < r) (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ}
    (hb : |b.im| < r / 3) :
    ‖SA g h z a W₀ c R y b‖
      ≤ 2 * Real.exp 1 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h))) := by
  have hyI := Ioo_subset_Icc_self hy
  have hb' : |b.im| < r := by linarith
  have hθ := hA.mem y hyI b hb'
  have h1 := hA.near y hyI b hb'
  have h2 : |(a y b).im| < r / 2 := by
    have h3 : |(a y b - b).im| ≤ r / 8 := (Complex.abs_im_le_norm _).trans h1
    rw [Complex.sub_im] at h3
    have h4 := abs_sub_abs_le_abs_sub (a y b).im b.im
    linarith
  have h5 := hV.source y hy _ h2
  have h6 := hA.E_bound y hyI _ hθ
  have h7 : 1 / 2 ≤ ‖1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)‖ := by
    have h8 := norm_sub_le (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b))
      (Ebar (TSol g h) z ((y : ℂ) * I) (a y b))
    rw [add_sub_cancel_right, norm_one] at h8
    linarith
  unfold SA
  rw [norm_mul, norm_div]
  have h9 : ‖srcA g h z c R y (a y b)‖ / ‖1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b)‖
      ≤ 2 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h))) := by
    rw [div_le_iff₀ (by linarith)]
    have h10 := (norm_nonneg _).trans h5
    nlinarith
  calc _ ≤ Real.exp 1 * (2 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h)))) :=
        mul_le_mul (norm_cexp_tauA_le hA hh hyS.le hrh hc hyI hb').1 h9 (by positivity)
          (Real.exp_pos _).le
    _ = 2 * Real.exp 1 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h))) := by ring

end

/-! ## The Fourier coefficients of `Y` -/

section

variable {g : TrigPoly} {h : ℝ} {z : ℂ} {yS r r' K : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
  {c : ℂ} {MR MS : ℝ} {R : ℂ × ℂ → ℂ}

/-- `|c_n(Y(y, ·))| ≤ e M_R/δ(y) e^{-r|n|}`. -/
theorem norm_fcoeff_YA_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) (hyS : yS < aSing)
    (hr : 0 < r) (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) (n : ℤ) :
    ‖fcoeff (YA h a W₀ c R y) n‖
      ≤ Real.exp 1 * (MR / dlt aSing y) * Real.exp (-(r * |(n : ℝ)|)) := by
  have hRd : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ R ((y : ℂ) * I, θ) := fun y hy θ hθ => (hV.an y hy θ hθ).differentiableAt
  exact norm_fcoeff_le_strip hr
    (fun b hb => (YA_deriv (c := c) hA hh hRd hy hb).2.differentiableWithinAt)
    (fun b hb => YA_per hA hg2 hV hy hb)
    (fun b hb => norm_YA_le hA hh hyS hrh hc hV hy hb) n

/-- `|c_n(S̃(y, ·))| ≤ 2e M_S h^{-2} e^{-2δ(y)/h} e^{-r|n|/3}`. -/
theorem norm_fcoeff_SA_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) (hyS : yS < aSing)
    (hr : 0 < r) (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) (n : ℤ) :
    ‖fcoeff (SA g h z a W₀ c R y) n‖
      ≤ 2 * Real.exp 1 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h)))
        * Real.exp (-(r / 3 * |(n : ℝ)|)) := by
  have h3 : ∀ b : ℂ, |b.im| < r / 3 → |b.im| < r := fun b hb => by linarith
  exact norm_fcoeff_le_strip (by linarith)
    ((SA_holo hA hV hy).mono fun b hb => h3 b hb)
    (fun b hb => SA_per hA hh hg2 hV hy (h3 b hb))
    (fun b hb => norm_SA_le hA hh hyS hr hrh hc hV hy hb) n

/-- `c_n(Y(y, ·)) = 0` for even `n`. -/
theorem fcoeff_YA_even (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) (hr : 0 < r)
    (hg2 : g.PeriodN 2) (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ}
    (hy : y ∈ Ioo (-yS) yS) {n : ℤ} (hn : Even n) : fcoeff (YA h a W₀ c R y) n = 0 := by
  have hRd : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ R ((y : ℂ) * I, θ) := fun y hy θ hθ => (hV.an y hy θ hθ).differentiableAt
  have hreal : ∀ x : ℝ, |((x : ℝ) : ℂ).im| < r := fun x => by simpa using hr
  have hcont : Continuous fun x : ℝ => YA h a W₀ c R y x :=
    ContinuousOn.comp_continuous (s := {b : ℂ | |b.im| < r})
      (fun b hb => (YA_deriv (c := c) hA hh hRd hy hb).2.continuousAt.continuousWithinAt)
      continuous_ofReal hreal
  unfold fcoeff
  rw [integral_antiperiodic_even hcont (fun x => by
    push_cast
    exact YA_anti hA hg2 hV hy (hreal x)) hn, mul_zero]

/-- **Equation (7.7) for `Y`**: `Y_n' = (n/h)(1 - i W₀') Y_n + i S̃_n`, `W₀' = i H₀`. -/
theorem hasDerivAt_fcoeff_YA (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h)
    (hyS : yS < aSing) (hr : 0 < r) (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2)
    (hMR : 0 ≤ MR) (hMS : 0 ≤ MS) (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ}
    (hy : y ∈ Ioo (-yS) yS) (n : ℤ) :
    HasDerivAt (fun y => fcoeff (YA h a W₀ c R y) n)
      (((n / h : ℝ) : ℂ) * (1 - I * (I * H₀ y)) * fcoeff (YA h a W₀ c R y) n
        + I * fcoeff (SA g h z a W₀ c R y) n) y := by
  have hRd : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ R ((y : ℂ) * I, θ) := fun y hy θ hθ => (hV.an y hy θ hθ).differentiableAt
  obtain ⟨B, hB⟩ := hA.H0_bdd
  have hreal : ∀ x : ℝ, |((x : ℝ) : ℂ).im| < r := fun x => by simpa using hr
  have hreal3 : ∀ x : ℝ, |((x : ℝ) : ℂ).im| < r / 3 := fun x => by
    simpa using (by linarith : 0 < r / 3)
  have hδ : ∀ y ∈ Ioo (-yS) yS, aSing - yS ≤ dlt aSing y := fun y hy => by
    unfold dlt
    have := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    linarith
  have key := hasDerivAt_fcoeff_transport_source (F := YA h a W₀ c R)
    (c := fun y => -I * (1 + H₀ y) * (1 / h : ℂ)) (s := fun y b => I * SA g h z a W₀ c R y b)
    (M := Real.exp 1 * (MR / (aSing - yS))) (Mc := (1 + B) * (1 / h))
    (Ms := 2 * Real.exp 1 * (MS / h ^ 2)) hr
    (fun y hy b hb => (YA_deriv (c := c) hA hh hRd hy hb).2.differentiableWithinAt)
    (fun y hy => by
      have h1 := YA_per hA hg2 hV hy (b := 0) (by simpa using hr)
      have e : ((2 * π : ℝ) : ℂ) = 0 + 2 * (π : ℂ) := by push_cast; ring
      rw [e, h1, Complex.ofReal_zero])
    (fun y hy b hb => (norm_YA_le hA hh hyS hrh hc hV hy hb).trans (by
      have h1 : 0 < aSing - yS := by linarith
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hMR h1 (hδ y hy))
        (Real.exp_pos _).le))
    (fun y hy => by
      have h1 := hB y (Ioo_subset_Icc_self hy)
      have h2 : ‖(1 / h : ℂ)‖ = 1 / h := by
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, h2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith))
    (fun y hy => continuous_const.mul (ContinuousOn.comp_continuous
      (s := {b : ℂ | |b.im| < r}) (SA_holo hA hV hy).continuousOn continuous_ofReal hreal))
    (fun y hy x => by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_SA_le hA hh hyS hr hrh hc hV hy (hreal3 x)).trans ?_
      have h1 : 0 ≤ dlt aSing y := by linarith [hδ y hy]
      have h2 : Real.exp (-(2 * dlt aSing y / h)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ 2 * dlt aSing y / h := by positivity
          linarith)
      have h3 : 0 ≤ MS / h ^ 2 := by positivity
      calc 2 * Real.exp 1 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing y / h)))
          ≤ 2 * Real.exp 1 * (MS / h ^ 2 * 1) := by gcongr
        _ = 2 * Real.exp 1 * (MS / h ^ 2) := by ring)
    (fun y hy x => (YA_deriv (c := c) hA hh hRd hy (hreal x)).1) hy n
  convert key using 1
  rw [fcoeff_const_mul]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **Formula (7.8) for `Y`** with an end point inside the interval. -/
theorem fcoeff_YA_zero (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h)
    (hyS : yS < aSing) (hr : 0 < r) (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2)
    (hMR : 0 ≤ MR) (hMS : 0 ≤ MS) (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ}
    (hy : y ∈ Ioo (-yS) yS) (n : ℤ) :
    fcoeff (YA h a W₀ c R 0) n
      = fcoeff (YA h a W₀ c R y) n * cexp (-(((n / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)))
        - I * ∫ v in (0)..y, cexp (-(((n / h : ℝ) : ℂ) * ((v : ℂ) - I * W₀ v)))
            * fcoeff (SA g h z a W₀ c R v) n := by
  have h0 : (0 : ℝ) ∈ Ioo (-yS) yS := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hsub : Set.uIcc 0 y ⊆ Ioo (-yS) yS := ordConnected_Ioo.uIcc_subset h0 hy
  refine xk_transport_of_bound (X := fun y => fcoeff (YA h a W₀ c R y) n) (W := W₀)
    (S := fun y => fcoeff (SA g h z a W₀ c R y) n) (W' := fun v => I * H₀ v)
    (Ms := 2 * Real.exp 1 * (MS / h ^ 2)) hA.W0_zero
    (fun v hv => hasDerivAt_fcoeff_YA hA hh hyS hr hrh hc hg2 hMR hMS hV (hsub hv) n)
    (fun v hv => hA.W0_deriv v (hsub hv)) (fun v hv => ?_)
  refine (norm_fcoeff_SA_le hA hh hyS hr hrh hc hg2 hV (hsub hv) n).trans ?_
  have h1 : 0 ≤ dlt aSing v := by
    unfold dlt
    have := abs_le.mpr ⟨(hsub hv).1.le, (hsub hv).2.le⟩
    linarith
  have h2 : Real.exp (-(2 * dlt aSing v / h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 2 * dlt aSing v / h := by positivity
      linarith)
  have h3 : Real.exp (-(r / 3 * |(n : ℝ)|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ r / 3 * |(n : ℝ)| := by positivity
      linarith)
  have h4 : 0 ≤ MS / h ^ 2 := by positivity
  calc 2 * Real.exp 1 * (MS / h ^ 2 * Real.exp (-(2 * dlt aSing v / h)))
        * Real.exp (-(r / 3 * |(n : ℝ)|))
      ≤ 2 * Real.exp 1 * (MS / h ^ 2 * 1) * 1 := by gcongr
    _ = 2 * Real.exp 1 * (MS / h ^ 2) := by ring

/-- The transport factor: `|e^{-(n/h)(y - iW₀(y))}| ≤ e^{-|n||y|/h + r|n|/8}` when `n y = |n||y|`
(Step 3 of the proof of Lemma 9.1). -/
theorem norm_transport_factor_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) {n : ℤ} (hny : (n : ℝ) * y = |(n : ℝ)| * |y|) :
    ‖cexp (-(((n / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)))‖
      ≤ Real.exp (-(|(n : ℝ)| * (|y| / h)) + r * |(n : ℝ)| / 8) := by
  refine (norm_exp_transport_le _ _ y).trans (Real.exp_le_exp.mpr ?_)
  rw [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh]
  have h1 := hA.W0_bound y hy
  have h2 : |(n : ℝ)| / h * ‖W₀ y‖ ≤ |(n : ℝ)| / h * (r / 8 * h) := by gcongr
  have h3 : |(n : ℝ)| / h * (r / 8 * h) = r * |(n : ℝ)| / 8 := by field_simp
  have h4 : (n : ℝ) / h * y = |(n : ℝ)| * (|y| / h) := by
    rw [div_mul_eq_mul_div, hny, mul_div_assoc]
  rw [h4]
  linarith

/-- The integrand of (7.8): for `n y = |n||y|`,
`|e^{-(n/h)(y - iW₀)} S̃_n(y)| ≤ 2e M_S e^{-5r|n|/24} h^{-2} e^{-2a/h} e^{(2 - |n|)|y|/h}`. -/
theorem norm_transport_integrand_le (hA : OneAngle g h z yS r r' K a W₀ H₀) (hh : 0 < h)
    (hyS : yS < aSing) (hr : 0 < r) (hrh : r * h ≤ 1) (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2)
    (hV : VarInput g h z yS r r' c MR MS R) {y : ℝ} (hy : y ∈ Ioo (-yS) yS)
    {n : ℤ} (hny : (n : ℝ) * y = |(n : ℝ)| * |y|) :
    ‖cexp (-(((n / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y))) * fcoeff (SA g h z a W₀ c R y) n‖
      ≤ 2 * Real.exp 1 * MS * Real.exp (-(5 / 24 * r * |(n : ℝ)|))
        * (1 / h ^ 2 * Real.exp (-(2 * aSing / h)) * Real.exp ((2 - |(n : ℝ)|) * |y| / h)) := by
  rw [norm_mul]
  have h1 := norm_transport_factor_le hA hh (Ioo_subset_Icc_self hy) hny
  have h2 := norm_fcoeff_SA_le hA hh hyS hr hrh hc hg2 hV hy n
  refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
  have e : ∀ A B D E F G : ℝ, A + B + D = E + F + G →
      Real.exp A * (2 * Real.exp 1 * (MS / h ^ 2 * Real.exp B) * Real.exp D)
        = 2 * Real.exp 1 * MS * Real.exp E * (1 / h ^ 2 * Real.exp F * Real.exp G) := by
    intro A B D E F G hs
    have h3 : Real.exp A * Real.exp B * Real.exp D = Real.exp E * Real.exp F * Real.exp G := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hs]
    calc Real.exp A * (2 * Real.exp 1 * (MS / h ^ 2 * Real.exp B) * Real.exp D)
        = 2 * Real.exp 1 * MS / h ^ 2 * (Real.exp A * Real.exp B * Real.exp D) := by ring
      _ = 2 * Real.exp 1 * MS / h ^ 2 * (Real.exp E * Real.exp F * Real.exp G) := by rw [h3]
      _ = _ := by ring
  apply e
  unfold dlt
  field_simp
  ring

end

/-! ## Steps 4 and 5 -/

section

variable {g : TrigPoly} {h : ℝ} {z : ℂ} {r r' K κ₀ : ℝ} {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
  {c : ℂ} {MR MS : ℝ} {R : ℂ × ℂ → ℂ}

/-- **Step 4 of Lemma 9.1 for one odd mode**, `y_* = a - κ₀ h`: formula (7.8) with the end point
`y = ±(y_* - h)`, the sign of `n`, gives estimate (9.7) with `κ₀ + 1` in place of `κ₀`:
`|Y_n(0)| ≤ (C'/h) e^{-5r|n|/24} (e^{-|n|(a/h - κ₀ - 1)} + e^{-a/h})`,
`C' = 2C²/(κ₀ + 1) + C`, `C = 1 + e M_R + 2e M_S`. -/
theorem norm_fcoeff_YA_zero_le (hA : OneAngle g h z (aSing - κ₀ * h) r r' K a W₀ H₀)
    (hh : 0 < h) (hκ : 0 < κ₀) (hκh : (κ₀ + 1) * h ≤ aSing) (hr : 0 < r) (hrh : r * h ≤ 1)
    (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2) (hMR : 0 ≤ MR) (hMS : 0 ≤ MS)
    (hV : VarInput g h z (aSing - κ₀ * h) r r' c MR MS R) (n : ℤ) :
    ‖fcoeff (YA h a W₀ c R 0) n‖
      ≤ (2 * (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS) ^ 2 / (κ₀ + 1)
          + (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS)) / h
        * Real.exp (-(5 / 24 * r * |(n : ℝ)|))
        * (Real.exp (-(|(n : ℝ)| * (aSing / h - (κ₀ + 1)))) + Real.exp (-(aSing / h))) := by
  have hκh0 : 0 < κ₀ * h := mul_pos hκ hh
  have hκh1 : κ₀ * h + h ≤ aSing := by linarith
  have hyS : aSing - κ₀ * h < aSing := by linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have heR : 0 ≤ Real.exp 1 * MR := mul_nonneg he.le hMR
  have heS : 0 ≤ Real.exp 1 * MS := mul_nonneg he.le hMS
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCR : Real.exp 1 * MR ≤ 2 * C := by linarith
  have hCS : 2 * Real.exp 1 * MS ≤ C := by linarith
  rw [← hC]
  have h00 : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) :=
    ⟨by linarith, by linarith⟩
  by_cases hev : Even n
  · rw [fcoeff_YA_even hA hh hr hg2 hV h00 hev, norm_zero]
    positivity
  -- `m = |n|` is odd
  have hm : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hodd : Odd n.natAbs := by
    rw [Int.natAbs_odd]
    exact Int.not_even_iff_odd.mp hev
  have hm13 : n.natAbs = 1 ∨ 3 ≤ n.natAbs := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0
    apply hev
    have : n = 0 := by exact_mod_cast h0
    rw [this]
    exact Even.zero
  -- the end point `y = s (a - (κ₀ + 1) h)`, `s = ±1` the sign of `n`
  obtain ⟨s, hs1, hsn⟩ : ∃ s : ℝ, |s| = 1 ∧ (n : ℝ) * s = |(n : ℝ)| := by
    rcases lt_or_gt_of_ne hn0 with h1 | h1
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h1]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos h1]; ring⟩
  have hy₁0 : 0 ≤ aSing - (κ₀ + 1) * h := by linarith
  have hsv : ∀ v ∈ Set.Icc (0 : ℝ) (aSing - (κ₀ + 1) * h),
      s * v ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) ∧ |s * v| = v ∧
        (n : ℝ) * (s * v) = |(n : ℝ)| * |s * v| := by
    intro v hv
    have h1 : |s * v| = v := by rw [abs_mul, hs1, one_mul, abs_of_nonneg hv.1]
    have h2 : |s * v| < aSing - κ₀ * h := by
      rw [h1]
      linarith [hv.2]
    refine ⟨⟨(abs_lt.mp h2).1, (abs_lt.mp h2).2⟩, h1, ?_⟩
    rw [h1, ← mul_assoc, hsn]
  obtain ⟨hyI, hyabs, hny⟩ := hsv (aSing - (κ₀ + 1) * h) ⟨hy₁0, le_rfl⟩
  have h78 := fcoeff_YA_zero hA hh hyS hr hrh hc hg2 hMR hMS hV hyI n
  -- the change of variables `v ↦ s v` in the integral
  have hsubst : ∀ f : ℝ → ℂ, ∫ v in (0 : ℝ)..(s * (aSing - (κ₀ + 1) * h)), f v
      = ∫ v in (0 : ℝ)..(aSing - (κ₀ + 1) * h), (s : ℂ) * f (s * v) := by
    intro f
    have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0)
      (b := aSing - (κ₀ + 1) * h) f s
    rw [mul_zero] at h1
    rw [← h1, intervalIntegral.integral_const_mul, Complex.real_smul]
  rw [hsubst] at h78
  have hmain := lemma_9_1_step4 (a := aSing) (κ₀ := κ₀ + 1) (ρ₂ := r) (C := C) (n := n.natAbs)
    hh (by linarith) hκh hC0 hr hm13 h78 ?_ ?_ ?_
  · rw [hm] at hmain
    exact hmain
  · -- the boundary value
    refine (norm_fcoeff_YA_le hA hh hyS hr hrh hc hg2 hV hyI n).trans ?_
    have hd : dlt aSing (s * (aSing - (κ₀ + 1) * h)) = (κ₀ + 1) * h := by
      unfold dlt
      rw [hyabs]
      ring
    rw [hd, hm, mul_comm (Real.exp (-(r * |(n : ℝ)|)))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hCR (by positivity)
  · -- the transport factor
    refine (norm_transport_factor_le hA hh (Ioo_subset_Icc_self hyI) hny).trans ?_
    rw [hyabs, hm, Real.exp_add]
    have h1 := mul_nonneg (Real.exp_pos (-(|(n : ℝ)| * ((aSing - (κ₀ + 1) * h) / h)))).le
      (Real.exp_pos (r * |(n : ℝ)| / 8)).le
    calc Real.exp (-(|(n : ℝ)| * ((aSing - (κ₀ + 1) * h) / h))) * Real.exp (r * |(n : ℝ)| / 8)
        ≤ C * (Real.exp (-(|(n : ℝ)| * ((aSing - (κ₀ + 1) * h) / h)))
          * Real.exp (r * |(n : ℝ)| / 8)) := le_mul_of_one_le_left h1 hC1
      _ = _ := by ring
  · -- the integrand
    intro v hv
    obtain ⟨hvI, hvabs, hnv⟩ := hsv v hv
    have hsn1 : ‖(s : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, hs1]
    rw [norm_mul, hsn1, one_mul]
    refine (norm_transport_integrand_le hA hh hyS hr hrh hc hg2 hV hvI hnv).trans ?_
    rw [hvabs, hm]
    gcongr

/-- **Steps 3–5 of Lemma 9.1**: for `R` with the properties `VarInput` on the straightened
segment, `|R(0, θ)| ≤ C₉ L_h` for `|Im θ| < r/8`, `L_h = h^{-1} e^{-a/h}`. -/
theorem lemma_9_1_core (hA : OneAngle g h z (aSing - κ₀ * h) r r' K a W₀ H₀)
    (hh : 0 < h) (hκ : 0 < κ₀) (hκh : (κ₀ + 1) * h ≤ aSing) (hr : 0 < r) (hrh : r * h ≤ 1)
    (hc : ‖c‖ ≤ 1 / 4) (hg2 : g.PeriodN 2) (hMR : 0 ≤ MR) (hMS : 0 ≤ MS)
    (hV : VarInput g h z (aSing - κ₀ * h) r r' c MR MS R) {θ : ℂ} (hθ : |θ.im| < r / 8) :
    ‖R (0, θ)‖
      ≤ Real.exp 1 * ((2 * (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS) ^ 2 / (κ₀ + 1)
          + (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS))
        * (Real.exp (κ₀ + 1) + 1) * cConst1 (r / 24) * (h⁻¹ * Real.exp (-(aSing / h)))) := by
  have hκh0 : 0 < κ₀ * h := mul_pos hκ hh
  have hκh1 : κ₀ * h + h ≤ aSing := by linarith
  have hyS : aSing - κ₀ * h < aSing := by linarith
  have h00 : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨b, hbθ, hab⟩ := hA.surj0 θ hθ
  have hbim : |b.im| ≤ r / 6 := by
    have h1 : |(b - θ).im| ≤ r / 24 := (Complex.abs_im_le_norm _).trans hbθ
    rw [Complex.sub_im] at h1
    have h2 := abs_sub_abs_le_abs_sub b.im θ.im
    linarith
  have hb : |b.im| < r := by linarith
  -- `R(0, θ) = e^{-cτ} Y(0, b)`
  have hR : R (0, θ) = cexp (-(c * tauA h a W₀ 0 b)) * YA h a W₀ c R 0 b := by
    unfold YA
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, hab,
      Complex.ofReal_zero, zero_mul]
  -- the Fourier series of `Y(0, ·)` at `b`
  have hRd : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ R ((y : ℂ) * I, θ) := fun y hy θ hθ => (hV.an y hy θ hθ).differentiableAt
  have hser := eq_tsum_fcoeff_strip (F := YA h a W₀ c R 0) (σ' := r / 2) hr
    (fun b hb => (YA_deriv (c := c) hA hh hRd h00 hb).2.differentiableWithinAt)
    (fun b hb => YA_per hA hg2 hV h00 hb)
    (fun b hb => norm_YA_le hA hh hyS hrh hc hV h00 hb) (by linarith) (by linarith)
    (θ := b) (by linarith)
  have hser' : YA h a W₀ c R 0 b = ∑' n : ℤ, fcoeff (YA h a W₀ c R 0) n * cexp (I * n * b) := by
    rw [hser]
    refine tsum_congr fun n => ?_
    congr 2
    ring
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h5 := lemma_9_1_step5 (X := fun n => fcoeff (YA h a W₀ c R 0) n) (a := aSing)
    (κ₀ := κ₀ + 1) (r := r / 6) (β := b)
    (C := 2 * (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS) ^ 2 / (κ₀ + 1)
      + (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS)) hh hr (by positivity) le_rfl
    (by rwa [le_div_iff₀ hh]) hbim
    (fun n hn h0 => hn (by
      rw [h0]
      exact fcoeff_YA_even hA hh hr hg2 hV h00 Even.zero))
    (fun n => norm_fcoeff_YA_zero_le hA hh hκ hκh hr hrh hc hg2 hMR hMS hV n)
  rw [hR, norm_mul]
  refine mul_le_mul (norm_cexp_tauA_le hA hh hyS.le hrh hc (Ioo_subset_Icc_self h00) hb).2 ?_
    (norm_nonneg _) he.le
  rw [hser']
  exact h5

end

end Separatrix.Dynamics
