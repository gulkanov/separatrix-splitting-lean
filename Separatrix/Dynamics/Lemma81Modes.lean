module

public import Separatrix.Dynamics.Lemma81Item1
public import Separatrix.Dynamics.FourierODE
public import Separatrix.Dynamics.FourierInversion

/-!
# Lemma 8.1, item 2, for the solution of (E1): the Fourier modes of `X`

The second half of Lemma 7.2, item 5, for `S = 0` and one angle: the
passage from the transport equation `-i ∂_y X + (1 - i W₀') h⁻¹ ∂_β X = 0` to the equation
`X_k' = (k/h)(1 - i W₀') X_k` (7.7) for the Fourier coefficients and its solution
`X_k(y) = X_k(0) e^{(k/h)(y - i W₀(y))}`, which is item 2 of Lemma 8.1.

* `fcoeff_const_mul`: `c_k(cF) = c c_k(F)`.
* `hasDerivAt_fcoeff_transport`: **the Fourier coefficients of a solution of `∂_y F = c ∂_b F`**
  satisfy `c_k' = c(y) i k c_k`; this is the differentiation under the integral sign, with the
  uniform bound of `∂_y F` from Cauchy's estimate.
* `eq_mul_cexp_of_transport`: the solution `X(y) = X(0) e^{λ(y - i W₀(y))}` of
  `X' = λ (1 + H₀) X`, `W₀' = i H₀`, `W₀(0) = 0`.
* `DTSol_bounded`: `𝒟 = T^u - T^s` is bounded on the segment `u = iy`, `|y| ≤ y_*`, uniformly
  for `|Im θ| ≤ r < σ` (compactness and periodicity).
* `lemma_8_1_item2_TSol`: **Lemma 8.1, item 2**, for the solution of (E1):
  `X_k(y) = X_k(0) e^{(k/h)(y - i W₀(y))}` and `Ξ_k(y) = Ξ_k(0) e^{(k/h)(y - i W₀(y))}` on
  `(-y_*, y_*)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `c_k(cF) = c c_k(F)`. -/
theorem fcoeff_const_mul (c : ℂ) (F : ℂ → ℂ) (k : ℤ) :
    fcoeff (fun w => c * F w) k = c * fcoeff F k := by
  unfold fcoeff
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The strip `|Im w| < r` is open. -/
theorem isOpen_imStrip (r : ℝ) : IsOpen {w : ℂ | |w.im| < r} :=
  isOpen_lt (by fun_prop) continuous_const

/-- **The Fourier coefficients of a solution of `∂_y F = c(y) ∂_b F`** (the passage from the
transport equation to (7.7)): if for `y ∈ (y₁, y₂)` the function `F(y, ·)` is holomorphic and
bounded by `M` on the strip `|Im b| < r`, `F(y, 2π) = F(y, 0)`, `|c(y)| ≤ M_c`, and on the real
line `∂_y F(y, x) = c(y) ∂_x F(y, x)`, then `c_k(F(y, ·))' = c(y) i k c_k(F(y, ·))`. -/
theorem hasDerivAt_fcoeff_transport {F : ℝ → ℂ → ℂ} {c : ℝ → ℂ} {y₁ y₂ r M Mc : ℝ}
    (hr : 0 < r) (hF : ∀ y ∈ Ioo y₁ y₂, DifferentiableOn ℂ (F y) {w : ℂ | |w.im| < r})
    (hper : ∀ y ∈ Ioo y₁ y₂, F y ((2 * π : ℝ) : ℂ) = F y ((0 : ℝ) : ℂ))
    (hM : ∀ y ∈ Ioo y₁ y₂, ∀ w : ℂ, |w.im| < r → ‖F y w‖ ≤ M)
    (hc : ∀ y ∈ Ioo y₁ y₂, ‖c y‖ ≤ Mc)
    (hd : ∀ y ∈ Ioo y₁ y₂, ∀ x : ℝ, HasDerivAt (fun y' => F y' x) (c y * deriv (F y) x) y)
    {y : ℝ} (hy : y ∈ Ioo y₁ y₂) (k : ℤ) :
    HasDerivAt (fun y => fcoeff (F y) k) (c y * (I * k) * fcoeff (F y) k) y := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {w : ℂ | |w.im| < r} := fun x => by
    simp [hr]
  have hMc : 0 ≤ Mc := (norm_nonneg _).trans (hc y hy)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy 0 (by simpa using hr))
  set δ := min (y - y₁) (y₂ - y) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [hy.1]) (by linarith [hy.2])
  have hball : ∀ y' ∈ ball y δ, y' ∈ Ioo y₁ y₂ := by
    intro y' hy'
    rw [Real.ball_eq_Ioo] at hy'
    have h1 : δ ≤ y - y₁ := min_le_left _ _
    have h2 : δ ≤ y₂ - y := min_le_right _ _
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hderiv : ∀ y' ∈ Ioo y₁ y₂, ∀ x : ℝ, HasDerivAt (F y') (deriv (F y') x) (x : ℂ) :=
    fun y' hy' x => ((hF y' hy').differentiableAt
      ((isOpen_imStrip r).mem_nhds (hreal x))).hasDerivAt
  have hcd : Continuous fun x : ℝ => deriv (F y) x :=
    ((hF y hy).deriv (isOpen_imStrip r)).continuousOn.comp_continuous continuous_ofReal hreal
  have key := hasDerivAt_fcoeff_param (G := F) (G' := fun y' x => c y' * deriv (F y') x)
    (C := Mc * (M / (r / 2 / 2))) hδ0
    (fun y' hy' x => hd y' (hball y' hy') x)
    (fun y' hy' x => by
      rw [norm_mul]
      have hx : |(x : ℂ).im| < r - r / 2 := by simp; linarith
      exact mul_le_mul (hc y' (hball y' hy'))
        (norm_deriv_le_strip (by linarith) (hF y' (hball y' hy')) (hM y' (hball y' hy')) hx)
        (norm_nonneg _) hMc)
    (fun y' hy' => (hF y' (hball y' hy')).continuousOn.comp_continuous continuous_ofReal hreal)
    (continuous_const.mul hcd) k
  have e1 : fcoeff (fun x => c y * deriv (F y) x) k = c y * fcoeff (deriv (F y)) k :=
    fcoeff_const_mul (c y) (deriv (F y)) k
  have e2 : fcoeff (deriv (F y)) k = I * k * fcoeff (F y) k :=
    fcoeff_deriv_of_periodic (fun x => (hderiv y hy x).comp_ofReal) hcd (hper y hy) k
  convert key using 1
  rw [e1, e2]
  ring

/-- **Solution of (7.7) with `S̃ = 0`**: if `X' = λ (1 + H₀) X` and `W₀' = i H₀` on an interval
`(y₁, y₂) ∋ 0`, and `W₀(0) = 0`, then `X(y) = X(0) e^{λ (y - i W₀(y))}` (by `xk_transport`). -/
theorem eq_mul_cexp_of_transport {X W₀ H₀ : ℝ → ℂ} {lam y₁ y₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo y₁ y₂)
    (hW0 : W₀ 0 = 0) (hX : ∀ y ∈ Ioo y₁ y₂, HasDerivAt X (lam * (1 + H₀ y) * X y) y)
    (hW : ∀ y ∈ Ioo y₁ y₂, HasDerivAt W₀ (I * H₀ y) y) {y : ℝ} (hy : y ∈ Ioo y₁ y₂) :
    X y = X 0 * cexp (lam * ((y : ℂ) - I * W₀ y)) := by
  have hsub : [[(0 : ℝ), y]] ⊆ Ioo y₁ y₂ := ordConnected_Ioo.uIcc_subset h0 hy
  have h := xk_transport (X := X) (W := W₀) (S := fun _ => 0) (W' := fun v => I * H₀ v)
    (lam := lam) (y := y) hW0
    (fun v hv => by
      convert hX v (hsub hv) using 1
      ring_nf
      rw [I_sq]
      ring)
    (fun v hv => hW v (hsub hv)) continuousOn_const
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero] at h
  rw [h, mul_assoc, ← Complex.exp_add]
  simp

/-- The point `iy` of the segment lies in `D^out` for `|y| < a - κ₁ h`. -/
theorem seg_mem_D {ϱ₁ ϱ₂ κ₁ h : ℝ} (hϱ₂ : 0 < ϱ₂) {y : ℝ} (hy : |y| < aSing - κ₁ * h) :
    ((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
  refine Or.inr ⟨?_, ?_⟩
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
    linarith
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero]
    linarith

/-- `𝒟(iy, ·)` has period `2π` in the angle. -/
theorem DTSol_add_two_pi (g : TrigPoly) (h : ℝ) (z : ℂ) (y : ℝ) (α : ℂ × ℂ) :
    DTSol g h z y (α.1, α.2 + 2 * π) = DTSol g h z y α := by
  unfold DTSol
  simp only
  rw [TSol_periodic]
  congr 1
  have := TSol_periodic g h (-((y : ℂ) * I)) (-α.2 - 2 * π) z
  rw [show -α.2 - 2 * π + 2 * π = -α.2 by ring] at this
  rw [show -(α.2 + 2 * π) = -α.2 - 2 * π by ring, this]

/-- **`𝒟 = T^u - T^s` is bounded on the segment**: for `y_* < a - κ₁ h` and `r < σ` there is `M`
with `|𝒟(iy, θ)| ≤ M` for `|y| ≤ y_*`, `|Im θ| ≤ r` (compactness of
`[-y_*, y_*] × ([0, 2π] + i[-r, r])` and periodicity in `θ`). -/
theorem DTSol_bounded {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) {z : ℂ} (hz : ‖z‖ < R₀ + 1)
    {yS : ℝ} (hySlt : yS < aSing - κ₁ * h) {r : ℝ} (hr : r < σ) :
    ∃ M : ℝ, ∀ y ∈ Icc (-yS) yS, ∀ α : ℂ × ℂ, |α.2.im| ≤ r → ‖DTSol g h z y α‖ ≤ M := by
  set K : Set (ℝ × ℂ) := Icc (-yS) yS ×ˢ (Icc 0 (2 * π) ×ℂ Icc (-r) r) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)
  have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by rwa [mem_ball, dist_zero_right]
  have hmemK : ∀ p ∈ K, |p.1| < aSing - κ₁ * h ∧ |p.2.im| < σ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have h2 : p.2.im ∈ Icc (-r) r := hp2.2
    exact ⟨lt_of_le_of_lt (abs_le.mpr ⟨hp1.1, hp1.2⟩) hySlt,
      lt_of_le_of_lt (abs_le.mpr ⟨h2.1, h2.2⟩) hr⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ => DTSol g h z p.1 (0, p.2)) K := by
    have hA := hT.analytic.continuousOn
    have hf1 : ContinuousOn (fun p : ℝ × ℂ => TSol g h ((p.1 : ℂ) * I) p.2 z) K := by
      refine (hA.comp (f := fun p : ℝ × ℂ => (((p.1 : ℂ) * I), p.2, z)) (by fun_prop)
        fun p hp => ?_)
      obtain ⟨h1, h2⟩ := hmemK p hp
      exact ⟨seg_mem_D hϱ₂ h1, h2, hzb⟩
    have hf2 : ContinuousOn (fun p : ℝ × ℂ => TSol g h (-((p.1 : ℂ) * I)) (-p.2) z) K := by
      refine (hA.comp (f := fun p : ℝ × ℂ => (-((p.1 : ℂ) * I), -p.2, z)) (by fun_prop)
        fun p hp => ?_)
      obtain ⟨h1, h2⟩ := hmemK p hp
      have e : -((p.1 : ℂ) * I) = (((-p.1 : ℝ)) : ℂ) * I := by push_cast; ring
      refine ⟨?_, ?_, hzb⟩
      · change -((p.1 : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
        rw [e]
        exact seg_mem_D hϱ₂ (by rwa [abs_neg])
      · change |(-p.2).im| < σ
        rwa [Complex.neg_im, abs_neg]
    exact hf1.add hf2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨M, fun y hy α hα => ?_⟩
  set per : ℝ → ℂ := fun s => DTSol g h z y (0, (s : ℂ) + α.2.im * I) with hper
  have hp : Function.Periodic per (2 * π) := by
    intro s
    simp only [hper]
    rw [← DTSol_add_two_pi g h z y (0, (s : ℂ) + α.2.im * I)]
    congr 2
    push_cast
    ring
  obtain ⟨s', hs', hs'eq⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos α.2.re
  have e1 : DTSol g h z y α = per α.2.re := by
    simp only [hper]
    unfold DTSol
    simp only
    rw [show (α.2.re : ℂ) + α.2.im * I = α.2 from Complex.re_add_im α.2]
  rw [e1, hs'eq]
  have hre : ((s' : ℂ) + α.2.im * I).re = s' := by simp
  have him : ((s' : ℂ) + α.2.im * I).im = α.2.im := by simp
  refine hM (y, (s' : ℂ) + α.2.im * I) ⟨hy, ?_, ?_⟩
  · change ((s' : ℂ) + α.2.im * I).re ∈ Icc 0 (2 * π)
    rw [hre]
    exact ⟨hs'.1, hs'.2.le⟩
  · change ((s' : ℂ) + α.2.im * I).im ∈ Icc (-r) r
    rw [him]
    exact abs_le.mp hα

/-- **Lemma 8.1, item 2, for the solution of (E1)** (one angle, `ν = 0`): with the objects of
Lemma 7.2 for `E = ½ (E^u + E^s)` on the segment (`lemma_8_1_straight_TSol`), the Fourier
coefficients of `X(y, ·) = 𝒟(iy, 𝔞_y(0, ·))` and of `Ξ(y, ·) = -h⁻¹ ∂_β X(y, ·)` satisfy
`X_k(y) = X_k(0) e^{(k/h)(y - i W₀(y))}` and `Ξ_k(y) = Ξ_k(0) e^{(k/h)(y - i W₀(y))}` on
`(-y_*, y_*)`; here `W₀` is the zero mode of `W`, `W₀(0) = 0`, `W₀' = i H₀`. This is the passage
to (7.7) in Lemma 7.2, item 5, with `S = 0`. -/
theorem lemma_8_1_item2_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 3 * ς < ρ) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ∧
        normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE ∧
        ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
          FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          FinNorm ρ (aSing - κ₀ * h) H1 ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
              (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
                (embF HB) H1) k y = H1 k y) ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip ρ,
            ‖gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
              (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖
                ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h) ∧
          ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              𝔞 y β ∈ polyStrip (ρ - ς) ∧
              𝔞 y β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
              AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς))) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
              α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
              𝔞 y (α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              ‖𝔞 y β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * aSing * h)) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              ∀ m : ℤ × ℤ, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
            gOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
                (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                  (oneF + (embF HB + H1))) 0 0 = 0 ∧
            (∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
              HasDerivAt (fun y' => gOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
                  (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                    (oneF + (embF HB + H1))) 0 y')
                (I * (embF HB + H1) 0 y) y) ∧
            ∀ k : ℤ, ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
              fcoeff (fun b => DTSol g h z y (𝔞 y (0, b))) k
                  = fcoeff (fun b => DTSol g h z 0 (𝔞 0 (0, b))) k
                    * cexp (((k / h : ℝ) : ℂ) * ((y : ℂ) - I * gOp ((0 : ℝ), 1 / h)
                      (aSing - κ₀ * h)
                      (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                        (oneF + (embF HB + H1))) 0 y)) ∧
                fcoeff (fun b => -((1 / h : ℝ) : ℂ)
                    * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k
                  = fcoeff (fun b => -((1 / h : ℝ) : ℂ)
                      * deriv (fun b' => DTSol g h z 0 (𝔞 0 (0, b'))) b) k
                    * cexp (((k / h : ℝ) : ℂ) * ((y : ℂ) - I * gOp ((0 : ℝ), 1 / h)
                      (aSing - κ₀ * h)
                      (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                        (oneF + (embF HB + H1))) 0 y)) := by
  obtain ⟨κS₁, h₁, AE, hh₁, hAE, hmain⟩ := lemma_8_1_straight_TSol hR₀ hg hσ hϱ₁ hϱ hρ hρσ hς
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  refine ⟨max κS₁ (κ₂ + 1), min h₁ h₂, AE, lt_min hh₁ hh₂, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz
  have hκ1 : κS₁ ≤ κ₀ := (le_max_left _ _).trans hκ₀
  have hκ2 : κ₂ + 1 ≤ κ₀ := (le_max_right _ _).trans hκ₀
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hT := hsol h hh hlt₂
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  have hν : |(0 : ℝ)| ≤ 1 / h := by rw [abs_zero]; positivity
  obtain ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, hgb, 𝔞, h𝔞, h𝔞an, h𝔞l, h𝔞b,
    hper, hpde⟩ := hmain κ₀ hκ1 h hh hlt₁ hh4 hκa hβ z hz 0 hν
  set yS := aSing - κ₀ * h with hySdef
  have hyS0 : 0 ≤ yS := by rw [hySdef]; linarith
  set W₀ : ℝ → ℂ := fun y' => gOp ((0 : ℝ), 1 / h) yS
    (-convF yS (embF (EBmode (TSol g h) z yS) + 0) (oneF + (embF HB + H1))) 0 y' with hW₀
  set H₀ : ℝ → ℂ := fun y' => (embF HB + H1) 0 y' with hH₀
  set r := ρ - 3 * ς with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ polyStrip r := by
    refine ⟨?_, ?_⟩ <;> simpa using hr0
  have hW00 : W₀ 0 = 0 := by
    simp [hW₀, gOp, gMode, lamK, gStart]
  have hWd : ∀ y ∈ Ioo (-yS) yS, HasDerivAt W₀ (I * H₀ y) y :=
    fun y hy => (hpde y hy (0, 0) h00).1
  -- the function `X(y, b) = 𝒟(iy, 𝔞_y(0, b))`
  set X : ℝ → ℂ → ℂ := fun y b => DTSol g h z y (𝔞 y (0, b)) with hXdef
  have hmem : ∀ b : ℂ, |b.im| < r → ((0 : ℂ), b) ∈ polyStrip r := fun b hb =>
    ⟨by simpa using hr0, hb⟩
  -- `X(y, ·)` is holomorphic, and `∂_y X = c(y) ∂_b X`
  set c : ℝ → ℂ := fun y => -I * (1 + H₀ y) * ((1 / h : ℝ) : ℂ) with hc
  have hXd : ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r →
      HasDerivAt (X y) (deriv (X y) b) b ∧
      HasDerivAt (fun y' => X y' b) (c y * deriv (X y) b) y := by
    intro y hy b hb
    obtain ⟨-, Xy, DXβ, hXy, hXβ, heq⟩ := hpde y hy (0, b) (hmem b hb)
    have hinr : HasFDerivAt (fun b' : ℂ => ((0 : ℂ), b')) (ContinuousLinearMap.inr ℂ ℂ ℂ) b :=
      (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt
    have hcomp := (hXβ.comp b hinr).hasDerivAt
    have hd : HasDerivAt (X y) (DXβ ((0 : ℂ), (1 : ℂ))) b := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hcomp
      exact hcomp
    have hdd : deriv (X y) b = DXβ ((0 : ℂ), (1 : ℂ)) := hd.deriv
    refine ⟨hdd ▸ hd, ?_⟩
    have e1 : DXβ (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
        = ((1 / h : ℝ) : ℂ) * DXβ ((0 : ℂ), (1 : ℂ)) := by
      have : (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ)) = ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp
      rw [this, map_smul, smul_eq_mul]
    have hXy' : Xy = c y * deriv (X y) b := by
      rw [hdd, hc]
      simp only [hH₀]
      rw [e1] at heq
      have hI : I * I = -1 := I_mul_I
      linear_combination I * heq
        + (Xy + I * (embF HB + H1) 0 y * ((1 / h : ℝ) : ℂ) * DXβ ((0 : ℂ), (1 : ℂ))) * hI
    rw [← hXy']
    exact hXy
  have hdiff : ∀ y ∈ Ioo (-yS) yS, DifferentiableOn ℂ (X y) {w : ℂ | |w.im| < r} :=
    fun y hy b hb => (hXd y hy b hb).1.differentiableAt.differentiableWithinAt
  -- periodicity
  have hXper : ∀ y ∈ Ioo (-yS) yS, X y ((2 * π : ℝ) : ℂ) = X y ((0 : ℝ) : ℂ) := by
    intro y hy
    have h1 := hper y (Ioo_subset_Icc_self hy) (0, 0) h00 (0, 1)
    have e : ((0 : ℂ), (0 : ℂ)) + angShift (0, 1) = ((0 : ℂ), (((2 * π : ℝ)) : ℂ)) := by
      ext <;> simp [angShift]
    rw [e] at h1
    simp only [hXdef, Complex.ofReal_zero]
    rw [h1]
    have e2 : 𝔞 y ((0 : ℂ), (0 : ℂ)) + angShift (0, 1)
        = ((𝔞 y ((0 : ℂ), (0 : ℂ))).1, (𝔞 y ((0 : ℂ), (0 : ℂ))).2 + 2 * π) := by
      ext <;> simp [angShift]
    rw [e2, DTSol_add_two_pi]
  -- the bound of `X`
  obtain ⟨M, hM⟩ := DTSol_bounded hT hϱ₂ (by linarith : ‖z‖ < R₀ + 1) hySlt
    (by linarith : ρ - ς < σ)
  have hXM : ∀ y ∈ Ioo (-yS) yS, ∀ w : ℂ, |w.im| < r → ‖X y w‖ ≤ M := by
    intro y hy w hw
    exact hM y (Ioo_subset_Icc_self hy) _ ((h𝔞 y (Ioo_subset_Icc_self hy) _ (hmem w hw)).1.2.le)
  -- the bound of `c`
  have hH₀c : Continuous H₀ := by
    have e : H₀ = fun y => HB 0 y + H1 0 y := by
      funext y
      simp [hH₀, embF]
    rw [e]
    exact (hHB.cont 0).add (hH1.cont 0)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -yS) (b := yS)).exists_bound_of_continuousOn
    hH₀c.continuousOn
  have hcb : ∀ y ∈ Ioo (-yS) yS, ‖c y‖ ≤ (1 + B) * (1 / h) := by
    intro y hy
    have hB' := hB y (Ioo_subset_Icc_self hy)
    simp only [hc, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hh)]
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  -- the equation for the Fourier coefficients and its solution
  have h0 : ∀ y ∈ Ioo (-yS) yS, (0 : ℝ) ∈ Ioo (-yS) yS := fun y hy =>
    ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hXk : ∀ k : ℤ, ∀ y ∈ Ioo (-yS) yS,
      fcoeff (X y) k = fcoeff (X 0) k * cexp (((k / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y)) := by
    intro k y hy
    refine eq_mul_cexp_of_transport (X := fun y => fcoeff (X y) k) (H₀ := H₀) (h0 y hy) hW00
      (fun y' hy' => ?_) hWd hy
    have hd := hasDerivAt_fcoeff_transport hr0 hdiff hXper hXM hcb
      (fun y'' hy'' x => (hXd y'' hy'' x (by simpa using hr0)).2) hy' k
    convert hd using 1
    simp only [hc]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  -- `Ξ_k = -(ik/h) X_k`
  have hXi : ∀ k : ℤ, ∀ y ∈ Ioo (-yS) yS,
      fcoeff (fun b => -((1 / h : ℝ) : ℂ) * deriv (X y) b) k
        = -((1 / h : ℝ) : ℂ) * (I * k * fcoeff (X y) k) := by
    intro k y hy
    rw [fcoeff_const_mul]
    congr 1
    have hreal : ∀ x : ℝ, (x : ℂ) ∈ {w : ℂ | |w.im| < r} := fun x => by simp [hr0]
    exact fcoeff_deriv_of_periodic (fun x => (hXd y hy x (by simpa using hr0)).1.comp_ofReal)
      (((hdiff y hy).deriv (isOpen_imStrip r)).continuousOn.comp_continuous
        continuous_ofReal hreal) (hXper y hy) k
  refine ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, hgb, 𝔞, h𝔞, h𝔞an, h𝔞l, h𝔞b,
    hper, hW00, hWd, fun k y hy => ⟨hXk k y hy, ?_⟩⟩
  change fcoeff (fun b => -((1 / h : ℝ) : ℂ) * deriv (X y) b) k
    = fcoeff (fun b => -((1 / h : ℝ) : ℂ) * deriv (X 0) b) k * _
  rw [hXi k y hy, hXi k 0 (h0 y hy), hXk k y hy]
  ring

end Separatrix.Dynamics
