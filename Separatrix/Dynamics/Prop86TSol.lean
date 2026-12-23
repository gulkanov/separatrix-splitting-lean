module

public import Separatrix.Dynamics.Lemma82Limits

/-!
# Proposition 8.6 for the solution of (E1): `[z¹] χ[zg] = 4π ĝ₁`, given (E2)

The paper obtains `∂_z 𝒟(0, θ; 0) = I_h(θ)` from Lemma 6.4 (independence of
the decomposition) and the formula for the first variation. Here the same equality is proved
directly: `T₁ = ∂_z T|_{z = 0}` satisfies the linear equation
`∂_u T₁ + h^{-1} ∂_θ T₁ = g(θ) ψ₀(u)²/2`, obtained by differentiating the Hamilton–Jacobi equation
(3.5) in `z` at `z = 0`, where `E^u = 0`; it is integrated along `(t, θ + t/h)`, `t ≤ 0`.

* `dirD`: the derivative of a function of `(u, θ, z)` in a direction; `dirD_comm`: the mixed
  derivatives are equal.
* `T1_transport`: the linear equation for `T₁`.
* `T1_zero_eq`: `T₁(0, θ) - T₁(0, 0) = ∫_{-∞}^0 (g(θ + t/h) - g(t/h)) 2 cosh^{-2} t dt`.
* `first_variation_zero_background`: **`[z¹] U_h(zg) = -∂²_θ I_h(0)/(2 L_h)`**.
* `prop_8_6_TSol`: **Proposition 8.6**, `χ'(0) = 4π ĝ₁`, given (E2).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real Interval ContDiff

/-! ## Directional derivatives in three variables -/

/-- The derivative of `F` in the direction `v`. -/
def dirD (v : ℂ × ℂ × ℂ) (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := fderiv ℂ F p v

theorem analyticAt_dirD {F : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} (hF : AnalyticAt ℂ F p)
    (v : ℂ × ℂ × ℂ) : AnalyticAt ℂ (dirD v F) p := by
  have h1 : AnalyticAt ℂ (fun q => fderiv ℂ F q) p := hF.fderiv
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h1

/-- **The mixed derivatives are equal** at a point of analyticity. -/
theorem dirD_comm {F : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} (hF : AnalyticAt ℂ F p)
    (v w : ℂ × ℂ × ℂ) : dirD v (dirD w F) p = dirD w (dirD v F) p := by
  have h1 : ∀ v w : ℂ × ℂ × ℂ, dirD v (dirD w F) p = fderiv ℂ (fderiv ℂ F) p v w := by
    intro v w
    have hd : DifferentiableAt ℂ (fderiv ℂ F) p := hF.fderiv.differentiableAt
    have h2 : HasFDerivAt (dirD w F)
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ F) p)) p :=
      (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp p hd.hasFDerivAt
    change fderiv ℂ (dirD w F) p v = _
    rw [h2.fderiv]
    rfl
  rw [h1, h1]
  exact (hF.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega v w

/-- Equality near a point is inherited by the directional derivative. -/
theorem dirD_congr {F G : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} (h : F =ᶠ[𝓝 p] G) (v : ℂ × ℂ × ℂ) :
    dirD v F p = dirD v G p := by
  unfold dirD
  rw [h.fderiv_eq]

theorem hasDerivAt_dirU {F : ℂ × ℂ × ℂ → ℂ} {u θ z : ℂ} (hF : DifferentiableAt ℂ F (u, θ, z)) :
    HasDerivAt (fun u' => F (u', θ, z)) (dirD (1, 0, 0) F (u, θ, z)) u :=
  HasFDerivAt.comp_hasDerivAt_of_eq (f := fun u' : ℂ => ((u', θ, z) : ℂ × ℂ × ℂ)) _
    hF.hasFDerivAt ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl

theorem hasDerivAt_dirZ {F : ℂ × ℂ × ℂ → ℂ} {u θ z : ℂ} (hF : DifferentiableAt ℂ F (u, θ, z)) :
    HasDerivAt (fun z' => F (u, θ, z')) (dirD (0, 0, 1) F (u, θ, z)) z :=
  HasFDerivAt.comp_hasDerivAt_of_eq (f := fun z' : ℂ => ((u, θ, z') : ℂ × ℂ × ℂ)) _
    hF.hasFDerivAt ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
    rfl

/-! ## The linear equation for `T₁ = ∂_z T|_{z = 0}` -/

/-- `T(u, θ; z)` as a function of three variables. -/
def TS (g : TrigPoly) (h : ℝ) (p : ℂ × ℂ × ℂ) : ℂ := TSol g h p.1 p.2.1 p.2.2

/-- `T₁ = ∂_z T`. -/
def T1 (g : TrigPoly) (h : ℝ) : ℂ × ℂ × ℂ → ℂ := dirD (0, 0, 1) (TS g h)

section

variable {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}

theorem analyticAt_TS (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hR₀ : 0 < R₀) {u θ : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hθ : |θ.im| < σ) : AnalyticAt ℂ (TS g h) (u, θ, 0) :=
  hT.analytic (u, θ, 0) ⟨hu, hθ, mem_ball_self (by linarith)⟩

/-- **The equation for `T₁`**: `∂_u T₁ + h^{-1} ∂_θ T₁ = g(θ) ψ₀(u)²/2` at `z = 0`, and
`|∂_u T₁| ≤ C_E h |ψ₀(u)|²` for `Re u < -ϱ₁`. -/
theorem T1_transport (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hR₀ : 0 < R₀)
    (hϱ₁ : 0 ≤ ϱ₁) (hκh : 0 ≤ κ₁ * h) (hCE : 0 ≤ C_E) (hh : 0 < h) {u θ : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hθ : |θ.im| < σ) :
    dirD (1, 0, 0) (T1 g h) (u, θ, 0) + (1 / h : ℂ) * dirD (0, 1, 0) (T1 g h) (u, θ, 0)
        = g.evalC θ * psi0 u ^ 2 / 2 ∧
      (u ∈ Dloc ϱ₁ → ‖dirD (1, 0, 0) (T1 g h) (u, θ, 0)‖ ≤ C_E * h * ‖psi0 u‖ ^ 2) := by
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero (cosh_ne_zero_of_D hϱ₁ hκh hu)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R₀ + 1) := mem_ball_self (by linarith)
  have hS : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), AnalyticAt ℂ (TS g h) (u, θ, z) := fun z hz =>
    hT.analytic (u, θ, z) ⟨hu, hθ, hz⟩
  -- the partial derivatives as functions of `z`
  have hU : ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      deriv (fun u' => TSol g h u' θ z) u = dirD (1, 0, 0) (TS g h) (u, θ, z) := fun z hz =>
    (hasDerivAt_dirU (hS z hz).differentiableAt).deriv
  have hTh : ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      deriv (fun θ' => TSol g h u θ' z) θ = dirD (0, 1, 0) (TS g h) (u, θ, z) := fun z hz =>
    (hasDerivAt_dirTh (hS z hz).differentiableAt).deriv
  have hBz := hasDerivAt_dirZ (analyticAt_dirD (hS 0 h0) (1, 0, 0)).differentiableAt
  have hAz := hasDerivAt_dirZ (analyticAt_dirD (hS 0 h0) (0, 1, 0)).differentiableAt
  rw [dirD_comm (hS 0 h0)] at hBz hAz
  change HasDerivAt _ (dirD (1, 0, 0) (T1 g h) (u, θ, 0)) 0 at hBz
  change HasDerivAt _ (dirD (0, 1, 0) (T1 g h) (u, θ, 0)) 0 at hAz
  -- `∂_u T = ψ₀² (1 + E^u)`, and `E^u = 0` at `z = 0`
  have hB : ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      dirD (1, 0, 0) (TS g h) (u, θ, z) = psi0 u ^ 2 * (1 + Eu (TSol g h) u θ z) := by
    intro z hz
    rw [← hU z hz]
    unfold Eu
    field_simp
    ring
  have hE0 : Eu (TSol g h) u θ 0 = 0 := by
    rcases hu with hu | hu
    · have h1 := hT.bound_loc u hu θ hθ 0 (by rw [norm_zero]; exact hR₀.le)
      rw [norm_zero, mul_zero, zero_mul] at h1
      exact norm_le_zero_iff.mp h1
    · have h1 := hT.bound_out u hu θ hθ 0 (by rw [norm_zero]; exact hR₀.le)
      rw [norm_zero, mul_zero, zero_mul, zero_mul, zero_div] at h1
      exact norm_le_zero_iff.mp h1
  have hB0 : dirD (1, 0, 0) (TS g h) (u, θ, 0) = psi0 u ^ 2 := by
    rw [hB 0 h0, hE0, add_zero, mul_one]
  constructor
  · have hd : HasDerivAt (fun z => (1 / h : ℂ) * dirD (0, 1, 0) (TS g h) (u, θ, z)
        + dirD (1, 0, 0) (TS g h) (u, θ, z) ^ 2 / (2 * psi0 u ^ 2)
        - (1 + z * g.evalC θ) * psi0 u ^ 2 / 2)
        ((1 / h : ℂ) * dirD (0, 1, 0) (T1 g h) (u, θ, 0)
          + ((2 : ℕ) : ℂ) * dirD (1, 0, 0) (TS g h) (u, θ, 0) ^ (2 - 1)
            * dirD (1, 0, 0) (T1 g h) (u, θ, 0) / (2 * psi0 u ^ 2)
          - (1 * g.evalC θ) * psi0 u ^ 2 / 2) 0 :=
      ((hAz.const_mul _).add ((hBz.pow 2).div_const _)).sub
        ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add 1 |>.mul_const _).div_const _)
    have hz : (fun z => (1 / h : ℂ) * dirD (0, 1, 0) (TS g h) (u, θ, z)
        + dirD (1, 0, 0) (TS g h) (u, θ, z) ^ 2 / (2 * psi0 u ^ 2)
        - (1 + z * g.evalC θ) * psi0 u ^ 2 / 2) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      have h1 := hT.hj u hu θ hθ z hz
      unfold HJ at h1
      rw [hU z hz, hTh z hz] at h1
      exact h1
    have h2 := hd.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hz)
    rw [hB0] at h2
    have h3 : ((2 : ℕ) : ℂ) * (psi0 u ^ 2) ^ (2 - 1) * dirD (1, 0, 0) (T1 g h) (u, θ, 0)
        / (2 * psi0 u ^ 2) = dirD (1, 0, 0) (T1 g h) (u, θ, 0) := by
      push_cast
      field_simp
    rw [h3] at h2
    linear_combination h2
  · intro hul
    refine hBz.le_of_lip' (by positivity) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR₀ : (0 : ℂ) ∈ ball (0 : ℂ) R₀)]
      with z hz
    have hzR := (mem_ball_zero_iff.mp hz).le
    have hz1 : z ∈ ball (0 : ℂ) (R₀ + 1) := by
      rw [mem_ball_zero_iff]
      linarith
    rw [hB0, hB z hz1, show psi0 u ^ 2 * (1 + Eu (TSol g h) u θ z) - psi0 u ^ 2
      = psi0 u ^ 2 * Eu (TSol g h) u θ z by ring, norm_mul, norm_pow, sub_zero]
    calc ‖psi0 u‖ ^ 2 * ‖Eu (TSol g h) u θ z‖ ≤ ‖psi0 u‖ ^ 2 * (C_E * ‖z‖ * h) := by
          gcongr
          exact hT.bound_loc u hul θ hθ z hzR
      _ = C_E * h * ‖psi0 u‖ ^ 2 * ‖z‖ := by ring

theorem psi0_sq_half_eq_kerC (t : ℝ) : psi0 (t : ℂ) ^ 2 / 2 = kerC t := by
  unfold psi0 kerC
  have hc : Complex.cosh (t : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos t).ne'
  field_simp

theorem integrable_evalC_kerC (g : TrigPoly) (h : ℝ) (θ : ℂ) :
    Integrable fun t : ℝ => g.evalC (θ + t / h) * kerC t := by
  have him : ∀ t : ℝ, |(θ + (t : ℂ) / h).im| < |θ.im| + 1 := by
    intro t
    have e : (θ + (t : ℂ) / h).im = θ.im := by
      rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [e]
    linarith
  have hc : Continuous fun t : ℝ => g.evalC (θ + t / h) := by
    unfold TrigPoly.evalC
    fun_prop
  exact integrable_kerC.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun t => norm_evalC_le g (him t))

/-- `J(θ) = ∫_{-∞}^0 g(θ + t/h) 2 cosh^{-2} t dt`. -/
def Jhalf (g : TrigPoly) (h : ℝ) (θ : ℂ) : ℂ := ∫ t : ℝ in Iic 0, g.evalC (θ + t / h) * kerC t

/-- `J(θ) + J(-θ) = I_h(θ)`, since `g` and the kernel are even. -/
theorem Jhalf_add_neg (g : TrigPoly) (h : ℝ) (θ : ℂ) :
    Jhalf g h θ + Jhalf g h (-θ) = firstVar0 g h θ := by
  have hint := integrable_evalC_kerC g h θ
  have h1 : Jhalf g h (-θ) = ∫ t : ℝ in Ioi 0, g.evalC (θ + t / h) * kerC t := by
    have h2 := integral_comp_neg_Iic (0 : ℝ) fun t : ℝ => g.evalC (θ + t / h) * kerC t
    rw [neg_zero] at h2
    rw [← h2]
    unfold Jhalf
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [kerC_neg, ← evalC_neg g (θ + ((-t : ℝ) : ℂ) / h)]
    congr 2
    push_cast
    ring
  rw [h1]
  exact intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn

/-- **`T₁` on the section `u = 0`**:
`T₁(0, θ) - T₁(0, 0) = ∫_{-∞}^0 (g(θ + t/h) - g(t/h)) 2 cosh^{-2} t dt`. -/
theorem T1_zero_eq (hT : E1Sol g R₀ 1 1 2 κ₁ C_E h (TSol g h)) (hR₀ : 0 < R₀)
    (hκh : 0 ≤ κ₁ * h) (hκa : κ₁ * h < aSing) (hCE : 0 ≤ C_E) (hh : 0 < h) {θ : ℂ}
    (hθ : |θ.im| < 1) :
    T1 g h (0, θ, 0) - T1 g h (0, 0, 0) = Jhalf g h θ - Jhalf g h 0 := by
  have h0θ : |((0 : ℂ)).im| < (1 : ℝ) := by simp
  -- the points `t ≤ 0` of the real axis lie in the domain
  have hdom : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    intro t ht
    rcases lt_or_ge t (-1) with h1 | h1
    · left
      change ((t : ℂ)).re < -1
      simpa using h1
    · right
      refine ⟨?_, ?_⟩
      · rw [Complex.ofReal_im, Complex.ofReal_re, abs_zero]
        linarith
      · rw [Complex.ofReal_re]
        linarith
  have him : ∀ (ϑ : ℂ) (t : ℝ), (ϑ + (t : ℂ) / h).im = ϑ.im := by
    intro ϑ t
    rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
  -- the derivative along the characteristic
  have hder : ∀ ϑ : ℂ, |ϑ.im| < 1 → ∀ t : ℝ, t ≤ 0 →
      HasDerivAt (fun s : ℝ => T1 g h ((s : ℂ), ϑ + s / h, 0)) (g.evalC (ϑ + t / h) * kerC t)
        t := by
    intro ϑ hϑ t ht
    have hϑt : |(ϑ + (t : ℂ) / h).im| < 1 := by rwa [him]
    have h1 := analyticAt_dirD (analyticAt_TS hT hR₀ (hdom t ht) hϑt) (0, 0, 1)
    have hcurve : HasDerivAt (fun s : ℂ => ((s, ϑ + s / h, 0) : ℂ × ℂ × ℂ)) (1, 1 / (h : ℂ), 0)
        (t : ℂ) :=
      (hasDerivAt_id _).prodMk ((((hasDerivAt_id (t : ℂ)).div_const (h : ℂ)).const_add ϑ).prodMk
        (hasDerivAt_const _ _))
    have h2 : HasDerivAt (fun s : ℂ => T1 g h (s, ϑ + s / h, 0))
        (fderiv ℂ (T1 g h) ((t : ℂ), ϑ + t / h, 0) (1, 1 / (h : ℂ), 0)) (t : ℂ) :=
      HasFDerivAt.comp_hasDerivAt_of_eq (t : ℂ) h1.differentiableAt.hasFDerivAt hcurve rfl
    refine h2.comp_ofReal.congr_deriv ?_
    have h3 := (T1_transport hT hR₀ zero_le_one hκh hCE hh (hdom t ht) hϑt).1
    have e : ((1 : ℂ), 1 / (h : ℂ), (0 : ℂ))
        = ((1 : ℂ), (0 : ℂ), (0 : ℂ)) + (1 / (h : ℂ)) • ((0 : ℂ), (1 : ℂ), (0 : ℂ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, smul_eq_mul, ← psi0_sq_half_eq_kerC, ← mul_div_assoc]
    exact h3
  have hcont : ∀ ϑ : ℂ, Continuous fun t : ℝ => g.evalC (ϑ + t / h) * kerC t := by
    intro ϑ
    refine Continuous.mul ?_ continuous_kerC
    unfold TrigPoly.evalC
    fun_prop
  have hftc : ∀ ϑ : ℂ, |ϑ.im| < 1 → ∀ L : ℝ, 0 ≤ L →
      T1 g h (0, ϑ, 0) - T1 g h (((-L : ℝ) : ℂ), ϑ + ((-L : ℝ) : ℂ) / h, 0)
        = ∫ t in (-L)..0, g.evalC (ϑ + t / h) * kerC t := by
    intro ϑ hϑ L hL
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := 0)
      (fun t ht => hder ϑ hϑ t (by
        rw [uIcc_of_le (by linarith)] at ht
        exact ht.2)) ((hcont ϑ).intervalIntegrable _ _)
    rw [h1, Complex.ofReal_zero, zero_div, add_zero]
  -- `T₁(-L, ·)` becomes constant as `L → ∞`
  obtain ⟨C, hC⟩ : ∃ C, C = h * (gNorm g 1 / 2 + C_E * h) := ⟨_, rfl⟩
  have hG0 : 0 ≤ gNorm g 1 := (norm_nonneg _).trans (norm_evalC_le g h0θ)
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hTh : ∀ L : ℝ, 1 < L → ∀ ϑ : ℂ, |ϑ.im| < 1 →
      ‖dirD (0, 1, 0) (T1 g h) (((-L : ℝ) : ℂ), ϑ, 0)‖ ≤ C * ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2 := by
    intro L hL ϑ hϑ
    have hul : ((-L : ℝ) : ℂ) ∈ Dloc 1 := by
      change (((-L : ℝ) : ℂ)).re < -1
      rw [Complex.ofReal_re]
      linarith
    obtain ⟨h1, h2⟩ := T1_transport hT hR₀ zero_le_one hκh hCE hh (Or.inl hul) hϑ
    have h3 := h2 hul
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have e : dirD (0, 1, 0) (T1 g h) (((-L : ℝ) : ℂ), ϑ, 0)
        = (h : ℂ) * (g.evalC ϑ * psi0 ((-L : ℝ) : ℂ) ^ 2 / 2
          - dirD (1, 0, 0) (T1 g h) (((-L : ℝ) : ℂ), ϑ, 0)) := by
      rw [← h1]
      field_simp
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc h * ‖g.evalC ϑ * psi0 ((-L : ℝ) : ℂ) ^ 2 / 2
          - dirD (1, 0, 0) (T1 g h) (((-L : ℝ) : ℂ), ϑ, 0)‖
        ≤ h * (gNorm g 1 * ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2 / 2
          + C_E * h * ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
          rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
          gcongr
          exact norm_evalC_le g hϑ
      _ = C * ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2 := by
          rw [hC]
          ring
  have hdiff : ∀ L : ℝ, 2 ≤ L →
      ‖T1 g h (((-L : ℝ) : ℂ), θ + ((-L : ℝ) : ℂ) / h, 0)
        - T1 g h (((-L : ℝ) : ℂ), 0 + ((-L : ℝ) : ℂ) / h, 0)‖
        ≤ C * (41 / 10) ^ 2 * ‖θ‖ * Real.exp (-L) := by
    intro L hL
    have hul : ((-L : ℝ) : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := hdom _ (by linarith)
    have hd : ∀ ϑ : ℂ, |ϑ.im| < 1 → HasDerivAt (fun ϑ' => T1 g h (((-L : ℝ) : ℂ), ϑ', 0))
        (dirTh (T1 g h) (((-L : ℝ) : ℂ), ϑ, 0)) ϑ := fun ϑ hϑ =>
      hasDerivAt_dirTh (F := T1 g h)
        (analyticAt_dirD (analyticAt_TS hT hR₀ hul hϑ) (0, 0, 1)).differentiableAt
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun ϑ => T1 g h (((-L : ℝ) : ℂ), ϑ, 0)) (s := {w : ℂ | |w.im| < 1})
      (C := C * ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2) (fun ϑ hϑ => (hd ϑ hϑ).differentiableAt)
      (fun ϑ hϑ => by
        rw [(hd ϑ hϑ).deriv]
        exact hTh L (by linarith) ϑ hϑ) (convex_strip 1)
      (x := 0 + ((-L : ℝ) : ℂ) / h) (y := θ + ((-L : ℝ) : ℂ) / h)
      (by change |(0 + ((-L : ℝ) : ℂ) / h).im| < 1; rwa [him])
      (by change |(θ + ((-L : ℝ) : ℂ) / h).im| < 1; rwa [him])
    refine h1.trans ?_
    have h2 : ‖psi0 ((-L : ℝ) : ℂ)‖ ≤ 41 / 10 * Real.exp (-L) := by
      have h3 := norm_psi0_le (u := ((-L : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
      rwa [Complex.ofReal_re] at h3
    have h4 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h5 : ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2 ≤ (41 / 10) ^ 2 * Real.exp (-L) := by
      calc ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2 ≤ (41 / 10 * Real.exp (-L)) ^ 2 := by gcongr
        _ = (41 / 10) ^ 2 * (Real.exp (-L) * Real.exp (-L)) := by ring
        _ ≤ (41 / 10) ^ 2 * (Real.exp (-L) * 1) := by gcongr
        _ = (41 / 10) ^ 2 * Real.exp (-L) := by ring
    rw [show θ + ((-L : ℝ) : ℂ) / h - (0 + ((-L : ℝ) : ℂ) / h) = θ by ring]
    calc C * ‖psi0 ((-L : ℝ) : ℂ)‖ ^ 2 * ‖θ‖ ≤ C * ((41 / 10) ^ 2 * Real.exp (-L)) * ‖θ‖ := by
          gcongr
      _ = C * (41 / 10) ^ 2 * ‖θ‖ * Real.exp (-L) := by ring
  -- the limit `L → ∞`
  have hlim1 : ∀ ϑ : ℂ, Tendsto (fun L : ℝ => ∫ t in (-L)..0, g.evalC (ϑ + t / h) * kerC t) atTop
      (𝓝 (Jhalf g h ϑ)) := fun ϑ =>
    intervalIntegral_tendsto_integral_Iic 0 (integrable_evalC_kerC g h ϑ).integrableOn
      tendsto_neg_atTop_atBot
  have hlim2 : Tendsto (fun L : ℝ => T1 g h (((-L : ℝ) : ℂ), θ + ((-L : ℝ) : ℂ) / h, 0)
      - T1 g h (((-L : ℝ) : ℂ), 0 + ((-L : ℝ) : ℂ) / h, 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 2).mono hdiff) ?_
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (C * (41 / 10) ^ 2 * ‖θ‖)
    rwa [mul_zero] at h1
  have hlim3 := ((hlim1 θ).sub (hlim1 0)).add hlim2
  rw [add_zero] at hlim3
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim3
  filter_upwards [eventually_ge_atTop 0] with L hL
  rw [← hftc θ hθ L hL, ← hftc 0 h0θ L hL]
  ring

end

/-! ## Proposition 8.6 -/

/-- **The first-variation formula for zero background**, `[z¹] U_h(zg) = -∂²_θ I_h(0)/(2 L_h)`,
for the solution of (E1) and small `h`. -/
theorem first_variation_zero_background {g : TrigPoly} (hg : g.MeanZero) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      deriv (Uh g h) 0 = -deriv (deriv (firstVar0 g h)) 0 / (2 * (Lh h : ℂ)) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists one_pos hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨min h₁ (aSing / κ₁), by positivity, fun h hh hlt => ?_⟩
  have hT := hsol h hh (hlt.trans_le (min_le_left _ _))
  have hκa : κ₁ * h < aSing := by
    have h1 := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  have hκh : 0 ≤ κ₁ * h := mul_nonneg (by linarith) hh.le
  have h0θ : |((0 : ℂ)).im| < (1 : ℝ) := by simp
  have hz0 : ‖(0 : ℂ)‖ < (1 : ℝ) + 1 := by rw [norm_zero]; norm_num
  have hFan : ∀ θ : ℂ, |θ.im| < 1 → AnalyticAt ℂ (FS g h) (0, θ, 0) := fun θ hθ =>
    analyticAt_FS_zero hT two_pos hκa hz0 hθ
  have hF0 := hFan 0 h0θ
  -- `U_h` near `z = 0` and its derivative
  have hUeq : Uh g h =ᶠ[𝓝 0] fun z => -dirTh (dirTh (FS g h)) (0, 0, z) / (2 * (Lh h : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num) :
      (0 : ℂ) ∈ ball (0 : ℂ) ((1 : ℝ) + 1))] with z hz
    unfold Uh
    rw [d2theta_eq_dirTh hT two_pos hκa one_pos (mem_ball_zero_iff.mp hz)]
  have hd1 := hasDerivAt_dirZ (analyticAt_dirTh (analyticAt_dirTh hF0)).differentiableAt
  rw [hUeq.deriv_eq, (hd1.fun_neg.div_const _).deriv]
  congr 2
  -- the order of the derivatives
  obtain ⟨d, hd⟩ : ∃ d, d = dirD (0, 0, 1) (FS g h) := ⟨_, rfl⟩
  have hdan : ∀ θ : ℂ, |θ.im| < 1 → AnalyticAt ℂ d (0, θ, 0) := fun θ hθ =>
    hd ▸ analyticAt_dirD (hFan θ hθ) _
  have hswap : dirD (0, 0, 1) (dirTh (dirTh (FS g h))) (0, 0, 0) = dirTh (dirTh d) (0, 0, 0) := by
    have h1 : dirD (0, 0, 1) (dirTh (dirTh (FS g h))) (0, 0, 0)
        = dirD (0, 1, 0) (dirD (0, 0, 1) (dirTh (FS g h))) (0, 0, 0) :=
      dirD_comm (analyticAt_dirTh hF0) (0, 0, 1) (0, 1, 0)
    rw [h1]
    have h2 : dirD (0, 0, 1) (dirTh (FS g h)) =ᶠ[𝓝 (0, 0, 0)] dirTh d := by
      filter_upwards [hF0.eventually_analyticAt] with p hp
      rw [hd]
      exact dirD_comm hp (0, 0, 1) (0, 1, 0)
    exact dirD_congr h2 (0, 1, 0)
  rw [hswap]
  -- the restriction to the section `u = 0`
  have hdT : ∀ θ : ℂ, |θ.im| < 1 → d (0, θ, 0) = T1 g h (0, θ, 0) + T1 g h (0, -θ, 0) := by
    intro θ hθ
    have hθ' : |(-θ).im| < 1 := by rwa [Complex.neg_im, abs_neg]
    have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
      right
      refine ⟨?_, ?_⟩
      · simpa using hκa
      · simp
    have h1 := hasDerivAt_dirZ (hFan θ hθ).differentiableAt
    have h2 := hasDerivAt_dirZ (analyticAt_TS hT one_pos h0D hθ).differentiableAt
    have h3 := hasDerivAt_dirZ (analyticAt_TS hT one_pos h0D hθ').differentiableAt
    have h4 : (fun z' => FS g h (0, θ, z')) = fun z' => TS g h (0, θ, z') + TS g h (0, -θ, z') := by
      funext z'
      unfold FS TS
      simp only [neg_zero]
    rw [h4] at h1
    rw [hd]
    exact h1.unique (h2.add h3)
  have hfv : ∀ θ : ℂ, |θ.im| < 1 →
      d (0, θ, 0) = 2 * (T1 g h (0, 0, 0) - Jhalf g h 0) + firstVar0 g h θ := by
    intro θ hθ
    have hθ' : |(-θ).im| < 1 := by rwa [Complex.neg_im, abs_neg]
    have h1 := T1_zero_eq hT one_pos hκh hκa hCE.le hh hθ
    have h2 := T1_zero_eq hT one_pos hκh hκa hCE.le hh hθ'
    rw [hdT θ hθ, ← Jhalf_add_neg]
    linear_combination h1 + h2
  have hnhds : ∀ θ : ℂ, |θ.im| < 1 → {θ : ℂ | |θ.im| < 1} ∈ 𝓝 θ := fun θ hθ =>
    (isOpen_imStrip 1).mem_nhds hθ
  have hder1 : ∀ θ : ℂ, |θ.im| < 1 → dirTh d (0, θ, 0) = deriv (firstVar0 g h) θ := by
    intro θ hθ
    have h1 := hasDerivAt_dirTh (hdan θ hθ).differentiableAt
    have h2 : (fun θ' => d (0, θ', 0)) =ᶠ[𝓝 θ]
        fun θ' => 2 * (T1 g h (0, 0, 0) - Jhalf g h 0) + firstVar0 g h θ' := by
      filter_upwards [hnhds θ hθ] with θ' hθ'
      exact hfv θ' hθ'
    rw [← h1.deriv, h2.deriv_eq, deriv_const_add]
  have h1 := hasDerivAt_dirTh (analyticAt_dirTh (hdan 0 h0θ)).differentiableAt
  have h2 : (fun θ' => dirTh d (0, θ', 0)) =ᶠ[𝓝 0] deriv (firstVar0 g h) := by
    filter_upwards [hnhds 0 h0θ] with θ' hθ'
    exact hder1 θ' hθ'
  rw [← h1.deriv, h2.deriv_eq]

/-- **Proposition 8.6** `[z¹] χ[zg] = 4π ĝ₁` for the first Stokes constant of the solution of (E1),
given (E2). -/
theorem prop_8_6_TSol (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) :
    deriv (chiStokes g) 0 = ((4 * π * g.coeff 1 : ℝ) : ℂ) := by
  obtain ⟨h₁, hh₁, hfv⟩ := first_variation_zero_background hg
  have h1 := (lemma_8_2_TSol hE2 hg one_pos).2.2.2 1
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  refine tendsto_nhds_unique h1 ((prop_8_6_computation g hg).congr' ?_)
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < h₁ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh₁)
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  exact (hfv h hh hlt).symm

end Separatrix.Dynamics
