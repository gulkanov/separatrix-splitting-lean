module

public import Separatrix.Dynamics.StraightTools
public import Separatrix.Dynamics.FourierInversion
public import Separatrix.Dynamics.Lemma81Item4
public import Separatrix.Dynamics.LocalAnalytic

/-!
# Fourier series in two angles

Section 7.3. Let `F` be holomorphic and bounded by `B` on `𝕋²_r` and `2π`-periodic in each
angle.

* `norm_cK_le_strip`: `|c_k(F)| ≤ B e^{-r|k|}`.
* `differentiableOn_fcoeff_snd`: the coefficient in the first angle is holomorphic in the second.
* `eq_tsum_cK`: **`F(β) = Σ_k c_k(F) e^{ik·β}` on `𝕋²_r`**.
* `dir2_evalF`: the derivatives of `Σ_k c_k e^{ik·β}` term by term.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

/-- **The decay of the coefficients** for a function periodic only on `𝕋²_r`. -/
theorem norm_cK_le_strip {F : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (polyStrip r))
    (hper : ∀ β ∈ polyStrip r, ∀ m, F (β + angShift m) = F β)
    (hB : ∀ β ∈ polyStrip r, ‖F β‖ ≤ B) (k : ℤ × ℤ) :
    ‖cK F k‖ ≤ B * Real.exp (-(r * kabs k)) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ → ℂ,
      G = fun w₁ w₂ => if (w₁, w₂) ∈ polyStrip r then F (w₁, w₂) else 0 := ⟨_, rfl⟩
  have hGF : ∀ w₁ w₂, (w₁, w₂) ∈ polyStrip r → G w₁ w₂ = F (w₁, w₂) := fun w₁ w₂ h => by
    rw [hG]
    exact ite_eq_left h
  have e : cK F k = fcoeff2 G k := by
    unfold cK
    exact cK_congr (F := F) (G := fun p => G p.1 p.2)
      (fun x => (hGF _ _ (real_mem_polyStrip hr x)).symm) k
  have h1 : ∀ w₁ w₂ : ℂ, ((w₁ + 2 * π, w₂) ∈ polyStrip r ↔ (w₁, w₂) ∈ polyStrip r) ∧
      ((w₁, w₂ + 2 * π) ∈ polyStrip r ↔ (w₁, w₂) ∈ polyStrip r) := by
    intro w₁ w₂
    constructor <;> · unfold polyStrip; simp
  rw [e]
  refine norm_fcoeff2_le hr (fun w₂ h2 => ?_) (fun w₁ h1 => ?_) ?_ (fun w₁ w₂ => ?_)
    (fun w₁ w₂ => ?_) (fun w₁ w₂ h1 h2 => ?_) k
  · have h3 : DifferentiableOn ℂ (fun w₁ => F (w₁, w₂)) {w : ℂ | |w.im| < r} :=
      hF.comp (f := fun w₁ : ℂ => (w₁, w₂)) (by fun_prop) fun w hw => ⟨hw, h2⟩
    exact h3.congr fun w hw => hGF w w₂ ⟨hw, h2⟩
  · have h3 : DifferentiableOn ℂ (fun w₂ => F (w₁, w₂)) {w : ℂ | |w.im| < r} :=
      hF.comp (f := fun w₂ : ℂ => (w₁, w₂)) (by fun_prop) fun w hw => ⟨h1, hw⟩
    exact h3.congr fun w hw => hGF w₁ w ⟨h1, hw⟩
  · have h3 : ({w : ℂ | |w.im| < r} ×ˢ {w : ℂ | |w.im| < r}) ⊆ polyStrip r :=
      fun p hp => ⟨hp.1, hp.2⟩
    exact (hF.continuousOn.mono h3).congr fun p hp => hGF p.1 p.2 (h3 hp)
  · rw [hG]
    simp only [(h1 w₁ w₂).1]
    split_ifs with h
    · have h2 := hper _ h (1, 0)
      have e : ((w₁, w₂) : ℂ × ℂ) + angShift (1, 0) = (w₁ + 2 * π, w₂) := by
        ext <;> simp [angShift]
      rwa [e] at h2
    · rfl
  · rw [hG]
    simp only [(h1 w₁ w₂).2]
    split_ifs with h
    · have h2 := hper _ h (0, 1)
      have e : ((w₁, w₂) : ℂ × ℂ) + angShift (0, 1) = (w₁, w₂ + 2 * π) := by
        ext <;> simp [angShift]
      rwa [e] at h2
    · rfl
  · rw [hGF w₁ w₂ ⟨h1, h2⟩]
    exact hB _ ⟨h1, h2⟩

/-- The Fourier coefficient in the first angle is holomorphic in the second one. -/
theorem differentiableOn_fcoeff_snd {F : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (polyStrip r)) (hB : ∀ β ∈ polyStrip r, ‖F β‖ ≤ B) (k : ℤ) :
    DifferentiableOn ℂ (fun w₂ => fcoeff (fun w₁ => F (w₁, w₂)) k) {w : ℂ | |w.im| < r} := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hmem : ∀ (x : ℝ), ∀ w ∈ {w : ℂ | |w.im| < r}, ((x : ℂ), w) ∈ polyStrip r := fun x w hw =>
    ⟨by simpa using hr, hw⟩
  unfold fcoeff
  refine DifferentiableOn.const_mul ?_ _
  simp only [intervalIntegral.integral_of_le hpi]
  refine differentiableOn_integral_of_bound (isOpen_imStrip r) (g := fun _ => B) (fun w hw => ?_)
    ?_ ?_ ?_
  · have h1 : Continuous fun x : ℝ => F ((x : ℂ), w) :=
      hF.continuousOn.comp_continuous (by fun_prop) fun x => hmem x w hw
    exact (h1.mul (by fun_prop)).aestronglyMeasurable
  · exact integrable_const B
  · refine Filter.Eventually.of_forall fun x w hw => ?_
    have h4 : ‖cexp (-(I * k * x))‖ = 1 := by
      rw [show -(I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h4, mul_one]
    exact hB _ (hmem x w hw)
  · refine Filter.Eventually.of_forall fun x => DifferentiableOn.mul_const ?_ _
    exact hF.comp (f := fun w : ℂ => ((x : ℂ), w)) (by fun_prop) fun w hw => hmem x w hw

/-- **The Fourier series in two angles**: `F(β) = Σ_k c_k(F) e^{ik·β}` on `𝕋²_r` for `F`
holomorphic, bounded and `2π`-periodic there. -/
theorem eq_tsum_cK {F : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (polyStrip r))
    (hper : ∀ β ∈ polyStrip r, ∀ m, F (β + angShift m) = F β)
    (hB : ∀ β ∈ polyStrip r, ‖F β‖ ≤ B) {β : ℂ × ℂ} (hβ : β ∈ polyStrip r) :
    F β = ∑' k : ℤ × ℤ, cK F k * cexp (I * (k.1 * β.1 + k.2 * β.2)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB β hβ)
  obtain ⟨r', h1, h2⟩ := exists_between (max_lt hβ.1 hβ.2)
  have h1a := (le_max_left _ _).trans_lt h1
  have h1b := (le_max_right _ _).trans_lt h1
  have hr'0 : 0 < r' := (abs_nonneg _).trans_lt h1a
  have hdec := norm_cK_le_strip hr hF hper hB
  -- the double series converges absolutely
  have hterm : ∀ k : ℤ × ℤ, ‖cK F k * cexp (I * (k.1 * β.1 + k.2 * β.2))‖
      ≤ B * (Real.exp (-((r - r') * |(k.1 : ℝ)|)) * Real.exp (-((r - r') * |(k.2 : ℝ)|))) := by
    intro k
    rw [norm_mul]
    calc ‖cK F k‖ * ‖cexp (I * (k.1 * β.1 + k.2 * β.2))‖
        ≤ B * Real.exp (-(r * kabs k)) * Real.exp (r' * kabs k) :=
          mul_le_mul (hdec k) (norm_cexp_le h1a.le h1b.le) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          unfold kabs
          ring
  have hs1 := summable_exp_abs_int (r := r - r') (by linarith)
  have hsum : Summable fun k : ℤ × ℤ => cK F k * cexp (I * (k.1 * β.1 + k.2 * β.2)) :=
    Summable.of_norm_bounded ((hs1.mul_of_nonneg hs1 (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).mul_left B) hterm
  rw [hsum.tsum_prod]
  -- the series in the first angle
  have hF1 : DifferentiableOn ℂ (fun w₁ => F (w₁, β.2)) {w : ℂ | |w.im| < r} :=
    hF.comp (f := fun w₁ : ℂ => (w₁, β.2)) (by fun_prop) fun w hw => ⟨hw, hβ.2⟩
  have e1 := eq_tsum_fcoeff_strip hr hF1 (fun w hw => by
    have h3 := hper (w, β.2) ⟨hw, hβ.2⟩ (1, 0)
    have e : ((w, β.2) : ℂ × ℂ) + angShift (1, 0) = (w + 2 * π, β.2) := by
      ext <;> simp [angShift]
    rwa [e] at h3) (fun w hw => hB _ ⟨hw, hβ.2⟩) h2 hr'0 h1a
  rw [show F β = F (β.1, β.2) from rfl, e1]
  refine tsum_congr fun k₁ => ?_
  -- the series in the second angle
  have e2 := eq_tsum_fcoeff_strip hr (differentiableOn_fcoeff_snd hr hF hB k₁) (fun w hw => by
    unfold fcoeff
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h3 := hper ((x : ℂ), w) ⟨by simpa using hr, hw⟩ (0, 1)
    have e : (((x : ℂ), w) : ℂ × ℂ) + angShift (0, 1) = ((x : ℂ), w + 2 * π) := by
      ext <;> simp [angShift]
    rw [e] at h3
    simp only
    rw [h3]) (M := B) (fun w hw => by
      have h3 : Continuous fun x : ℝ => F ((x : ℂ), w) :=
        hF.continuousOn.comp_continuous (by fun_prop) fun x => ⟨by simpa using hr, hw⟩
      exact norm_fcoeff_le_of_real h3 (fun x => hB _ ⟨by simpa using hr, hw⟩) k₁) h2 hr'0 h1b
  rw [e2, ← tsum_mul_right]
  refine tsum_congr fun k₂ => ?_
  unfold cK
  rw [fcoeff2_eq, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-! ## The derivatives of the series -/

/-- The family `c_k`, constant in `y`. -/
theorem finNorm_const {ρ : ℝ} {c : ℤ × ℤ → ℂ}
    (hc : Summable fun k => Real.exp (ρ * kabs k) * ‖c k‖) : FinNorm ρ 0 fun k _ => c k := by
  refine ⟨fun k => continuous_const, hc.of_nonneg_of_le (fun k => ?_) fun k => ?_⟩
  · exact mul_nonneg (Real.exp_pos _).le (supY_nonneg le_rfl continuous_const)
  · exact mul_le_mul_of_nonneg_left (supY_le le_rfl fun _ _ => le_rfl) (Real.exp_pos _).le

/-- The family `i (k · v) c_k` of the derivative in the direction `v`. -/
theorem summable_angLin {ρ ρ' : ℝ} (hρ' : ρ' < ρ) {c : ℤ × ℤ → ℂ}
    (hc : Summable fun k => Real.exp (ρ * kabs k) * ‖c k‖) (v : ℂ × ℂ) :
    Summable fun k => Real.exp (ρ' * kabs k) * ‖angLin k v * c k‖ := by
  refine (hc.mul_left ((ρ - ρ')⁻¹ * ‖v‖)).of_nonneg_of_le (fun k => by positivity) fun k => ?_
  rw [norm_mul]
  have h1 : ‖angLin k v‖ ≤ kabs k * ‖v‖ :=
    (angLin k).le_of_opNorm_le (norm_angLin_le k) v
  have h2 := kabs_mul_exp_le hρ' k
  calc Real.exp (ρ' * kabs k) * (‖angLin k v‖ * ‖c k‖)
      ≤ Real.exp (ρ' * kabs k) * (kabs k * ‖v‖ * ‖c k‖) := by gcongr
    _ = (kabs k * Real.exp (ρ' * kabs k)) * (‖v‖ * ‖c k‖) := by ring
    _ ≤ ((ρ - ρ')⁻¹ * Real.exp (ρ * kabs k)) * (‖v‖ * ‖c k‖) := by gcongr
    _ = _ := by ring

/-- **The derivative of the series term by term**:
`∂_v Σ_k c_k e^{ik·β} = Σ_k i (k · v) c_k e^{ik·β}` on `𝕋²_{ρ'}`, `ρ' < ρ`. -/
theorem dir2_series {ρ ρ' : ℝ} (hρ' : ρ' < ρ) {c : ℤ × ℤ → ℂ}
    (hc : Summable fun k => Real.exp (ρ * kabs k) * ‖c k‖) (v : ℂ × ℂ) {β : ℂ × ℂ}
    (hβ : β ∈ polyStrip ρ') :
    dir2 v (fun β => ∑' k : ℤ × ℤ, c k * cexp (I * (k.1 * β.1 + k.2 * β.2))) β
      = ∑' k : ℤ × ℤ, angLin k v * c k * cexp (I * (k.1 * β.1 + k.2 * β.2)) := by
  have h0 : (0 : ℝ) ∈ Icc (-0) (0 : ℝ) := by simp
  have h1 := hasFDerivAt_evalF_angle hρ' (finNorm_const hc) h0 hβ
  have hs : Summable fun k : ℤ × ℤ =>
      (c k * cexp (I * (k.1 * β.1 + k.2 * β.2))) • angLin k :=
    Summable.of_norm_bounded ((finNorm_const hc).summable.mul_left (ρ - ρ')⁻¹)
      fun k => norm_dEvalF_term_le hρ' (finNorm_const hc) h0 hβ.1.le hβ.2.le k
  have hm := (ContinuousLinearMap.apply ℂ ℂ v).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at hm
  unfold dir2
  change fderiv ℂ (fun β => evalF (fun k _ => c k) 0 β) β v = _
  rw [h1.fderiv]
  unfold dEvalF
  rw [hm]
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_eq_mul]
  ring

end Separatrix.Dynamics
