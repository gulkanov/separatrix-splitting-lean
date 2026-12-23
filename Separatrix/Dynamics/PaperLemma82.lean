module

public import Separatrix.Dynamics.PaperSec89
public import Separatrix.Dynamics.BackgroundHolo

/-!
# Lemma 8.2 in the paper's form

Section 8.2. The solution of (E1) depends analytically on the amplitude `z`, hence so do
the modes of the background `E_B` on the segment, the solution `H_B` of Lemma 7.2
(`BackgroundHolo.lean`) and the change of the angle `a(0, b)`. This gives the analyticity of
`𝒳_h = i h² e^{a/h} Ξ₁(0)`.

* `EBmode_holo`: the modes of `E_B(iy, ·; z)` are holomorphic in `z`.
* `angle_zero_holo`: `z ↦ a_z(0, b)` is holomorphic.
* `Xh_eq_XD`, `Xh_holo`: **`𝒳_h` is holomorphic in `z`**.
* `Main.lemma_8_2`: **Lemma 8.2**, items 1–4, without hypotheses.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

section

variable {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h κ₀ ρ ς AE K : ℝ}

/-- The modes of `E_B(iy, ·; z)` are holomorphic in `z`. -/
theorem EBmode_holo (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hκ₁h : 0 ≤ κ₁ * h) (hσ : 0 < σ) {yS : ℝ} (hyS : 0 ≤ yS) (hySlt : yS < aSing - κ₁ * h)
    {U : Set ℂ} (hU : IsOpen U) (hUR : U ⊆ ball (0 : ℂ) (R₀ + 1)) {B : ℝ}
    (hB : ∀ z ∈ U, ∀ y ∈ Icc (-yS) yS, ∀ x : ℝ, ‖Ebar (TSol g h) z ((y : ℂ) * I) x‖ ≤ B) (k : ℤ)
    (y : ℝ) : DifferentiableOn ℂ (fun z => EBmode (TSol g h) z yS k y) U := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hy := clampY_mem hyS y
  have hyabs : |clampY yS y| < aSing - κ₁ * h := (abs_le.mpr ⟨hy.1, hy.2⟩).trans_lt hySlt
  have hu : ((clampY yS y : ℝ) : ℂ) * I ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := seg_mem_D hϱ₂ hyabs
  have hu' : -(((clampY yS y : ℝ) : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    rw [neg_iy]
    exact seg_mem_D hϱ₂ (by rwa [abs_neg])
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ strip σ ∧ -(x : ℂ) ∈ strip σ := fun x => by
    constructor
    · change |(x : ℂ).im| < σ
      simpa using hσ
    · change |(-(x : ℂ)).im| < σ
      simpa using hσ
  unfold EBmode fcoeff
  refine DifferentiableOn.const_mul ?_ _
  simp only [intervalIntegral.integral_of_le hpi]
  refine differentiableOn_integral_of_bound hU (g := fun _ => B) (fun z hz => ?_)
    (integrable_const B) ?_ ?_
  · have h1 := Ebar_holo_angle hT hϱ₁ hϱ₂ hκ₁h (mem_ball_zero_iff.mp (hUR hz)) hyabs le_rfl
    have h2 : Continuous fun x : ℝ => Ebar (TSol g h) z (((clampY yS y : ℝ) : ℂ) * I) x :=
      h1.continuousOn.comp_continuous continuous_ofReal fun x => (hreal x).1
    exact (h2.mul (by fun_prop)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x z hz => ?_
    have h4 : ‖cexp (-(I * k * x))‖ = 1 := by
      rw [show -(I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h4, mul_one]
    exact hB z hz _ hy x
  · refine Filter.Eventually.of_forall fun x => DifferentiableOn.mul_const ?_ _
    unfold Ebar
    refine DifferentiableOn.div_const (DifferentiableOn.add ?_ ?_) _
    · exact (Eu_holo_z hT hϱ₁ hκ₁h (hreal x).1).comp
        (f := fun z : ℂ => (z, ((clampY yS y : ℝ) : ℂ) * I)) (by fun_prop) fun z hz => ⟨hUR hz, hu⟩
    · exact (Eu_holo_z hT hϱ₁ hκ₁h (hreal x).2).comp
        (f := fun z : ℂ => (z, -(((clampY yS y : ℝ) : ℂ) * I))) (by fun_prop)
        fun z hz => ⟨hUR hz, hu'⟩

/-- **The change of the angle at `u = 0` is holomorphic in the amplitude.** -/
theorem angle_zero_holo (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁)
    (hϱ₂ : 0 < ϱ₂) (hκ₁h : 0 ≤ κ₁ * h) (hσ : 0 < σ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hκa : κ₀ * h < aSing) (hκ₁₀ : κ₁ * h < κ₀ * h) (hAκ : 40 * AE ≤ κ₀) (hς : 0 < ς)
    (hςρ : 4 * ς < ρ) {a : ℂ → ℝ → ℂ → ℂ}
    (hA : ∀ z ∈ ball (0 : ℂ) R₀, ∃ W₀ H₀ : ℝ → ℂ,
      OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K (a z) W₀ H₀)
    (hF : ∀ z ∈ ball (0 : ℂ) R₀, AngleFix g h z κ₀ ρ ς AE (a z 0)) {b : ℂ}
    (hb : |b.im| < ρ - 3 * ς) : DifferentiableOn ℂ (fun z => a z 0 b) (ball 0 R₀) := by
  have hκ0 : 0 < κ₀ := by linarith
  have hρ : 0 < ρ := by linarith
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hUR : ball (0 : ℂ) R₀ ⊆ ball 0 (R₀ + 1) := ball_subset_ball (by linarith)
  have hex : ∀ z, ∃ HB : ℤ → ℝ → ℂ, z ∈ ball (0 : ℂ) R₀ →
      FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
      normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
      (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
        dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
          - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y) ∧
      (∀ θ : ℂ, |θ.im| < ρ → ‖∑' k : ℤ, ((1 / h : ℝ) : ℂ) * gOpNZ h (aSing - κ₀ * h)
        (-(EBmode (TSol g h) z (aSing - κ₀ * h))
          - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k 0
            * cexp (I * (k * θ))‖ ≤ ς / 8) ∧
      ∀ b : ℂ, |b.im| < ρ - 3 * ς → |(a z 0 b).im| < ρ - ς ∧
        a z 0 b - ∑' k : ℤ, ((1 / h : ℝ) : ℂ) * gOpNZ h (aSing - κ₀ * h)
          (-(EBmode (TSol g h) z (aSing - κ₀ * h))
            - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k 0
              * cexp (I * (k * a z 0 b)) = b := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R₀
    · obtain ⟨-, -, HB, h1⟩ := hF z hz
      exact ⟨HB, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose HB hHB using hex
  have H : BgFam ρ aSing h κ₀ AE (ball (0 : ℂ) R₀)
      (fun z => EBmode (TSol g h) z (aSing - κ₀ * h)) HB :=
    { E_fin := fun z hz => (hF z hz).1
      E_norm := fun z hz => (hF z hz).2.1
      E_clamp := fun z k y => by
        unfold EBmode
        rw [clampY_of_mem (clampY_mem hyS0 y)]
      E_holo := EBmode_holo hT hϱ₁ hϱ₂ hκ₁h hσ hyS0 (by linarith) isOpen_ball hUR (B := 1 / 2)
        fun z hz y hy x => by
          obtain ⟨W₀, H₀, h1⟩ := hA z hz
          exact h1.E_bound y hy x (by simpa using (by linarith : 0 < ρ - ς))
      H_fin := fun z hz => (hHB z hz).1
      H_norm := fun z hz => (hHB z hz).2.1
      H_fix := fun z hz => (hHB z hz).2.2.1 }
  have hW := H.W_holo isOpen_ball hρ hh hκ hκa.le hAκ
  refine angle_holo isOpen_ball (w := fun z k => ((1 / h : ℝ) : ℂ) * gOpNZ h (aSing - κ₀ * h)
    (-(EBmode (TSol g h) z (aSing - κ₀ * h))
      - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) (HB z)) k 0)
    (C := 1 / h * (κ₀⁻¹ * (18 * AE * h))) hς (by linarith) (fun k => (hW k).1.const_mul _)
    (fun z hz k => ?_) (fun z θ => rfl) (fun z hz θ hθ => (hHB z hz).2.2.2.1 θ hθ) le_rfl hb
    fun z hz => (hHB z hz).2.2.2.2 b hb
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 1 / h * ‖gOpNZ h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) (HB z)) k 0‖
      ≤ 1 / h * (κ₀⁻¹ * Real.exp (-(ρ * |(k : ℝ)|)) * (18 * AE * h)) :=
        mul_le_mul_of_nonneg_left ((hW k).2 z hz) (by positivity)
    _ = 1 / h * (κ₀⁻¹ * (18 * AE * h)) * Real.exp (-(ρ * |(k : ℝ)|)) := by ring

/-- `𝒳_h` through the first coefficient of `X(0, ·) = 𝒟(0, a(0, ·))`. -/
theorem Xh_eq_XD (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hκ₁h : 0 ≤ κ₁ * h) (hh : 0 < h) {z : ℂ} (hz1 : ‖z‖ < R₀ + 1) {yS r r' : ℝ} (hyS : 0 < yS)
    (hySlt : yS < aSing - κ₁ * h) (hr : 0 < r) (hr' : r' ≤ σ) {a : ℝ → ℂ → ℂ} {W₀ H₀ : ℝ → ℂ}
    (hA : OneAngle g h z yS r r' K a W₀ H₀) :
    Xh g h z a = I * (h : ℂ) ^ 2 * (Real.exp (aSing / h) : ℂ)
      * (-(1 / h : ℂ) * (I * fcoeff (XD g h z a 0) 1)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-yS) yS := ⟨by linarith, hyS⟩
  have hreal : ∀ x : ℝ, |(x : ℂ).im| < r := fun x => by simpa using hr
  have hd : DifferentiableOn ℂ (XD g h z a 0) {b : ℂ | |b.im| < r} := fun b hb =>
    (XD_deriv hA hT hϱ₁ hϱ₂ hh hκ₁h hz1 hySlt hr' h0 hb).2.differentiableWithinAt
  have h1 : fcoeff (fun b => deriv (XD g h z a 0) b) 1 = I * (1 : ℤ) * fcoeff (XD g h z a 0) 1 := by
    refine fcoeff_deriv_of_periodic (fun x => ?_) ?_ ?_ 1
    · exact ((hd.differentiableAt ((isOpen_imStrip r).mem_nhds (hreal x))).hasDerivAt).comp_ofReal
    · exact (hd.deriv (isOpen_imStrip r)).continuousOn.comp_continuous continuous_ofReal hreal
    · have h2 := XD_per hA (Ioo_subset_Icc_self h0) (b := 0) (by simpa using hr)
      rw [zero_add] at h2
      rw [show ((2 * π : ℝ) : ℂ) = 2 * π by push_cast; ring, h2, Complex.ofReal_zero]
  unfold Xh
  congr 1
  have h3 : fcoeff (XiD g h z a 0) 1 = -(1 / h : ℂ) * fcoeff (fun b => deriv (XD g h z a 0) b) 1 :=
    fcoeff_const_mul _ _ _
  rw [h3, h1]
  simp

/-- **`𝒳_h` is holomorphic in the amplitude `z`** (Lemma 8.2, item 3, the first claim). -/
theorem Xh_holo (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁)
    (hϱ₂ : 0 < ϱ₂) (hκ₁h : 0 ≤ κ₁ * h) (hσ : 0 < σ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hκa : κ₀ * h < aSing) (hκ₁₀ : κ₁ * h < κ₀ * h) (hAκ : 40 * AE ≤ κ₀) (hς : 0 < ς)
    (hςρ : 4 * ς < ρ) (hρσ : ρ ≤ σ) {a : ℂ → ℝ → ℂ → ℂ}
    (hA : ∀ z ∈ ball (0 : ℂ) R₀, ∃ W₀ H₀ : ℝ → ℂ,
      OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K (a z) W₀ H₀)
    (hF : ∀ z ∈ ball (0 : ℂ) R₀, AngleFix g h z κ₀ ρ ς AE (a z 0)) :
    DifferentiableOn ℂ (fun z => Xh g h z (a z)) (ball 0 R₀) := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hyS : 0 < aSing - κ₀ * h := by linarith
  have h0 : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := ⟨by linarith, hyS⟩
  have hUR : ball (0 : ℂ) R₀ ⊆ ball 0 (R₀ + 1) := ball_subset_ball (by linarith)
  have hr : 0 < ρ - 3 * ς := by linarith
  have hreal : ∀ x : ℝ, |(x : ℂ).im| < ρ - 3 * ς := fun x => by simpa using hr
  have hD0 : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have h1 := seg_mem_D (ϱ₁ := ϱ₁) (κ₁ := κ₁) (h := h) hϱ₂ (y := 0) (by
      rw [abs_zero]
      linarith)
    simpa using h1
  -- the solution at `u = 0` as a function of `(θ, z)`
  have hTj : DifferentiableOn ℂ (fun p : ℂ × ℂ => DS g h p.2 (((0 : ℝ) : ℂ) * I, p.1))
      (strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) := by
    intro p hp
    have hneg : -p.1 ∈ strip σ := by
      change |(-p.1).im| < σ
      rw [Complex.neg_im, abs_neg]
      exact hp.1
    have e1 : ((0 : ℝ) : ℂ) * I = 0 := by simp
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => TSol g h 0 p.1 p.2) p :=
      DifferentiableAt.comp (g := fun q : ℂ × ℂ × ℂ => TSol g h q.1 q.2.1 q.2.2)
        (f := fun p : ℂ × ℂ => ((0, p.1, p.2) : ℂ × ℂ × ℂ)) p
        (hT.analytic (0, p.1, p.2) ⟨hD0, hp.1, hp.2⟩).differentiableAt (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => TSol g h 0 (-p.1) p.2) p :=
      DifferentiableAt.comp (g := fun q : ℂ × ℂ × ℂ => TSol g h q.1 q.2.1 q.2.2)
        (f := fun p : ℂ × ℂ => ((0, -p.1, p.2) : ℂ × ℂ × ℂ)) p
        (hT.analytic (0, -p.1, p.2) ⟨hD0, hneg, hp.2⟩).differentiableAt (by fun_prop)
    have h3 : (fun p : ℂ × ℂ => DS g h p.2 (((0 : ℝ) : ℂ) * I, p.1))
        = fun p => TSol g h 0 p.1 p.2 + TSol g h 0 (-p.1) p.2 := by
      funext p
      unfold DS
      simp only [e1, neg_zero]
    rw [h3]
    exact (h1.add h2).differentiableWithinAt
  -- a bound on the compact set of the values of the angle
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -(ρ - 3 * ς)) (b := 2 * π + (ρ - 3 * ς))).reProdIm
    (isCompact_Icc (a := -(ρ - ς)) (b := ρ - ς))).prod (isCompact_closedBall (0 : ℂ) R₀)
      |>.exists_bound_of_continuousOn (hTj.continuousOn.mono fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        rw [Complex.mem_reProdIm] at h1
        refine ⟨?_, ?_⟩
        · have h3 := abs_le.mpr ⟨h1.2.1, h1.2.2⟩
          change |p.1.im| < σ
          linarith
        · rw [mem_ball_zero_iff]
          have := mem_closedBall_zero_iff.mp h2
          linarith)
  have hang := fun b (hb : |b.im| < ρ - 3 * ς) => angle_zero_holo hT hϱ₁ hϱ₂ hκ₁h hσ hh hκ hκa hκ₁₀
    hAκ hς hςρ hA hF (b := b) hb
  have hmem : ∀ z ∈ ball (0 : ℂ) R₀, ∀ x : ℝ,
      |(a z 0 x).im| < ρ - ς ∧ ‖a z 0 x - x‖ ≤ ρ - 3 * ς := by
    intro z hz x
    obtain ⟨W₀, H₀, h1⟩ := hA z hz
    refine ⟨h1.mem 0 (Ioo_subset_Icc_self h0) x (hreal x),
      (h1.near 0 (Ioo_subset_Icc_self h0) x (hreal x)).trans (by linarith)⟩
  have hint : DifferentiableOn ℂ (fun z => fcoeff (XD g h z (a z) 0) 1) (ball 0 R₀) := by
    unfold fcoeff
    refine DifferentiableOn.const_mul ?_ _
    simp only [intervalIntegral.integral_of_le hpi]
    refine differentiableOn_integral_of_bound isOpen_ball (g := fun _ => B) (fun z hz => ?_)
      (integrable_const B) ?_ ?_
    · obtain ⟨W₀, H₀, h1⟩ := hA z hz
      have h2 : DifferentiableOn ℂ (XD g h z (a z) 0) {b : ℂ | |b.im| < ρ - 3 * ς} := fun b hb =>
        (XD_deriv h1 hT hϱ₁ hϱ₂ hh hκ₁h (mem_ball_zero_iff.mp (hUR hz)) (by linarith)
          (by linarith) h0 hb).2.differentiableWithinAt
      have h3 : Continuous fun x : ℝ => XD g h z (a z) 0 x :=
        h2.continuousOn.comp_continuous continuous_ofReal hreal
      exact (h3.mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun x hx z hz => ?_
      have h4 : ‖cexp (-(I * (1 : ℤ) * x))‖ = 1 := by
        rw [show -(I * ((1 : ℤ) : ℂ) * (x : ℂ)) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, h4, mul_one]
      obtain ⟨h1, h2⟩ := hmem z hz x
      refine hB (a z 0 x, z) ⟨?_, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz).le⟩
      rw [Complex.mem_reProdIm]
      have h5 := abs_le.mp ((Complex.abs_re_le_norm _).trans h2)
      rw [Complex.sub_re, Complex.ofReal_re] at h5
      have h6 := abs_lt.mp h1
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, h6.1.le, h6.2.le⟩
    · refine Filter.Eventually.of_forall fun x => DifferentiableOn.mul_const ?_ _
      exact hTj.comp (f := fun z : ℂ => (a z 0 x, z))
        ((hang x (hreal x)).prodMk differentiableOn_id) fun z hz =>
          ⟨(hmem z hz x).1.trans (by linarith), hUR hz⟩
  refine ((hint.const_mul (I)).const_mul (-(1 / h : ℂ))).const_mul
    (I * (h : ℂ) ^ 2 * (Real.exp (aSing / h) : ℂ)) |>.congr fun z hz => ?_
  obtain ⟨W₀, H₀, h1⟩ := hA z hz
  exact Xh_eq_XD hT hϱ₁ hϱ₂ hκ₁h hh (mem_ball_zero_iff.mp (hUR hz)) hyS (by linarith) hr
    (by linarith) h1

end

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

open scoped Nat in
/-- **Lemma 8.2** for the solution `T^u` of (E1), without hypotheses. `𝒟 = T^u - T^s` (`DS`),
`𝓙(x, θ; z) = lim_{h → 0} h² ∂_u 𝒟(i(a - xh), θ; z)` (`Jlim`, formula (8.6)),
`𝒳_h = i h² e^{a/h} Ξ₁(0)` (`Xh`), `U_h(zg) = -∂²_θ 𝒟(0, 0)/(2 L_h)` (`Uh`), and `a_{h,z}` is the
change of the angle of Lemma 7.2 on the segment `|y| ≤ a - κ₀h` (`OneAngle`), `ρ₂ = ρ - 3ς`. There
are constants with the following properties for `0 < h < h₁`, `|z| ≤ R₀`.
1. `|h² ∂_u 𝒟(i(a - xh), θ)| ≤ C₈ e^{-x}` for `κ₆ ≤ x ≤ a/h`, `|Im θ| < ρ₂/2`; for `x ≥ κ₆` the
   limit `𝓙` exists, `|𝓙(x, θ; z)| ≤ C₈ e^{-x}`, and `𝓙` is analytic in `(θ, z)`.
2. The limit `χ[zg] = lim_{x → ∞} i e^x 𝓙^{[1]}(x; z)` exists (for every `z`), is analytic in `z`,
   and `χ[0] = 0`.
3. `𝒳_h` is analytic in `z`, `|𝒳_h| ≤ C₈`, and `𝒳_h → χ[zg]` locally uniformly on `|z| < R₀`.
4. `|U_h(zg) - 𝒳_h| ≤ C₈ h`; `U_h(zg) → χ[zg]` locally uniformly, and all the Taylor coefficients of
   `U_h(zg)` at zero converge to those of `χ[zg]`.

The paper has `κ₆ = κ₀ + 2`; here `κ₆` is a possibly larger constant. -/
theorem lemma_8_2 {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ} (hR₀ : 0 < R₀) {σ : ℝ} (hσ : 0 < σ)
    {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ (κ₀ K κ₆ h₁ C₈ : ℝ) (a : ℝ → ℂ → ℝ → ℂ → ℂ), 0 < κ₆ ∧ 0 < h₁ ∧ 0 ≤ C₈ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∃ W₀ H₀ : ℝ → ℂ,
        OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K (a h z) W₀ H₀) ∧
      -- item 1
      ((∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ x : ℝ, κ₆ ≤ x → x * h ≤ aSing →
          ∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
            ‖(h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)‖
              ≤ C₈ * Real.exp (-x)) ∧
        (∀ x : ℝ, κ₆ ≤ x → ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ,
          Tendsto (fun h : ℝ => (h : ℂ) ^ 2
            * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) (𝓝[>] 0)
              (𝓝 (Jlim g x θ z))) ∧
        (∀ x : ℝ, κ₆ ≤ x → ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
          ‖Jlim g x θ z‖ ≤ C₈ * Real.exp (-x)) ∧
        ∀ x : ℝ, κ₆ ≤ x → AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Jlim g x p.1 p.2)
          (strip σ ×ˢ ball (0 : ℂ) R₀)) ∧
      -- item 2
      ((∀ z : ℂ, Tendsto (fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1)
          atTop (𝓝 (chiStokes g z))) ∧
        DifferentiableOn ℂ (chiStokes g) (ball 0 R₀) ∧ chiStokes g 0 = 0) ∧
      -- item 3
      ((∀ h : ℝ, 0 < h → h < h₁ → DifferentiableOn ℂ (fun z => Xh g h z (a h z)) (ball 0 R₀) ∧
          ∀ z : ℂ, ‖z‖ ≤ R₀ → ‖Xh g h z (a h z)‖ ≤ C₈) ∧
        TendstoLocallyUniformlyOn (fun h z => Xh g h z (a h z)) (chiStokes g) (𝓝[>] 0)
          (ball 0 R₀)) ∧
      -- item 4
      (∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
          ‖Uh g h z - Xh g h z (a h z)‖ ≤ C₈ * h) ∧
        TendstoLocallyUniformlyOn (fun h : ℝ => Uh g h) (chiStokes g) (𝓝[>] 0) (ball 0 R₀) ∧
        ∀ k : ℕ, Tendsto (fun h : ℝ => iteratedDeriv k (Uh g h) 0 / (k ! : ℂ)) (𝓝[>] 0)
          (𝓝 (iteratedDeriv k (chiStokes g) 0 / (k ! : ℂ))) := by
  obtain ⟨κ₀, K, κ₆, h₁, C₈, AE, κ₂, C_E, hκ₆, hh₁, hC₈, hκ2, hκAE, hκ₂0, hκ₂κ, hmain⟩ :=
    lemma_8_2_core_TSol hR₀ hg hσ hρσ hς hςρ
  obtain ⟨κ₆', C₈', -, hC₈', hJ⟩ := norm_Jlim_le E2_holds hR₀ hg hσ hρσ hς hςρ
  obtain ⟨κ₇, -, hJa⟩ := Jlim_analytic E2_holds hg hR₀ hσ
  obtain ⟨κ₈, -, hJt⟩ := tendsto_Jlim E2_holds hR₀ hg hσ
  obtain ⟨l1, l2, -, l4⟩ := lemma_8_2_TSol E2_holds hg hR₀
  have hex : ∀ (h : ℝ) (z : ℂ), ∃ a : ℝ → ℂ → ℂ, 0 < h → h < h₁ → ‖z‖ ≤ R₀ →
      (∃ W₀ H₀ : ℝ → ℂ, OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K a W₀ H₀) ∧
      AngleFix g h z κ₀ ρ ς AE (a 0) ∧ ‖Xh g h z a‖ ≤ C₈ ∧ ‖Uh g h z - Xh g h z a‖ ≤ C₈ * h ∧
      ∀ x : ℝ, κ₆ ≤ x → x * h ≤ aSing → ∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
        ‖(h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)‖
          ≤ C₈ * Real.exp (-x) := by
    intro h z
    by_cases hc : 0 < h ∧ h < h₁ ∧ ‖z‖ ≤ R₀
    · obtain ⟨a, W₀, H₀, hA, hF, hX, hUX, hx⟩ := (hmain h hc.1 hc.2.1).2.2 z hc.2.2
      exact ⟨a, fun _ _ _ => ⟨⟨W₀, H₀, hA⟩, hF, hX, hUX, fun x h1 h2 => (hx x h1 h2).1⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose a ha using hex
  have hle : ∀ x : ℝ, C₈ * Real.exp (-x) ≤ max C₈ C₈' * Real.exp (-x) ∧
      C₈' * Real.exp (-x) ≤ max C₈ C₈' * Real.exp (-x) := fun x =>
    ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le⟩
  have hx6 : ∀ x : ℝ, max (max κ₆ κ₆') (max κ₇ κ₈ + 1) ≤ x →
      κ₆ ≤ x ∧ κ₆' ≤ x ∧ κ₇ < x ∧ κ₈ < x := by
    intro x hx
    have h1 := (le_max_left (max κ₆ κ₆') (max κ₇ κ₈ + 1)).trans hx
    have h2 := (le_max_right (max κ₆ κ₆') (max κ₇ κ₈ + 1)).trans hx
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1,
      by linarith [le_max_left κ₇ κ₈], by linarith [le_max_right κ₇ κ₈]⟩
  refine ⟨κ₀, K, max (max κ₆ κ₆') (max κ₇ κ₈ + 1), h₁, max C₈ C₈', a,
    lt_max_of_lt_left (lt_max_of_lt_left hκ₆), hh₁,
    hC₈.trans (le_max_left _ _), fun h hh hlt z hz => (ha h z hh hlt hz).1,
    ⟨fun h hh hlt z hz x hx hxa θ hθ => ((ha h z hh hlt hz).2.2.2.2 x
        (hx6 x hx).1 hxa θ hθ).trans (hle x).1,
      fun x hx z hz θ hθ => hJt z hz θ hθ x (hx6 x hx).2.2.2,
      fun x hx z hz θ hθ => (hJ x (hx6 x hx).2.1 z hz θ hθ).trans (hle x).2,
      fun x hx => hJa x (hx6 x hx).2.2.1⟩,
    ⟨fun z => (chiStokes_spec E2_holds hg z).1, l1, chiStokes_zero E2_holds hg⟩,
    ⟨fun h hh hlt => ⟨?_, fun z hz => ((ha h z hh hlt hz).2.2.1).trans (le_max_left _ _)⟩, ?_⟩,
    fun h hh hlt z hz => ((ha h z hh hlt hz).2.2.2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le), l2, l4⟩
  · obtain ⟨hκa, hT, -⟩ := hmain h hh hlt
    exact Xh_holo hT zero_le_one two_pos (mul_nonneg hκ₂0 hh.le) hσ hh hκ2 hκa
      (mul_lt_mul_of_pos_right hκ₂κ hh) hκAE hς hςρ (by linarith)
      (fun z hz => (ha h z hh hlt (mem_ball_zero_iff.mp hz).le).1)
      fun z hz => (ha h z hh hlt (mem_ball_zero_iff.mp hz).le).2.1
  · refine tendstoLocallyUniformlyOn_of_norm_sub_le (C := C₈) l2 ?_
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < h₁ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh₁)
    filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh z hz
    rw [norm_sub_rev]
    exact (ha h z hh hlt (mem_ball_zero_iff.mp hz).le).2.2.2.1

end Separatrix.Main
