module

public import Separatrix.Dynamics.Lemma82TSol

/-!
# The normalized fast entry `U_h(zg)` as a function of `z`

Auxiliary results for Lemma 8.2, items 3 and 4.

* `FS`: the function `𝒟(u, θ; z)` of the three variables; `analyticAt_FS_zero`: it is analytic at
  the points `(0, θ, z)`, `|Im θ| < σ`, `|z| < R₀ + 1`.
* `Uh_eq_fderiv`: `∂²_θ 𝒟(0, 0; z)` as an iterated directional derivative of `FS`.
* `Uh_holo_TSol`: **`U_h(zg)` is analytic in `z` for `|z| < R₀`**.
* `Uh_zero_TSol`: `U_h(0) = 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `𝒟(u, θ; z) = T(u, θ; z) + T(-u, -θ; z)` as a function of three variables. -/
def FS (g : TrigPoly) (h : ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  TSol g h p.1 p.2.1 p.2.2 + TSol g h (-p.1) (-p.2.1) p.2.2

/-- `𝒟` is analytic in `(u, θ, z)` at the points `(0, θ, z)`. -/
theorem analyticAt_FS_zero {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hκa : κ₁ * h < aSing) {z : ℂ}
    (hz1 : ‖z‖ < R₀ + 1) {θ : ℂ} (hθ : |θ.im| < σ) : AnalyticAt ℂ (FS g h) (0, θ, z) := by
  have h0 : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have := seg_mem_D (ϱ₁ := ϱ₁) (κ₁ := κ₁) (h := h) hϱ₂ (y := 0) (by simpa using hκa)
    simpa using this
  have hz : z ∈ ball (0 : ℂ) (R₀ + 1) := mem_ball_zero_iff.mpr hz1
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => TSol g h p.1 p.2.1 p.2.2) (0, θ, z) :=
    hT.analytic _ ⟨h0, hθ, hz⟩
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => TSol g h p.1 p.2.1 p.2.2) (-(0 : ℂ), -θ, z) := by
    refine hT.analytic _ ⟨?_, ?_, hz⟩
    · change -(0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
      rwa [neg_zero]
    · change |(-θ).im| < σ
      rwa [Complex.neg_im, abs_neg]
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => ((-p.1, -p.2.1, p.2.2) : ℂ × ℂ × ℂ)) (0, θ, z) :=
    analyticAt_fst.neg.prod ((analyticAt_fst.comp analyticAt_snd).neg.prod
      (analyticAt_snd.comp analyticAt_snd))
  exact h1.add (AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => TSol g h p.1 p.2.1 p.2.2)
    (f := fun p : ℂ × ℂ × ℂ => ((-p.1, -p.2.1, p.2.2) : ℂ × ℂ × ℂ)) (x := (0, θ, z)) h2 h3)

/-- The directional derivative in `θ` of a function of `(u, θ, z)`. -/
def dirTh (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := fderiv ℂ F p ((0 : ℂ), (1 : ℂ), (0 : ℂ))

theorem analyticAt_dirTh {F : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} (hF : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (dirTh F) p := by
  have h1 : AnalyticAt ℂ (fun q => fderiv ℂ F q) p := hF.fderiv
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ), (0 : ℂ))).analyticAt _).comp h1

theorem hasDerivAt_dirTh {F : ℂ × ℂ × ℂ → ℂ} {u θ z : ℂ} (hF : DifferentiableAt ℂ F (u, θ, z)) :
    HasDerivAt (fun θ' => F (u, θ', z)) (dirTh F (u, θ, z)) θ :=
  HasFDerivAt.comp_hasDerivAt_of_eq (f := fun θ' : ℂ => ((u, θ', z) : ℂ × ℂ × ℂ)) _
    hF.hasFDerivAt ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
    rfl

/-- `∂²_θ 𝒟(0, 0; z)` through the directional derivatives of `FS`. -/
theorem d2theta_eq_dirTh {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hκa : κ₁ * h < aSing)
    (hσ : 0 < σ) {z : ℂ} (hz1 : ‖z‖ < R₀ + 1) :
    deriv (fun θ => partTh (DS g h z) (0, θ)) 0 = dirTh (dirTh (FS g h)) (0, 0, z) := by
  have h1 : ∀ θ : ℂ, |θ.im| < σ → partTh (DS g h z) (0, θ) = dirTh (FS g h) (0, θ, z) := by
    intro θ hθ
    have hF := (analyticAt_FS_zero hT hϱ₂ hκa hz1 hθ).differentiableAt
    have hD : DifferentiableAt ℂ (DS g h z) (0, θ) := by
      have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => ((p.1, p.2, z) : ℂ × ℂ × ℂ)) (0, θ) :=
        differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _))
      exact DifferentiableAt.comp (g := FS g h)
        (f := fun p : ℂ × ℂ => ((p.1, p.2, z) : ℂ × ℂ × ℂ)) (0, θ) hF h2
    have h3 : HasDerivAt (fun θ' => DS g h z (0, θ')) (partTh (DS g h z) (0, θ)) θ :=
      HasFDerivAt.comp_hasDerivAt_of_eq (f := fun θ' : ℂ => (((0 : ℂ), θ') : ℂ × ℂ)) _
        hD.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) rfl
    exact h3.unique (hasDerivAt_dirTh hF)
  have h0 : |((0 : ℂ)).im| < σ := by simpa using hσ
  have h2 : (fun θ => partTh (DS g h z) (0, θ)) =ᶠ[𝓝 0] fun θ => dirTh (FS g h) (0, θ, z) := by
    filter_upwards [(isOpen_imStrip σ).mem_nhds h0] with θ hθ
    exact h1 θ hθ
  rw [h2.deriv_eq]
  exact (hasDerivAt_dirTh
    (analyticAt_dirTh (analyticAt_FS_zero hT hϱ₂ hκa hz1 h0)).differentiableAt).deriv

/-- **`U_h(zg)` is analytic in `z`** on `|z| < R₀ + 1` for small `h`. -/
theorem Uh_holo_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      DifferentiableOn ℂ (Uh g h) (ball (0 : ℂ) (R₀ + 1)) ∧ Uh g h 0 = 0 := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨h₂, hh₂, h85⟩ := lemma_8_1_item5_TSol hR₀ hg (σ := 1) one_pos (ϱ₁ := 1) one_pos
    one_lt_two
  refine ⟨min (min h₁ h₂) (aSing / κ₁), by positivity, fun h hh hlt => ?_⟩
  have hlt₁ : h < h₁ := (hlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := (hlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hκa : κ₁ * h < aSing := by
    have h1 := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  have hT := hsol h hh hlt₁
  have hκh : 0 ≤ κ₁ * h := mul_nonneg (by linarith) hh.le
  constructor
  · intro z₀ hz₀
    have hz1 : ‖z₀‖ < R₀ + 1 := mem_ball_zero_iff.mp hz₀
    have h0 : |((0 : ℂ)).im| < (1 : ℝ) := by simp
    have h1 := analyticAt_dirTh (analyticAt_dirTh (analyticAt_FS_zero hT two_pos hκa hz1 h0))
    have h2 : AnalyticAt ℂ (fun z : ℂ => (((0 : ℂ), (0 : ℂ), z) : ℂ × ℂ × ℂ)) z₀ :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    have h3 : DifferentiableAt ℂ (fun z => dirTh (dirTh (FS g h)) (0, 0, z)) z₀ :=
      (AnalyticAt.comp (g := dirTh (dirTh (FS g h)))
        (f := fun z : ℂ => (((0 : ℂ), (0 : ℂ), z) : ℂ × ℂ × ℂ)) (x := z₀) h1 h2).differentiableAt
    have h4 : Uh g h =ᶠ[𝓝 z₀]
        fun z => -dirTh (dirTh (FS g h)) (0, 0, z) / (2 * (Lh h : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      unfold Uh
      rw [d2theta_eq_dirTh hT two_pos hκa one_pos (mem_ball_zero_iff.mp hz)]
    exact ((h3.neg.div_const _).congr_of_eventuallyEq h4).differentiableWithinAt
  · -- at `z = 0` the function `E^u` vanishes
    have hz1 : ‖(0 : ℂ)‖ < R₀ + 1 := by
      rw [norm_zero]
      linarith
    obtain ⟨-, -, hdd⟩ := h85 h hh hlt₂ 0 (by rw [norm_zero]; exact hR₀.le)
    have hseg : (0 : ℂ) ∈ Dout 2 κ₁ h := by
      refine ⟨?_, ?_⟩
      · simpa using hκa
      · simp
    have hE : ∀ θ : ℂ, |θ.im| < 1 → Eu (TSol g h) 0 θ 0 = 0 := by
      intro θ hθ
      have h1 := hT.bound_out 0 hseg θ hθ 0 (by rw [norm_zero]; exact hR₀.le)
      rw [norm_zero, mul_zero, zero_mul, zero_mul, zero_div] at h1
      exact norm_le_zero_iff.mp h1
    have h1 : (fun θ => partU (DS g h 0) (0, θ)) =ᶠ[𝓝 0] fun _ => 0 := by
      have h0 : |((0 : ℂ)).im| < (1 : ℝ) := by simp
      filter_upwards [(isOpen_imStrip 1).mem_nhds h0] with θ hθ
      have h2 := partU_D_eq_of_sol hT zero_le_one hκh hz1 (Or.inr hseg)
        (by rw [neg_zero]; exact Or.inr hseg) (θ := θ) hθ
      have hθ' : |(-θ).im| < 1 := by rwa [Complex.neg_im, abs_neg]
      rw [neg_zero, hE θ hθ, hE (-θ) hθ', sub_zero, mul_zero] at h2
      exact h2
    unfold Uh
    have h3 : deriv (fun θ => partTh (DS g h 0) (0, θ)) 0 = 0 := by
      refine hdd.trans ?_
      have h4 : deriv (fun θ => partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 0
          + TSol g h (-p.1) (-p.2) 0) (0, θ)) 0 = 0 := by
        have h5 := h1.deriv_eq
        rw [deriv_const] at h5
        exact h5
      rw [h4, mul_zero]
    rw [h3, neg_zero, zero_div]

end Separatrix.Dynamics
