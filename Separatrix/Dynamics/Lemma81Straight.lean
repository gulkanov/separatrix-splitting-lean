module

public import Separatrix.Dynamics.Lemma72TSol
public import Separatrix.Dynamics.Lemma81Transport

/-!
# Lemma 8.1: the difference `𝒟 = T^u - T^s` in the straightened coordinates (first step)

The proof of Lemma 8.1 applies Lemma 7.2, item 5, with `S = 0` to the
difference `𝒟(u, θ) = T^u(u, θ) - T^s(u, θ) = T(u, θ) + T(-u, -θ)` on the segment `u = iy`, which
satisfies the transport equation (8.2) `(1 + E) ∂_u 𝒟 + h^{-1} ∂_θ 𝒟 = 0`. Here this hypothesis of
item 5 is verified for the solution `TSol` of (E1): with `𝒟(y, α) = T(iy, α₂) + T(-iy, -α₂)`
(independent of `α₁`), `∂_u = -i ∂_y` on the segment and `E` the Fourier series of the modes of
`½ (E^u + E^s)` (`evalF_EBmode_eq_Ebar`),
`(1 + E)(-i ∂_y 𝒟) + ω · ∂_α 𝒟 = 0` for every `ω = (ν, 1/h)`.

* `formula_8_2_of_sol`: formula (8.2) for a given solution of (E1) (the core of
  `formula_8_2_TSol`).
* `DTSol`: `𝒟(y, α) = T(iy, α₂) + T(-iy, -α₂)`.
* `transport_DTSol`: **the hypothesis of Lemma 7.2, item 5, with `S = 0`**, for `𝒟 = DTSol`, with
  `∂_y 𝒟 = i ∂_u 𝒟`.
* `lemma_8_1_straight_TSol`: **the first step of the proof of Lemma 8.1**: `X(y, β) = 𝒟(y, 𝔞_y(β))`
  satisfies `-i ∂_y X + (1 - i W₀') ω · ∂_β X = 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **Formula (8.2) for a given solution of (E1)**: for `G(u, θ) = T(u, θ) + T(-u, -θ)`,
`(1 + E) ∂_u G + h^{-1} ∂_θ G = 0` with `E = ½ (E^u(u, θ) + E^u(-u, -θ))`. -/
theorem formula_8_2_of_sol {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hh : 0 < h)
    (hκ₁h : 0 ≤ κ₁ * h) {z : ℂ} (hz1 : ‖z‖ < R₀ + 1) {u θ : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hu' : -u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hθ : θ ∈ strip σ) :
    (1 + (Eu (TSol g h) u θ z + Eu (TSol g h) (-u) (-θ) z) / 2)
        * partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (u, θ)
      + partTh (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (u, θ) / h
      = 0 := by
  obtain ⟨hGan, hHJ, hEuG⟩ := e1Sol_sliceD hT hz1
  set G : ℂ × ℂ → ℂ := fun x => TSol g h x.1 x.2 z with hG
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have hm : ((u, θ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := ⟨hu, hθ⟩
  have hm' : ((-u, -θ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := ⟨hu', hθ'⟩
  have hd : DifferentiableAt ℂ G (u, θ) := (hGan _ hm).differentiableAt
  have hd' : DifferentiableAt ℂ G (-(u, θ)) := (hGan _ hm').differentiableAt
  have hD : (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      = fun p => G p + (fun p => G (-p)) p := rfl
  obtain ⟨hnu, hnθ⟩ := partU_neg_comp hd'
  have hd'' : DifferentiableAt ℂ (fun p : ℂ × ℂ => G (-p)) (u, θ) :=
    hd'.comp (u, θ) differentiableAt_id.neg
  have hsU : partU (fun p : ℂ × ℂ => G p + (fun p => G (-p)) p) (u, θ)
      = partU G (u, θ) + partU (fun p => G (-p)) (u, θ) := by
    unfold partU
    rw [fderiv_fun_add hd hd'']
    rfl
  have hsT : partTh (fun p : ℂ × ℂ => G p + (fun p => G (-p)) p) (u, θ)
      = partTh G (u, θ) + partTh (fun p => G (-p)) (u, θ) := by
    unfold partTh
    rw [fderiv_fun_add hd hd'']
    rfl
  have hneg : -((u, θ) : ℂ × ℂ) = ((-u, -θ) : ℂ × ℂ) := rfl
  rw [hneg] at hnu hnθ
  have hc : Complex.cosh u ≠ 0 := cosh_ne_zero_of_D hϱ₁ hκ₁h hu
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hc
  have hE1 := hEuG _ hm
  have hE2 := hEuG _ hm'
  have hJ1 := hHJ _ hm
  have hJ2 := hHJ _ hm'
  simp only at hE1 hE2 hJ1 hJ2
  rw [psi0_neg] at hE2 hJ2
  rw [evalC_neg] at hJ2
  have hU1 : partU G (u, θ) = psi0 u ^ 2 * (1 + Eu (TSol g h) u θ z) := by
    rw [hE1]
    field_simp
    ring
  have hU2 : partU G (-u, -θ) = psi0 u ^ 2 * (1 + Eu (TSol g h) (-u) (-θ) z) := by
    rw [hE2]
    field_simp
    ring
  rw [hD, hsU, hsT, hnu, hnθ]
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have key : partTh G (u, θ) / h - partTh G (-u, -θ) / h
      = -(partU G (u, θ) ^ 2 - partU G (-u, -θ) ^ 2) / (2 * psi0 u ^ 2) := by
    have e1 : partTh G (u, θ) / h = 1 / (h : ℂ) * partTh G (u, θ) := by ring
    have e2 : partTh G (-u, -θ) / h = 1 / (h : ℂ) * partTh G (-u, -θ) := by ring
    rw [e1, e2]
    linear_combination hJ1 - hJ2
  have hsq : (partU G (u, θ) ^ 2 - partU G (-u, -θ) ^ 2) / (2 * psi0 u ^ 2)
      = (1 + (Eu (TSol g h) u θ z + Eu (TSol g h) (-u) (-θ) z) / 2)
        * (partU G (u, θ) + -partU G (-u, -θ)) := by
    rw [hU1, hU2]
    field_simp
    ring
  calc (1 + (Eu (TSol g h) u θ z + Eu (TSol g h) (-u) (-θ) z) / 2)
        * (partU G (u, θ) + -partU G (-u, -θ)) + (partTh G (u, θ) + -partTh G (-u, -θ)) / h
      = (partU G (u, θ) ^ 2 - partU G (-u, -θ) ^ 2) / (2 * psi0 u ^ 2)
        + (partTh G (u, θ) / h - partTh G (-u, -θ) / h) := by rw [hsq]; ring
    _ = 0 := by rw [key]; ring

/-- `𝒟(y, α) = T(iy, α₂) + T(-iy, -α₂)` (`= T^u - T^s` on the segment `u = iy`, as a function of
the two angles `α = (x, θ)`, independent of `x`). -/
def DTSol (g : TrigPoly) (h : ℝ) (z : ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ :=
  TSol g h ((y : ℂ) * I) α.2 z + TSol g h (-((y : ℂ) * I)) (-α.2) z

/-- The real-linear map `(t, β) ↦ (t i, β₂)`. -/
def segLin : ℝ × (ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).smulRight I).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)))

theorem segLin_apply (p : ℝ × (ℂ × ℂ)) : segLin p = ((p.1 : ℂ) * I, p.2.2) := by
  simp [segLin, Complex.real_smul]

/-- **The hypothesis of Lemma 7.2, item 5, with `S = 0` for `𝒟 = T^u - T^s`**: on the segment,
for `|Im α₂| < σ/2` and every `ν`, `𝒟 = DTSol` is differentiable (jointly over `ℝ`, and complex
differentiable in `α`) and `(1 + E)(-i ∂_y 𝒟) + ω · ∂_α 𝒟 = 0`, `ω = (ν, 1/h)`, with `E` the
Fourier series of the modes of `½ (E^u + E^s)`. -/
theorem transport_DTSol {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁)
    (hϱ₂ : 0 < ϱ₂) (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₁h : 0 ≤ κ₁ * h) (hR₀ : 0 ≤ R₀) {z : ℂ}
    (hz : ‖z‖ ≤ R₀) {yS : ℝ} (hySlt : yS < aSing - κ₁ * h) {y : ℝ} (hy : y ∈ Icc (-yS) yS)
    {α : ℂ × ℂ} (hα : |α.2.im| < σ / 2) (ν : ℝ) :
    ∃ L : ℝ × (ℂ × ℂ) →L[ℝ] ℂ, ∃ Dα : ℂ × ℂ →L[ℂ] ℂ,
      HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => DTSol g h z p.1 p.2) L (y, α) ∧
      HasFDerivAt (DTSol g h z y) Dα α ∧
      L (1, 0) = I * partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
        ((y : ℂ) * I, α.2) ∧
      (1 + evalF (embF (EBmode (TSol g h) z yS) + 0) y α) * (-I * L (1, 0))
        + Dα ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0 := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hyy : |y| < aSing - κ₁ * h := lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hseg : ((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero]
      linarith
  have hsegneg : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
    rw [e]
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero]
      have : |-y| < aSing - κ₁ * h := by rwa [abs_neg]
      linarith
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero]
      linarith
  have hθ : α.2 ∈ strip σ := by
    change |α.2.im| < σ
    linarith
  have hθ' : -α.2 ∈ strip σ := by
    change |(-α.2).im| < σ
    rw [Complex.neg_im, abs_neg]
    linarith
  -- `G(u, θ) = T(u, θ) + T(-u, -θ)` is differentiable at `(iy, α₂)`
  obtain ⟨hGan, -, -⟩ := e1Sol_sliceD hT hz1
  set G : ℂ × ℂ → ℂ := fun p => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z with hGdef
  have hdG : DifferentiableAt ℂ G ((y : ℂ) * I, α.2) := by
    have h1 : DifferentiableAt ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) ((y : ℂ) * I, α.2) :=
      (hGan ((y : ℂ) * I, α.2) ⟨hseg, hθ⟩).differentiableAt
    have h2 : DifferentiableAt ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) (-((y : ℂ) * I), -α.2) :=
      (hGan (-((y : ℂ) * I), -α.2) ⟨hsegneg, hθ'⟩).differentiableAt
    have h2' : DifferentiableAt ℂ (fun p : ℂ × ℂ => TSol g h (-p.1) (-p.2) z)
        ((y : ℂ) * I, α.2) := h2.comp ((y : ℂ) * I, α.2) differentiableAt_id.neg
    exact h1.add h2'
  set D := fderiv ℂ G ((y : ℂ) * I, α.2) with hDdef
  -- the derivatives of `𝒟`
  have hfun : (fun p : ℝ × (ℂ × ℂ) => DTSol g h z p.1 p.2) = G ∘ segLin := by
    funext p
    simp only [Function.comp_apply, segLin_apply, DTSol, hGdef]
  have hL : HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => DTSol g h z p.1 p.2)
      ((D.restrictScalars ℝ).comp segLin) (y, α) := by
    rw [hfun]
    have hG' : HasFDerivAt G (D.restrictScalars ℝ) (segLin (y, α)) := by
      rw [segLin_apply]
      exact hdG.hasFDerivAt.restrictScalars ℝ
    exact hG'.comp (y, α) segLin.hasFDerivAt
  have hfunα : DTSol g h z y = G ∘ fun β : ℂ × ℂ => ((y : ℂ) * I, β.2) := by
    funext β
    simp only [Function.comp_apply, DTSol, hGdef]
  have hDα : HasFDerivAt (DTSol g h z y)
      (D.comp ((ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ))) α := by
    rw [hfunα]
    have hin : HasFDerivAt (fun β : ℂ × ℂ => (((y : ℂ) * I, β.2) : ℂ × ℂ))
        ((ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)) α := by
      have := (hasFDerivAt_const ((y : ℂ) * I) α).prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := α))
      convert this using 1
      ext <;> simp
    exact hdG.hasFDerivAt.comp α hin
  -- the transport equation
  have hE : evalF (embF (EBmode (TSol g h) z yS) + 0) y α
      = (Eu (TSol g h) ((y : ℂ) * I) α.2 z + Eu (TSol g h) (-((y : ℂ) * I)) (-α.2) z) / 2 := by
    rw [add_zero, evalF_EBmode_eq_Ebar hT hσ hϱ₁ hϱ₂ hCE hh hκ₁h hR₀ hz hySlt hy hα]
    rfl
  have h82 := formula_8_2_of_sol hT hϱ₁.le hh hκ₁h hz1 hseg hsegneg hθ
  have hL10 : ((D.restrictScalars ℝ).comp segLin) ((1 : ℝ), (0 : ℂ × ℂ))
      = I * partU G ((y : ℂ) * I, α.2) := by
    rw [ContinuousLinearMap.comp_apply, segLin_apply, ContinuousLinearMap.coe_restrictScalars']
    unfold partU
    rw [← hDdef]
    have e : ((((1 : ℝ) : ℂ) * I, ((0 : ℂ × ℂ)).2) : ℂ × ℂ) = I • ((1 : ℂ), (0 : ℂ)) := by
      ext <;> simp
    rw [e, map_smul, smul_eq_mul]
  have hDω : (D.comp ((ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)))
      ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = ((1 / h : ℝ) : ℂ) * partTh G ((y : ℂ) * I, α.2) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    unfold partTh
    rw [← hDdef]
    have e : ContinuousLinearMap.inr ℂ ℂ ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ
        ((ν : ℂ), ((1 / h : ℝ) : ℂ))) = ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [e, map_smul, smul_eq_mul]
  refine ⟨_, _, hL, hDα, hL10, ?_⟩
  rw [hE, hL10, hDω]
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have e1 : ((1 / h : ℝ) : ℂ) * partTh G ((y : ℂ) * I, α.2)
      = partTh G ((y : ℂ) * I, α.2) / h := by
    push_cast
    field_simp
  rw [e1]
  have hII : -I * (I * partU G ((y : ℂ) * I, α.2)) = partU G ((y : ℂ) * I, α.2) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hII]
  exact h82

/-- **The first step of the proof of Lemma 8.1**: by Lemma 7.2, item 5, with `S = 0`
(`lemma_7_2_item5_pde_TSol`, `transport_DTSol`), the function `X(y, β) = 𝒟(y, 𝔞_y(β))`,
`𝒟 = T^u - T^s`, satisfies `-i ∂_y X + (1 - i W₀') ω · ∂_β X = 0` on
`(-y_*, y_*) × 𝕋²_{ρ-3ς}`, `W₀' = i H₀`; `‖H_B‖_{ρ,1} ≤ 20 A_E` and `H₁ = 0` on the segment;
`𝔞_y` is analytic and `𝔞_y(β + 2πm) = 𝔞_y(β) + 2πm`. -/
theorem lemma_8_1_straight_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) :
    ∃ κS h₁ AE : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h → h < h₁ →
      h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ν : ℝ, |ν| ≤ 1 / h →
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
            dUgOp (ν, 1 / h) (aSing - κ₀ * h)
              (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
                (embF HB) H1) k y = H1 k y) ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip ρ,
            ‖gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
              (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖
                ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h) ∧
          ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              𝔞 y β ∈ polyStrip (ρ - ς) ∧
              𝔞 y β - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
              AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς))) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
              α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
              𝔞 y (α - gAngle h ν (WnzFam h (aSing - κ₀ * h) ν
                (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              ‖𝔞 y β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * aSing * h)) ∧
            (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              ∀ m : ℤ × ℤ, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
            ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
              HasDerivAt (fun y' => gOp (ν, 1 / h) (aSing - κ₀ * h)
                  (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
                    (oneF + (embF HB + H1))) 0 y')
                (I * (embF HB + H1) 0 y) y ∧
              ∃ Xy : ℂ, ∃ DXβ : ℂ × ℂ →L[ℂ] ℂ,
                HasDerivAt (fun y' => DTSol g h z y' (𝔞 y' β)) Xy y ∧
                HasFDerivAt (fun β' => DTSol g h z y (𝔞 y β')) DXβ β ∧
                -I * Xy + (1 - I * (I * (embF HB + H1) 0 y))
                  * DXβ ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0 := by
  obtain ⟨κS₁, h₁, AE, hh₁, hAE, hmain⟩ := lemma_7_2_item5_pde_TSol hR₀ hg hσ hϱ₁ hϱ hρ hρσ hς
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  refine ⟨max κS₁ (κ₂ + 1), min h₁ h₂, AE, lt_min hh₁ hh₂, hAE, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz ν hν
  have hκ1 : κS₁ ≤ κ₀ := (le_max_left _ _).trans hκ₀
  have hκ2 : κ₂ + 1 ≤ κ₀ := (le_max_right _ _).trans hκ₀
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hT := hsol h hh hlt₂
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  obtain ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, hgb, 𝔞, h𝔞, hper, hpde⟩ :=
    hmain κ₀ hκ1 h hh hlt₁ hh4 hκa hβ z hz ν hν
  -- the derivatives of `𝒟` and the transport equation, as functions of `(y, α)`
  have hex : ∀ (y : ℝ) (α : ℂ × ℂ), ∃ L : ℝ × (ℂ × ℂ) →L[ℝ] ℂ, ∃ Dα : ℂ × ℂ →L[ℂ] ℂ,
      y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) → α ∈ polyStrip (ρ - ς) →
        HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => DTSol g h z p.1 p.2) L (y, α) ∧
        HasFDerivAt (DTSol g h z y) Dα α ∧
        (1 + evalF (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0) y α) * (-I * L (1, 0))
          + Dα ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0 := by
    intro y α
    by_cases hc : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) ∧ α ∈ polyStrip (ρ - ς)
    · have hα2 : |α.2.im| < σ / 2 := by linarith [hc.2.2]
      obtain ⟨L, Dα, h1, h2, -, h3⟩ := transport_DTSol hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz
        hySlt (Ioo_subset_Icc_self hc.1) hα2 ν
      exact ⟨L, Dα, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun hy hα => absurd ⟨hy, hα⟩ hc⟩
  choose L Dα hLD using hex
  refine ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, hgb, 𝔞,
    fun y hy β hβ' => (h𝔞 y hy).1 β hβ', fun y hy => (h𝔞 y hy).2.1,
    fun y hy => (h𝔞 y hy).2.2.1, fun y hy => (h𝔞 y hy).2.2.2, hper,
    fun y hy β hβ' => ?_⟩
  obtain ⟨hW0, Xy, DXβ, hXy, hXβ, heq⟩ := hpde (DTSol g h z) (fun _ _ => 0) L Dα
    (fun y hy α hα => hLD y α hy hα) y hy β hβ'
  refine ⟨hW0, Xy, DXβ, hXy, hXβ, ?_⟩
  rw [heq, zero_div]

end Separatrix.Dynamics
