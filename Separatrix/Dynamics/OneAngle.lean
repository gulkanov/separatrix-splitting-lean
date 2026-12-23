module

public import Separatrix.Dynamics.Lemma81Item4

/-!
# Lemma 7.2 for one angle and the background of (E1): the straightening of the segment

Lemmas 8.1 and 9.1 use Lemma 7.2 only for the background
`E = ½ (E^u + E^s)` of the solution of (E1) on the segment `u = iy`, with one angle. This file
packs the result into a structure that no longer mentions the families of modes.

* `OneAngle g h z y_* r r' K a W₀ H₀`: the properties of the change of the angle that are used
  later. In `oneAngle_TSol` the function `b ↦ a(y, b)` is the inverse of the change of the angle
  `θ ↦ b = θ - h^{-1}(W - W₀)(y, θ)` of Lemma 7.2, item 4, and `W₀` is the zero mode of `W`; the
  structure does not mention `W` and records only the consequences: `a(y, ·)` maps the strip
  `|Im b| < r` into `|Im θ| < r'`, the bounds, `W₀' = i H₀`, and, as the field `transport`, item 5:
  if `(1 + E) ∂_u G + h^{-1} ∂_θ G = S` on the segment, then `X(y, b) = G(iy, a(y, b))` satisfies
  `-i ∂_y X + (1 - i W₀') h^{-1} ∂_b X = S/(1 + E)` at `θ = a(y, b)`.
* `oneAngle_transport`: the field `transport` from Lemma 7.2, item 5, with `ν = 0`.
* `oneAngle_shift`: `a(y, b + 2π/N) = a(y, b) + 2π/N` for a profile of period `2π/N`.
* `AngleFix`: the origin of `a(0, ·)`: it solves `θ - h^{-1}(W - W₀)(0, θ) = b` with `W` built from
  the solution `H_B` of items 1–2 of Lemma 7.2. It is used only for the analyticity of `𝒳_h`.
* `oneAngle_TSol_fix`, `oneAngle_TSol`: **the straightening exists**: for `κ₀ ≥ κ_*` and
  `0 < h < h₁(κ₀)`, `|z| ≤ R₀`,
  on `|y| ≤ y_* = a - κ₀ h`, with `r = ρ - 3ς`, `r' = ρ - ς`, `|a(y, b) - b| ≤ r/8`,
  `|W₀| ≤ (r/8) h` and `|E| ≤ 1/2`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The straightening of the segment `u = iy`, `|y| ≤ y_*`, for one angle** (Lemma 7.2 with
`E₁ = 0` and `E = ½ (E^u + E^s)` for the solution of (E1)): the properties of the inverse
`a(y, ·)` of `θ ↦ θ - h^{-1}(W - W₀)(y, θ)` and of the zero mode `W₀` of `W` that are used later
(`W` itself is not recorded). Besides the bounds by constants, `|a(y, b) - b|`, `|W₀|/h` and
`|E|` are at most `K h/δ(y)`. -/
structure OneAngle (g : TrigPoly) (h : ℝ) (z : ℂ) (yS r r' K : ℝ) (a : ℝ → ℂ → ℂ)
    (W₀ H₀ : ℝ → ℂ) : Prop where
  W0_zero : W₀ 0 = 0
  W0_deriv : ∀ y ∈ Ioo (-yS) yS, HasDerivAt W₀ (I * H₀ y) y
  W0_bound : ∀ y ∈ Icc (-yS) yS, ‖W₀ y‖ ≤ r / 8 * h
  H0_bdd : ∃ B : ℝ, ∀ y ∈ Icc (-yS) yS, ‖H₀ y‖ ≤ B
  holo : ∀ y ∈ Icc (-yS) yS, DifferentiableOn ℂ (a y) {b : ℂ | |b.im| < r}
  mem : ∀ y ∈ Icc (-yS) yS, ∀ b : ℂ, |b.im| < r → |(a y b).im| < r'
  near : ∀ y ∈ Icc (-yS) yS, ∀ b : ℂ, |b.im| < r → ‖a y b - b‖ ≤ r / 8
  shift : ∀ N : ℕ, 0 < N → g.PeriodN N → ∀ y ∈ Icc (-yS) yS, ∀ b : ℂ, |b.im| < r →
    a y (b + 2 * (π : ℂ) / N) = a y b + 2 * (π : ℂ) / N
  surj0 : ∀ θ : ℂ, |θ.im| < r / 8 → ∃ b : ℂ, ‖b - θ‖ ≤ r / 24 ∧ a 0 b = θ
  E_holo : ∀ y ∈ Icc (-yS) yS,
    DifferentiableOn ℂ (Ebar (TSol g h) z ((y : ℂ) * I)) {θ : ℂ | |θ.im| < r'}
  E_bound : ∀ y ∈ Icc (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
    ‖Ebar (TSol g h) z ((y : ℂ) * I) θ‖ ≤ 1 / 2
  near_K : ∀ y ∈ Icc (-yS) yS, ∀ b : ℂ, |b.im| < r → ‖a y b - b‖ ≤ K * (h / dlt aSing y)
  W0_K : ∀ y ∈ Icc (-yS) yS, ‖W₀ y‖ ≤ K * (h / dlt aSing y) * h
  E_K : ∀ y ∈ Icc (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
    ‖Ebar (TSol g h) z ((y : ℂ) * I) θ‖ ≤ K * (h / dlt aSing y)
  transport : ∀ (G : ℂ × ℂ → ℂ) (S : ℝ → ℂ → ℂ),
    (∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ G ((y : ℂ) * I, θ) ∧
      (1 + Ebar (TSol g h) z ((y : ℂ) * I) θ) * partU G ((y : ℂ) * I, θ)
        + (1 / h : ℂ) * partTh G ((y : ℂ) * I, θ) = S y θ) →
    ∀ y ∈ Ioo (-yS) yS, ∀ b : ℂ, |b.im| < r →
      ∃ Xy Xb : ℂ, HasDerivAt (fun y' : ℝ => G ((y' : ℂ) * I, a y' b)) Xy y ∧
        HasDerivAt (fun b' : ℂ => G ((y : ℂ) * I, a y b')) Xb b ∧
        -I * Xy + (1 + H₀ y) * ((1 / h : ℂ) * Xb)
          = S y (a y b) / (1 + Ebar (TSol g h) z ((y : ℂ) * I) (a y b))

/-- **Item 5 of Lemma 7.2 for one angle**: the transport equation of two angles with `ν = 0`,
applied to `𝒟(y, α) = G(iy, α₂)`, gives the field `transport` of `OneAngle`. -/
theorem oneAngle_transport {E₂ : ℝ → ℂ → ℂ} {h yS r r' : ℝ} (hr0 : 0 < r)
    {W H₀ : ℝ → ℂ} {E : ℝ → ℂ × ℂ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hE : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip r', E y α = E₂ y α.2)
    (hmem : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, 𝔞 y β ∈ polyStrip r')
    (hpde : ∀ (𝒟 S : ℝ → ℂ × ℂ → ℂ) (L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ)
      (Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ),
      (∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip r',
        HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
        HasFDerivAt (𝒟 y) (Dα y α) α ∧
        (1 + E y α) * (-I * L y α (1, 0)) + Dα y α (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
          = S y α) →
      ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r,
        HasDerivAt W (I * H₀ y) y ∧
        ∃ Xy : ℂ, ∃ DXβ : ℂ × ℂ →L[ℂ] ℂ,
          HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧
          HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DXβ β ∧
          -I * Xy + (1 - I * (I * H₀ y)) * DXβ (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
            = S y (𝔞 y β) / (1 + E y (𝔞 y β)))
    (G : ℂ × ℂ → ℂ) (S : ℝ → ℂ → ℂ)
    (hG : ∀ y ∈ Ioo (-yS) yS, ∀ θ : ℂ, |θ.im| < r' →
      DifferentiableAt ℂ G ((y : ℂ) * I, θ) ∧
      (1 + E₂ y θ) * partU G ((y : ℂ) * I, θ)
        + (1 / h : ℂ) * partTh G ((y : ℂ) * I, θ) = S y θ)
    {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {b : ℂ} (hb : |b.im| < r) :
    ∃ Xy Xb : ℂ, HasDerivAt (fun y' : ℝ => G ((y' : ℂ) * I, (𝔞 y' (0, b)).2)) Xy y ∧
      HasDerivAt (fun b' : ℂ => G ((y : ℂ) * I, (𝔞 y (0, b')).2)) Xb b ∧
      -I * Xy + (1 + H₀ y) * ((1 / h : ℂ) * Xb)
        = S y (𝔞 y (0, b)).2 / (1 + E₂ y (𝔞 y (0, b)).2) := by
  have hβ : ((0 : ℂ), b) ∈ polyStrip r := ⟨by simpa using hr0, hb⟩
  obtain ⟨-, Xy, DXβ, hXy, hXβ, heq⟩ := hpde (fun y α => G ((y : ℂ) * I, α.2))
    (fun y α => S y α.2)
    (fun y α => ((fderiv ℂ G ((y : ℂ) * I, α.2)).restrictScalars ℝ).comp segLin)
    (fun y α => (fderiv ℂ G ((y : ℂ) * I, α.2)).comp
      ((ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)))
    (fun y hy α hα => by
      obtain ⟨hd, heq⟩ := hG y hy α.2 hα.2
      refine ⟨?_, ?_, ?_⟩
      · have hfun : (fun p : ℝ × (ℂ × ℂ) => G ((p.1 : ℂ) * I, p.2.2)) = G ∘ segLin := by
          funext p
          simp only [Function.comp_apply, segLin_apply]
        rw [hfun]
        have hG' : HasFDerivAt G ((fderiv ℂ G ((y : ℂ) * I, α.2)).restrictScalars ℝ)
            (segLin (y, α)) := by
          rw [segLin_apply]
          exact hd.hasFDerivAt.restrictScalars ℝ
        exact hG'.comp (y, α) segLin.hasFDerivAt
      · have hin : HasFDerivAt (fun β : ℂ × ℂ => (((y : ℂ) * I, β.2) : ℂ × ℂ))
            ((ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)) α := by
          have := (hasFDerivAt_const ((y : ℂ) * I) α).prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := α))
          convert this using 1
          ext <;> simp
        exact hd.hasFDerivAt.comp α hin
      · have hL10 : (((fderiv ℂ G ((y : ℂ) * I, α.2)).restrictScalars ℝ).comp segLin)
            ((1 : ℝ), (0 : ℂ × ℂ)) = I * partU G ((y : ℂ) * I, α.2) := by
          rw [ContinuousLinearMap.comp_apply, segLin_apply,
            ContinuousLinearMap.coe_restrictScalars']
          unfold partU
          have e : ((((1 : ℝ) : ℂ) * I, ((0 : ℂ × ℂ)).2) : ℂ × ℂ) = I • ((1 : ℂ), (0 : ℂ)) := by
            ext <;> simp
          rw [e, map_smul, smul_eq_mul]
        have hDω : ((fderiv ℂ G ((y : ℂ) * I, α.2)).comp
            ((ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)))
              (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
            = ((1 / h : ℝ) : ℂ) * partTh G ((y : ℂ) * I, α.2) := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          unfold partTh
          have e : ContinuousLinearMap.inr ℂ ℂ ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ
              (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))) = ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
            ext <;> simp
          rw [e, map_smul, smul_eq_mul]
        rw [hL10, hDω, hE y hy α hα, ← heq]
        have hII : -I * (I * partU G ((y : ℂ) * I, α.2)) = partU G ((y : ℂ) * I, α.2) := by
          rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
        rw [hII]
        push_cast
        ring) y hy (0, b) hβ
  have hinr : HasFDerivAt (fun b' : ℂ => ((0 : ℂ), b')) (ContinuousLinearMap.inr ℂ ℂ ℂ) b :=
    (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt
  have hcomp := (hXβ.comp b hinr).hasDerivAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hcomp
  refine ⟨Xy, DXβ ((0 : ℂ), (1 : ℂ)), hXy, hcomp, ?_⟩
  have e1 : DXβ (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
      = ((1 / h : ℝ) : ℂ) * DXβ ((0 : ℂ), (1 : ℂ)) := by
    have : (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ)) = ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_smul, smul_eq_mul]
  rw [e1, hE y hy _ (hmem y hy _ hβ)] at heq
  rw [← heq]
  have hI : I * (I * H₀ y) = -H₀ y := by
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [hI]
  push_cast
  ring

/-- **The shift `b ↦ b + 2π/N`** for a profile of period `2π/N`:
`𝔞(0, b + 2π/N)₂ = 𝔞(0, b)₂ + 2π/N`, if the modes of `H_B` vanish unless `N ∣ k` and `H₁ = 0` on
the segment. -/
theorem oneAngle_shift {N : ℕ} (hN : 0 < N) {g : TrigPoly} (hgN : g.PeriodN N)
    {h : ℝ} {z : ℂ} {yS ρ ς : ℝ} (hyS : 0 ≤ yS) (hr0 : 0 < ρ - 3 * ς)
    {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHBz : ∀ k, ¬ (N : ℤ) ∣ k → ∀ y ∈ Icc (-yS) yS, HB k y = 0)
    (hH10 : ∀ k, ∀ y ∈ Icc (-yS) yS, H1 k y = 0) {y : ℝ} {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
      𝔞 β - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y (𝔞 β) = β)
    (h𝔞l : ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α
        ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α) = α)
    {b : ℂ} (hb : |b.im| < ρ - 3 * ς) :
    (𝔞 ((0 : ℂ), b + 2 * (π : ℂ) / N)).2 = (𝔞 ((0 : ℂ), b)).2 + 2 * (π : ℂ) / N := by
  have hs : (2 * (π : ℂ) / N).im = 0 := by
    rw [show (2 * (π : ℂ) / N) = ((2 * π / N : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_im _
  have hg_y : ∀ α, gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y
      (α + ((0 : ℂ), 2 * (π : ℂ) / N))
        = gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α := by
    intro α
    unfold gAngle
    rw [evalF_add_two_pi_div hN (fun m hm => WnzFam_eq_zero_of_period hyS
      (fun l hl y' => EBmode_eq_zero hN hgN h z yS hl y') hHBz hH10 hm y) α]
  have := angle_inverse_shift hs hg_y h𝔞 h𝔞l (β := ((0 : ℂ), b)) ⟨by simpa using hr0, hb⟩
  have e : ((0 : ℂ), b) + ((0 : ℂ), 2 * (π : ℂ) / N) = ((0 : ℂ), b + 2 * (π : ℂ) / N) := by
    simp
  rw [e] at this
  rw [this]
  simp

/-- `E(iy, ·) = ½ (E^u + E^s)(iy, ·)` is holomorphic on `𝕋_σ` for the points of the segment. -/
theorem Ebar_holo_angle {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₁ : 0 ≤ ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hκ₁h : 0 ≤ κ₁ * h) {z : ℂ} (hz : ‖z‖ < R₀ + 1) {y : ℝ} (hy : |y| < aSing - κ₁ * h) {r : ℝ}
    (hr : r ≤ σ) :
    DifferentiableOn ℂ (Ebar (TSol g h) z ((y : ℂ) * I)) {θ : ℂ | |θ.im| < r} := by
  have hJ := Eu_holo_joint hT hϱ₁ hκ₁h hz
  have hΩo : IsOpen ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := isOpen_D.prod (isOpen_strip σ)
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  intro θ hθ
  have hθσ : |θ.im| < σ := lt_of_lt_of_le hθ hr
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z) ((y : ℂ) * I, θ) :=
    hJ.differentiableAt (hΩo.mem_nhds ⟨seg_mem_D hϱ₂ hy, hθσ⟩)
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
      (-((y : ℂ) * I), -θ) := by
    refine hJ.differentiableAt (hΩo.mem_nhds ⟨?_, ?_⟩)
    · change -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
      rw [e]
      exact seg_mem_D hϱ₂ (by rwa [abs_neg])
    · change |(-θ).im| < σ
      rwa [Complex.neg_im, abs_neg]
  have h1' : DifferentiableAt ℂ (fun t : ℂ => Eu (TSol g h) ((y : ℂ) * I) t z) θ :=
    DifferentiableAt.comp (g := fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
      (f := fun t : ℂ => (((y : ℂ) * I, t) : ℂ × ℂ)) θ h1
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h2' : DifferentiableAt ℂ (fun t : ℂ => Eu (TSol g h) (-((y : ℂ) * I)) (-t) z) θ :=
    DifferentiableAt.comp (g := fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
      (f := fun t : ℂ => ((-((y : ℂ) * I), -t) : ℂ × ℂ)) θ h2
      ((differentiableAt_const _).prodMk differentiableAt_id.neg)
  exact ((h1'.add h2').div_const 2).differentiableWithinAt

/-- The field `surj0` of `OneAngle`: if `𝔞(α - G) = α` for the value `G` of the correction of the
angle at `α = (0, θ)`, `G₁ = 0` and `|G| ≤ r/24`, then `b = θ - G₂` solves `𝔞(0, b)₂ = θ`. -/
theorem oneAngle_surj0 {𝔞₀ : ℂ × ℂ → ℂ × ℂ} {G : ℂ × ℂ} {r : ℝ} {θ : ℂ} (hr : 0 < r)
    (hθ : |θ.im| < r / 8) (hG1 : G.1 = 0) (hG : ‖G‖ ≤ r / 24)
    (hinv : ((0 : ℂ), θ) - G ∈ polyStrip r → 𝔞₀ (((0 : ℂ), θ) - G) = ((0 : ℂ), θ)) :
    ∃ b : ℂ, ‖b - θ‖ ≤ r / 24 ∧ (𝔞₀ (0, b)).2 = θ := by
  have hβeq : ((0 : ℂ), θ) - G = ((0 : ℂ), θ - G.2) := by
    ext
    · simp [hG1]
    · simp
  have hG2 : |G.2.im| ≤ r / 24 := ((Complex.abs_im_le_norm _).trans (norm_snd_le G)).trans hG
  have hbim : |(θ - G.2).im| < r := by
    rw [Complex.sub_im]
    have := abs_sub θ.im G.2.im
    linarith
  refine ⟨θ - G.2, ?_, ?_⟩
  · have e : θ - G.2 - θ = -G.2 := by ring
    rw [e, norm_neg]
    exact (norm_snd_le G).trans hG
  · rw [hβeq] at hinv
    rw [hinv ⟨by simpa using hr, hbim⟩]

/-- `A (h/δ) + 4 a h ≤ (A + 4a²) h/δ` for `δ = a - |y| > 0`. -/
theorem add_four_mul_le {A h y : ℝ} (hh : 0 < h) (hδ : 0 < dlt aSing y) :
    A * (h / dlt aSing y) + 4 * aSing * h ≤ (A + 4 * aSing ^ 2) * (h / dlt aSing y) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have h1 : 4 * aSing * h ≤ 4 * aSing ^ 2 * (h / dlt aSing y) := by
    rw [← mul_div_assoc, le_div_iff₀ hδ]
    have h2 : dlt aSing y ≤ aSing := by
      unfold dlt
      linarith [abs_nonneg y]
    calc 4 * aSing * h * dlt aSing y ≤ 4 * aSing * h * aSing := by gcongr
      _ = 4 * aSing ^ 2 * h := by ring
  linarith

/-- If `δ x ≤ C h`, `κ h ≤ δ` and `2C ≤ κ`, then `x ≤ 1/2`. -/
theorem le_half_of_mul_le {δ x C h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hx : 0 ≤ x)
    (h1 : δ * x ≤ C * h) (hδ : κ * h ≤ δ) (hC : 2 * C ≤ κ) : x ≤ 1 / 2 := by
  have h3 := mul_le_mul_of_nonneg_right hδ hx
  have h4 : κ * x ≤ C := by
    have h5 : h * (κ * x) ≤ h * C := by linarith
    exact le_of_mul_le_mul_left h5 hh
  have h6 : κ * x ≤ κ * (1 / 2) := by linarith
  exact le_of_mul_le_mul_left h6 hκ

/-- **The origin of the change of the angle at `u = 0`** (Lemma 7.2, items 1–4, with `E₁ = 0`):
`H_B` solves `H_B = ∂_u 𝒢[-E_B (1 + H_B)]` on the segment `|y| ≤ y_* = a - κ₀h`,
`W = 𝒢[-E_B (1 + H_B)]`, and `θ = a₀(b)` solves `θ - h^{-1}(W - W₀)(0, θ) = b`. -/
def AngleFix (g : TrigPoly) (h : ℝ) (z : ℂ) (κ₀ ρ ς AE : ℝ) (a₀ : ℂ → ℂ) : Prop :=
  FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ∧
  normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE ∧
  ∃ HB : ℤ → ℝ → ℂ, FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
    normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
    (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y) ∧
    (∀ θ : ℂ, |θ.im| < ρ → ‖∑' k : ℤ, ((1 / h : ℝ) : ℂ) * gOpNZ h (aSing - κ₀ * h)
      (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k 0
          * cexp (I * (k * θ))‖ ≤ ς / 8) ∧
    ∀ b : ℂ, |b.im| < ρ - 3 * ς → |(a₀ b).im| < ρ - ς ∧
      a₀ b - ∑' k : ℤ, ((1 / h : ℝ) : ℂ) * gOpNZ h (aSing - κ₀ * h)
        (-(EBmode (TSol g h) z (aSing - κ₀ * h))
          - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k 0
            * cexp (I * (k * a₀ b)) = b

/-- For `E₁ = 0` and `H₁ = 0` on the segment `W - W₀` depends only on the fast angle. -/
theorem evalF_WnzFam_one {h yS ν : ℝ} (hyS : 0 ≤ yS) {EB HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hH1 : ∀ k, ∀ y ∈ Icc (-yS) yS, H1 k y = 0) (y : ℝ) (α : ℂ × ℂ) :
    evalF (WnzFam h yS ν EB HB 0 H1) y α
      = ∑' k : ℤ, gOpNZ h yS (-EB - convF1 yS EB HB) k y * cexp (I * (k * α.2)) := by
  have hX : ∀ k : ℤ × ℤ, WnzFam h yS ν EB HB 0 H1 k y
      = if k.1 = 0 then gOpNZ h yS (-EB - convF1 yS EB HB) k.2 y else 0 := by
    intro k
    have hrF : rhsFull yS (embF EB) 0 (embF HB) H1 k = fun _ => 0 := by
      funext v
      have hz : ∀ m, H1 m (clampY yS v) = 0 := fun m => hH1 m _ (clampY_mem hyS v)
      simp [rhsFull, convF, hz]
    unfold WnzFam
    simp only [Pi.add_apply]
    have h2 : (if k = 0 then (0 : ℝ → ℂ)
        else gOp (ν, 1 / h) yS (rhsFull yS (embF EB) 0 (embF HB) H1) k) y = 0 := by
      split_ifs
      · rfl
      · unfold gOp
        rw [hrF, gMode_zero_fun]
    rw [h2, add_zero]
    unfold embF
    split_ifs <;> rfl
  unfold evalF
  have hz : ∀ x ∉ Set.range (fun k₂ : ℤ => ((0 : ℤ), k₂)),
      WnzFam h yS ν EB HB 0 H1 x y * cexp (I * (x.1 * α.1 + x.2 * α.2)) = 0 := fun x hx => by
    have hx1 : x.1 ≠ 0 := fun h => hx ⟨x.2, Prod.ext h.symm rfl⟩
    rw [hX, ite_eq_right hx1, zero_mul]
  rw [← injective_zero_prod.tsum_eq (fun x hx => by
    by_contra hc
    exact hx (hz x hc))]
  refine tsum_congr fun k => ?_
  rw [hX]
  simp

theorem continuous_embF_add_zero {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ} (h1 : Continuous (HB 0))
    (h2 : Continuous (H1 0)) : Continuous fun y => (embF HB + H1) 0 y := by
  have e : (fun y => (embF HB + H1) 0 y) = fun y => HB 0 y + H1 0 y := by
    funext y
    simp [embF]
  rw [e]
  exact h1.add h2

/-- The property `AngleFix` from the output of Lemma 7.2 at `y = 0`. -/
theorem angleFix_of {g : TrigPoly} {h : ℝ} {z : ℂ} {κ₀ ρ ς AE : ℝ} (hh : 0 < h) (hκ0 : 0 < κ₀)
    (hκa : κ₀ * h ≤ aSing) (ha0 : 0 < aSing) (hAE : 0 ≤ AE) (hςρ : 3 * ς < ρ)
    (hβ : 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hbB : normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    (hgb : ∀ α ∈ polyStrip ρ, ‖gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
      (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) 0 α‖
        ≤ 18 * AE * (h / dlt aSing 0) + 4 * aSing * h) {𝔞₀ : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞₀ β ∈ polyStrip (ρ - ς) ∧
      𝔞₀ β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) 0 (𝔞₀ β) = β) :
    AngleFix g h z κ₀ ρ ς AE fun b => (𝔞₀ (0, b)).2 := by
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hς : 0 ≤ ς := by
    have : 0 ≤ 18 * AE / κ₀ := by positivity
    have : 0 ≤ 4 * aSing * h := by positivity
    linarith
  have hG := fun α : ℂ × ℂ => evalF_WnzFam_one (h := h) (ν := 0) hyS0
    (EB := EBmode (TSol g h) z (aSing - κ₀ * h)) (HB := HB) hH10 0 α
  have hsum : ∀ θ : ℂ, ∑' k : ℤ, ((1 / h : ℝ) : ℂ) * gOpNZ h (aSing - κ₀ * h)
      (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k 0
          * cexp (I * (k * θ))
      = (gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) 0 ((0 : ℂ), θ)).2 := by
    intro θ
    change _ = ((1 / h : ℝ) : ℂ) * evalF (WnzFam h (aSing - κ₀ * h) 0
      (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) 0 ((0 : ℂ), θ)
    rw [hG, ← tsum_mul_left]
    exact tsum_congr fun k => mul_assoc _ _ _
  refine ⟨hEB, hA, HB, hHB, hbB, hfixB, fun θ hθ => ?_, fun b hb => ?_⟩
  · rw [hsum]
    refine (norm_snd_le _).trans ((hgb ((0 : ℂ), θ) ⟨by simpa using (by linarith : 0 < ρ),
      hθ⟩).trans ?_)
    have hd0 : dlt aSing 0 = aSing := by simp [dlt]
    rw [hd0]
    have e1 : h / aSing ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ ha0 hκ0]
      linarith
    calc 18 * AE * (h / aSing) + 4 * aSing * h ≤ 18 * AE * (1 / κ₀) + 4 * aSing * h := by gcongr
      _ = 18 * AE / κ₀ + 4 * aSing * h := by ring
      _ ≤ ς / 8 := hβ
  · obtain ⟨h1, h2⟩ := h𝔞 ((0 : ℂ), b) ⟨by simpa using (by linarith : 0 < ρ - 3 * ς), hb⟩
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    have h5 : 𝔞₀ (0, b) = ((0 : ℂ), (𝔞₀ (0, b)).2) := by
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_sub, gAngle, Complex.ofReal_zero, zero_mul, sub_zero] at h3
      exact h3
    refine ⟨h1.2, ?_⟩
    rw [hsum, ← h5]
    exact h4

/-- **The straightening of the segment for the background of (E1)** (Lemma 7.2 with one angle,
`E₁ = 0`): for `0 < 4ς < ρ < σ/2` and `κ₀ ≥ κ_*` there is `h₁ > 0` such that for `0 < h < h₁` and
`|z| ≤ R₀` the change of the angle exists on `|y| ≤ a - κ₀ h` with `r = ρ - 3ς`, `r' = ρ - ς`. The
constant `K` does not depend on `κ₀`, `h`, `z`. The last claim records the origin of `a(0, ·)`. -/
theorem oneAngle_TSol_fix {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ κS K AE : ℝ, 0 ≤ K ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → 2 ≤ κ₀ ∧ 40 * AE ≤ κ₀ ∧
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → κ₀ * h ≤ aSing ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∃ (a : ℝ → ℂ → ℂ) (W₀ H₀ : ℝ → ℂ),
          OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K a W₀ H₀ ∧
          AngleFix g h z κ₀ ρ ς AE (a 0) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hρ : 0 ≤ ρ := by linarith
  have hr0 : 0 < ρ - 3 * ς := by linarith
  obtain ⟨κS₁, h₁, AE, hh₁, hAE, hmain⟩ :=
    lemma_7_2_item5_pde_TSol hR₀ hg hσ one_pos one_lt_two hρ hρσ hς
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨AW, hAW⟩ : ∃ x : ℝ, x = (C_E * R₀ / aSing ^ 3) ^ 2 / 2 + 20 * AE ^ 2 := ⟨_, rfl⟩
  have hAW0 : 0 ≤ AW := by rw [hAW]; positivity
  obtain ⟨CR, hCR⟩ : ∃ x : ℝ, x = C_E * R₀ / aSing ^ 3 := ⟨_, rfl⟩
  have hCR0 : 0 ≤ CR := by rw [hCR]; positivity
  obtain ⟨K, hKdef⟩ : ∃ x : ℝ, x = 18 * AE + 4 * aSing ^ 2 + AW + CR := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hK1 : 18 * AE + 4 * aSing ^ 2 ≤ K := by linarith
  have ha2 : 0 ≤ 4 * aSing ^ 2 := by positivity
  have hK2 : AW ≤ K := by linarith
  have hK3 : CR ≤ K := by linarith
  refine ⟨max (max κS₁ (κ₂ + 1)) (max (max 2 (40 * AE))
    (max (max (8 * AW / (ρ - 3 * ς)) (2 * CR)) (288 * AE / ς))), K, AE, hK0, fun κ₀ hκ₀ => ?_⟩
  have hκA := (le_max_left _ _).trans hκ₀
  have hκB := (le_max_right _ _).trans hκ₀
  have hκ1 : κS₁ ≤ κ₀ := (le_max_left _ _).trans hκA
  have hκ2 : κ₂ + 1 ≤ κ₀ := (le_max_right _ _).trans hκA
  have hκ3 : 2 ≤ κ₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκB
  have hκ4 : 40 * AE ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκB
  have hκC := (le_max_right _ _).trans hκB
  have hκ5 : 8 * AW ≤ κ₀ * (ρ - 3 * ς) := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hκC
    rwa [div_le_iff₀ hr0] at this
  have hκ6 : 2 * CR ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκC
  have hκ7 : 288 * AE ≤ κ₀ * ς := by
    have := (le_max_right _ _).trans hκC
    rwa [div_le_iff₀ hς] at this
  have hκ0 : 0 < κ₀ := by linarith
  have hK : 0 < 24 * (18 * AE + 4 * aSing) := by positivity
  refine ⟨hκ3, hκ4, min (min h₁ h₂) (min (min (1 / 4) (aSing / κ₀)) (min (ς / (64 * aSing))
    ((ρ - 3 * ς) / (24 * (18 * AE + 4 * aSing))))), by positivity, ?_⟩
  intro h hh hlt
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₁ : h < h₁ := hlA.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlA.trans_le (min_le_right _ _)
  have hh4 : h ≤ 1 / 4 := (hlB.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hκa : κ₀ * h ≤ aSing := by
    have := (hlB.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ hκ0] at this
    linarith
  refine ⟨hκa, fun z hz => ?_⟩
  have hhς : h * (64 * aSing) ≤ ς := by
    have := (hlB.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rwa [le_div_iff₀ (by positivity)] at this
  have hhr : h * (24 * (18 * AE + 4 * aSing)) ≤ ρ - 3 * ς := by
    have := (hlB.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rwa [le_div_iff₀ hK] at this
  have hAκ : 18 * AE / κ₀ ≤ ς / 16 := by
    rw [div_le_iff₀ hκ0]
    linarith
  have hβ : 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 := by linarith
  have hT := hsol h hh hlt₂
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hν : |(0 : ℝ)| ≤ 1 / h := by rw [abs_zero]; positivity
  obtain ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, hgb, 𝔞, h𝔞, hper, hpde⟩ :=
    hmain κ₀ hκ1 h hh hlt₁ hh4 hκa hβ z hz 0 hν
  have hyabs : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), |y| < aSing - κ₂ * h :=
    fun y hy => lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hySlt
  have hδ : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), κ₀ * h ≤ dlt aSing y :=
    fun y hy => by
      unfold dlt
      have := abs_le.mpr ⟨hy.1, hy.2⟩
      linarith
  have hmem0 : ∀ b : ℂ, |b.im| < ρ - 3 * ς → ((0 : ℂ), b) ∈ polyStrip (ρ - 3 * ς) :=
    fun b hb => ⟨by simpa using hr0, hb⟩
  have hsub : ∀ β ∈ polyStrip (ρ - ς), β ∈ polyStrip ρ := fun β hβ' =>
    ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩
  have h0I : (0 : ℝ) ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := ⟨by linarith, hyS0⟩
  refine ⟨fun y b => (𝔞 y (0, b)).2, fun y => gOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
    (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
      (oneF + (embF HB + H1))) 0 y, fun y => (embF HB + H1) 0 y, ?_, ?_⟩
  swap
  · exact angleFix_of hh hκ0 hκa ha0 hAE (by linarith) hβ hEB hA hHB hbB hfixB hH10
      (fun α hα => hgb 0 h0I α hα) (h𝔞 0 h0I).1
  have hδpos : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), 0 < dlt aSing y :=
    fun y hy => lt_of_lt_of_le (by positivity) (hδ y hy)
  have hW0 : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖gOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
        (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
          (oneF + (embF HB + H1))) 0 y‖ ≤ AW * h ^ 2 / dlt aSing y := by
    intro y hy
    have hmean : ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
        ‖EBmode (TSol g h) z (aSing - κ₀ * h) 0 v‖
          ≤ (C_E * R₀ / aSing ^ 3) ^ 2 / 2 * (h / dlt aSing v) ^ 2 :=
      fun v hv => norm_EBmode_zero_le hg hT hσ one_pos two_pos hCE.le hh hκ₂h hR₀.le hz hySlt hv
    have h1 := norm_W0_le hρ hh hκ0 hκa hEB hA hHB hbB hH1 hH10 hmean 0 hy
    rwa [← hAW] at h1
  -- `a(y, b) - b = g_y` at `𝔞_y(0, b)`
  have hnear : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ b : ℂ, |b.im| < ρ - 3 * ς →
      ‖(𝔞 y (0, b)).2 - b‖ ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h := by
    intro y hy b hb
    obtain ⟨hα, hinv⟩ := (h𝔞 y hy).1 _ (hmem0 b hb)
    have h1 := hgb y hy _ (hsub _ hα)
    have h2 : (𝔞 y (0, b)).2 - b = (gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y (0, b))).2 := by
      have := congrArg Prod.snd hinv
      simp only [Prod.snd_sub] at this
      linear_combination this
    rw [h2]
    exact (norm_snd_le _).trans h1
  have hEE : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < ρ - ς →
      dlt aSing y * ‖Ebar (TSol g h) z ((y : ℂ) * I) θ‖ ≤ CR * h := by
    intro y hy θ hθ
    have h1 := dlt_mul_norm_Ebar_iy_le hT two_pos hCE.le hh.le hκ₂h hR₀.le (hyabs y hy)
      (θ := θ) (by change |θ.im| < σ; linarith) hz
    refine h1.trans (le_of_eq ?_)
    rw [hCR]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gOp, gMode, lamK, gStart]
  · intro y hy
    exact (hpde (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun y _ α _ => ⟨hasFDerivAt_const _ _, hasFDerivAt_const _ _, by simp⟩) y hy (0, 0)
      (hmem0 0 (by simpa using hr0))).1
  · intro y hy
    refine (hW0 y hy).trans ?_
    calc AW * h ^ 2 / dlt aSing y ≤ AW * h ^ 2 / (κ₀ * h) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hδ y hy)
      _ = AW / κ₀ * h := by field_simp
      _ ≤ (ρ - 3 * ς) / 8 * h := by
          refine mul_le_mul_of_nonneg_right ?_ hh.le
          rw [div_le_iff₀ hκ0]
          linarith
  · exact isCompact_Icc.exists_bound_of_continuousOn
      (continuous_embF_add_zero (hHB.cont 0) (hH1.cont 0)).continuousOn
  · intro y hy b hb
    have h1 := ((h𝔞 y hy).2.1 _ (hmem0 b hb)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun b' : ℂ => 𝔞 y (0, b')) b :=
      DifferentiableAt.comp (g := 𝔞 y) (f := fun b' : ℂ => ((0 : ℂ), b')) b h1
        ((differentiableAt_const _).prodMk differentiableAt_id)
    exact h2.snd.differentiableWithinAt
  · intro y hy b hb
    exact ((h𝔞 y hy).1 _ (hmem0 b hb)).1.2
  · intro y hy b hb
    have e1 : h / dlt aSing y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ (hδpos y hy) hκ0]
      linarith [hδ y hy]
    calc _ ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h := hnear y hy b hb
      _ ≤ 18 * AE * (1 / κ₀) + 4 * aSing * h := by gcongr
      _ = 18 * AE / κ₀ + 4 * aSing * h := by ring
      _ ≤ (ρ - 3 * ς) / 8 := by linarith
  · intro N hN hgN y hy b hb
    exact oneAngle_shift hN hgN hyS0 hr0 (HB_eq_zero_of_period hρ hh hκ3 hκa hEB hA
      (by linarith) hHB hfixB (fun k hk y => EBmode_eq_zero hN hgN h z (aSing - κ₀ * h) hk y))
      hH10 (h𝔞 y hy).1 (h𝔞 y hy).2.2.1 hb
  · intro θ hθ
    have hαρς : ((0 : ℂ), θ) ∈ polyStrip (ρ - ς) :=
      ⟨by simpa using (by linarith : 0 < ρ - ς), by
        change |θ.im| < ρ - ς
        linarith⟩
    have hαρ := hsub _ hαρς
    refine oneAngle_surj0 hr0 hθ (by simp [gAngle]) ((hgb 0 h0I _ hαρ).trans ?_)
      ((h𝔞 0 h0I).2.2.1 ((0 : ℂ), θ) hαρς)
    have hd0 : dlt aSing 0 = aSing := by simp [dlt]
    rw [hd0]
    have h3 : h / aSing ≤ h := div_le_self hh.le ha1
    have h4 : 18 * AE * (h / aSing) ≤ 18 * AE * h := by gcongr
    linarith
  · intro y hy
    exact Ebar_holo_angle hT zero_le_one two_pos hκ₂h hz1 (hyabs y hy) (by linarith)
  · intro y hy θ hθ
    exact le_half_of_mul_le hh hκ0 (norm_nonneg _) (hEE y hy θ hθ) (hδ y hy) hκ6
  · intro y hy b hb
    exact ((hnear y hy b hb).trans (add_four_mul_le hh (hδpos y hy))).trans
      (mul_le_mul_of_nonneg_right hK1 (div_nonneg hh.le (hδpos y hy).le))
  · intro y hy
    refine (hW0 y hy).trans ?_
    calc AW * h ^ 2 / dlt aSing y = AW * (h / dlt aSing y) * h := by ring
      _ ≤ K * (h / dlt aSing y) * h := by
          have := hδpos y hy
          gcongr
  · intro y hy θ hθ
    have h1 := hEE y hy θ hθ
    rw [← mul_div_assoc, le_div_iff₀ (hδpos y hy)]
    calc _ = dlt aSing y * ‖Ebar (TSol g h) z ((y : ℂ) * I) θ‖ := mul_comm _ _
      _ ≤ CR * h := h1
      _ ≤ K * h := by gcongr
  · intro G S hGS y hy b hb
    exact oneAngle_transport hr0
      (fun y hy α hα => by
        rw [add_zero, evalF_EBmode_eq_Ebar hT hσ one_pos two_pos hCE.le hh hκ₂h hR₀.le hz hySlt
          (Ioo_subset_Icc_self hy) (by linarith [hα.2])])
      (fun y hy β hβ' => ((h𝔞 y (Ioo_subset_Icc_self hy)).1 β hβ').1) hpde G S hGS hy hb

/-- **The straightening of the segment for the background of (E1)** (`oneAngle_TSol_fix` without the
last claim). -/
theorem oneAngle_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ κS K : ℝ, 0 ≤ K ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∃ (a : ℝ → ℂ → ℂ) (W₀ H₀ : ℝ → ℂ),
        OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K a W₀ H₀ := by
  obtain ⟨κS, K, AE, hK, hmain⟩ := oneAngle_TSol_fix hR₀ hg hσ hρσ hς hςρ
  refine ⟨κS, K, hK, fun κ₀ hκ₀ => ?_⟩
  obtain ⟨-, -, h₁, hh₁, hall⟩ := hmain κ₀ hκ₀
  refine ⟨h₁, hh₁, fun h hh hlt z hz => ?_⟩
  obtain ⟨a, W₀, H₀, hA, -⟩ := (hall h hh hlt).2 z hz
  exact ⟨a, W₀, H₀, hA⟩

end Separatrix.Dynamics
