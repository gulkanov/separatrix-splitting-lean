module

public import Separatrix.Dynamics.OneAngle
public import Separatrix.Dynamics.Lemma82Modes
public import Separatrix.Dynamics.PaperLemma72

/-!
# Lemma 8.1 as one theorem

Section 8.1. The items of Lemma 8.1 were proved one by one, each with its own objects of
Lemma 7.2 (the solution `H_B` and the inverse `𝔞_y` of the change of the angle). These objects are
unique on the segment, so all the items hold for the same objects.

* `bAng`, `Hang`: the change of the angle `𝔟_y(θ) = θ - h^{-1}(W - W₀)(y, θ)` and `H(y, θ)`.
* `straight_objects_unique`: the uniqueness of `H_B` and `𝔞_y`.
* `lemma_8_1`: **Lemma 8.1**, items 1–5.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The change of the angle** `𝔟_y(θ) = θ - h^{-1} (W - W₀)(y, θ)`, `W = 𝒢[-E_B (1 + H_B)]`. -/
def bAng (h yS : ℝ) (EB HB : ℤ → ℝ → ℂ) (y : ℝ) (θ : ℂ) : ℂ :=
  θ - ∑' k : ℤ, ((1 / h : ℝ) : ℂ) * gOpNZ h yS (-EB - convF1 yS EB HB) k y * cexp (I * (k * θ))

/-- The function `H(y, θ) = Σ_k H_{B,k}(y) e^{ikθ}`. -/
def Hang (HB : ℤ → ℝ → ℂ) (y : ℝ) (θ : ℂ) : ℂ := ∑' k : ℤ, HB k y * cexp (I * (k * θ))

/-- `𝔟_y` through the function `g_y` of Lemma 7.2, item 4. -/
theorem bAng_eq {h yS : ℝ} (hyS : 0 ≤ yS) {EB HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hH1 : ∀ k, ∀ y ∈ Icc (-yS) yS, H1 k y = 0) (y : ℝ) (α : ℂ × ℂ) :
    bAng h yS EB HB y α.2 = α.2 - (gAngle h 0 (WnzFam h yS 0 EB HB 0 H1) y α).2 := by
  unfold bAng
  congr 1
  change _ = ((1 / h : ℝ) : ℂ) * evalF (WnzFam h yS 0 EB HB 0 H1) y α
  rw [evalF_WnzFam_one hyS hH1, ← tsum_mul_left]
  exact tsum_congr fun k => mul_assoc _ _ _

/-- `H` through the family `H_B + H₁`, `H₁ = 0` on the segment. -/
theorem Hang_eq {yS : ℝ} {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hH1 : ∀ k, ∀ y ∈ Icc (-yS) yS, H1 k y = 0) {y : ℝ} (hy : y ∈ Icc (-yS) yS) (α : ℂ × ℂ) :
    evalF (embF HB + H1) y α = Hang HB y α.2 := by
  unfold evalF Hang
  have hX : ∀ k : ℤ × ℤ, (embF HB + H1) k y = if k.1 = 0 then HB k.2 y else 0 := fun k => by
    rw [Pi.add_apply, Pi.add_apply, hH1 k y hy, add_zero]
    unfold embF
    split_ifs <;> rfl
  have hz : ∀ x ∉ Set.range (fun k₂ : ℤ => ((0 : ℤ), k₂)),
      (embF HB + H1) x y * cexp (I * (x.1 * α.1 + x.2 * α.2)) = 0 := fun x hx => by
    have hx1 : x.1 ≠ 0 := fun h => hx ⟨x.2, Prod.ext h.symm rfl⟩
    rw [hX, ite_eq_right hx1, zero_mul]
  rw [← injective_zero_prod.tsum_eq (fun x hx => by
    by_contra hc
    exact hx (hz x hc))]
  refine tsum_congr fun k => ?_
  rw [hX]
  simp

/-- **The objects of Lemma 7.2 for the background are unique**: two solutions `H_B` coincide on the
segment, and so do the inverses of the change of the angles. -/
theorem straight_objects_unique {ρ ς h κ₀ AE ε : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hκa : κ₀ * h ≤ aSing) (hς : 0 < ς) (hε : ε ≤ ς / 8) {EB HB HB' : ℤ → ℝ → ℂ}
    {H1 H1' : ℤ × ℤ → ℝ → ℂ} (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) EB)
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) EB ≤ AE) (hAκ : 20 * AE ≤ κ₀)
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hHB' : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB')
    (hfix : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-EB - convF1 (aSing - κ₀ * h) EB HB) k y = HB k y)
    (hfix' : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-EB - convF1 (aSing - κ₀ * h) EB HB') k y = HB' k y)
    (hH1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    (hH1' : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1' k y = 0) {y : ℝ}
    (hgb : ∀ α ∈ polyStrip ρ, ‖gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB 0 H1) y α‖ ≤ ε)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => gAngle h 0
      (WnzFam h (aSing - κ₀ * h) 0 EB HB 0 H1) y (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => gAngle h 0
      (WnzFam h (aSing - κ₀ * h) 0 EB HB 0 H1) y (α₁, w)) {w : ℂ | |w.im| < ρ})
    {𝔞 𝔞' : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
      𝔞 β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB 0 H1) y (𝔞 β) = β)
    (h𝔞' : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞' β ∈ polyStrip (ρ - ς) ∧
      𝔞' β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB' 0 H1') y (𝔞' β) = β) :
    (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), HB k y = HB' k y) ∧
      (∀ α, gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB' 0 H1') y α
        = gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB 0 H1) y α) ∧
      ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞' β = 𝔞 β := by
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hu := background_fixed_unique hρ hh hκ hκa hEB hA hAκ hHB hHB' hfix hfix'
  have hF : -EB - convF1 (aSing - κ₀ * h) EB HB' = -EB - convF1 (aSing - κ₀ * h) EB HB := by
    funext k v
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    congr 1
    unfold convF1
    refine tsum_congr fun l => ?_
    rw [hu (k - l) _ (clampY_mem hyS0 v)]
  have hg : ∀ α, gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB' 0 H1') y α
      = gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0 EB HB 0 H1) y α := by
    intro α
    unfold gAngle
    rw [evalF_WnzFam_one hyS0 hH1', evalF_WnzFam_one hyS0 hH1, hF]
  refine ⟨hu, hg, fun β hβ => ?_⟩
  obtain ⟨a1, a2⟩ := h𝔞 β hβ
  obtain ⟨b1, b2⟩ := h𝔞' β hβ
  rw [hg] at b2
  exact (angle_change hς hε hg1 hg2 hgb).2.1 _ b1 _ a1 (b2.trans a2.symm)

/-- `∂_b 𝒟(iy, 𝔞(0, b))` through the derivative of `β ↦ 𝒟(iy, 𝔞(β))`. -/
theorem fderiv_DTSol_comp {g : TrigPoly} {h : ℝ} {z : ℂ} {y : ℝ} {𝔞 : ℂ × ℂ → ℂ × ℂ} {b : ℂ}
    (hd : DifferentiableAt ℂ (fun β => DTSol g h z y (𝔞 β)) (0, b)) (c : ℂ) :
    fderiv ℂ (fun β => DTSol g h z y (𝔞 β)) (0, b) (0, c)
      = c * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b := by
  have h1 : HasDerivAt (fun b' : ℂ => ((0 : ℂ), b')) ((0 : ℂ), (1 : ℂ)) b :=
    (hasDerivAt_const b _).prodMk (hasDerivAt_id b)
  have h2 := (hd.hasFDerivAt.comp_hasDerivAt b h1).deriv
  have h3 : deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b
      = fderiv ℂ (fun β => DTSol g h z y (𝔞 β)) (0, b) (0, 1) := h2
  rw [h3, show ((0 : ℂ), c) = c • ((0 : ℂ), (1 : ℂ)) by ext <;> simp, map_smul, smul_eq_mul]

/-- The Fourier coefficients depend only on the values at the real angles. -/
theorem fcoeff_congr_real {F G : ℂ → ℂ} (h : ∀ x : ℝ, F x = G x) (k : ℤ) :
    fcoeff F k = fcoeff G k := by
  unfold fcoeff
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [h x]

/-- The coefficients of `Ξ(y, ·)` for two inverses of the change of the angle that coincide on
`𝕋²_r`. -/
theorem fcoeff_XiD_of_eq {g : TrigPoly} {h : ℝ} {z : ℂ} {y r : ℝ} (hr : 0 < r)
    {𝔞 𝔞' : ℂ × ℂ → ℂ × ℂ} {a : ℝ → ℂ → ℂ} (ha : ∀ b, a y b = (𝔞 (0, b)).2)
    (he : ∀ β ∈ polyStrip r, 𝔞' β = 𝔞 β) (k : ℤ) :
    fcoeff (fun b => -((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y (𝔞' (0, b'))) b) k
      = fcoeff (XiD g h z a y) k := by
  refine fcoeff_congr_real (fun x => ?_) k
  unfold XiD
  have h1 : (fun b' => DTSol g h z y (𝔞' (0, b'))) =ᶠ[𝓝 (x : ℂ)] XD g h z a y := by
    have h2 : {b : ℂ | |b.im| < r} ∈ 𝓝 (x : ℂ) :=
      (isOpen_imStrip r).mem_nhds (by simpa using hr)
    filter_upwards [h2] with b hb
    rw [he (0, b) ⟨by simpa using hr, hb⟩]
    unfold XD
    rw [ha]
    rfl
  rw [h1.deriv_eq]
  push_cast
  rfl

/-- **Item 1 of Lemma 8.1** for one of the coinciding inverses. -/
theorem item1_of_eq {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {z : ℂ} {y r ρ' : ℝ} (hr : 0 < r)
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hz1 : ‖z‖ < R₀ + 1)
    (hy : |y| < aSing - κ₁ * h) (hρ' : ρ' ≤ σ) {𝔞 𝔞' : ℂ × ℂ → ℂ × ℂ} {a : ℝ → ℂ → ℂ}
    (ha : ∀ b, a y b = (𝔞 (0, b)).2) (he : ∀ β ∈ polyStrip r, 𝔞' β = 𝔞 β)
    (han : AnalyticOnNhd ℂ 𝔞' (polyStrip r)) (hmem : ∀ β ∈ polyStrip r, 𝔞' β ∈ polyStrip ρ')
    {b : ℂ} (hb : |b.im| < r) :
    -(fderiv ℂ (fun β => DTSol g h z y (𝔞' β)) (0, b) (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ)))
      = XiD g h z a y b := by
  have hβ : ((0 : ℂ), b) ∈ polyStrip r := ⟨by simpa using hr, hb⟩
  have hd : DifferentiableAt ℂ (fun β => DTSol g h z y (𝔞' β)) (0, b) := by
    have h1 : AnalyticAt ℂ (DS g h z) ((y : ℂ) * I, (𝔞' (0, b)).2) :=
      analyticAt_DS hT hϱ₂ hz1 hy ((hmem _ hβ).2.trans_le hρ')
    have h2 : DifferentiableAt ℂ (fun β : ℂ × ℂ => (((y : ℂ) * I, (𝔞' β).2) : ℂ × ℂ)) (0, b) :=
      (differentiableAt_const _).prodMk (han _ hβ).differentiableAt.snd
    exact DifferentiableAt.comp (g := DS g h z)
      (f := fun β : ℂ × ℂ => (((y : ℂ) * I, (𝔞' β).2) : ℂ × ℂ)) (0, b) h1.differentiableAt h2
  rw [Complex.ofReal_zero, fderiv_DTSol_comp hd]
  unfold XiD
  have h1 : (fun b' => DTSol g h z y (𝔞' (0, b'))) =ᶠ[𝓝 b] XD g h z a y := by
    filter_upwards [(isOpen_imStrip r).mem_nhds hb] with b' hb'
    rw [he (0, b') ⟨by simpa using hr, hb'⟩]
    unfold XD
    rw [ha]
    rfl
  rw [h1.deriv_eq]
  push_cast
  ring

/-- `∂_u 𝒟` is odd, since `𝒟(-u, -θ) = 𝒟(u, θ)`. -/
theorem partU_DS_neg (g : TrigPoly) (h : ℝ) (z : ℂ) (q : ℂ × ℂ) :
    partU (DS g h z) (-q) = -partU (DS g h z) q := by
  have e : (DS g h z ∘ (ContinuousLinearEquiv.neg ℂ (M := ℂ × ℂ))) = DS g h z := by
    funext x
    change DS g h z (-x) = DS g h z x
    unfold DS
    simp only [Prod.fst_neg, Prod.snd_neg, neg_neg]
    exact add_comm _ _
  have h1 := (ContinuousLinearEquiv.neg ℂ (M := ℂ × ℂ)).comp_right_fderiv (f := DS g h z) (x := q)
  rw [e] at h1
  have h2 := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ => L ((1 : ℂ), (0 : ℂ))) h1
  have h3 : partU (DS g h z) q = fderiv ℂ (DS g h z) (-q) (-((1 : ℂ), (0 : ℂ))) := h2
  rw [h3, map_neg, neg_neg]
  rfl

/-- **Lemma 8.1.** Let `T = T^u` be the solution of (E1) for the profile `zg`, `|z| ≤ R₀`, `g` of
period `2π/N`, `𝒟(u, θ) = T^u - T^s` (`DS`), `E = ½(E^u + E^s)`; `ρ < σ/2`, `4ς < ρ`,
`ρ₂ = ρ - 3ς`, `y_* = a - κ₀h`. For `κ₀ ≥ κ_*` and `0 < h < h₇(κ₀)` the objects of Lemma 7.2 for one
angle exist on the segment `|y| ≤ y_*`: the solution `H` (`Hang H_B`), `‖H_B‖_{ρ,1} ≤ 20 A_E`, the
zero mode `W₀`, `W₀(0) = 0`, the change of the angle `𝔟_y` (`bAng`) and its inverse `a(y, ·)`. With
`X(y, b) = 𝒟(iy, a(y, b))` and `Ξ(y, b) = -h^{-1} ∂_b X(y, b)` (`XiD`):
1. `∂_u 𝒟(iy, θ) = (1 + H(y, θ)) Ξ(y, 𝔟_y(θ))`;
2. `Ξ_k(y) = Ξ_k(0) exp[(k/h)(y - iW₀(y))]`;
3. `|Ξ_k(y)| ≤ C₇ h^{-2} e^{-3ρ₂|k|/4} exp[-(|k| y_* - k y)/h]`;
4. `Ξ_k = 0` unless `N ∣ k`, and
   `|E^u - E^s|(iy, θ) ≤ C₇ (δ(y)²/h²) e^{N(κ₀ + 1)} e^{-Nδ(y)/h}` for `|Im θ| < ρ₂/2`;
5. `∂_u 𝒟(-u, -θ) = -∂_u 𝒟(u, θ)`, and
   `∂²_θ 𝒟(0, 0) = -h (1 + E(0, 0)) ∂_θ ∂_u 𝒟(0, 0)`. -/
theorem lemma_8_1 {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) {N : ℕ} (hN : 0 < N)
    (hgN : g.PeriodN N) {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hςρ : 4 * ς < ρ) :
    ∃ κS AE C₇ : ℝ, 0 ≤ AE ∧ 0 ≤ C₇ ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∃ h₇ : ℝ, 0 < h₇ ∧ ∀ h : ℝ, 0 < h →
      h < h₇ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ (HB : ℤ → ℝ → ℂ) (W₀ : ℝ → ℂ) (a : ℝ → ℂ → ℂ),
          (FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
            normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
            (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
              dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
                - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
                = HB k y) ∧
            W₀ 0 = 0 ∧
            (∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), HasDerivAt W₀ (I * HB 0 y) y) ∧
            ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ b : ℂ, |b.im| < ρ - 3 * ς →
              |(a y b).im| < ρ - ς ∧
              bAng h (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB y (a y b) = b) ∧
          -- item 1
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < ρ - ς →
            |(bAng h (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB y θ).im|
              < ρ - 3 * ς →
            partU (DS g h z) ((y : ℂ) * I, θ) = (1 + Hang HB y θ) * XiD g h z a y
              (bAng h (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB y θ)) ∧
          -- item 2
          (∀ k : ℤ, ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), fcoeff (XiD g h z a y) k
            = fcoeff (XiD g h z a 0) k * cexp (((k / h : ℝ) : ℂ) * ((y : ℂ) - I * W₀ y))) ∧
          -- item 3
          (∀ k : ℤ, ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ‖fcoeff (XiD g h z a y) k‖
            ≤ C₇ / h ^ 2 * Real.exp (-(3 / 4 * (ρ - 3 * ς) * |(k : ℝ)|))
              * Real.exp (-((|(k : ℝ)| * (aSing - κ₀ * h) - k * y) / h))) ∧
          -- item 4
          ((∀ k : ℤ, ¬(N : ℤ) ∣ k → ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
              fcoeff (XiD g h z a y) k = 0) ∧
            ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < (ρ - 3 * ς) / 2 →
              ‖Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖
                ≤ C₇ * (dlt aSing y ^ 2 / h ^ 2) * Real.exp (N * (κ₀ + 1))
                  * Real.exp (-(N * dlt aSing y / h))) ∧
          -- item 5
          (∀ q : ℂ × ℂ, partU (DS g h z) (-q) = -partU (DS g h z) q) ∧
          deriv (fun θ => partTh (DS g h z) (0, θ)) 0 = -h * (1 + Eu (TSol g h) 0 0 z)
            * deriv (fun θ => partU (DS g h z) (0, θ)) 0 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hρ : 0 ≤ ρ := by linarith
  have hr0 : 0 < ρ - 3 * ς := by linarith
  obtain ⟨κ1, h1, A1, hh1, hA1, T1⟩ :=
    lemma_8_1_item1_TSol hR₀ hg hσ (ϱ₁ := 1) one_pos (ϱ₂ := 2) one_lt_two hρ hρσ hς
  obtain ⟨κ2, h2, A2, hh2, hA2, T2⟩ := lemma_8_1_item2_TSol hR₀ hg hσ (ϱ₁ := 1) one_pos
    (ϱ₂ := 2) one_lt_two hρ hρσ hς (by linarith)
  obtain ⟨κ3, h3, A3, C3, hh3, hA3, hC3, T3⟩ := lemma_8_1_item3_TSol hR₀ hg hσ (ϱ₁ := 1) one_pos
    (ϱ₂ := 2) one_lt_two hρ hρσ hς (by linarith)
  obtain ⟨κ4, h4, A4, C4, hh4, hA4, hC4, T4⟩ := lemma_8_1_item4_TSol hR₀ hg hN hgN hσ (ϱ₁ := 1)
    one_pos (ϱ₂ := 2) one_lt_two hρ hρσ hς hςρ
  obtain ⟨h5, hh5, T5⟩ := lemma_8_1_item5_TSol hR₀ hg hσ (ϱ₁ := 1) one_pos (ϱ₂ := 2) one_lt_two
  obtain ⟨κ6, h6, C_E, hκ6, hh6, -, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨Am, hAm⟩ : ∃ x, x = A1 + A2 + A3 + A4 := ⟨_, rfl⟩
  have hAm0 : 0 ≤ Am := by rw [hAm]; positivity
  refine ⟨max (max (max κ1 κ2) (max κ3 κ4)) (κ6 + 1 + 2 + 40 * A2 + 288 * Am / ς), A2, max C3 C4,
    hA2, hC3.trans (le_max_left _ _), fun κ₀ hκ₀ => ?_⟩
  have hκA := (le_max_left _ _).trans hκ₀
  have hκB := (le_max_right _ _).trans hκ₀
  have k1 : κ1 ≤ κ₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκA
  have k2 : κ2 ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκA
  have k3 : κ3 ≤ κ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκA
  have k4 : κ4 ≤ κ₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκA
  have q0 : 0 ≤ 288 * Am / ς := by positivity
  have k5 : 2 ≤ κ₀ := by linarith
  have k6 : κ6 + 1 ≤ κ₀ := by linarith
  have k7 : 40 * A2 ≤ κ₀ := by linarith
  have k8 : 288 * Am ≤ κ₀ * ς := by
    have : 288 * Am / ς ≤ κ₀ := by linarith
    rwa [div_le_iff₀ hς] at this
  have hκ0 : 0 < κ₀ := by linarith
  refine ⟨min (min (min h1 h2) (min h3 h4)) (min (min h5 h6) (min (1 / 4) (min (aSing / κ₀)
    (ς / (64 * aSing))))), by positivity, fun h hh hlt z hz => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7, l8, l9⟩ := hlt
  have hκa : κ₀ * h < aSing := by
    rw [lt_div_iff₀ hκ0] at l8
    linarith
  rw [lt_div_iff₀ (by positivity)] at l9
  have hβ : ∀ A : ℝ, A ≤ Am → 18 * A / κ₀ + 4 * aSing * h ≤ ς / 8 := by
    intro A hA
    have e1 : 18 * A / κ₀ ≤ ς / 16 := by
      rw [div_le_iff₀ hκ0]
      linarith
    linarith
  have hyS0 : 0 < aSing - κ₀ * h := by linarith
  have hT := hsol h hh l6
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  obtain ⟨hEB, hA, HB, H1, hHB, hfix, hbB, hH1, -, hH10, hgb, 𝔞, i1, i2, -, -, -, hW0, hWd, i8⟩ :=
    T2 κ₀ k2 h hh l2 l7.le hκa.le (hβ A2 (by rw [hAm]; linarith)) z hz
  obtain ⟨HB₁, H1₁, hHB₁, hfix₁, -, -, -, hH10₁, T1'⟩ :=
    T1 κ₀ k1 h hh l1 l7.le hκa.le (hβ A1 (by rw [hAm]; linarith)) z hz 0
      (by rw [abs_zero]; positivity)
  obtain ⟨HB₃, H1₃, 𝔞₃, hHB₃, hfix₃, -, -, hH10₃, h𝔞₃, -, T3'⟩ :=
    T3 κ₀ k3 h hh l3 l7.le hκa.le (hβ A3 (by rw [hAm]; linarith)) z hz
  obtain ⟨HB₄, H1₄, 𝔞₄, hHB₄, hfix₄, -, hH10₄, h𝔞₄, T4', T4''⟩ :=
    T4 κ₀ k4 h hh l4 l7.le hκa.le (hβ A4 (by rw [hAm]; linarith)) z hz
  -- the bound and the holomorphy of the change of the angles
  have hE0 : FinNorm ρ (aSing - κ₀ * h) (0 : ℤ × ℤ → ℝ → ℂ) :=
    ⟨fun _ => continuous_const, by simp [supY]⟩
  obtain ⟨-, -, -, n1, n2⟩ := straight_norms (ν := 0) hρ hh hκ0 hκa.le hEB hHB hE0 hH1
  have hXn := (gOp2_nz_facts hyS0.le ((0 : ℝ), 1 / h) n1 n2
    (wnzFam_eq h (aSing - κ₀ * h) 0 (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1)).1
  have hgb' : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip ρ,
      ‖gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖ ≤ 18 * A2 / κ₀ + 4 * aSing * h := by
    intro y hy α hα
    have hδ : κ₀ * h ≤ dlt aSing y := dlt_pos_of_mem hy
    have e1 : h / dlt aSing y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hδ) hκ0]
      linarith
    calc _ ≤ 18 * A2 * (h / dlt aSing y) + 4 * aSing * h := hgb y hy α hα
      _ ≤ 18 * A2 * (1 / κ₀) + 4 * aSing * h := by gcongr
      _ = 18 * A2 / κ₀ + 4 * aSing * h := by ring
  -- the uniqueness
  have huni : ∀ (HB' : ℤ → ℝ → ℂ) (H1' : ℤ × ℤ → ℝ → ℂ),
      FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB' →
      (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
        dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
          - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB') k y = HB' k y) →
      (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1' k y = 0) →
      ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ 𝔞' : ℂ × ℂ → ℂ × ℂ,
        (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞' β ∈ polyStrip (ρ - ς) ∧
          𝔞' β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
            (EBmode (TSol g h) z (aSing - κ₀ * h)) HB' 0 H1') y (𝔞' β) = β) →
        (∀ k, HB k y = HB' k y) ∧
        (∀ α, gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
            (EBmode (TSol g h) z (aSing - κ₀ * h)) HB' 0 H1') y α
          = gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
            (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) ∧
        ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞' β = 𝔞 y β := by
    intro HB' H1' g1 g2 g3 y hy 𝔞' g4
    obtain ⟨s1, s2⟩ := gAngle_sep (h := h) (ν := 0) hXn hy
    obtain ⟨u1, u2, u3⟩ := straight_objects_unique hρ hh k5 hκa.le hς
      (hβ A2 (by rw [hAm]; linarith)) hEB hA (by linarith) hHB g1 hfix g2 hH10 g3
      (hgb' y hy) s1 s2 (i1 y hy) g4
    exact ⟨fun k => u1 k y hy, u2, u3⟩
  have hsub : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := fun y hy => Ioo_subset_Icc_self hy
  obtain ⟨-, -, c3⟩ := T5 h hh l5 z hz
  refine ⟨HB, fun y => gOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
    (-convF (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h)) + 0)
      (oneF + (embF HB + H1))) 0 y, fun y b => (𝔞 y (0, b)).2,
    ⟨hHB, hbB, hfix, hW0, fun y hy => ?_, fun y hy b hb => ?_⟩, fun y hy θ hθ hbθ => ?_,
    fun k y hy => ?_, fun k y hy => ?_, ⟨fun k hk y hy => ?_, fun y hy θ hθ => ?_⟩,
    partU_DS_neg g h z, c3⟩
  · refine (hWd y hy).congr_deriv ?_
    rw [Pi.add_apply, Pi.add_apply, hH10 0 y (hsub y hy), add_zero]
    rfl
  · obtain ⟨j1, j2⟩ := i1 y hy (0, b) ⟨by simpa using hr0, hb⟩
    refine ⟨j1.2, ?_⟩
    rw [bAng_eq hyS0.le hH10]
    exact congrArg Prod.snd j2
  · -- item 1
    obtain ⟨𝔞₁, an₁, inv₁, id₁⟩ := T1' y hy
    obtain ⟨v1, v2, v3⟩ := huni HB₁ H1₁ hHB₁ hfix₁ hH10₁ y hy 𝔞₁ inv₁
    have hα : ((0 : ℂ), θ) ∈ polyStrip (ρ - ς) :=
      ⟨by simpa using (by linarith : 0 < ρ - ς), hθ⟩
    have e1 : ((0 : ℂ), θ) - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB₁ 0 H1₁) y ((0 : ℂ), θ)
        = ((0 : ℂ), bAng h (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB y θ) := by
      rw [v2, bAng_eq hyS0.le hH10 y ((0 : ℂ), θ)]
      ext
      · simp [gAngle]
      · rfl
    have e2 := id₁ _ hα (by
      rw [e1]
      exact ⟨by simpa using hr0, hbθ⟩)
    rw [e1, Hang_eq hH10₁ hy] at e2
    have e3 : Hang HB₁ y θ = Hang HB y θ := tsum_congr fun k => by rw [v1 k]
    have hyabs : |y| < aSing - κ6 * h := by
      have h1 : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
      have h2 : (κ6 + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right k6 hh.le
      linarith
    have e4 := item1_of_eq (a := fun y b => (𝔞 y (0, b)).2) hr0 hT two_pos hz1 hyabs
      (by linarith : ρ - ς ≤ σ) (fun b => rfl) v3 an₁ (fun β hβ' => (inv₁ β hβ').1) hbθ
    rw [e3, e4] at e2
    exact e2
  · -- item 2
    have h1 := (i8 k y hy).2
    have h0 : (0 : ℝ) ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h) := ⟨by linarith, hyS0⟩
    rw [fcoeff_XiD_of_eq (a := fun y b => (𝔞 y (0, b)).2) hr0 (fun b => rfl) (fun β _ => rfl),
      fcoeff_XiD_of_eq (a := fun y b => (𝔞 y (0, b)).2) hr0 (fun b => rfl) (fun β _ => rfl)] at h1
    exact h1
  · -- item 3
    obtain ⟨-, -, v3⟩ := huni HB₃ H1₃ hHB₃ hfix₃ hH10₃ y (hsub y hy) (𝔞₃ y) (h𝔞₃ y (hsub y hy))
    have h1 := T3' k y hy
    rw [fcoeff_XiD_of_eq (a := fun y b => (𝔞 y (0, b)).2) hr0 (fun b => rfl) v3] at h1
    refine h1.trans ?_
    have := le_max_left C3 C4
    gcongr
  · -- item 4
    obtain ⟨-, -, v3⟩ := huni HB₄ H1₄ hHB₄ hfix₄ hH10₄ y (hsub y hy) (𝔞₄ y) (h𝔞₄ y (hsub y hy))
    have h1 := T4' k hk y hy
    rwa [fcoeff_XiD_of_eq (a := fun y b => (𝔞 y (0, b)).2) hr0 (fun b => rfl) v3] at h1
  · refine (T4'' y hy θ hθ).trans ?_
    have := le_max_right C3 C4
    gcongr

end Separatrix.Dynamics
