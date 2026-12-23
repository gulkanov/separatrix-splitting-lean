module

public import Separatrix.Dynamics.Lemma73Item2
public import Separatrix.Dynamics.Lemma72GW

/-!
# Lemma 7.2, item 5: the transport equation in the straightened coordinates (first part)

Item 5 of the straightening lemma: if `(1 + E) ∂_u 𝒟 + ω · ∂_α 𝒟 = S`, then
`X(y, β) = 𝒟(y, 𝔞_y(β))` satisfies `-i ∂_y X + (1 - i W₀') ω · ∂_β X = S̃`,
`S̃ = S/(1 + E)` at `α = 𝔞_y(β)`, and the Fourier coefficients of `X` satisfy (7.7). In the paper:
`𝖫 β = ω (1 + E)(1 - i W₀')` for `β = 𝔟_y(α)`, and `S = 𝖫 𝒟 = (1 + E)[-i ∂_y X + (1 - i W₀') ω ·
∂_β X]`. On the segment `∂_u = -i ∂_y`.

Here the computation at one point is done abstractly (`straightened_transport`): it uses the
derivatives of `𝔞` (`(1 - ∂_α g) ∂_y 𝔞 = ∂_y g`, `(1 - ∂_α g) ∘ D_β 𝔞 = id`), the chain rule and
the identity (K) `-i ∂_y g + (1 - i W₀') ω = (1 - ∂_α g)(ω/(1 + E))`, which is equation (7.4) in
disguise. For the solution of items 1–2 all the hypotheses are verified, which gives the
transport equation for `X` (`lemma_7_2_item_5_pde`). The passage to the Fourier coefficients of
`X` (equation (7.7)) is done for `S = 0` and one angle (`ν = 0`) in `Lemma81Modes.lean`
(`hasDerivAt_fcoeff_transport`, `lemma_8_1_item2_TSol`).

* `straightened_transport`: **the transport equation for `X` at a point** (abstract).
* `angle_inverse_fderiv_beta`: `(1 - ∂_α g) ∘ D_β 𝔞_y = id`.
* `angle_inverse_deriv_y`: `y ↦ 𝔞_y(β)` has a derivative `v` with `(1 - ∂_α g) v = ∂_y g`.
* `item5_K`: the identity (K) for the solution of items 1–2 (from `evalF_lam_gOp`, i.e. (7.4),
  and `g_y = ω (W - W₀)`).
* `lemma_7_2_item_5_pde`: **item 5, first half**: `𝔞_y(β + 2πm) = 𝔞_y(β) + 2πm`, `W₀' = i H₀`, and
  `-i ∂_y X + (1 - i W₀') ω · ∂_β X = S/(1 + E)` for `X(y, β) = 𝒟(y, 𝔞_y(β))`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- **The transport equation in the straightened coordinates, at one point.** Let `𝔞` satisfy
`(1 - A) v = g_y` for its derivative `v` in `y` and `(1 - A) ∘ D_β = id` for its derivative in `β`,
with `1 - A` injective, let `𝒟` be differentiable at `(y, 𝔞_y(β))` (jointly over `ℝ`, and
complex differentiable in `α`), and let `(1 + E)(-i ∂_y 𝒟) + ∂_α 𝒟(ω) = S` and
`-i g_y + (1 - i W₀') ω = (1 - A)(ω/(1 + E))`. Then `X(y, β) = 𝒟(y, 𝔞_y(β))` satisfies
`-i ∂_y X + (1 - i W₀') ∂_β X(ω) = S/(1 + E)`. -/
theorem straightened_transport {𝒟 : ℝ → ℂ × ℂ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ} {y : ℝ}
    {β : ℂ × ℂ} {A Dβ : ℂ × ℂ →L[ℂ] ℂ × ℂ} {v gy ω : ℂ × ℂ}
    {L : ℝ × (ℂ × ℂ) →L[ℝ] ℂ} {Dα : ℂ × ℂ →L[ℂ] ℂ} {E W0' S : ℂ}
    (hinj : Function.Injective (ContinuousLinearMap.id ℂ (ℂ × ℂ) - A))
    (hv : HasDerivAt (fun y' => 𝔞 y' β) v y)
    (hAv : (ContinuousLinearMap.id ℂ (ℂ × ℂ) - A) v = gy)
    (hDβ : HasFDerivAt (𝔞 y) Dβ β)
    (hADβ : (ContinuousLinearMap.id ℂ (ℂ × ℂ) - A).comp Dβ = ContinuousLinearMap.id ℂ (ℂ × ℂ))
    (h𝒟 : HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) L (y, 𝔞 y β))
    (h𝒟α : HasFDerivAt (𝒟 y) Dα (𝔞 y β))
    (hK : -I • gy + (1 - I * W0') • ω = (ContinuousLinearMap.id ℂ (ℂ × ℂ) - A) ((1 + E)⁻¹ • ω))
    (hE : 1 + E ≠ 0) (htr : (1 + E) * (-I * L (1, 0)) + Dα ω = S) :
    HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) (L (1, v)) y ∧
      HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) (Dα.comp Dβ) β ∧
      -I * L (1, v) + (1 - I * W0') * (Dα.comp Dβ) ω = S / (1 + E) := by
  -- the chain rule in `y` and in `β`
  have hpath : HasDerivAt (fun y' => ((y', 𝔞 y' β) : ℝ × (ℂ × ℂ))) ((1 : ℝ), v) y :=
    (hasDerivAt_id y).prodMk hv
  have hXy : HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) (L (1, v)) y := by
    have h' := h𝒟.comp_hasDerivAt y hpath
    exact h'
  have hXβ : HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) (Dα.comp Dβ) β := h𝒟α.comp β hDβ
  refine ⟨hXy, hXβ, ?_⟩
  -- the derivative of `𝒟` in the direction of `α` is `Dα`
  have hLα : ∀ w : ℂ × ℂ, L (0, w) = Dα w := by
    have h1 : HasFDerivAt (fun α => 𝒟 y α) (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)))
        (𝔞 y β) := by
      have hin : HasFDerivAt (fun α : ℂ × ℂ => ((y, α) : ℝ × (ℂ × ℂ)))
          (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)) (𝔞 y β) :=
        (hasFDerivAt_const y _).prodMk (hasFDerivAt_id _)
      have h' := h𝒟.comp (𝔞 y β) hin
      exact h'
    have h2 := h𝒟α.restrictScalars ℝ
    have e := h1.unique h2
    intro w
    have := congrArg (fun T : ℂ × ℂ →L[ℝ] ℂ => T w) e
    simpa using this
  have hsplit : L (1, v) = L (1, 0) + Dα v := by
    rw [← hLα v, ← map_add]
    simp
  -- the vector `z = -i v + (1 - i W₀') D_β ω` solves `(1 - A) z = (1 - A)(ω/(1 + E))`
  have hz : -I • v + (1 - I * W0') • Dβ ω = (1 + E)⁻¹ • ω := by
    apply hinj
    have hD : (ContinuousLinearMap.id ℂ (ℂ × ℂ) - A) (Dβ ω) = ω := by
      have := congrArg (fun T : ℂ × ℂ →L[ℂ] ℂ × ℂ => T ω) hADβ
      simpa using this
    rw [map_add, map_smul, map_smul, hAv, hD, hK]
  have hDz : Dα (-I • v + (1 - I * W0') • Dβ ω) = Dα ((1 + E)⁻¹ • ω) := by rw [hz]
  rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hDz
  have hDz' : (-I * Dα v + (1 - I * W0') * Dα (Dβ ω)) * (1 + E) = Dα ω := by
    rw [hDz]
    field_simp
  rw [hsplit, ContinuousLinearMap.comp_apply, eq_div_iff hE]
  linear_combination hDz' + htr

/-- **The derivative of `𝔞_y` in `β`**: `(1 - ∂_α g) ∘ D_β 𝔞_y = id` at `α = 𝔞_y(β)`. -/
theorem angle_inverse_fderiv_beta {ρ ς yS h ν : ℝ} (hς : 0 < ς) {X : ℤ × ℤ → ℝ → ℂ}
    (hX : FinNorm ρ yS X) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 β ∈ polyStrip (ρ - ς) ∧ 𝔞 β - gAngle h ν X y (𝔞 β) = β)
    (h𝔞3 : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς))) {β : ℂ × ℂ}
    (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    HasFDerivAt 𝔞 (fderiv ℂ 𝔞 β) β ∧
      (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X y (𝔞 β)).comp (fderiv ℂ 𝔞 β)
        = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  have hd𝔞 : HasFDerivAt 𝔞 (fderiv ℂ 𝔞 β) β := (h𝔞3 β hβ).differentiableAt.hasFDerivAt
  refine ⟨hd𝔞, ?_⟩
  have hev : (fun β' => 𝔞 β' - gAngle h ν X y (𝔞 β')) =ᶠ[𝓝 β] id :=
    Filter.eventually_of_mem ((isOpen_polyStrip _).mem_nhds hβ) fun β' hβ' => (h𝔞 β' hβ').2
  have hg := hasFDerivAt_gAngle (h := h) (ν := ν) hς hX hy (h𝔞 β hβ).1
  have hcomp : HasFDerivAt (fun β' => 𝔞 β' - gAngle h ν X y (𝔞 β'))
      (fderiv ℂ 𝔞 β - (angA h ν X y (𝔞 β)).comp (fderiv ℂ 𝔞 β)) β := by
    have h' := hd𝔞.sub (hg.comp β hd𝔞)
    exact h'
  have hid : HasFDerivAt (fun β' => 𝔞 β' - gAngle h ν X y (𝔞 β'))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) β :=
    (hasFDerivAt_id β).congr_of_eventuallyEq hev
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
  exact hcomp.unique hid

/-- **The derivative of `𝔞_y(β)` in `y`**: there is `v` with `∂_y 𝔞_y(β) = v` and
`(1 - ∂_α g) v = ∂_y g` at `α = 𝔞_y(β)`; and `1 - ∂_α g` is injective. -/
theorem angle_inverse_deriv_y {ρ ς ε yS h ν : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    {X X' : ℤ × ℤ → ℝ → ℂ} (hX : FinNorm ρ yS X) (hX' : FinNorm ρ yS X')
    (hXd : ∀ k, ∀ y ∈ Ioo (-yS) yS, HasDerivAt (X k) (X' k y) y)
    (hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ ε)
    {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-yS) yS) {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    Function.Injective (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X y₀ (𝔞 y₀ β)) ∧
    ∃ v : ℂ × ℂ, HasDerivAt (fun y => 𝔞 y β) v y₀ ∧
      (ContinuousLinearMap.id ℂ (ℂ × ℂ) - angA h ν X y₀ (𝔞 y₀ β)) v
        = ((ν : ℂ) * evalF X' y₀ (𝔞 y₀ β), ((1 / h : ℝ) : ℂ) * evalF X' y₀ (𝔞 y₀ β)) := by
  have hyI : y₀ ∈ Icc (-yS) yS := Ioo_subset_Icc_self hy₀
  have hinv := isInvertible_angF2 hς hε hX hyI (hb y₀ hyI) (h𝔞 y₀ hyI β hβ).1
  have hs := angle_inverse_hasStrictFDerivAt_y hς hε hX hX' hXd hb h𝔞 hy₀ hβ
  refine ⟨fun x x' hxx => hinv.injective hxx, _, hs.hasFDerivAt.hasDerivAt, ?_⟩
  change (angF2 h ν X y₀ (𝔞 y₀ β))
    ((-(angF2 h ν X y₀ (𝔞 y₀ β)).inverse ∘L angF1 h ν X' y₀ (𝔞 y₀ β)) 1) = _
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg, angF1,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, neg_neg]
  exact hinv.self_apply_inverse _

/-- **The identity (K) for the solution of Lemma 7.2, items 1–2**: on the segment and `𝕋²_{ρ'}`,
`ρ' < ρ`, with `g_y = gAngle h ν (WnzFam …) y`, `∂_y g = ω e'`
(`e' = Σ_{k≠0} i(∂_u 𝒢 r)_k e^{ik·α}`, the derivative family of `gOp2_nz_facts`),
`W₀' = i H₀(y)`:
`-i ∂_y g + (1 - i W₀') ω = (1 - ∂_α g)(ω/(1 + E))` (equation (7.4) in disguise). -/
theorem item5_K {ρ ρ' a h κ₀ ν : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ' < ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hH1 : FinNorm ρ (a - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
        = H1 k y)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ')
    (hE0 : 1 + evalF (embF EB + E1) y α ≠ 0) :
    -I • ((ν : ℂ) * evalF (fun k => if k = 0 then 0 else fun y => I *
          (dUgOp (ν, 1 / h) (a - κ₀ * h) (embF (-EB - convF1 (a - κ₀ * h) EB HB)) k y
            + dUgOp (ν, 1 / h) (a - κ₀ * h)
              (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y)) y α,
        ((1 / h : ℝ) : ℂ) * evalF (fun k => if k = 0 then 0 else fun y => I *
          (dUgOp (ν, 1 / h) (a - κ₀ * h) (embF (-EB - convF1 (a - κ₀ * h) EB HB)) k y
            + dUgOp (ν, 1 / h) (a - κ₀ * h)
              (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y)) y α)
      + (1 - I * (I * (embF HB + H1) 0 y)) • (((ν : ℂ), ((1 / h : ℝ) : ℂ)) : ℂ × ℂ)
      = (ContinuousLinearMap.id ℂ (ℂ × ℂ)
          - angA h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α)
          ((1 + evalF (embF EB + E1) y α)⁻¹ • (((ν : ℂ), ((1 / h : ℝ) : ℂ)) : ℂ × ℂ)) := by
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have h1 : |α.1.im| ≤ ρ' := hα.1.le
  have h2 : |α.2.im| ≤ ρ' := hα.2.le
  have h1' : |α.1.im| ≤ ρ := h1.trans hρ'.le
  have h2' : |α.2.im| ≤ ρ := h2.trans hρ'.le
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  -- the families
  have hEB2 := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1).1
  have hHB0 := normRj_le_weighted hh hκ hyS hHB
  have hHB2 := (finNorm_embF hyS0 hHB0.1).1
  have hE := (FinNorm.add hyS0 hEB2 hE1).1
  have hH := (FinNorm.add hyS0 hHB2 hH1).1
  have hfix := lemma_7_2_item_1 hρ hh hκ hyS hEB hHB hE1 hH1 hfixB hfix1
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ hyS hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hrBc).1).1
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2).1 hH1).1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF EB) E1 (embF HB) H1) :=
    FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  -- (a) `e' = i (H(y, α) - H₀(y))`
  have hmode : ∀ k, dUgOp (ν, 1 / h) yS (embF (-EB - convF1 yS EB HB)) k y
      + dUgOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1) k y
      = (embF HB + H1) k y := by
    intro k
    have hd := congrFun (congrFun (dUgOp_add (ω := (ν, 1 / h)) (yS := yS)
      hrBe.cont hrFc.cont) k) y
    rw [Pi.add_apply, Pi.add_apply] at hd
    rw [← hd, dUgOp_congr hyS0
      (fun k v hv => (rhs_split hρ hh hκ hyS hEB hHB hE1 hH1 k v hv).symm) k hy]
    exact hfix k y hy
  have hsH := (norm_evalF_le hH hy h1' h2').1.of_norm
  have hsplit0 : evalF (embF HB + H1) y α = (embF HB + H1) 0 y
      + ∑' k : ℤ × ℤ, (if k = 0 then 0
        else (embF HB + H1) k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) := by
    unfold evalF
    rw [hsH.tsum_eq_add_tsum_ite 0]
    simp
  have he' : evalF (fun k => if k = 0 then 0 else fun y => I *
      (dUgOp (ν, 1 / h) yS (embF (-EB - convF1 yS EB HB)) k y
        + dUgOp (ν, 1 / h) yS (rhsFull yS (embF EB) E1 (embF HB) H1) k y)) y α
      = I * (evalF (embF HB + H1) y α - (embF HB + H1) 0 y) := by
    rw [hsplit0, add_sub_cancel_left, ← tsum_mul_left]
    unfold evalF
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [hmode k]
      ring
  -- (b) `∂_α g(ω) = ω · Σ_k i λ_k W_k e^{ik·α}`
  set ωv : ℂ × ℂ := ((ν : ℂ), ((1 / h : ℝ) : ℂ)) with hωv
  obtain ⟨hSV, hV⟩ := evalF_lam_gOp hρ hρ' hyS0 (ν, 1 / h) hE hH hfix hy h1 h2
  have hXn := (gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h yS ν EB HB E1 H1)).1
  have hsum : Summable fun k : ℤ × ℤ =>
      (WnzFam h yS ν EB HB E1 H1 k y * cexp (I * (k.1 * α.1 + k.2 * α.2))) • angLin k :=
    Summable.of_norm_bounded (hXn.summable.mul_left (ρ - ρ')⁻¹)
      fun k => norm_dEvalF_term_le hρ' hXn hy h1 h2 k
  have hDω : dEvalF (WnzFam h yS ν EB HB E1 H1) y α ωv
      = ∑' k : ℤ × ℤ, I * (lamK (ν, 1 / h) k : ℂ)
        * gOp (ν, 1 / h) yS (-convF yS (embF EB + E1) (oneF + (embF HB + H1))) k y
        * cexp (I * (k.1 * α.1 + k.2 * α.2)) := by
    have hm := (ContinuousLinearMap.apply ℂ ℂ ωv).map_tsum hsum
    simp only [ContinuousLinearMap.apply_apply] at hm
    unfold dEvalF
    rw [hm]
    refine tsum_congr fun k => ?_
    rw [smul_apply, angLin_apply, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk
      simp [lamK]
    · rw [wnzFam_eq_gOp hρ hh hκ hyS hEB hHB hE1 hH1 ν hk hy, hωv]
      simp only [lamK]
      push_cast
      ring
  -- the identity, componentwise
  set Ê := evalF (embF EB + E1) y α with hÊ
  set Ĥ := evalF (embF HB + H1) y α with hĤ
  have hA : angA h ν (WnzFam h yS ν EB HB E1 H1) y α ((1 + Ê)⁻¹ • ωv)
      = ((1 + Ê)⁻¹ * ((ν : ℂ) * dEvalF (WnzFam h yS ν EB HB E1 H1) y α ωv),
        (1 + Ê)⁻¹ * (((1 / h : ℝ) : ℂ) * dEvalF (WnzFam h yS ν EB HB E1 H1) y α ωv)) := by
    simp only [angA, map_smul, ContinuousLinearMap.prod_apply, smul_apply,
      Prod.smul_mk, smul_eq_mul]
  rw [sub_apply, ContinuousLinearMap.id_apply, hA, he', hDω, hV]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hωv]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hωv]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **Lemma 7.2, item 5, the transport equation in the straightened coordinates** (the first half
of item 5, before the passage to the Fourier coefficients (7.7)). For the solution of items 1–2,
`W = 𝒢[-E(1 + H)]` with `W₀' = i H₀` and the inverses `𝔞_y` of the changes of angles: if `𝒟` is
differentiable on `(-y_*, y_*) × 𝕋²_{ρ-ς}` (jointly over `ℝ`, and complex differentiable in `α`)
and satisfies `(1 + E)(-i ∂_y 𝒟) + ω · ∂_α 𝒟 = S` there (`∂_u = -i ∂_y` on the segment), then
`X(y, β) = 𝒟(y, 𝔞_y(β))` satisfies `-i ∂_y X + (1 - i W₀') ω · ∂_β X = S/(1 + E)` at
`α = 𝔞_y(β)`, for `y ∈ (-y_*, y_*)` and `β ∈ 𝕋²_{ρ-3ς}`. Here `ε_E ≤ η h` with `η ≤ 1/4`; the paper
has `η = h` (`lemma_7_2_item_5_pde`). -/
theorem lemma_7_2_item_5_pde_eta {ρ a h κ₀ ν AE εE ς η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hη4 : η ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ}
    {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ η * h)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8) :
    ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
      FinNormj ρ a h 1 (a - κ₀ * h) HB ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) ∧
      normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE ∧
      FinNorm ρ (a - κ₀ * h) H1 ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
          = H1 k y) ∧
      normR ρ (a - κ₀ * h) H1 ≤ 4 * εE ∧
      (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
        ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
          ≤ 18 * AE * (h / dlt a y) + 4 * a * η) ∧
      ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
        (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), (∀ β ∈ polyStrip (ρ - 3 * ς),
          𝔞 y β ∈ polyStrip (ρ - ς) ∧
          𝔞 y β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 y β) = β) ∧
          AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς)) ∧
          (∀ α ∈ polyStrip (ρ - ς),
            α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α ∈ polyStrip (ρ - 3 * ς) →
            𝔞 y (α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α) = α) ∧
          (∀ β ∈ polyStrip (ρ - 3 * ς), ‖𝔞 y β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * η))) ∧
        (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m : ℤ × ℤ,
          𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
        ∀ (𝒟 S : ℝ → ℂ × ℂ → ℂ) (L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ)
          (Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ),
          (∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
            HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
            HasFDerivAt (𝒟 y) (Dα y α) α ∧
            (1 + evalF (embF EB + E1) y α) * (-I * L y α (1, 0))
              + Dα y α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = S y α) →
          ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
            HasDerivAt (fun y' => gOp (ν, 1 / h) (a - κ₀ * h)
                (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y')
              (I * (embF HB + H1) 0 y) y ∧
            ∃ Xy : ℂ, ∃ DXβ : ℂ × ℂ →L[ℂ] ℂ,
              HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧
              HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DXβ β ∧
              -I * Xy + (1 - I * (I * (embF HB + H1) 0 y)) * DXβ ((ν : ℂ), ((1 / h : ℝ) : ℂ))
                = S y (𝔞 y β) / (1 + evalF (embF EB + E1) y (𝔞 y β)) := by
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hitem⟩ :=
    lemma_7_2_item_4_eta (ν := ν) hρ hh hh4 hη4 hκ hyS hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  refine ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1,
    fun y hy α hα => (hitem y hy).2.2.1 α hα, ?_⟩
  have hκ0 : 0 < κ₀ := by linarith
  set yS := a - κ₀ * h with hySdef
  have hyS0 : (0 : ℝ) ≤ yS := by rw [hySdef]; linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  set X := WnzFam h yS ν EB HB E1 H1 with hXdef
  -- the family of the inverses
  have hex : ∀ y : ℝ, ∃ 𝔟 : ℂ × ℂ → ℂ × ℂ, y ∈ Icc (-yS) yS →
      (∀ β ∈ polyStrip (ρ - 3 * ς), 𝔟 β ∈ polyStrip (ρ - ς) ∧ 𝔟 β - gAngle h ν X y (𝔟 β) = β) ∧
      AnalyticOnNhd ℂ 𝔟 (polyStrip (ρ - 3 * ς)) ∧
      (∀ α ∈ polyStrip (ρ - ς), α - gAngle h ν X y α ∈ polyStrip (ρ - 3 * ς) →
        𝔟 (α - gAngle h ν X y α) = α) ∧
      (∀ β ∈ polyStrip (ρ - 3 * ς), ‖𝔟 β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * η)) := by
    intro y
    by_cases hy : y ∈ Icc (-yS) yS
    · obtain ⟨-, -, -, 𝔟, h1, h2, h3⟩ := hitem y hy
      exact ⟨𝔟, fun _ => ⟨fun β hβ' => ⟨(h1 β hβ').1, (h1 β hβ').2.2⟩, h3, h2,
        fun β hβ' => (h1 β hβ').2.1⟩⟩
    · exact ⟨id, fun h' => absurd h' hy⟩
  choose 𝔞 h𝔞 using hex
  -- `|g_y| ≤ ε_β` on `𝕋²_ρ`
  have hb : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip ρ,
      ‖gAngle h ν X y α‖ ≤ 18 * AE / κ₀ + 4 * a * η := by
    intro y hy α hα
    obtain ⟨-, -, hgδ, -⟩ := hitem y hy
    have hδ : κ₀ * h ≤ dlt a y := dlt_pos_of_mem hy
    have hδpos : 0 < dlt a y := lt_of_lt_of_le (by positivity) hδ
    have e1 : h / dlt a y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ hδpos hκ0]
      linarith
    calc ‖gAngle h ν X y α‖ ≤ 18 * AE * (h / dlt a y) + 4 * a * η := hgδ α hα
      _ ≤ 18 * AE * (1 / κ₀) + 4 * a * η :=
          add_le_add_left (mul_le_mul_of_nonneg_left e1 (by linarith)) _
      _ = 18 * AE / κ₀ + 4 * a * η := by ring
  -- the modes of `X` and their derivatives
  have hHB0 := normRj_le_weighted hh hκ0 hyS hHB
  have hrBc : FinNormj ρ a h 1 yS (-EB - convF1 yS EB HB) :=
    FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ0 hyS hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hrBc).1).1
  have hEB2 := finNorm_embF hyS0 (normRj_le_weighted hh hκ0 hyS hEB).1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hrFc : FinNorm ρ yS (rhsFull yS (embF EB) E1 (embF HB) H1) := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB).1
  obtain ⟨hXn, hX'n, hXd⟩ :=
    gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h yS ν EB HB E1 H1)
  have h𝔞' : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧ 𝔞 y β - gAngle h ν X y (𝔞 y β) = β :=
    fun y hy β' hβ'' => (h𝔞 y hy).1 β' hβ''
  refine ⟨𝔞, fun y hy => h𝔞 y hy, fun y hy β' hβ'' m =>
    angle_inverse_periodic hς hβ hXn hy (hb y hy) (h𝔞' y hy) hβ'' m,
    fun 𝒟 S L Dα h𝒟 y hy β hβ' => ?_⟩
  have hyI : y ∈ Icc (-yS) yS := Ioo_subset_Icc_self hy
  obtain ⟨hα, -⟩ := h𝔞' y hyI β hβ'
  -- `W₀' = i H₀`
  have hfix := lemma_7_2_item_1 hρ hh hκ0 hyS hEB hHB hE1 hH1 hfixB hfix1
  have hW0 : HasDerivAt (fun y' => gOp (ν, 1 / h) yS
      (-convF yS (embF EB + E1) (oneF + (embF HB + H1))) 0 y') (I * (embF HB + H1) 0 y) y := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hE := (FinNorm.add hyS0 hEB2.1 hE1).1
    have hr := (FinNorm.neg (lemma_7_1_prod hρ hyS0 hE
      (FinNorm.add hyS0 hone (FinNorm.add hyS0 hHB2.1 hH1).1).1).1).1
    have hd := hasDerivAt_gMode (lam := lamK (ν, 1 / h) 0) (yS := yS) (hr.cont 0) y
    have hl : lamK (ν, 1 / h) 0 = 0 := by simp [lamK]
    have h0 := hfix 0 y hyI
    simp only [dUgOp, gOp, hl, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at h0
    refine hd.congr_deriv ?_
    rw [hl, Complex.ofReal_zero, zero_mul, add_zero, h0]
  -- `1 + E ≠ 0` at `α = 𝔞_y(β)`
  have hE0 : 1 + evalF (embF EB + E1) y (𝔞 y β) ≠ 0 := by
    have hE := FinNorm.add hyS0 hEB2.1 hE1
    have hn := (norm_evalF_le hE.1 hyI (by linarith [hα.1]) (by linarith [hα.2])).2
    have hAB : normR ρ yS (embF EB) ≤ AE / κ₀ := by
      rw [hEB2.2]
      calc normRj ρ a h 0 yS EB ≤ (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS EB :=
            (normRj_le_weighted hh hκ0 hyS hEB).2
        _ ≤ (κ₀ ^ 1)⁻¹ * AE := by gcongr
        _ = AE / κ₀ := by rw [pow_one]; ring
    have hsum := hE.2
    intro h0
    have h1 : evalF (embF EB + E1) y (𝔞 y β) = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hn
    linarith
  -- the derivatives of `𝔞`
  obtain ⟨hinj, v, hv, hAv⟩ := angle_inverse_deriv_y hς hβ hXn hX'n (fun k y _ => hXd k y) hb
    h𝔞' hy hβ'
  obtain ⟨hDβ, hADβ⟩ := angle_inverse_fderiv_beta (h := h) (ν := ν) hς hXn hyI
    ((h𝔞 y hyI).1) ((h𝔞 y hyI).2.1) hβ'
  obtain ⟨hL, hDα, htr⟩ := h𝒟 y hy (𝔞 y β) hα
  have hK := item5_K hρ (by linarith : ρ - ς < ρ) hh hκ0 hyS hEB hHB hE1 hH1 hfixB hfix1 hyI
    hα hE0
  obtain ⟨hXy, hXβ, heq⟩ := straightened_transport hinj hv hAv hDβ hADβ hL hDα hK hE0 htr
  exact ⟨hW0, _, _, hXy, hXβ, heq⟩

/-- **Lemma 7.2, item 5, the transport equation in the straightened coordinates**, as in the paper:
`ε_E ≤ h²` (`lemma_7_2_item_5_pde_eta` with `η = h`). -/
theorem lemma_7_2_item_5_pde {ρ a h κ₀ ν AE εE ς : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ h ^ 2)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * h ≤ ς / 8) :
    ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ,
      FinNormj ρ a h 1 (a - κ₀ * h) HB ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) ∧
      normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE ∧
      FinNorm ρ (a - κ₀ * h) H1 ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp (ν, 1 / h) (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) k y
          = H1 k y) ∧
      normR ρ (a - κ₀ * h) H1 ≤ 4 * εE ∧
      (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
        ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
          ≤ 18 * AE * (h / dlt a y) + 4 * a * h) ∧
      ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
        (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), (∀ β ∈ polyStrip (ρ - 3 * ς),
          𝔞 y β ∈ polyStrip (ρ - ς) ∧
          𝔞 y β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 y β) = β) ∧
          AnalyticOnNhd ℂ (𝔞 y) (polyStrip (ρ - 3 * ς)) ∧
          (∀ α ∈ polyStrip (ρ - ς),
            α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α ∈ polyStrip (ρ - 3 * ς) →
            𝔞 y (α - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α) = α) ∧
          (∀ β ∈ polyStrip (ρ - 3 * ς), ‖𝔞 y β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * h))) ∧
        (∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m : ℤ × ℤ,
          𝔞 y (β + angShift m) = 𝔞 y β + angShift m) ∧
        ∀ (𝒟 S : ℝ → ℂ × ℂ → ℂ) (L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ)
          (Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ),
          (∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
            HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
            HasFDerivAt (𝒟 y) (Dα y α) α ∧
            (1 + evalF (embF EB + E1) y α) * (-I * L y α (1, 0))
              + Dα y α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = S y α) →
          ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
            HasDerivAt (fun y' => gOp (ν, 1 / h) (a - κ₀ * h)
                (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y')
              (I * (embF HB + H1) 0 y) y ∧
            ∃ Xy : ℂ, ∃ DXβ : ℂ × ℂ →L[ℂ] ℂ,
              HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧
              HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DXβ β ∧
              -I * Xy + (1 - I * (I * (embF HB + H1) 0 y)) * DXβ ((ν : ℂ), ((1 / h : ℝ) : ℂ))
                = S y (𝔞 y β) / (1 + evalF (embF EB + E1) y (𝔞 y β)) :=
  lemma_7_2_item_5_pde_eta hρ hh hh4 hh4 hκ hyS hEB hA hE1 hε hAκ hsmall (by rwa [← sq]) hν hς hβ

end Separatrix.Dynamics
