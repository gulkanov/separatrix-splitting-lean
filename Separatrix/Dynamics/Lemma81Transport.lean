module

public import Separatrix.Dynamics.LabelHoloPhase
public import Separatrix.Dynamics.Reversibility
public import Separatrix.Dynamics.Lemma81

/-!
# Section 8.1: the transport equation for `𝒟 = T^u - T^s`

Section 8.1 of the paper sets `T^s(u, θ) = -T^u(-u, -θ)` and
`𝒟 = T^u - T^s` (formula (8.1)); since `g` and `ψ₀` are even, `T^s` satisfies the same equation
(3.5), `∂_u T^s = ψ₀² (1 + E^s)` with `E^s(u, θ) = E^u(-u, -θ)`, and subtracting the two equations
gives (8.2): `[(1 + E) ∂_u + h^{-1} ∂_θ] 𝒟 = 0`, `E = ½ (E^u + E^s)`, `∂_u 𝒟 = ψ₀² (E^u - E^s)`.
Here this is proved for the solution `TSol` of (E1), at every point `(u, θ)` with `u` and `-u` in
`D^loc ∪ D^out` and `θ ∈ 𝕋_σ`.

* `partU_neg_comp`, `partTh_neg_comp`: the derivatives of `(u, θ) ↦ G(-u, -θ)`.
* `formula_8_2_TSol`: **formula (8.2)** for `TSol`.
* `lemma_8_1_item5_TSol`: **Lemma 8.1, item 5**, for `TSol`: `∂_u 𝒟` is odd, `∂_u 𝒟(0, 0) = 0`,
  `∂²_θ 𝒟(0, 0) = -h (1 + E(0, 0)) ∂_θ ∂_u 𝒟(0, 0)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace

/-- The derivatives of `(u, θ) ↦ G(-u, -θ)`: `∂_u = -(∂_u G)(-u, -θ)`, `∂_θ = -(∂_θ G)(-u, -θ)`. -/
theorem partU_neg_comp {G : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hG : DifferentiableAt ℂ G (-x)) :
    partU (fun p => G (-p)) x = -partU G (-x) ∧ partTh (fun p => G (-p)) x = -partTh G (-x) := by
  have hn : HasFDerivAt (fun p : ℂ × ℂ => -p) (-ContinuousLinearMap.id ℂ (ℂ × ℂ)) x :=
    (hasFDerivAt_id x).neg
  have h : HasFDerivAt (fun p => G (-p)) ((fderiv ℂ G (-x)).comp (-ContinuousLinearMap.id ℂ _)) x :=
    hG.hasFDerivAt.comp x hn
  unfold partU partTh
  rw [h.fderiv]
  simp

/-- **Formula (8.2) for the solution of (E1)**: for `R₀ > 0`, a profile `g` with zero mean,
`σ, ϱ₁ > 0` and `ϱ₂ > ϱ₁` there are `κ₁ ≥ 1` and `h₁ > 0` such that for `0 < h < h₁`, `|z| ≤ R₀`,
and
`(u, θ)` with `u, -u ∈ D^loc ∪ D^out`, `θ ∈ 𝕋_σ`, the function
`𝒟(u, θ) = T^u(u, θ) - T^s(u, θ) = T(u, θ) + T(-u, -θ)` satisfies
`∂_u 𝒟 = ψ₀² (E^u - E^s)` and `(1 + E) ∂_u 𝒟 + h^{-1} ∂_θ 𝒟 = 0`, with `E^s(u, θ) = E^u(-u, -θ)`,
`E = ½ (E^u + E^s)`. -/
theorem formula_8_2_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ κ₁ h₁ : ℝ, 1 ≤ κ₁ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ u θ : ℂ, u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h → -u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h → θ ∈ strip σ →
        partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (u, θ)
            = psi0 u ^ 2 * (Eu (TSol g h) u θ z - Eu (TSol g h) (-u) (-θ) z) ∧
          (1 + (Eu (TSol g h) u θ z + Eu (TSol g h) (-u) (-θ) z) / 2)
              * partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (u, θ)
            + partTh (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (u, θ) / h
            = 0 := by
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, -, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  refine ⟨κ₁, h₁, hκ₁1, hh₁, fun h hh hlt z hz u θ hu hu' hθ => ?_⟩
  have hT := hsol h hh hlt
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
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
  -- the field and the equations at `(u, θ)` and `(-u, -θ)`
  have hc : Complex.cosh u ≠ 0 := cosh_ne_zero_of_D hϱ₁.le (mul_nonneg (by linarith) hh.le) hu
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
  refine ⟨by rw [hU1, hU2]; ring, ?_⟩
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

/-- **Lemma 8.1, item 5, for the solution of (E1)**: for `R₀ > 0`, a profile `g` with zero mean,
`σ, ϱ₁ > 0` and `ϱ₂ > ϱ₁` there is `h₁ > 0` such that for `0 < h < h₁`, `|z| ≤ R₀`, the function
`𝒟(u, θ) = T(u, θ) + T(-u, -θ)` (`= T^u - T^s`) satisfies `∂_u 𝒟(-u, -θ) = -∂_u 𝒟(u, θ)` near
`(0, 0)`, `∂_u 𝒟(0, 0) = 0` and `∂²_θ 𝒟(0, 0) = -h (1 + E(0, 0)) ∂_θ ∂_u 𝒟(0, 0)`,
`E(0, 0) = E^u(0, 0)`. -/
theorem lemma_8_1_item5_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)),
        partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (-q)
          = -partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) q) ∧
      partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (0, 0) = 0 ∧
      deriv (fun θ =>
          partTh (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (0, θ)) 0
        = -h * (1 + Eu (TSol g h) 0 0 z) * deriv (fun θ =>
          partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) (0, θ)) 0 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, -, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  obtain ⟨κ₂, h₂, -, hh₂, htr⟩ := formula_8_2_TSol hR₀ hg hσ hϱ₁ hϱ
  refine ⟨min (min h₁ h₂) (min (aSing / (κ₁ + 1)) (aSing / (|κ₂| + 1))),
    lt_min (lt_min hh₁ hh₂) (lt_min (by positivity) (by positivity)), ?_⟩
  intro h hh hlt z hz
  have hlt₁ : h < h₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlta : h < aSing / (κ₁ + 1) := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hltb : h < aSing / (|κ₂| + 1) :=
    hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hT := hsol h hh hlt₁
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg (by linarith) hh.le
  obtain ⟨hGan, -, -⟩ := e1Sol_sliceD hT hz1
  set G : ℂ × ℂ → ℂ := fun x => TSol g h x.1 x.2 z with hG
  set Ω : Set (ℂ × ℂ) := (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ with hΩdef
  have hΩ : IsOpen Ω := isOpen_D.prod (isOpen_strip σ)
  -- the line `u = 0` lies in the domains
  have h0D : ∀ κ : ℝ, κ * h < aSing → (0 : ℂ) ∈ Dout ϱ₂ κ h := by
    intro κ hκ
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_im, abs_zero, Complex.zero_re, sub_zero]
      linarith
    · simp only [Complex.zero_re]
      linarith
  have hκ₁a : κ₁ * h < aSing := by
    rw [lt_div_iff₀ (by linarith)] at hlta
    nlinarith
  have hκ₂a : κ₂ * h < aSing := by
    rw [lt_div_iff₀ (by positivity)] at hltb
    have : κ₂ * h ≤ |κ₂| * h := mul_le_mul_of_nonneg_right (le_abs_self κ₂) hh.le
    nlinarith
  have hstrip0 : (0 : ℂ) ∈ strip σ := by
    change |(0 : ℂ).im| < σ
    simpa using hσ
  have hneg_strip : ∀ θ ∈ strip σ, -θ ∈ strip σ := by
    intro θ hθ
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  -- `𝒟` is analytic near the points `(0, θ)`
  have hΩ' : IsOpen {q : ℂ × ℂ | q ∈ Ω ∧ -q ∈ Ω} :=
    hΩ.inter (hΩ.preimage continuous_neg)
  have hDan : ∀ q ∈ {q : ℂ × ℂ | q ∈ Ω ∧ -q ∈ Ω},
      AnalyticAt ℂ (fun p : ℂ × ℂ => G p + G (-p)) q := by
    intro q hq
    have hn : AnalyticAt ℂ (fun p : ℂ × ℂ => -p) q := analyticAt_id.neg
    exact (hGan _ hq.1).add ((hGan _ hq.2).comp hn)
  have hline : ∀ θ ∈ strip σ, ((0 : ℂ), θ) ∈ {q : ℂ × ℂ | q ∈ Ω ∧ -q ∈ Ω} := by
    intro θ hθ
    refine ⟨⟨Or.inr (h0D κ₁ hκ₁a), hθ⟩, ?_⟩
    change ((-(0 : ℂ), -θ) : ℂ × ℂ) ∈ Ω
    rw [neg_zero]
    exact ⟨Or.inr (h0D κ₁ hκ₁a), hneg_strip θ hθ⟩
  have hD0 : ((0 : ℂ), (0 : ℂ)) ∈ {q : ℂ × ℂ | q ∈ Ω ∧ -q ∈ Ω} := hline 0 hstrip0
  have hDeq : (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      = fun p : ℂ × ℂ => G p + G (-p) := rfl
  rw [hDeq]
  -- oddness of `∂_u 𝒟`
  have hsym : (fun p : ℂ × ℂ => (fun p : ℂ × ℂ => G p + G (-p)) (-p))
      = fun p : ℂ × ℂ => G p + G (-p) := by
    funext p
    simp only [neg_neg]
    ring
  have hodd : ∀ q ∈ {q : ℂ × ℂ | q ∈ Ω ∧ -q ∈ Ω},
      partU (fun p : ℂ × ℂ => G p + G (-p)) (-q) = -partU (fun p : ℂ × ℂ => G p + G (-p)) q := by
    intro q hq
    have hq' : -q ∈ {q : ℂ × ℂ | q ∈ Ω ∧ -q ∈ Ω} := ⟨hq.2, by rw [neg_neg]; exact hq.1⟩
    have h1 := (partU_neg_comp (G := fun p : ℂ × ℂ => G p + G (-p)) (x := -q)
      (by rw [neg_neg]; exact (hDan q hq).differentiableAt)).1
    rw [hsym, neg_neg] at h1
    exact h1
  have hzero : partU (fun p : ℂ × ℂ => G p + G (-p)) (0, 0) = 0 := by
    have h1 := hodd _ hD0
    have e : -(((0 : ℂ), (0 : ℂ)) : ℂ × ℂ) = ((0 : ℂ), (0 : ℂ)) := by simp
    rw [e] at h1
    have : (2 : ℂ) * partU (fun p : ℂ × ℂ => G p + G (-p)) (0, 0) = 0 := by
      linear_combination h1
    simpa using this
  refine ⟨Filter.eventually_of_mem (hΩ'.mem_nhds hD0) hodd, hzero, ?_⟩
  -- the second equality: differentiate (8.2) along the line `u = 0`
  have hlin : ∀ θ : ℂ, AnalyticAt ℂ (fun θ : ℂ => (((0 : ℂ), θ) : ℂ × ℂ)) θ :=
    fun θ => analyticAt_const.prod analyticAt_id
  have hdu : DifferentiableAt ℂ (fun θ => partU (fun p : ℂ × ℂ => G p + G (-p)) (0, θ)) 0 := by
    have h1 : DifferentiableAt ℂ (fun q => partU (fun p : ℂ × ℂ => G p + G (-p)) q) (0, 0) :=
      ((hDan _ hD0).fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    exact h1.comp (0 : ℂ) (hlin 0).differentiableAt
  have hdθ : DifferentiableAt ℂ (fun θ => partTh (fun p : ℂ × ℂ => G p + G (-p)) (0, θ)) 0 := by
    have h1 : DifferentiableAt ℂ (fun q => partTh (fun p : ℂ × ℂ => G p + G (-p)) q) (0, 0) :=
      ((hDan _ hD0).fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    exact h1.comp (0 : ℂ) (hlin 0).differentiableAt
  have hEj := Eu_holo_joint hT hϱ₁.le hκ₁h hz1
  have hde : DifferentiableAt ℂ
      (fun θ => (Eu (TSol g h) 0 θ z + Eu (TSol g h) (-0) (-θ) z) / 2) 0 := by
    have hm1 : (((0 : ℂ), (0 : ℂ)) : ℂ × ℂ) ∈ Ω := hD0.1
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z) (0, 0) :=
      hEj.differentiableAt (hΩ.mem_nhds hm1)
    have h2 : DifferentiableAt ℂ (fun θ => Eu (TSol g h) 0 θ z) 0 :=
      h1.comp (0 : ℂ) (hlin 0).differentiableAt
    have h3 : DifferentiableAt ℂ (fun θ : ℂ => Eu (TSol g h) (-0) (-θ) z) 0 := by
      have hc : DifferentiableAt ℂ (fun θ : ℂ => ((-(0 : ℂ), -θ) : ℂ × ℂ)) 0 := by fun_prop
      have hm : (((-(0 : ℂ)), -(0 : ℂ)) : ℂ × ℂ) = ((0 : ℂ), (0 : ℂ)) := by simp
      have h1' : DifferentiableAt ℂ (fun p : ℂ × ℂ => Eu (TSol g h) p.1 p.2 z)
          ((-(0 : ℂ)), -(0 : ℂ)) := by rw [hm]; exact h1
      exact h1'.comp (0 : ℂ) hc
    exact (h2.add h3).div_const 2
  have htr0 : ∀ᶠ θ in 𝓝 (0 : ℂ),
      (1 + (fun θ => (Eu (TSol g h) 0 θ z + Eu (TSol g h) (-0) (-θ) z) / 2) θ)
          * (fun θ => partU (fun p : ℂ × ℂ => G p + G (-p)) (0, θ)) θ
        + (h : ℂ)⁻¹ * (fun θ => partTh (fun p : ℂ × ℂ => G p + G (-p)) (0, θ)) θ = 0 := by
    filter_upwards [(isOpen_strip σ).mem_nhds hstrip0] with θ hθ
    have h0' : -(0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₂ h := by
      rw [neg_zero]
      exact Or.inr (h0D κ₂ hκ₂a)
    have h1 := (htr h hh hlt₂ z hz 0 θ (Or.inr (h0D κ₂ hκ₂a)) h0' hθ).2
    rw [hDeq] at h1
    rw [inv_mul_eq_div]
    exact h1
  have h2 := lemma_8_1_item5_second (e := fun θ => (Eu (TSol g h) 0 θ z
      + Eu (TSol g h) (-0) (-θ) z) / 2) (Complex.ofReal_ne_zero.mpr hh.ne') htr0
    hde.hasDerivAt hdu.hasDerivAt hdθ.hasDerivAt hzero
  rw [h2]
  simp only [neg_zero]
  ring

end Separatrix.Dynamics
