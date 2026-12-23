module

public import Separatrix.Dynamics.E2Proof
public import Separatrix.Dynamics.Lemma82Limits

/-!
# The first Stokes constant does not depend on the choice of the solution of (E1)

The paper defines the first Stokes constant `χ[zg]` (Definition 8.4) through a solution `T^u` with
the properties of (E1). Here `chiStokes` is defined through the solution `TSol` constructed in
Section A.7. The two definitions agree: by `Eu_unique` two solutions with the properties of (E1)
have the same `∂_u T` for small `h`.

* `symD T z`: the function `𝒟(u, θ) = T(u, θ; z) + T(-u, -θ; z)`, that is, `T^u - T^s`.
* `tendsto_Jlim_any`: for every family of solutions with the properties of (E1), with any constants,
  the limit (8.6) exists and is the function `Jlim`.
* `Main.def_8_4_any`: **Definition 8.4 for any family of solutions**: the limit (8.8) computed from
  this family is `chiStokes`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `𝒟(u, θ) = T(u, θ; z) + T(-u, -θ; z)`, the difference `T^u - T^s` for a solution `T = T^u` of
(E1). -/
def symD (T : ℂ → ℂ → ℂ → ℂ) (z : ℂ) (p : ℂ × ℂ) : ℂ := T p.1 p.2 z + T (-p.1) (-p.2) z

theorem DS_eq_symD (g : TrigPoly) (h : ℝ) (z : ℂ) : DS g h z = symD (TSol g h) z := rfl

/-- `∂_u 𝒟(iy, θ) = (∂_u T)(iy, θ) - (∂_u T)(-iy, -θ)` for every solution with the properties of
(E1). -/
theorem partU_symD_eq {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {z : ℂ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₂ : 0 < ϱ₂) (hz1 : ‖z‖ < R₀ + 1) {y : ℝ}
    (hy : |y| < aSing - κ₁ * h) {θ : ℂ} (hθ : |θ.im| < σ) :
    partU (symD T z) ((y : ℂ) * I, θ)
      = deriv (fun u => T u θ z) ((y : ℂ) * I)
        - deriv (fun u => T u (-θ) z) (-((y : ℂ) * I)) := by
  obtain ⟨hGan, -, -⟩ := e1Sol_sliceD hT hz1
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have hm : ((-((y : ℂ) * I), -θ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := by
    refine ⟨?_, ?_⟩
    · change -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
      rw [e]
      exact seg_mem_D hϱ₂ (by rwa [abs_neg])
    · change |(-θ).im| < σ
      rwa [Complex.neg_im, abs_neg]
  have a1 : DifferentiableAt ℂ (fun x : ℂ × ℂ => T x.1 x.2 z) ((y : ℂ) * I, θ) :=
    (hGan ((y : ℂ) * I, θ) ⟨seg_mem_D hϱ₂ hy, hθ⟩).differentiableAt
  have a2 : DifferentiableAt ℂ (fun x : ℂ × ℂ => T x.1 x.2 z) (-((y : ℂ) * I), -θ) :=
    (hGan _ hm).differentiableAt
  have h1 : DifferentiableAt ℂ (fun u => T u θ z) ((y : ℂ) * I) :=
    DifferentiableAt.comp (g := fun x : ℂ × ℂ => T x.1 x.2 z)
      (f := fun u : ℂ => ((u, θ) : ℂ × ℂ)) _ a1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h2 : DifferentiableAt ℂ (fun u => T u (-θ) z) (-((y : ℂ) * I)) :=
    DifferentiableAt.comp (g := fun x : ℂ × ℂ => T x.1 x.2 z)
      (f := fun u : ℂ => ((u, -θ) : ℂ × ℂ)) _ a2
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hD : DifferentiableAt ℂ (symD T z) ((y : ℂ) * I, θ) :=
    a1.add (DifferentiableAt.comp (g := fun x : ℂ × ℂ => T x.1 x.2 z)
      (f := fun p : ℂ × ℂ => -p) (((y : ℂ) * I, θ) : ℂ × ℂ) a2 differentiableAt_id.neg)
  have h3 : HasDerivAt (fun u => symD T z (u, θ)) (partU (symD T z) ((y : ℂ) * I, θ))
      ((y : ℂ) * I) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun u : ℂ => ((u, θ) : ℂ × ℂ)) _ hD.hasFDerivAt
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl
  have h4 : HasDerivAt (fun u => T u θ z + T (-u) (-θ) z)
      (deriv (fun u => T u θ z) ((y : ℂ) * I)
        + deriv (fun u => T u (-θ) z) (-((y : ℂ) * I)) * -1) ((y : ℂ) * I) :=
    h1.hasDerivAt.add (HasDerivAt.comp ((y : ℂ) * I) h2.hasDerivAt (hasDerivAt_neg _))
  rw [h3.unique h4]
  ring

/-- **For every family of solutions with the properties of (E1) the limit (8.6) exists and is the
function `𝓙` defined through the solution `TSol`.** -/
theorem tendsto_Jlim_any (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero)
    {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h₁ : ℝ} (hR₀ : 0 < R₀) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂)
    (hκ₁ : 0 < κ₁) (hh₁ : 0 < h₁) {T : ℝ → ℂ → ℂ → ℂ → ℂ}
    (hT : ∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (T h)) :
    ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ x : ℝ, κ₆ < x →
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2
        * partU (symD (T h) z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) (𝓝[>] 0)
          (𝓝 (Jlim g x θ z)) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₆, hκ₆, hJ⟩ := tendsto_Jlim hE2 hR₀ hg hσ
  obtain ⟨κ₁', h₁', C_E', hκ₁', hh₁', hCE', -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  obtain ⟨κ, hκ⟩ : ∃ x, x = max κ₁ κ₁' := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ x, x = max C_E C_E' := ⟨_, rfl⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₁ (hκ ▸ le_max_left _ _)
  have hC0 : 0 ≤ C := hCE'.le.trans (hC ▸ le_max_right _ _)
  obtain ⟨h₂, hh₂, hsm⟩ := exists_small_unique g σ (κ := κ) (C := C) hR₀ hκ0 hC0
  refine ⟨max κ₆ κ, lt_max_of_lt_left hκ₆, fun z hz θ hθ x hx => ?_⟩
  have hx6 : κ₆ < x := (le_max_left _ _).trans_lt hx
  have hxκ : κ < x := (le_max_right _ _).trans_lt hx
  have hx0 : 0 < x := hκ0.trans hxκ
  refine (hJ z hz θ hθ x hx6).congr' ?_
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (min h₁ h₁') (min h₂ (aSing / x)) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  obtain ⟨h5, h6, h7, h8⟩ := hsm h hh (hlB.trans_le (min_le_left _ _))
  have hxh : x * h < aSing := by
    have h9 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hx0] at h9
    linarith
  have hT1 := (hT h hh (hlA.trans_le (min_le_left _ _))).mono (κ := κ) (C := C)
    (hκ ▸ le_max_left _ _) (hC ▸ le_max_left _ _) hh.le
  have hT2 := (hsol h hh (hlA.trans_le (min_le_right _ _))).mono (κ := κ) (C := C)
    (hκ ▸ le_max_right _ _) (hC ▸ le_max_right _ _) hh.le
  have hϱ₂ : 0 < ϱ₂ := hϱ₁.trans hϱ
  have hzR := mem_ball_zero_iff.mp hz
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hy : |aSing - x * h| < aSing - κ * h := by
    rw [abs_of_nonneg (by linarith)]
    have := mul_lt_mul_of_pos_right hxκ hh
    linarith
  have e : -(((aSing - x * h : ℝ) : ℂ) * I) = ((-(aSing - x * h) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hD1 : ((aSing - x * h : ℝ) : ℂ) * I ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := seg_mem_D hϱ₂ hy
  have hD2 : -(((aSing - x * h : ℝ) : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := by
    rw [e]
    exact seg_mem_D hϱ₂ (by rwa [abs_neg])
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  rw [DS_eq_symD, partU_symD_eq hT2 hϱ₂ hz1 hy hθ, partU_symD_eq hT1 hϱ₂ hz1 hy hθ,
    deriv_unique hg hT2 hT1 hϱ₁ hϱ hh h5 h6 hC0 h7 h8 hzR.le hθ hD1,
    deriv_unique hg hT2 hT1 hϱ₁ hϱ hh h5 h6 hC0 h7 h8 hzR.le hθ' hD2]

end Separatrix.Dynamics

namespace Separatrix.Main

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Definition 8.4 does not depend on the choice of the solution of (E1).** Let `T_h`,
`0 < h < h₁`, be any family of solutions with the properties of (E1) for the profile `g`, with any
constants, let `|z| < R₀` and `𝒟(u, θ) = T_h(u, θ; z) + T_h(-u, -θ; z)`. Then for large `x` the
limit (8.6), `𝓙(x, θ) = lim_{h → 0} h² ∂_u 𝒟(i(a - xh), θ)`, exists, and
`lim_{x → ∞} i e^x 𝓙^{[1]}(x) = χ[zg]` (formula (8.8)) with `χ = chiStokes`. -/
theorem def_8_4_any {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h₁ : ℝ} (hR₀ : 0 < R₀)
    (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκ₁ : 0 < κ₁) (hh₁ : 0 < h₁)
    {T : ℝ → ℂ → ℂ → ℂ → ℂ}
    (hT : ∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (T h)) {z : ℂ} (hz : ‖z‖ < R₀) :
    ∃ (κ₆ : ℝ) (J : ℝ → ℂ → ℂ), 0 < κ₆ ∧
      (∀ x : ℝ, κ₆ < x → ∀ θ ∈ strip σ, Tendsto (fun h : ℝ => (h : ℂ) ^ 2
        * partU (symD (T h) z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) (𝓝[>] 0) (𝓝 (J x θ))) ∧
      Tendsto (fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (J x) 1) atTop (𝓝 (chiStokes g z)) := by
  obtain ⟨κ₆, hκ₆, H⟩ := tendsto_Jlim_any E2_holds hg hR₀ hσ hϱ₁ hϱ hκ₁ hh₁ hT
  exact ⟨κ₆, fun x θ => Jlim g x θ z, hκ₆,
    fun x hx θ hθ => H z (mem_ball_zero_iff.mpr hz) θ hθ x hx, (chiStokes_spec E2_holds hg z).1⟩

end Separatrix.Main
