module

public import Separatrix.Dynamics.Lemma82Modes
public import Separatrix.Dynamics.Osgood
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The limit of `h² ∂_u 𝒟` near the singularity, given (E2)

Auxiliary results for formula (8.6) and Lemma 8.2, items 1 and 2. Statement (E2)
(`E2Statement`) gives the limit of `h² ∂_u T^u(ia + hζ, θ; z)` near the upper singularity `ia` for
*every* family of solutions with the properties of (E1). For `𝒟 = T^u - T^s` one also needs the
limit near `-ia`.

* `conjT`: the function `T̃(u, θ; z) = conj T(ū, θ̄; z̄)`; `e1Sol_conjT`: if `T` has the properties
  of (E1), so does `T̃`.
* `exists_J_limit`: **the limit in (8.6) exists**, by (E2) applied to `T^u` and to `T̃^u`. The paper
  uses the symmetry (8.5), that is, `Ẽ^u = E^u`; it is not needed for the existence of the limit.
* `Jlim`: the function `𝓙(x, θ; z)` of (8.6).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-! ## The conjugate solution -/

/-- `T̃(u, θ; z) = conj T(ū, θ̄; z̄)`. -/
def conjT (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) : ℂ := conj (T (conj u) (conj θ) (conj z))

/-- The profile is real and even: `conj g(θ̄) = g(θ)`. -/
theorem evalC_conj (g : TrigPoly) (θ : ℂ) : conj (g.evalC (conj θ)) = g.evalC θ := by
  rw [← evalC_neg g θ]
  unfold TrigPoly.evalC
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

theorem deriv_conjT_fst (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) :
    deriv (fun u' => conjT T u' θ z) u
      = conj (deriv (fun u' => T u' (conj θ) (conj z)) (conj u)) :=
  congrFun (deriv_conj_conj (f := fun u' => T u' (conj θ) (conj z))) u

theorem deriv_conjT_snd (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) :
    deriv (fun θ' => conjT T u θ' z) θ
      = conj (deriv (fun θ' => T (conj u) θ' (conj z)) (conj θ)) :=
  congrFun (deriv_conj_conj (f := fun θ' => T (conj u) θ' (conj z))) θ

theorem Eu_conjT (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) :
    Eu (conjT T) u θ z = conj (Eu T (conj u) (conj θ) (conj z)) := by
  unfold Eu
  rw [deriv_conjT_fst, psi0_conj, map_sub, map_div₀, map_pow, Complex.conj_conj, map_one]

theorem conj_mem_Dloc {ϱ₁ : ℝ} {u : ℂ} (hu : u ∈ Dloc ϱ₁) : conj u ∈ Dloc ϱ₁ := by
  change (conj u).re < -ϱ₁
  rw [Complex.conj_re]
  exact hu

theorem conj_mem_Dout {ϱ₂ κ₁ h : ℝ} {u : ℂ} (hu : u ∈ Dout ϱ₂ κ₁ h) : conj u ∈ Dout ϱ₂ κ₁ h := by
  change |(conj u).im| < aSing - κ₁ * h - (conj u).re ∧ -ϱ₂ < (conj u).re
  rw [Complex.conj_re, Complex.conj_im, abs_neg]
  exact hu

theorem conj_mem_strip {σ : ℝ} {θ : ℂ} (hθ : θ ∈ strip σ) : conj θ ∈ strip σ := by
  change |(conj θ).im| < σ
  rw [Complex.conj_im, abs_neg]
  exact hθ

theorem conj_mem_ball {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : conj z ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hz ⊢
  rwa [Complex.norm_conj]

/-- **If `T` has the properties of (E1), so does `T̃(u, θ; z) = conj T(ū, θ̄; z̄)`**, with the same
constants: the equation has real coefficients and the domains are symmetric. -/
theorem e1Sol_conjT {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (conjT T) := by
  have hD : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, conj u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := fun u hu =>
    hu.elim (fun h1 => Or.inl (conj_mem_Dloc h1)) fun h1 => Or.inr (conj_mem_Dout h1)
  constructor
  · -- analyticity
    have hΩ : IsOpen ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) :=
      isOpen_D.prod ((isOpen_strip σ).prod isOpen_ball)
    have hd : ∀ p ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1),
        DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => conjT T p.1 p.2.1 p.2.2) p := by
      rintro ⟨u, θ, z⟩ ⟨hu, hθ, hz⟩
      have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
          (star ((u, θ, z) : ℂ × ℂ × ℂ)) :=
        (hT.analytic (conj u, conj θ, conj z)
          ⟨hD u hu, conj_mem_strip hθ, conj_mem_ball hz⟩).differentiableAt
      have h2 := h1.star_star
      rw [star_star] at h2
      exact h2
    refine osgood3 hΩ (fun p hp => (hd p hp).continuousAt.continuousWithinAt)
      (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · exact DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => conjT T p.1 p.2.1 p.2.2)
        (f := fun ξ : ℂ => ((ξ, p.2.1, p.2.2) : ℂ × ℂ × ℂ)) p.1 (hd p hp)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    · exact DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => conjT T p.1 p.2.1 p.2.2)
        (f := fun η : ℂ => ((p.1, η, p.2.2) : ℂ × ℂ × ℂ)) p.2.1 (hd p hp)
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    · exact DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => conjT T p.1 p.2.1 p.2.2)
        (f := fun ζ : ℂ => ((p.1, p.2.1, ζ) : ℂ × ℂ × ℂ)) p.2.2 (hd p hp)
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  · intro u hu θ hθ z hz
    unfold conjT
    have e : conj (θ + 2 * π) = conj θ + 2 * (π : ℂ) := by
      rw [map_add, map_mul, Complex.conj_ofReal, map_ofNat]
    rw [e, hT.periodic _ (hD u hu) _ (conj_mem_strip hθ) _ (conj_mem_ball hz)]
  · intro u hu θ hθ z hz
    have h1 := hT.hj _ (hD u hu) _ (conj_mem_strip hθ) _ (conj_mem_ball hz)
    unfold HJ at h1 ⊢
    rw [deriv_conjT_fst, deriv_conjT_snd]
    have h2 := congrArg conj h1
    rw [psi0_conj] at h2
    simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_one, map_zero, Complex.conj_conj,
      Complex.conj_ofReal, evalC_conj, map_ofNat] at h2
    exact h2
  · intro u hu θ hθ z hz
    rw [Eu_conjT, Complex.norm_conj]
    have h1 := hT.bound_loc _ (conj_mem_Dloc hu) _ (conj_mem_strip hθ) (conj z)
      (by rwa [Complex.norm_conj])
    rwa [Complex.norm_conj] at h1
  · intro u hu θ hθ z hz
    rw [Eu_conjT, Complex.norm_conj]
    have h1 := hT.bound_out _ (conj_mem_Dout hu) _ (conj_mem_strip hθ) (conj z)
      (by rwa [Complex.norm_conj])
    have e : (conj u) ^ 2 + (aSing : ℂ) ^ 2 = conj (u ^ 2 + (aSing : ℂ) ^ 2) := by simp
    rwa [Complex.norm_conj, Complex.cosh_conj, Complex.norm_conj, e, Complex.norm_conj] at h1

/-! ## The limit (8.6) -/

/-- `∂_u 𝒟(iy, θ) = (∂_u T)(iy, θ) - (∂_u T)(-iy, -θ)`. -/
theorem partU_DS_eq {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {z : ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hz1 : ‖z‖ < R₀ + 1) {y : ℝ}
    (hy : |y| < aSing - κ₁ * h) {θ : ℂ} (hθ : |θ.im| < σ) :
    partU (DS g h z) ((y : ℂ) * I, θ)
      = deriv (fun u => TSol g h u θ z) ((y : ℂ) * I)
        - deriv (fun u => TSol g h u (-θ) z) (-((y : ℂ) * I)) := by
  obtain ⟨hGan, -, -⟩ := e1Sol_sliceD hT hz1
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have h1 : DifferentiableAt ℂ (fun u => TSol g h u θ z) ((y : ℂ) * I) :=
    DifferentiableAt.comp (g := fun x : ℂ × ℂ => TSol g h x.1 x.2 z)
      (f := fun u : ℂ => ((u, θ) : ℂ × ℂ)) _
      (hGan ((y : ℂ) * I, θ) ⟨seg_mem_D hϱ₂ hy, hθ⟩).differentiableAt
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h2 : DifferentiableAt ℂ (fun u => TSol g h u (-θ) z) (-((y : ℂ) * I)) := by
    have hm : ((-((y : ℂ) * I), -θ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ := by
      refine ⟨?_, ?_⟩
      · change -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h
        rw [e]
        exact seg_mem_D hϱ₂ (by rwa [abs_neg])
      · change |(-θ).im| < σ
        rwa [Complex.neg_im, abs_neg]
    exact DifferentiableAt.comp (g := fun x : ℂ × ℂ => TSol g h x.1 x.2 z)
      (f := fun u : ℂ => ((u, -θ) : ℂ × ℂ)) _ (hGan _ hm).differentiableAt
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h3 : HasDerivAt (fun u => DS g h z (u, θ)) (partU (DS g h z) ((y : ℂ) * I, θ))
      ((y : ℂ) * I) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun u : ℂ => ((u, θ) : ℂ × ℂ)) _
      (analyticAt_DS hT hϱ₂ hz1 hy hθ).differentiableAt.hasFDerivAt
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl
  have h4 : HasDerivAt (fun u => TSol g h u θ z + TSol g h (-u) (-θ) z)
      (deriv (fun u => TSol g h u θ z) ((y : ℂ) * I)
        + deriv (fun u => TSol g h u (-θ) z) (-((y : ℂ) * I)) * -1) ((y : ℂ) * I) :=
    h1.hasDerivAt.add (HasDerivAt.comp ((y : ℂ) * I) h2.hasDerivAt (hasDerivAt_neg _))
  rw [h3.unique h4]
  ring

/-- `h² ∂_u 𝒟(i(a - xh), θ; z)` through the values of `h² ∂_u T` and `h² ∂_u T̃` near the upper
singularity `ia`: at `u = ia + hζ`, `ζ = -ix`, it is
`h² (∂_u T)(u, θ; z) - conj(h² (∂_u T̃)(u, -θ̄; z̄))`. -/
theorem scaled_partU_DS_eq {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {z : ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hh : 0 < h)
    (hz1 : ‖z‖ < R₀ + 1) {x : ℝ} (hκx : κ₁ < x) (hxh : x * h < aSing) {θ : ℂ}
    (hθ : θ ∈ strip σ) :
    (h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)
      = (h : ℂ) ^ 2 * deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * -(I * x))
        - conj ((h : ℂ) ^ 2 * deriv (fun u => conjT (TSol g h) u (conj (-θ)) (conj z))
          (I * (aSing : ℂ) + h * -(I * x))) := by
  have hy : |aSing - x * h| < aSing - κ₁ * h := by
    rw [abs_of_nonneg (by linarith)]
    have h2 : κ₁ * h < x * h := mul_lt_mul_of_pos_right hκx hh
    linarith
  have e1 : I * (aSing : ℂ) + (h : ℂ) * -(I * x) = ((aSing - x * h : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : conj (((aSing - x * h : ℝ) : ℂ) * I) = -(((aSing - x * h : ℝ) : ℂ) * I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [partU_DS_eq hT hϱ₂ hz1 hy hθ, e1, deriv_conjT_fst, e2, Complex.conj_conj,
    Complex.conj_conj, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- **The limit in (8.6) exists, given (E2)**: for `R₀ > 0`, a profile `g` with zero mean and
`σ > 0` there is `κ₆` such that for `|z| < R₀`, `|Im θ| < σ`, `x > κ₆` the function
`h² ∂_u 𝒟(i(a - xh), θ; z)` has a limit as `h → 0+`. -/
theorem exists_J_limit (hE2 : E2Statement) {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly}
    (hg : g.MeanZero) {σ : ℝ} (hσ : 0 < σ) :
    ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ x : ℝ, κ₆ < x → ∃ L : ℂ,
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2
        * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) (𝓝[>] 0) (𝓝 L) := by
  have hπ := Real.pi_pos
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, -, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κa, hκa, hlima⟩ := hE2 R₀ g σ 1 2 κ₁ C_E h₁ (fun h => TSol g h) hR₀ hg one_pos
    one_lt_two (by linarith) hh₁ hsol (π / 8) (3 * π / 8)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨κb, hκb, hlimb⟩ := hE2 R₀ g σ 1 2 κ₁ C_E h₁ (fun h => conjT (TSol g h)) hR₀ hg one_pos
    one_lt_two (by linarith) hh₁ (fun h hh hlt => e1Sol_conjT (hsol h hh hlt)) (π / 8) (3 * π / 8)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨max κa κb, by linarith [le_max_left κa κb], fun z hz θ hθ x hx => ?_⟩
  have hxa : κa < x := (le_max_left _ _).trans_lt hx
  have hxb : κb < x := (le_max_right _ _).trans_lt hx
  have hx0 : 0 < x := by linarith
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨La, hLa⟩ := hlima z hz θ hθ (-(I * x)) (neg_I_mul_mem_sectorU hxa)
  obtain ⟨Lb, hLb⟩ := hlimb (conj z) (conj_mem_ball hz) (conj (-θ)) (conj_mem_strip hθ')
    (-(I * x)) (neg_I_mul_mem_sectorU hxb)
  have hLb' := (Complex.continuous_conj.tendsto Lb).comp hLb
  refine ⟨La - conj Lb, (hLa.sub hLb').congr' ?_⟩
  have hz1 : ‖z‖ < R₀ + 1 := by
    rw [mem_ball_zero_iff] at hz
    linarith
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₁ (aSing / x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hxh : x * h < aSing := by
    have h2 := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hx0] at h2
    linarith
  exact (scaled_partU_DS_eq (hsol h hh hlt₁) two_pos hh hz1 (by linarith) hxh hθ).symm

/-- **The function `𝓙(x, θ; z) = lim_{h → 0} h² ∂_u 𝒟(i(a - xh), θ; z)`** (formula (8.6)). -/
def Jlim (g : TrigPoly) (x : ℝ) (θ z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun h : ℝ =>
    (h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)

/-- The limit (8.6), given (E2). -/
theorem tendsto_Jlim (hE2 : E2Statement) {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly}
    (hg : g.MeanZero) {σ : ℝ} (hσ : 0 < σ) :
    ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ x : ℝ, κ₆ < x →
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2
        * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) (𝓝[>] 0) (𝓝 (Jlim g x θ z)) := by
  obtain ⟨κ₆, hκ₆, hlim⟩ := exists_J_limit hE2 hR₀ hg hσ
  exact ⟨κ₆, hκ₆, fun z hz θ hθ x hx => tendsto_nhds_limUnder (hlim z hz θ hθ x hx)⟩

end Separatrix.Dynamics
