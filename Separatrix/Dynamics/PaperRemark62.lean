module

public import Separatrix.Dynamics.PaperGenFun
public import Separatrix.Dynamics.Remark62

/-!
# Remark 6.2 for the functions of the paper

Section 6.1. For `V = 0` (`ε = 0`) the momentum of the unstable manifold is
`p^u = p^u_B = ψ₀(1 + E^u)` with the function `E^u` of the solution of (E1), and the function
`T^u` of (6.1) differs from the function `T^u` of (E1) by a constant.

* `FW_zero_indep`: for `ε = 0` the solution does not depend on the slow angle.
* `remark_6_2_paper`: **Remark 6.2**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

variable {ι : Type*} [Fintype ι]

/-- For `ε = 0` the solution does not depend on the slow angle. -/
theorem FW_zero_indep (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z u x θ : ℂ) :
    FW M f h ν z 0 (u, x, θ) = FW M f h ν z 0 (u, 0, θ) := by
  obtain ⟨g⟩ : Nonempty TrigPoly2 := ⟨⟨fun _ => 0, 0, fun _ => rfl, fun _ _ => rfl⟩⟩
  unfold FW
  rw [cW_zero M f g]
  exact Two.TF_zero_indep M g z (ν, 1 / h) u x θ

/-- **Remark 6.2.** For `0 < h < h₁`, `K₁h ≤ ρ ≤ 1/4`, `|z| ≤ R₀`, every `ν` and `V = 0`:
`p^u(u, α) = ψ₀(u) (1 + E^u(u, θ))` on `D_ρ × 𝕋²₁`, where `E^u` is the function (3.6) of the
solution `TSol` of (E1), and there is a constant `c` with `T^u(u, α) = TSol(u, θ) + c`, where `T^u`
is the function (6.1). -/
theorem remark_6_2_paper {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K₁ h₁ : ℝ, 0 < K₁ ∧ 0 < h₁ ∧ ∀ ρ h : ℝ, 0 < h → h < h₁ → K₁ * h ≤ ρ → ρ ≤ 1 / 4 →
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ,
        (∀ u ∈ Two.Drho ρ, ∀ α ∈ polyStrip 1,
          pU M f h ν u α z 0 = psi0 u * (1 + Eu (TSol M h) u α.2 z)) ∧
        ∃ c : ℂ, ∀ u ∈ Two.Drho ρ, ∀ α ∈ polyStrip 1,
          TuW M f h ν z 0 (u, α) = TSol M h u α.2 z + c := by
  obtain ⟨K₁, h₁, hK₁, hh₁, hE⟩ := Efun_zero_eq_TSol hM f hR₀
  obtain ⟨κ₁, h₂, C_E, hκ₁, hh₂, -, -, hE1⟩ :=
    E1_exists hR₀ hM one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  refine ⟨max K₁ (max κ₁ K₀), min (min h₁ h₂) 1, lt_max_of_lt_left hK₁, by positivity,
    fun ρ h hh hlt hKρ hρ4 z hz ν => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hK₁ρ : K₁ * h ≤ ρ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans hKρ
  have hκρ : κ₁ * h ≤ ρ := (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hh.le).trans hKρ
  have hK₀ρ : K₀ * (h + 0) ≤ ρ := by
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hh.le).trans hKρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity : 0 < K₀ * h) (by simpa using hK₀ρ)
  have hIs := (hsol ρ h 0 hh l3.le hρ0 (by linarith) le_rfl hK₀ρ ν).1 z hz (0 : ι → ℂ)
    (by simp [epsN])
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  obtain ⟨hGan, hGhj, hGE⟩ := e1Sol_sliceD (hE1 h hh l2) hz1
  have hEq := hE ρ h hh l1 hK₁ρ hρ4 z hz ν
  have hsub : Two.Drho ρ ⊆ Dloc 1 ∪ Dout 2 κ₁ h := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨by linarith [hx.1], hx.2⟩
  refine ⟨fun u hu α hα => ?_, ?_⟩
  · unfold pU
    rw [Two.Pgr_eq' hρ0.le (p := (u, α)) hu, hEq u hu α hα]
  -- the two functions of `(u, θ)`
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℂ × ℂ → ℂ, T₁ = fun p => FW M f h ν z 0 (p.1, 0, p.2) := ⟨_, rfl⟩
  have hmem : ∀ p ∈ Two.Drho ρ ×ˢ strip (1 : ℝ), ((0 : ℂ), p.2) ∈ polyStrip 1 := fun p hp =>
    ⟨by simp, hp.2⟩
  have hFd : ∀ p ∈ Two.Drho ρ ×ˢ strip (1 : ℝ),
      HasFDerivAt (FW M f h ν z 0) (fderiv ℂ (FW M f h ν z 0) (p.1, 0, p.2)) (p.1, 0, p.2) :=
    fun p hp => (hIs.analytic (p.1, 0, p.2) ⟨hp.1, hmem p hp⟩).differentiableAt.hasFDerivAt
  have hT₁d : ∀ p ∈ Two.Drho ρ ×ˢ strip (1 : ℝ), HasFDerivAt T₁
      ((fderiv ℂ (FW M f h ν z 0) (p.1, 0, p.2)).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        ((0 : ℂ × ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)))) p := by
    intro p hp
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => ((p.1, 0, p.2) : ℂ × ℂ × ℂ))
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          ((0 : ℂ × ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ))) p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const (0 : ℂ) p).prodMk hasFDerivAt_snd)
    rw [hT₁]
    exact (hFd p hp).comp p h1
  have hU : ∀ p ∈ Two.Drho ρ ×ˢ strip (1 : ℝ),
      partU T₁ p = dirD (1, 0, 0) (FW M f h ν z 0) (p.1, 0, p.2) := fun p hp => by
    unfold partU dirD
    rw [(hT₁d p hp).fderiv]
    simp
  have hTh : ∀ p ∈ Two.Drho ρ ×ˢ strip (1 : ℝ),
      partTh T₁ p = dirD (0, 0, 1) (FW M f h ν z 0) (p.1, 0, p.2) := fun p hp => by
    unfold partTh dirD
    rw [(hT₁d p hp).fderiv]
    simp
  -- no dependence on the slow angle
  have hX : ∀ p ∈ Two.Drho ρ ×ˢ strip (1 : ℝ),
      dirD (0, 1, 0) (FW M f h ν z 0) (p.1, 0, p.2) = 0 := by
    intro p hp
    have h1 : HasDerivAt (fun x : ℂ => ((p.1, x, p.2) : ℂ × ℂ × ℂ)) ((0 : ℂ), (1 : ℂ), (0 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℂ) p.1).prodMk ((hasDerivAt_id (0 : ℂ)).prodMk
        (hasDerivAt_const (0 : ℂ) p.2))
    have h2 := (hFd p hp).comp_hasDerivAt (0 : ℂ) h1
    have h3 : (FW M f h ν z 0 ∘ fun x : ℂ => ((p.1, x, p.2) : ℂ × ℂ × ℂ))
        = fun _ => FW M f h ν z 0 (p.1, 0, p.2) :=
      funext fun x => FW_zero_indep M f h ν z p.1 x p.2
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const (0 : ℂ) _)
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hΩ : IsOpen (Two.Drho ρ ×ˢ strip (1 : ℝ)) := (Two.isOpen_Drho ρ).prod (isOpen_strip 1)
  have hstrip : IsPreconnected (strip (1 : ℝ)) := by
    have e : strip (1 : ℝ) = Complex.imLm ⁻¹' Ioo (-1) 1 := by
      ext x
      change |x.im| < 1 ↔ _
      simp [abs_lt]
    rw [e]
    exact ((convex_Ioo _ _).linear_preimage _).isPreconnected
  have hconn : IsPreconnected (Two.Drho ρ) := by
    have h1 := isPreconnected_D (ϱ₁ := 1) (ϱ₂ := 2) (κ := ρ) (h := 1) one_lt_two (by
      rw [mul_one]
      linarith [one_le_aSing])
    rwa [Two.Drho_eq, mul_one] at h1
  obtain ⟨c, hc⟩ := remark_6_2 (T₁ := T₁) (T₂ := fun p : ℂ × ℂ => TSol M h p.1 p.2 z)
    (K := fun θ => 1 + z * M.evalC θ) hhc hΩ (hconn.prod hstrip)
    (fun p hp => (hT₁d p hp).differentiableAt.differentiableWithinAt)
    (fun p hp => (hGan p ⟨hsub hp.1, hp.2⟩).differentiableAt.differentiableWithinAt)
    (fun p hp => by
      have hψ := Two.psi0_ne_zero_Drho hρ0.le hp.1
      have h1 := hEq p.1 hp.1 (0, p.2) (hmem p hp)
      have h2 := hGE p ⟨hsub hp.1, hp.2⟩
      rw [hU p hp]
      unfold Two.Efun at h1
      simp only at h1
      rw [h2] at h1
      have h3 := sub_left_injective h1
      field_simp at h3
      exact h3)
    (fun p hp => by
      have h1 := hIs.hj (p.1, 0, p.2) ⟨hp.1, hmem p hp⟩
      rw [Two.dirD_angles, hX p hp, mul_zero, zero_add] at h1
      have h2 : KzV M f z 0 (0, p.2) = 1 + z * M.evalC p.2 := by
        unfold KzV Vweak
        simp
      simp only at h1
      rw [h2] at h1
      rw [hU p hp, hTh p hp]
      refine Eq.trans ?_ h1
      push_cast
      ring)
    (fun p hp => by
      refine Eq.trans ?_ (hGhj p ⟨hsub hp.1, hp.2⟩)
      ring)
  refine ⟨c + 4, fun u hu α hα => ?_⟩
  have h1 := hc (u, α.2) ⟨hu, hα.2⟩
  rw [hT₁] at h1
  simp only at h1
  unfold TuW
  rw [show ((u, α) : ℂ × ℂ × ℂ) = (u, α.1, α.2) from rfl, FW_zero_indep, h1]
  ring

end Separatrix.Dynamics
