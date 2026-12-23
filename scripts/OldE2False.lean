import Separatrix

/-!
# The conditions `0 < ϱ₁ < ϱ₂` in statement (E2) are essential

This file is not part of the library. `E2StatementOld` is the definition `E2Statement`
(`Separatrix/Dynamics/Periodic.lean`) without the conditions `0 < ϱ₁ < ϱ₂`. It is false: for `ϱ₂ = -10`
the set `D^out` is empty, so the properties of (E1) restrict `T_h` only for `Re u < -1`, and near the
singularity `ia` one may take `T_h = u/h³`, for which `h² ∂_u T_h = 1/h` has no limit.

Check: `lake env lean -DautoImplicit=false scripts/OldE2False.lean` prints the axioms of
`not_E2StatementOld`.
-/

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- Statement (E2) without the conditions `0 < ϱ₁ < ϱ₂`. -/
def E2StatementOld : Prop :=
  ∀ (R₀ : ℝ) (g : TrigPoly) (σ ϱ₁ ϱ₂ κ₁ C_E h₁ : ℝ) (T : ℝ → ℂ → ℂ → ℂ → ℂ),
    0 < R₀ → g.MeanZero → 0 < κ₁ → 0 < h₁ →
    (∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (T h)) →
    ∀ β₀ β₂ : ℝ, 0 < β₀ → β₀ < π / 4 → π / 4 < β₂ → β₂ < π / 2 →
      ∃ κ₆ : ℝ, κ₁ ≤ κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ₆ β₀ β₂,
        ∃ L : ℂ, Tendsto
          (fun h : ℝ => (h : ℂ) ^ 2 * deriv (fun u => T h u θ z) (I * aSing + h * ζ))
          (𝓝[>] 0) (𝓝 L)

/-- The solution on `Re u < -1`, an arbitrary function elsewhere. -/
def Tbad (g : TrigPoly) (h : ℝ) (u θ z : ℂ) : ℂ :=
  if u.re < -1 then TSol g h u θ z else u / (h : ℂ) ^ 3

theorem Tbad_eq (g : TrigPoly) (h : ℝ) {u : ℂ} (hu : u.re < -1) :
    Tbad g h u = TSol g h u := by
  funext θ z
  simp only [Tbad, hu, ite_true]

theorem Tbad_ev (g : TrigPoly) (h : ℝ) {u : ℂ} (hu : u.re < -1) :
    ∀ᶠ w in 𝓝 u, Tbad g h w = TSol g h w := by
  have ho : IsOpen {w : ℂ | w.re < -1} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [ho.mem_nhds hu] with w hw
  exact Tbad_eq g h hw

theorem Dout_empty {κ₁ h : ℝ} (hκ : 0 ≤ κ₁ * h) {u : ℂ} (hu : u ∈ Dout (-10) κ₁ h) : False := by
  obtain ⟨h1, h2⟩ := hu
  have h3 := abs_nonneg u.im
  have h4 : aSing < 2 := by
    unfold aSing
    linarith [Real.pi_lt_four]
  linarith

theorem e1Sol_Tbad {g : TrigPoly} {κ₁ C_E h : ℝ} (hκ : 0 ≤ κ₁ * h)
    (hT : E1Sol g 1 1 1 2 κ₁ C_E h (TSol g h)) :
    E1Sol g 1 1 1 (-10) κ₁ C_E h (Tbad g h) := by
  have hre : ∀ u ∈ Dloc 1 ∪ Dout (-10) κ₁ h, u.re < -1 := by
    rintro u (hu | hu)
    · exact hu
    · exact (Dout_empty hκ hu).elim
  have hdu : ∀ u : ℂ, u.re < -1 → ∀ θ z : ℂ,
      deriv (fun u' => Tbad g h u' θ z) u = deriv (fun u' => TSol g h u' θ z) u := by
    intro u hu θ z
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Tbad_ev g h hu] with w hw
    rw [hw]
  have hEu : ∀ u : ℂ, u.re < -1 → ∀ θ z : ℂ, Eu (Tbad g h) u θ z = Eu (TSol g h) u θ z := by
    intro u hu θ z
    unfold Eu
    rw [hdu u hu θ z]
  constructor
  · rintro ⟨u, θ, z⟩ ⟨hu, hθ, hz⟩
    have hu' := hre u hu
    refine (hT.analytic (u, θ, z) ⟨Or.inl hu', hθ, hz⟩).congr ?_
    have hc : Tendsto (fun p : ℂ × ℂ × ℂ => p.1) (𝓝 (u, θ, z)) (𝓝 u) :=
      continuous_fst.tendsto _
    filter_upwards [hc.eventually (Tbad_ev g h hu')] with p hp
    rw [hp]
  · intro u hu θ hθ z hz
    rw [Tbad_eq g h (hre u hu)]
    exact hT.periodic u (Or.inl (hre u hu)) θ hθ z hz
  · intro u hu θ hθ z hz
    have h1 := hT.hj u (Or.inl (hre u hu)) θ hθ z hz
    unfold HJ at h1 ⊢
    rw [hdu u (hre u hu) θ z, Tbad_eq g h (hre u hu)]
    exact h1
  · intro u hu θ hθ z hz
    rw [hEu u hu θ z]
    exact hT.bound_loc u hu θ hθ z hz
  · intro u hu
    exact (Dout_empty hκ hu).elim

/-- **Statement (E2) without the conditions is false.** -/
theorem not_E2StatementOld : ¬ E2StatementOld := by
  intro hE2
  have hπ := Real.pi_pos
  have hg : (TrigPoly.cos 2).MeanZero := by simp [TrigPoly.MeanZero, TrigPoly.cos]
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists one_pos hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κ₆, hκ₆, hlim⟩ := hE2 1 (TrigPoly.cos 2) 1 1 (-10) κ₁ C_E h₁
    (fun h => Tbad (TrigPoly.cos 2) h) one_pos hg (by linarith) hh₁
    (fun h hh hlt => e1Sol_Tbad (mul_nonneg (by linarith) hh.le) (hsol h hh hlt))
    (π / 8) (3 * π / 8) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨L, hL⟩ := hlim 0 (mem_ball_self one_pos) 0 (by change |(0 : ℂ).im| < 1; simp)
    (-(I * ((κ₆ + 1 : ℝ) : ℂ))) (neg_I_mul_mem_sectorU (lt_add_one κ₆))
  -- the function under the limit is `1/h`
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, (h : ℂ) ^ 2 * deriv (fun u => Tbad (TrigPoly.cos 2) h u 0 0)
      (I * aSing + h * -(I * ((κ₆ + 1 : ℝ) : ℂ))) = ((h⁻¹ : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hh)
    have hre : (I * (aSing : ℂ) + h * -(I * ((κ₆ + 1 : ℝ) : ℂ))).re = 0 := by simp
    have ho : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : (fun u => Tbad (TrigPoly.cos 2) h u 0 0)
        =ᶠ[𝓝 (I * (aSing : ℂ) + h * -(I * ((κ₆ + 1 : ℝ) : ℂ)))] fun u => u / (h : ℂ) ^ 3 := by
      have hmem : (-1 : ℝ) < (I * (aSing : ℂ) + h * -(I * ((κ₆ + 1 : ℝ) : ℂ))).re := by
        rw [hre]
        norm_num
      filter_upwards [ho.mem_nhds hmem] with w hw
      have hw' : ¬ w.re < -1 := not_lt.mpr (le_of_lt hw)
      simp only [Tbad, hw', ite_false]
    rw [hev.deriv_eq, deriv_div_const, deriv_id'']
    push_cast
    field_simp
  have h2 : Tendsto (fun h : ℝ => ‖((h⁻¹ : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 ‖L‖) := (hL.congr' h1).norm
  have h3 : Tendsto (fun h : ℝ => ‖((h⁻¹ : ℝ) : ℂ)‖) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hh))]
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h2

end Separatrix.Dynamics

#print axioms Separatrix.Dynamics.not_E2StatementOld
