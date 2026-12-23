module

public import Separatrix.Dynamics.PaperLemma53
public import Separatrix.Dynamics.TwoAction

/-!
# The half-trajectories of the solution of (6.4) on the deep domain

Section 6.1. `F = FW` is the solution of (6.4) for `K = 1 + zM + Σ_i ε_i f_i`.

* `IsSol.deriv_angle`: the derivative of `F(U(0), α)` in the angles is the first variation along
  the trajectory, on an arbitrary domain.
* `exists_half_traj`: the label trajectory of `F` on `(-∞, 0]` with `U(0) = u` for `δ(u) ≥ 2ρ`,
  `|Re u| ≤ δ(u)/32`: Lemma 5.1 on `[-t_*, 0]`, then `D^loc`.
* `IsHalfLabel.near_bounds`, `IsHalfLabel.far_bounds`, `IsHalfLabel.weights`: `|ψ₀(U)| ≤ C/d(t)` on
  `[-t_*, 0]` and the exponential decay for `t ≤ -t_*`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

namespace Two

section

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ}

/-- **The derivative of `T(α) = F(U(0), α)` in the angles** along a trajectory `U`, for a solution
on an arbitrary domain `D` (`SmallSol.deriv_angle` for `D = D`). -/
theorem IsSol.deriv_angle {D : Set ℂ} {B₀ B' : ℝ} (hIs : IsSol K ω D 1 B₀ B' F)
    (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK) {v : ℂ × ℂ} (hv : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1)
    {U : ℝ → ℂ} {α : ℂ × ℂ} {CU CT σ' g : ℝ} (hg0 : 0 < g) (hσg : σ' + g = 1)
    (hα : α ∈ polyStrip σ') (hUD : ∀ t ≤ 0, U t ∈ D) (hψ : ∀ t ≤ 0, psi0 (U t) ≠ 0)
    (hU : ∀ t ≤ 0, HasDerivAt U (dirD (1, 0, 0) F (U t, shiftA α ω t) / psi0 (U t) ^ 2) t)
    (hdec : ∀ t ≤ 0, mWeight (U t) ≤ CU * Real.exp t)
    (htanh : ∀ t ≤ 0, 1 + ‖Complex.tanh (U t)‖ ≤ CT) :
    IntegrableOn (fun t : ℝ => dir2 v K (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) (Iic 0) ∧
      dir2 v (fun β => F (U 0, β)) α
        = ∫ t in Iic (0 : ℝ), dir2 v K (shiftA α ω t) * (psi0 (U t) ^ 2 / 2) := by
  have hCK : 0 ≤ CK := (norm_nonneg _).trans (hKb 0 (zero_mem_polyStrip one_pos))
  have hmem : ∀ {s : ℂ}, ‖s‖ < g → ∀ β ∈ polyStrip σ', β + s • v ∈ polyStrip 1 := by
    intro s hs β hβ
    have := add_smul_mem_polyStrip hβ hv hs.le
    rwa [hσg] at this
  -- the shifted solution
  obtain ⟨Fs, hFs⟩ : ∃ Fs : ℂ → ℂ × ℂ × ℂ → ℂ, Fs = fun s p => F (p + ((0 : ℂ), s • v)) := ⟨_, rfl⟩
  have hshift : ∀ (s : ℂ) (p : ℂ × ℂ × ℂ), p + ((0 : ℂ), s • v) = (p.1, p.2 + s • v) := by
    intro s p
    ext <;> simp
  have hdir : ∀ (s : ℂ) (w p : ℂ × ℂ × ℂ), dirD w (Fs s) p = dirD w F (p.1, p.2 + s • v) := by
    intro s w p
    unfold dirD
    rw [hFs]
    simp only
    rw [fderiv_comp_add_right, hshift]
  have hsol : ∀ s ∈ ball (0 : ℂ) (g / 4), IsSol (fun β => K (β + s • v)) ω D σ' B₀ B'
      (Fs s) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    have hm : ∀ p ∈ D ×ˢ polyStrip σ', ((p.1, p.2 + s • v) : ℂ × ℂ × ℂ)
        ∈ D ×ˢ polyStrip 1 := fun p hp => ⟨hp.1, hmem (by linarith) p.2 hp.2⟩
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hFs]
      refine AnalyticAt.comp (g := F) (f := fun p : ℂ × ℂ × ℂ => p + ((0 : ℂ), s • v)) (x := p) ?_
        (analyticAt_id.add analyticAt_const)
      rw [hshift]
      exact hIs.analytic _ (hm p hp)
    · rw [hdir, hdir]
      exact hIs.hj _ (hm p hp)
    · rw [hdir]
      exact hIs.bound_w _ (hm p hp)
    · have h1 := hIs.bound_T _ (hm p hp)
      rw [hFs]
      simp only
      rw [hshift]
      exact h1
  have h0b : ball (0 : ℂ) g ⊆ {s | ‖s‖ < g} := fun s hs => mem_ball_zero_iff.mp hs
  -- the family of lines in the direction `v`
  have hline : ∀ β ∈ polyStrip σ', ∀ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (polyStrip 1) →
      ∀ s : ℂ, ‖s‖ < g → HasDerivAt (fun s : ℂ => G (β + s • v)) (dir2 v G (β + s • v)) s := by
    intro β hβ G hG s hs
    have h1 : HasDerivAt (fun s : ℂ => β + s • v) v s := by
      have := ((hasDerivAt_id s).smul_const v).const_add β
      simpa using this
    exact (hG _ (hmem hs β hβ)).differentiableAt.hasFDerivAt.comp_hasDerivAt s h1
  -- the Lipschitz bound
  have hLip : ∀ s ∈ ball (0 : ℂ) (g / 4), ∀ p ∈ D ×ˢ polyStrip σ',
      ‖dirD (1, 0, 0) (Fs s) p - dirD (1, 0, 0) (Fs 0) p‖ ≤ 2 / g * B₀ * ‖s‖ * mWeight p.1 := by
    intro s hs p hp
    rw [mem_ball_zero_iff] at hs
    rw [hdir, hdir, zero_smul, add_zero]
    have hg : DifferentiableOn ℂ
        (fun s : ℂ => dirD (1, 0, 0) F (p.1, p.2 + s • v) - psi0 p.1 ^ 2) (ball 0 g) := by
      intro s' hs'
      have h2 := hline p.2 hp.2 (fun β => dirD (1, 0, 0) F (p.1, β)) (fun β hβ =>
        AnalyticAt.comp (g := dirD (1, 0, 0) F) (f := fun β : ℂ × ℂ => ((p.1, β) : ℂ × ℂ × ℂ))
          (x := β) (analyticAt_dirD (hIs.analytic (p.1, β) ⟨hp.1, hβ⟩) _)
          (analyticAt_const.prod analyticAt_id)) s' (h0b hs')
      exact (h2.differentiableAt.sub_const _).differentiableWithinAt
    have h3 := norm_sub_zero_le (M := mWeight p.1 * B₀) hg0 hg
      (fun s' hs' => hIs.bound_w (p.1, p.2 + s' • v) ⟨hp.1, hmem (h0b hs') p.2 hp.2⟩) (τ := s)
      (by linarith)
    simp only [zero_smul, add_zero, sub_sub_sub_cancel_right] at h3
    refine h3.trans (le_of_eq ?_)
    ring
  -- the expansion of `K`
  have hKe : ∀ s ∈ ball (0 : ℂ) (g / 4), ∀ β ∈ polyStrip σ',
      ‖K (β + s • v) - K (β + (0 : ℂ) • v) - s * dir2 v K β‖
        ≤ 16 * CK / g ^ 2 * ‖s‖ ^ 2 := by
    intro s hs β hβ
    rw [mem_ball_zero_iff] at hs
    have hg : DifferentiableOn ℂ (fun s : ℂ => K (β + s • v)) (ball 0 g) := fun s' hs' =>
      (hline β hβ K hKan s' (h0b hs')).differentiableAt.differentiableWithinAt
    have h3 := second_order_bound (c := 0) (R := g) (M := CK) hg0 hg
      (fun s' hs' => hKb _ (hmem (h0b hs') β hβ)) (v := s) (by rw [sub_zero]; linarith)
    rw [(hline β hβ K hKan 0 (by simpa using hg0)).deriv] at h3
    simp only [zero_smul, add_zero, sub_zero] at h3 ⊢
    rwa [mul_comm (dir2 v K β) s] at h3
  -- the bound of `∂_v K`
  have hKd : ∀ β ∈ polyStrip σ', ‖dir2 v K β‖ ≤ CK / (g / 2) := by
    intro β hβ
    have hg : DifferentiableOn ℂ (fun s : ℂ => K (β + s • v)) (ball 0 g) := fun s' hs' =>
      (hline β hβ K hKan s' (h0b hs')).differentiableAt.differentiableWithinAt
    have h4 : closedBall (0 : ℂ) (g / 2) ⊆ ball 0 g := closedBall_subset_ball (by linarith)
    have h3 := norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := g / 2) (C := CK)
      (by positivity) (hg.diffContOnCl_ball h4)
      (fun s' hs' => hKb _ (hmem (h0b (h4 (sphere_subset_closedBall hs'))) β hβ))
    rw [(hline β hβ K hKan 0 (by simpa using hg0)).deriv, zero_smul, add_zero] at h3
    exact h3
  obtain ⟨hint, hvar⟩ := first_variation (F := Fs) (K := fun s β => K (β + s • v)) (k := dir2 v K)
    (by positivity) hsol (by positivity) hLip hKe
    (fun β hβ => (analyticAt_dir2 (hKan β (polyStrip_mono (by linarith) hβ))
      v).continuousAt.continuousWithinAt) hKd hα hUD
    hψ (fun t ht => by
      rw [hdir, zero_smul, add_zero]
      exact hU t ht) hdec htanh
  have h1 : HasDerivAt (fun s => Fs s (U 0, α)) (dir2 v (fun β => F (U 0, β)) α) 0 := by
    have h2 := hline α hα (fun β => F (U 0, β)) (fun β hβ => AnalyticAt.comp (g := F)
      (f := fun β : ℂ × ℂ => ((U 0, β) : ℂ × ℂ × ℂ)) (x := β)
      (hIs.analytic _ ⟨hUD 0 le_rfl, hβ⟩) (analyticAt_const.prod analyticAt_id)) 0
      (by simpa using hg0)
    rw [zero_smul, add_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    rw [hFs]
    simp only
    rw [hshift]
  exact ⟨hint, h1.unique hvar⟩

end

end Two

section

variable {ι : Type*} [Fintype ι]

/-- **The label trajectory of `F` on `(-∞, 0]`** with `U(0) = u` and the phases `α`. -/
structure IsHalfLabel (F : ℂ × ℂ × ℂ → ℂ) (ω : ℝ × ℝ) (ρ : ℝ) (α : ℂ × ℂ) (u : ℂ) (U : ℝ → ℂ) :
    Prop where
  zero : U 0 = u
  deriv : ∀ t ≤ 0, HasDerivAt U (1 + Two.Efun F (U t, Two.shiftA α ω t)) t
  mem : ∀ t ≤ 0, U t ∈ Two.Drho ρ
  strip : ∀ t ≤ 0, (U t).re < 0 ∨ |(U t).im| < π / 2
  near : ∀ t ≤ 0, -tStar ≤ t → ‖U t - u - t‖ ≤ |t| / 32
  far : ∀ t ≤ -tStar, (U t).re ≤ -rho1' 1 (1 / 10) + 9 / 10 * (t + tStar)

theorem exists_half_traj {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K h₁ : ℝ, 0 < K ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ε : ι → ℂ, epsN ε ≤ r → ∀ α ∈ polyStrip 1, ∀ u : ℂ, 2 * ρ ≤ dltU u →
        |u.re| ≤ 1 / 32 * dltU u →
          ∃ U : ℝ → ℂ, IsHalfLabel (FW M f h ν z ε) (ν, 1 / h) ρ α u U := by
  obtain ⟨K, h₁, hK, hh₁, hmain⟩ := exists_two_labels hM f hR₀
  refine ⟨K, h₁, hK, hh₁, fun ρ h r hpar hlt ν z hz ε hε α hα u hδρ hre => ?_⟩
  obtain ⟨-, ⟨B, B', hF⟩, hfar, hlab⟩ := hmain ρ h r hpar hlt ν z hz ε hε
  obtain ⟨U₁, X, hU0, -, hUX⟩ := hlab α hα u hδρ hre
  obtain ⟨hh, hr, hρ, hρ4, -, -⟩ := hpar
  have hT := tStar_pos
  have hmT : -tStar ∈ Icc (-tStar) 0 := ⟨le_rfl, by linarith⟩
  have hδa : dltU u ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u.im]
  have ha2 := aSing_lt_two
  have hreT : (U₁ (-tStar)).re ≤ -rho1' 1 (1 / 10) := by
    have h1 := (hUX _ hmT).1.2.1
    have h3 := (Complex.abs_re_le_norm _).trans (h1.trans (min_le_right _ _))
    have h4 : (U₁ (-tStar) - u - ((-tStar : ℝ) : ℂ)).re = (U₁ (-tStar)).re - u.re + tStar := by
      simp
    rw [h4] at h3
    have h5 := abs_le.mp h3
    have h6 := abs_le.mp hre
    linarith [tStar_ge]
  obtain ⟨V, hV0, hVc, hVd, hVre⟩ := hfar.exists_label_far
    (Two.shiftA_mem hα (ν, 1 / h) (-tStar)) (u₀ := U₁ (-tStar)) (by linarith [two_le_rho1'])
  -- the far part as a function of `t ≤ -t_*`
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : ℝ → ℂ, U₂ = fun t => V (t + tStar) := ⟨_, rfl⟩
  have hU₂d : ∀ t < -tStar, HasDerivAt U₂
      (1 + Two.Efun (FW M f h ν z ε) (U₂ t, Two.shiftA α (ν, 1 / h) t)) t := by
    intro t ht
    have h1 := hVd (t + tStar) (by linarith)
    rw [shiftA_add, show -tStar + (t + tStar) = t by ring] at h1
    rw [hU₂]
    exact h1.comp_add_const t tStar
  have hU₂re : ∀ t ≤ -tStar, (U₂ t).re ≤ -rho1' 1 (1 / 10) + 9 / 10 * (t + tStar) := by
    intro t ht
    have h1 := hVre (t + tStar) (by linarith)
    rw [hU₂]
    simp only
    linarith
  have hloc : ∀ t ≤ -tStar, U₂ t ∈ Dloc 1 := fun t ht => by
    have h1 := hU₂re t ht
    have h2 := two_le_rho1'
    change (U₂ t).re < -1
    linarith
  have hU₂c : ContinuousWithinAt U₂ (Iic (-tStar)) (-tStar) := by
    rw [hU₂]
    have h1 : ContinuousWithinAt V (Iic 0) (-tStar + tStar) := by
      rw [neg_add_cancel]
      exact hVc 0 self_mem_Iic
    refine ContinuousWithinAt.comp (t := Iic 0) h1
      (Continuous.continuousWithinAt (by fun_prop)) fun t ht => ?_
    have ht' : t ≤ -tStar := ht
    change t + tStar ≤ 0
    linarith
  have hU₂T : U₂ (-tStar) = U₁ (-tStar) := by
    rw [hU₂]
    simp only
    rw [neg_add_cancel, hV0]
  -- the glued trajectory
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℂ, U = fun t => if t ≤ -tStar then U₂ t else U₁ t := ⟨_, rfl⟩
  have hUle : ∀ t ≤ -tStar, U t = U₂ t := fun t ht => by
    rw [hU]
    exact ite_eq_left ht
  have hUgt : ∀ t, -tStar < t → U t = U₁ t := fun t ht => by
    rw [hU]
    exact ite_eq_right (not_le.mpr ht)
  have hUge : ∀ t, -tStar ≤ t → U t = U₁ t := fun t ht => by
    rcases eq_or_lt_of_le ht with h1 | h1
    · rw [← h1, hUle _ le_rfl, hU₂T]
    · exact hUgt t h1
  refine ⟨U, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht ht' => ?_,
    fun t ht => ?_⟩
  · rw [hUge 0 (by linarith), hU0]
  · rcases lt_trichotomy t (-tStar) with h1 | h1 | h1
    · have h2 := hU₂d t h1
      rw [hUle t h1.le]
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h1] with s hs
      exact hUle s (le_of_lt hs)
    · obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun s =>
          1 + Two.Efun (FW M f h ν z ε) (U₂ s, Two.shiftA α (ν, 1 / h) s) := ⟨_, rfl⟩
      have h2 : HasDerivAt U₁ (g (-tStar)) (-tStar) := by
        rw [hg]
        simp only
        rw [hU₂T]
        exact (hUX _ hmT).1.1
      have h3 : ContinuousWithinAt g (Iio (-tStar)) (-tStar) := by
        rw [hg]
        have h4 := (hF.analyticAt_Efun hρ.le (p := (U₂ (-tStar), Two.shiftA α (ν, 1 / h) (-tStar)))
          ⟨Or.inl (hloc _ le_rfl), Two.shiftA_mem hα _ _⟩).continuousAt
        refine continuousWithinAt_const.add (ContinuousAt.comp_continuousWithinAt
          (g := Two.Efun (FW M f h ν z ε))
          (f := fun s : ℝ => ((U₂ s, Two.shiftA α (ν, 1 / h) s) : ℂ × ℂ × ℂ)) h4 ?_)
        exact (hU₂c.mono Iio_subset_Iic_self).prodMk
          (continuous_shiftA α _).continuousAt.continuousWithinAt
      have h5 := hasDerivAt_glue h2 (fun s hs => by rw [hg]; exact hU₂d s hs) hU₂c h3 hU₂T
      rw [h1, hUle _ le_rfl]
      have h6 : g (-tStar) = 1 + Two.Efun (FW M f h ν z ε)
          (U₂ (-tStar), Two.shiftA α (ν, 1 / h) (-tStar)) := by rw [hg]
      rw [← h6, hU]
      exact h5
    · have h2 := (hUX t ⟨h1.le, ht⟩).1.1
      rw [hUgt t h1]
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h1] with s hs
      exact hUgt s hs
  · rcases le_or_gt t (-tStar) with h1 | h1
    · rw [hUle t h1]
      exact Or.inl (hloc t h1)
    · rw [hUgt t h1]
      exact (hUX t ⟨h1.le, ht⟩).1.2.2.2.1
  · rcases le_or_gt t (-tStar) with h1 | h1
    · rw [hUle t h1]
      left
      have h2 : (U₂ t).re < -1 := hloc t h1
      linarith
    · rw [hUgt t h1]
      exact (hUX t ⟨h1.le, ht⟩).1.2.2.2.2
  · rw [hUge t ht']
    exact (hUX t ⟨ht', ht⟩).1.2.2.1
  · rw [hUle t ht]
    exact hU₂re t ht

/-! ## The bounds along the half-trajectory -/

/-- `C_ψ = 6 + 8(a + t_*)`: `|ψ₀(U(t))| ≤ C_ψ/d(t)` on `[-t_*, 0]`. -/
def Cpsi : ℝ := 6 + 8 * (aSing + tStar)

theorem Cpsi_pos : 0 < Cpsi := by
  have h1 := aSing_pos
  have h2 := tStar_pos
  unfold Cpsi
  positivity

variable {F : ℂ × ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {ρ : ℝ} {α : ℂ × ℂ} {u : ℂ} {U : ℝ → ℂ}

/-- On `[-t_*, 0]`: `|ψ₀(U)| ≤ C_ψ/d(t)` and `1 + |tanh U| ≤ C_T/d(t)`, `d(t) = δ(u) + |t|`. -/
theorem IsHalfLabel.near_bounds (H : IsHalfLabel F ω ρ α u U) (hδ : 0 < dltU u)
    (hre : |u.re| ≤ 1 / 32 * dltU u) {t : ℝ} (ht : t ∈ Icc (-tStar) 0) :
    ‖psi0 (U t)‖ ≤ Cpsi / (dltU u + |t|) ∧
      1 + ‖Complex.tanh (U t)‖ ≤ Two.CT tStar / (dltU u + |t|) := by
  have hu₀ : u ∈ Uset (1 / 8) (dltU u) 1 := ⟨by rw [mul_one], by linarith⟩
  have hd : 0 < dltU u + |t| := by positivity
  have h1 : ‖U t - u - t‖ ≤ (dltU u + |t|) / 8 := by
    have := H.near t ht.2 ht.1
    linarith [abs_nonneg t]
  have e : u + (t : ℂ) + (U t - u - t) = U t := by ring
  have ha := aSing_pos
  have hT := tStar_pos
  constructor
  · rcases le_or_gt (dltU u + |t|) 1 with h2 | h2
    · have h3 := (lemma_5_1_item4_point' hu₀ (by linarith) ht.2 h1 hd h2).1
      rw [e] at h3
      refine h3.trans ?_
      unfold Cpsi
      gcongr
      linarith
    · have h3 := (lemma_5_1_item4_far' hu₀ (by linarith) ht.2 ht.1 h1 h2).1
      rw [e] at h3
      refine h3.trans ?_
      unfold Cpsi
      gcongr
      linarith
  · have h3 := Two.one_add_tanh_tube (ξ := U t - u - t) hδ (by linarith) ht.2 ht.1 h1
    rwa [e] at h3

/-- For `t ≤ -t_*`: `Re U ≤ -2`, `e^{Re U} ≤ (1/1440) e^{0.9(t + t_*)}`. -/
theorem IsHalfLabel.far_bounds (H : IsHalfLabel F ω ρ α u U) {t : ℝ} (ht : t ≤ -tStar) :
    (U t).re ≤ -2 ∧ Real.exp (U t).re ≤ 1 / 1440 * Real.exp (9 / 10 * (t + tStar)) := by
  have h1 := H.far t ht
  have h2 := two_le_rho1'
  refine ⟨by linarith, ?_⟩
  have h3 := exp_neg_rho1'_le (ϱ₁ := 1) (r := 1 / 10) (by norm_num)
  calc Real.exp (U t).re ≤ Real.exp (-rho1' 1 (1 / 10) + 9 / 10 * (t + tStar)) :=
        Real.exp_le_exp.mpr h1
    _ = Real.exp (-rho1' 1 (1 / 10)) * Real.exp (9 / 10 * (t + tStar)) := Real.exp_add _ _
    _ ≤ 1 / 10 / 144 * Real.exp (9 / 10 * (t + tStar)) := by gcongr
    _ = 1 / 1440 * Real.exp (9 / 10 * (t + tStar)) := by norm_num

/-- The weights decay exponentially along the half-trajectory (constants depending on `δ(u)`). -/
theorem IsHalfLabel.weights (H : IsHalfLabel F ω ρ α u U) (hδ : 0 < dltU u)
    (hre : |u.re| ≤ 1 / 32 * dltU u) :
    ∃ CU CT' : ℝ, ∀ t ≤ 0, mWeight (U t) ≤ CU * Real.exp t ∧ 1 + ‖Complex.tanh (U t)‖ ≤ CT' := by
  have hT := tStar_pos
  have hCψ := Cpsi_pos
  have hCT := Two.CT_pos hT.le
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Two.CT tStar / dltU u + (2 + 1 / Real.sinh 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨((Cpsi / dltU u) ^ 2 + 1) * A * Real.exp tStar, A, fun t ht => ?_⟩
  have htanh : 1 + ‖Complex.tanh (U t)‖ ≤ A := by
    rcases le_or_gt (-tStar) t with h1 | h1
    · have h2 := (H.near_bounds hδ hre ⟨h1, ht⟩).2
      have h3 : Two.CT tStar / (dltU u + |t|) ≤ Two.CT tStar / dltU u :=
        div_le_div_of_nonneg_left hCT.le hδ (by linarith [abs_nonneg t])
      have h4 : 0 ≤ 2 + 1 / Real.sinh 1 := by positivity
      linarith
    · have h2 := tanh_le_of_re_le one_pos (u := U t) (by linarith [(H.far_bounds h1.le).1])
      have h3 : 0 ≤ Two.CT tStar / dltU u := by positivity
      linarith
  refine ⟨?_, htanh⟩
  have hψ : ‖psi0 (U t)‖ ^ 2 ≤ ((Cpsi / dltU u) ^ 2 + 1) * (Real.exp tStar * Real.exp t) := by
    rw [← Real.exp_add]
    rcases le_or_gt (-tStar) t with h1 | h1
    · have h2 := (H.near_bounds hδ hre ⟨h1, ht⟩).1
      have h3 : Cpsi / (dltU u + |t|) ≤ Cpsi / dltU u :=
        div_le_div_of_nonneg_left hCψ.le hδ (by linarith [abs_nonneg t])
      have h4 : 1 ≤ Real.exp (tStar + t) := Real.one_le_exp (by linarith)
      have h5 : ‖psi0 (U t)‖ ^ 2 ≤ (Cpsi / dltU u) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h2.trans h3) 2
      nlinarith [sq_nonneg (Cpsi / dltU u)]
    · obtain ⟨h2, h3⟩ := H.far_bounds h1.le
      have h4 : ‖psi0 (U t)‖ ≤ 1 * Real.exp (9 / 10 * (t + tStar)) := by
        refine (norm_psi0_le h2).trans ?_
        have := Real.exp_pos (9 / 10 * (t + tStar))
        linarith
      have h5 : Real.exp (9 / 10 * (t + tStar)) ^ 2 ≤ Real.exp (tStar + t) := by
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      have h6 : ‖psi0 (U t)‖ ^ 2 ≤ Real.exp (9 / 10 * (t + tStar)) ^ 2 := by
        rw [one_mul] at h4
        exact pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h7 := Real.exp_pos (tStar + t)
      nlinarith [sq_nonneg (Cpsi / dltU u)]
  unfold mWeight
  calc ‖psi0 (U t)‖ ^ 2 * (1 + ‖Complex.tanh (U t)‖)
      ≤ ((Cpsi / dltU u) ^ 2 + 1) * (Real.exp tStar * Real.exp t) * A := by gcongr
    _ = _ := by ring

end

end Separatrix.Dynamics
