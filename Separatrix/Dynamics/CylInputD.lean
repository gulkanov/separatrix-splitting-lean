module

public import Separatrix.Dynamics.CylInputC

/-!
# S3, fourth part: joint analyticity in the parameter and the point

* `s3_joint`: let `c z`, `|z| < 1`, be a family of profiles such that the modes satisfy
  `SlowModes` with constants independent of `z` and depend holomorphically on `z`. Then
  `(z, p) ↦ TF (c z) ω p` is analytic on `{|z| < 1} × D_{κh} × 𝕋²₁` (Osgood's lemma for a product).

The majorants in `SlowModes` may depend on `z`; their norms with the weight `e^{2|k|}` are uniformly
bounded, which gives a uniform majorant `C e^{-|k|}` of the terms of the series in `𝕋²₁`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

section

variable {C κ h s : ℝ} {ω : ℝ × ℝ}

/-- The terms of the series of `T₁` with a majorant that depends only on the constant `C`. -/
theorem s3_T_term_le {c : ℤ × ℤ → ℂ} (H : SlowModes C κ h s ω c) (hh : 0 < h) (hs : 0 ≤ s) {u : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) (k : ℤ × ℤ) :
    ‖Two.T1T c ω k u * Two.eK k α‖
      ≤ ‖psi0 u‖ ^ 2 * (s + h) * C * Real.exp (-(1 * kabs k)) := by
  obtain ⟨S, hS0, hSs, hSn, -, -, hT⟩ := H.bound
  have h1 : Two.wtS 2 k * S k ≤ C :=
    (hSs.le_tsum k fun i _ => mul_nonneg (Two.wtS_pos 2 i).le (hS0 i)).trans hSn
  have h2 : Two.wtS 1 k * S k ≤ C * Real.exp (-(1 * kabs k)) := by
    have e : Two.wtS 1 k = Two.wtS 2 k * Real.exp (-(1 * kabs k)) := by
      unfold Two.wtS
      rw [← Real.exp_add]
      congr 1
      ring
    calc Two.wtS 1 k * S k = Two.wtS 2 k * S k * Real.exp (-(1 * kabs k)) := by
          rw [e]
          ring
      _ ≤ C * Real.exp (-(1 * kabs k)) := by gcongr
  calc ‖Two.T1T c ω k u * Two.eK k α‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * (Two.wtS 1 k * S k) :=
        s3_term_le (hT k u hu) (Two.norm_eK_le hα k)
    _ ≤ ‖psi0 u‖ ^ 2 * (s + h) * (C * Real.exp (-(1 * kabs k))) := by gcongr
    _ = _ := by ring

/-- `F(p)` is holomorphic in the parameter. -/
theorem s3_holo_param {c : ℂ → ℤ × ℤ → ℂ} (hh : 0 < h) (hs : 0 ≤ s)
    (H : ∀ z ∈ ball (0 : ℂ) 1, SlowModes C κ h s ω (c z))
    (hz : ∀ k, ∀ u ∈ Two.Drho (κ * h),
      DifferentiableOn ℂ (fun z => Two.T1T (c z) ω k u) (ball 0 1))
    {p : ℂ × ℂ × ℂ} (hp : p ∈ Two.Drho (κ * h) ×ˢ polyStrip 1) :
    DifferentiableOn ℂ (fun z => Two.TF (c z) ω p) (ball 0 1) := by
  unfold Two.TF
  refine (differentiableOn_const _).add ?_
  exact differentiableOn_tsum_of_summable_norm
    ((summable_exp_kabs one_pos).mul_left (‖psi0 p.1‖ ^ 2 * (s + h) * C))
    (fun k => (hz k p.1 hp.1).mul_const _) isOpen_ball
    fun k z hzb => s3_T_term_le (H z hzb) hh hs hp.1 hp.2 k

/-- **Joint analyticity in the parameter `z` and the point `p`.** -/
theorem s3_joint {c : ℂ → ℤ × ℤ → ℂ} (hh : 0 < h) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1)
    (hs : 0 ≤ s) (H : ∀ z ∈ ball (0 : ℂ) 1, SlowModes C κ h s ω (c z))
    (hc : ∀ z, Summable fun k => Two.wtS 2 k * ‖c z k‖)
    (hz : ∀ k, ∀ u ∈ Two.Drho (κ * h),
      DifferentiableOn ℂ (fun z => Two.T1T (c z) ω k u) (ball 0 1)) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Two.TF (c q.1) ω q.2)
      (ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1)) := by
  obtain ⟨M₁, -, hM⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨C₃, -, hC₃⟩ := weight_m3 one_pos one_lt_two
  have hO : IsOpen (Two.Drho (κ * h) ×ˢ polyStrip 1) :=
    (Two.isOpen_Drho _).prod (isOpen_polyStrip 1)
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1)) := isOpen_ball.prod hO
  refine osgood_prod hU (fun q hq => ?_) (fun q hq v => ?_) fun q hq v => ?_
  · -- the bound
    refine ⟨4 * (C₃ / (κ * h)) + M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) * (s + h) * C, ?_⟩
    filter_upwards [hU.mem_nhds hq] with p hp
    have hC0 : 0 ≤ C := by
      obtain ⟨S, hS0, -, hSn, -⟩ := (H p.1 hp.1).bound
      exact (Two.nrmS_nonneg hS0).trans hSn
    have h1 := s3_T_series (H p.1 hp.1) hh hs hp.2.1 hp.2.2
    have h2 := hC₃ κ h hκh hκh1 p.2.1 hp.2.1
    have h3 := hM κ h hκh p.2.1 hp.2.1
    have h4 : ‖psi0 p.2.1‖ ^ 2 ≤ mWeight p.2.1 := by
      unfold mWeight
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
    unfold Two.TF
    refine (norm_add_le _ _).trans (add_le_add ?_ (h1.trans ?_))
    · rw [norm_mul, Complex.norm_ofNat]
      linarith
    · have h5 := h4.trans h3
      gcongr
  · -- the parameter
    have h1 := (s3_holo_param hh hs H hz hq.2).differentiableAt (isOpen_ball.mem_nhds hq.1)
    refine DifferentiableAt.comp (g := fun z => Two.TF (c z) ω q.2)
      (f := fun ζ : ℂ => q.1 + ζ • v) 0 ?_ (by fun_prop)
    rw [zero_smul, add_zero]
    exact h1
  · -- the point
    obtain ⟨B, B', hF, -⟩ := s3_isSol (H q.1 hq.1) hκh hκh1 (hc q.1)
    have h1 := (hF.analytic q.2 hq.2).differentiableAt
    refine DifferentiableAt.comp (g := Two.TF (c q.1) ω)
      (f := fun ζ : ℂ => q.2 + ζ • v) 0 ?_ (by fun_prop)
    rw [zero_smul, add_zero]
    exact h1

end

end Separatrix.Dynamics.Cyl
