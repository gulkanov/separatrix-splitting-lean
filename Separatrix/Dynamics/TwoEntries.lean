module

public import Separatrix.Dynamics.TwoVar
public import Separatrix.Dynamics.Lemma92TSol

/-!
# The entries of the matrix `∂²_α 𝒟(0, 0)` as functions of the weak amplitude

The problem with the weak term, Section 10.1. For the solution with the weak term `τf`
the entries of `D(τ) = ∂²_α 𝒟(0, 0)` are analytic in `|τ| < e₂` with bounds independent of `h`, and
the derivative at `τ = 0` is the matrix `H` of the second derivatives of the first variation,
`H = H_E + H_O`, given by `firstVarE` and `firstVarO`.

* `RealFacts`: the output of `exists_real_sol` for one `h`, `ν`; `G3`: `𝒟(0, α)` as a function of
  `(τ, α)`; `G3_analytic`.
* `det_hessM_eq`: `det ∂² = ∂²₁₁ ∂²₂₂ - (∂²₁₂)²`; `hes_add`.
* `LabelFacts`: the properties of the background trajectories used; `deriv_entries`:
  **`H = ∂²(firstVarE + firstVarO)`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-- The solution near the real labels for one `h` and one `ν` (the output of `exists_real_sol`). -/
def RealFacts (M : TrigPoly) (f : TrigPoly2) (R₀ e₂ C h ν : ℝ) : Prop :=
  ∃ S S' : ℤ × ℤ → ℝ, nrmS 1 S ≤ C ∧ nrmS 1 S' ≤ C ∧
    (∀ z τ : ℂ, ‖z‖ ≤ R₀ → ‖τ‖ ≤ e₂ →
      Modes (cMf M f z τ) (ν, 1 / h) Dreal 1 S S' ∧
      IsSol (KMf M f z τ) (ν, 1 / h) Dreal 1 (nrmS 1 S) (nrmS 1 S')
        (TF (cMf M f z τ) (ν, 1 / h)) ∧
      ∀ p ∈ Dreal ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (cMf M f z τ) (ν, 1 / h)) p = wF (cMf M f z τ) (ν, 1 / h) p) ∧
    ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ k, ∀ u ∈ Dreal,
      DifferentiableOn ℂ (fun τ => WT (cMf M f z τ) (ν, 1 / h) k u) (ball 0 e₂) ∧
      DifferentiableOn ℂ (fun τ => T1T (cMf M f z τ) (ν, 1 / h) k u) (ball 0 e₂)

/-- `𝒟(0, α)` as a function of `(τ, α)`. -/
def G3 (M : TrigPoly) (f : TrigPoly2) (z : ℂ) (ν h : ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  Dsym (TF (cMf M f z p.1) (ν, 1 / h)) 0 p.2

theorem norm_Dsym_zero_le {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' : ℝ}
    {F : ℂ × ℂ × ℂ → ℂ} (hF : IsSol K ω D σ B B' F) (h0 : (0 : ℂ) ∈ D) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) : ‖Dsym F 0 α‖ ≤ 8 * B' := by
  have h1 := hF.bound_T (0, α) ⟨h0, hα⟩
  have h2 := hF.bound_T (0, -α) ⟨h0, neg_mem_polyStrip hα⟩
  simp only [Complex.tanh_zero, mul_zero, sub_zero] at h1 h2
  have h3 : mWeight 0 = 4 := by
    unfold mWeight
    rw [psi0]
    norm_num
  rw [h3] at h1 h2
  unfold Dsym
  rw [neg_zero]
  calc _ ≤ 4 * B' + 4 * B' := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 8 * B' := by ring

/-- **`𝒟(0, α)` is jointly analytic in `(τ, α)`** for `|τ| < e₂`, with a bound independent of
`h`. -/
theorem G3_analytic {M : TrigPoly} {f : TrigPoly2} {R₀ e₂ C h ν : ℝ}
    (H : RealFacts M f R₀ e₂ C h ν) {z : ℂ} (hz : ‖z‖ ≤ R₀) :
    AnalyticOnNhd ℂ (G3 M f z ν h) (ball 0 e₂ ×ˢ polyStrip 1) ∧
      ∀ p ∈ ball (0 : ℂ) e₂ ×ˢ polyStrip 1, ‖G3 M f z ν h p‖ ≤ 8 * C := by
  obtain ⟨S, S', -, hnS', hone, hpar⟩ := H
  have hle : ∀ τ ∈ ball (0 : ℂ) e₂, ‖τ‖ ≤ e₂ := fun τ hτ => (mem_ball_zero_iff.mp hτ).le
  have h0D : (-(0 : ℂ)) ∈ Dreal := by
    rw [neg_zero]
    exact zero_mem_Dreal
  have hb : ∀ p ∈ ball (0 : ℂ) e₂ ×ˢ polyStrip 1, ‖G3 M f z ν h p‖ ≤ 8 * C := by
    intro p hp
    refine (norm_Dsym_zero_le (hone z p.1 hz (hle _ hp.1)).2.1 zero_mem_Dreal hp.2).trans ?_
    linarith
  -- the holomorphy in `τ`
  have hτ : ∀ α ∈ polyStrip 1, DifferentiableOn ℂ
      (fun τ => TF (cMf M f z τ) (ν, 1 / h) (0, α)) (ball 0 e₂) := by
    intro α hα
    unfold TF
    refine (differentiableOn_const _).add ?_
    rcases (ball (0 : ℂ) e₂).eq_empty_or_nonempty with he | ⟨τ₀, hτ₀⟩
    · rw [he]
      exact differentiableOn_empty
    have hSs := (hone z τ₀ hz (hle _ hτ₀)).1.S's
    refine differentiableOn_tsum_of_summable_norm (u := fun k => mWeight 0 * (wtS 1 k * S' k))
      (hSs.mul_left _) (fun k => (hpar z hz k 0 zero_mem_Dreal).2.mul_const _) isOpen_ball ?_
    intro k τ hτ
    have H := (hone z τ hz (hle _ hτ)).1
    rw [norm_mul]
    calc _ ≤ (mWeight 0 * S' k) * wtS 1 k :=
          mul_le_mul (H.bT k 0 zero_mem_Dreal) (norm_eK_le hα k) (norm_nonneg _)
            ((norm_nonneg _).trans (H.bT k 0 zero_mem_Dreal))
      _ = _ := by ring
  refine ⟨osgood3_of_bounded (M := 8 * C) (isOpen_ball.prod (isOpen_polyStrip 1)) hb
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_), hb⟩
  · have h1 := (hτ p.2 hp.2).differentiableAt (isOpen_ball.mem_nhds hp.1)
    have h2 := (hτ (-p.2) (neg_mem_polyStrip hp.2)).differentiableAt (isOpen_ball.mem_nhds hp.1)
    have h3 := h1.add h2
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    change Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0 (p.2.1, p.2.2) = _
    unfold Dsym
    rw [neg_zero]
    rfl
  · have h1 := (Dsym_analyticAt (hone z p.1 hz (hle _ hp.1)).2.1 zero_mem_Dreal h0D p.2
      hp.2).differentiableAt
    exact (hasDerivAt_dir2_fst (x := p.2.1) (θ := p.2.2) h1).differentiableAt
  · have h1 := (Dsym_analyticAt (hone z p.1 hz (hle _ hp.1)).2.1 zero_mem_Dreal h0D p.2
      hp.2).differentiableAt
    exact (hasDerivAt_dir2_snd (x := p.2.1) (θ := p.2.2) h1).differentiableAt

/-! ## The Hessian matrix and its entries -/

theorem hes_eq_dir2 {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    hes11 F = dir2 (1, 0) (dir2 (1, 0) F) 0 ∧ hes12 F = dir2 (0, 1) (dir2 (1, 0) F) 0 ∧
      hes22 F = dir2 (0, 1) (dir2 (0, 1) F) 0 := by
  have hx : Tendsto (fun x : ℂ => ((x, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun x : ℂ => ((x, 0) : ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  have hθ : Tendsto (fun θ : ℂ => ((0, θ) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun θ : ℂ => ((0, θ) : ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · have h1 : deriv (fun x => F (x, 0)) =ᶠ[𝓝 0] fun x => dir2 (1, 0) F (x, 0) := by
      filter_upwards [hx.eventually hF.eventually_analyticAt] with x hx'
      exact (hasDerivAt_dir2_fst hx'.differentiableAt).deriv
    unfold hes11
    rw [h1.deriv_eq]
    exact (hasDerivAt_dir2_fst (analyticAt_dir2 hF (1, 0)).differentiableAt).deriv
  · have h1 : (fun θ => deriv (fun x => F (x, θ)) 0) =ᶠ[𝓝 0] fun θ => dir2 (1, 0) F (0, θ) := by
      filter_upwards [hθ.eventually hF.eventually_analyticAt] with θ hθ'
      exact (hasDerivAt_dir2_fst hθ'.differentiableAt).deriv
    unfold hes12
    rw [h1.deriv_eq]
    exact (hasDerivAt_dir2_snd (analyticAt_dir2 hF (1, 0)).differentiableAt).deriv
  · have h1 : deriv (fun θ => F (0, θ)) =ᶠ[𝓝 0] fun θ => dir2 (0, 1) F (0, θ) := by
      filter_upwards [hθ.eventually hF.eventually_analyticAt] with θ hθ'
      exact (hasDerivAt_dir2_snd hθ'.differentiableAt).deriv
    unfold hes22
    rw [h1.deriv_eq]
    exact (hasDerivAt_dir2_snd (analyticAt_dir2 hF (0, 1)).differentiableAt).deriv

/-- `det ∂²F(0) = ∂²₁₁F ∂²₂₂F - (∂²₁₂F)²`. -/
theorem det_hessM_eq {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    (hessM F 0).det = hes11 F * hes22 F - hes12 F ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hes_eq_dir2 hF
  have e0 : e2 0 = (1, 0) := rfl
  have e1 : e2 1 = (0, 1) := rfl
  rw [Matrix.det_fin_two, hessM_eq_dir2 hF, hessM_eq_dir2 hF, hessM_eq_dir2 hF, hessM_eq_dir2 hF,
    e0, e1, dir2_comm hF (1, 0) (0, 1), h1, h2, h3]
  ring

theorem dir2_add {F G : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hF : AnalyticAt ℂ F q) (hG : AnalyticAt ℂ G q)
    (v : ℂ × ℂ) : dir2 v (fun α => F α + G α) q = dir2 v F q + dir2 v G q := by
  unfold dir2
  rw [fderiv_fun_add hF.differentiableAt hG.differentiableAt]
  rfl

theorem dir2_dir2_add {F G : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hF : AnalyticAt ℂ F q)
    (hG : AnalyticAt ℂ G q) (v w : ℂ × ℂ) : dir2 v (dir2 w fun α => F α + G α) q
      = dir2 v (dir2 w F) q + dir2 v (dir2 w G) q := by
  have h1 : (dir2 w fun α => F α + G α) =ᶠ[𝓝 q] fun α => dir2 w F α + dir2 w G α := by
    filter_upwards [hF.eventually_analyticAt, hG.eventually_analyticAt] with α h2 h3
    exact dir2_add h2 h3 w
  have h2 : dir2 v (dir2 w fun α => F α + G α) q = dir2 v (fun α => dir2 w F α + dir2 w G α) q := by
    unfold dir2 at h1 ⊢
    rw [h1.fderiv_eq]
  rw [h2]
  exact dir2_add (analyticAt_dir2 hF w) (analyticAt_dir2 hG w) v

theorem hes_add {F G : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    hes11 (fun α => F α + G α) = hes11 F + hes11 G ∧
      hes12 (fun α => F α + G α) = hes12 F + hes12 G ∧
      hes22 (fun α => F α + G α) = hes22 F + hes22 G := by
  obtain ⟨a1, a2, a3⟩ := hes_eq_dir2 hF
  obtain ⟨b1, b2, b3⟩ := hes_eq_dir2 hG
  obtain ⟨c1, c2, c3⟩ := hes_eq_dir2 (hF.fun_add hG)
  rw [a1, a2, a3, b1, b2, b3, c1, c2, c3]
  exact ⟨dir2_dir2_add hF hG _ _, dir2_dir2_add hF hG _ _, dir2_dir2_add hF hG _ _⟩

/-- `hes` depends only on the germ. -/
theorem hes_congr {F G : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (h : F =ᶠ[𝓝 0] G) :
    hes11 F = hes11 G ∧ hes12 F = hes12 G ∧ hes22 F = hes22 G := by
  have hG : AnalyticAt ℂ G 0 := hF.congr h
  obtain ⟨a1, a2, a3⟩ := hes_eq_dir2 hF
  obtain ⟨b1, b2, b3⟩ := hes_eq_dir2 hG
  have key : ∀ v w : ℂ × ℂ, dir2 v (dir2 w F) 0 = dir2 v (dir2 w G) 0 := by
    intro v w
    have h1 : dir2 w F =ᶠ[𝓝 0] dir2 w G := by
      filter_upwards [h.eventuallyEq_nhds] with α hα
      unfold dir2
      rw [hα.fderiv_eq]
    change fderiv ℂ (dir2 w F) 0 v = fderiv ℂ (dir2 w G) 0 v
    rw [h1.fderiv_eq]
  rw [a1, a2, a3, b1, b2, b3]
  exact ⟨key _ _, key _ _, key _ _⟩

/-! ## The derivative at `τ = 0` -/

/-- The properties of the background label trajectories `W(0, θ, z)` with the label `0` used
below. -/
def LabelFacts (M : TrigPoly) (h : ℝ) (z : ℂ) (W : ℂ × ℂ × ℂ → ℝ → ℂ) : Prop :=
  ∀ θ : ℂ, |θ.im| < 1 → W (0, θ, z) 0 = 0 ∧
    (∀ t ≤ (0 : ℝ), HasDerivAt (W (0, θ, z))
      (1 + Eu (TSol M h) (W (0, θ, z) t) (θ + t / h) z) t) ∧
    (∀ t ∈ Icc (-3 : ℝ) 0, ‖W (0, θ, z) t - t‖ ≤ 1 / 10) ∧
    ∀ t ≤ (-3 : ℝ), (W (0, θ, z) t).re ≤ -1 - 1 + 9 / 10 * (t + 3)

theorem labelFacts_of_family {M : TrigPoly} {R₀ κ h : ℝ} {W : ℂ × ℂ × ℂ → ℝ → ℂ}
    (hW : IsLabelFam M R₀ 1 1 3 κ h W) (hκ : κ * h < aSing) {z : ℂ} (hz : ‖z‖ ≤ R₀) :
    LabelFacts M h z W := by
  intro θ hθ
  obtain ⟨h1, h2, -, h4, h5⟩ := hW.1 0 (UsetO_subset κ h (zero_mem_UsetO hκ)) θ hθ z hz
  refine ⟨h1, h2, fun t ht => ?_, h4⟩
  have := (h5 t ht).trans (min_le_right _ _)
  rw [sub_zero] at this
  linarith

/-- **The derivative of the entries of `D(τ)` at `τ = 0`** is the Hessian of the first variation
`firstVarE + firstVarO`. -/
theorem deriv_entries {M : TrigPoly} {f : TrigPoly2} {R₀ e₂ C h ν : ℝ} (he₂ : 0 < e₂)
    (H : RealFacts M f R₀ e₂ C h ν) {z : ℂ} (hz : ‖z‖ ≤ R₀) {W : ℂ × ℂ × ℂ → ℝ → ℂ}
    (hW : LabelFacts M h z W)
    (hTS : ∀ u ∈ Dreal, ∀ α ∈ polyStrip 1, dirD (1, 0, 0) (TF (cMf M f z 0) (ν, 1 / h)) (u, α)
      = psi0 u ^ 2 * (1 + Eu (TSol M h) u α.2 z))
    (hE : AnalyticAt ℂ (firstVarE f ν h (fun θ => W (0, θ, z)) fun θ => W (0, -θ, z)) 0)
    (hO : AnalyticAt ℂ (firstVarO f W ν h z) 0) :
    deriv (fun τ => hes11 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)) 0
        = hes11 (firstVarE f ν h (fun θ => W (0, θ, z)) fun θ => W (0, -θ, z))
          + hes11 (firstVarO f W ν h z) ∧
      deriv (fun τ => hes12 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)) 0
        = hes12 (firstVarE f ν h (fun θ => W (0, θ, z)) fun θ => W (0, -θ, z))
          + hes12 (firstVarO f W ν h z) ∧
      deriv (fun τ => hes22 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)) 0
        = hes22 (firstVarE f ν h (fun θ => W (0, θ, z)) fun θ => W (0, -θ, z))
          + hes22 (firstVarO f W ν h z) := by
  obtain ⟨CU, CT, hfacts⟩ := traj_facts
  have hG := (G3_analytic H hz).1 (0, 0, 0)
    ⟨mem_ball_self he₂, by simp [polyStrip]⟩
  obtain ⟨S, S', -, -, hone, hpar⟩ := H
  have hU : ∀ θ : ℂ, |θ.im| < 1 → ∀ t ≤ (0 : ℝ), W (0, θ, z) t ∈ Dreal ∧
      mWeight (W (0, θ, z) t) ≤ CU * Real.exp t ∧ 1 + ‖Complex.tanh (W (0, θ, z) t)‖ ≤ CT ∧
      ((W (0, θ, z) t).re < 0 ∨ |(W (0, θ, z) t).im| < Real.pi / 2) := fun θ hθ =>
    hfacts (W (0, θ, z)) (hW θ hθ).2.2.1 (hW θ hθ).2.2.2
  -- the derivative of `T(0, α)` in `τ`
  have hT : ∀ α ∈ polyStrip 1, HasDerivAt (fun s => TF (cMf M f z s) (ν, 1 / h) (0, α))
      (Eplus f W ν h z α + Oplus f W ν h z α) 0 := by
    intro α hα
    obtain ⟨h1, h2, -, -⟩ := hW α.2 hα.2
    have h3 := (deriv_tau_TF (U := W (0, α.2, z)) (α := α) he₂ (fun τ hτ => hone z τ hz hτ)
      (fun k u hu => (hpar z hz k u hu).1) hα (fun t ht => ⟨(hU α.2 hα.2 t ht).1,
        (hU α.2 hα.2 t ht).2.1, (hU α.2 hα.2 t ht).2.2.1⟩) (fun t ht => by
        have h4 := h2 t ht
        have hψ : psi0 (W (0, α.2, z) t) ≠ 0 :=
          div_ne_zero two_ne_zero (cosh_ne_zero_Dreal (hU α.2 hα.2 t ht).1)
        rw [hTS _ (hU α.2 hα.2 t ht).1 _ (shiftA_mem hα _ t)]
        refine h4.congr_deriv ?_
        have e : (shiftA α (ν, 1 / h) t).2 = α.2 + t / h := by
          unfold shiftA
          simp only
          push_cast
          ring
        rw [e]
        field_simp)).2
    rw [h1] at h3
    rwa [integral_evalC_eq hα (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hU α.2 hα.2 t ht).1) (fun t ht => (hU α.2 hα.2 t ht).2.1)] at h3
  have hV : ∀ᶠ α in 𝓝 (0 : ℂ × ℂ), HasDerivAt (fun τ => G3 M f z ν h (τ, α))
      (firstVarE f ν h (fun θ => W (0, θ, z)) (fun θ => W (0, -θ, z)) α
        + firstVarO f W ν h z α) 0 := by
    filter_upwards [(isOpen_polyStrip 1).mem_nhds (zero_mem_polyStrip one_pos)] with α hα
    have h1 := (hT α hα).add (hT (-α) (neg_mem_polyStrip hα))
    rw [firstVarE_eq (fun θ hθ t ht => (hU θ hθ t ht).2.2.2) hα, firstVarO_eq]
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    change Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0 α = _
    unfold Dsym
    rw [neg_zero]
    rfl
  obtain ⟨d1, d2, d3⟩ := deriv_hes_param hG hV
  obtain ⟨a1, a2, a3⟩ := hes_add hE hO
  rw [a1] at d1
  rw [a2] at d2
  rw [a3] at d3
  exact ⟨d1, d2, d3⟩

end Two

end Separatrix.Dynamics
