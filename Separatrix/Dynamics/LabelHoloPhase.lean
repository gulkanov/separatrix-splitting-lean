module

public import Separatrix.Dynamics.LabelHoloTSol

/-!
# The background label trajectory is holomorphic in the phase

The first variation of Section 10.1 (formula (10.5)) is a function of
`α = (x, θ)` given by integrals along the background half-trajectories with the phase `θ`, and its
analyticity in `θ` rests on the holomorphic dependence of the label trajectory `U_θ(t; u₀)`
(`U' = 1 + E^u(U, θ + t/h)`, `U(0) = u₀`) on the complex phase `θ`. Here this is proved for the
solution `TSol` of (E1), for a fixed label `u₀ ∈ 𝒰^{1/8}_κ` and every `t ≤ 0`, on the whole strip
`𝕋_σ`.

* `Eu_holo_joint`: `(u, ϑ) ↦ E^u(u, ϑ)` is holomorphic on `(D^loc ∪ D^out) × 𝕋_σ`.
* `Eu_phase_lip`: if `|E^u(y, ϑ)| ≤ M` for all `ϑ ∈ 𝕋_σ`, then `ϑ ↦ E^u(y, ϑ)` is
  `4M/(σ - σ')`-Lipschitz on `𝕋_{σ'}`, `σ' < σ` (Cauchy's estimate in the phase).
* `label_holo_phase_tube`, `label_holo_phase_tail`: Steps A and B (`ode_holomorphic_param` after
  the time reversal; the field depends on the phase holomorphically and Lipschitz-continuously,
  uniformly in `t` and `u`).
* `label_traj_holo_phase_TSol`: **the family `θ ↦ U_θ(t; u₀)` of background label trajectories is
  holomorphic on `𝕋_σ` for every `t ≤ 0`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- For a solution of (E1) the field `(u, ϑ) ↦ E^u(u, ϑ)` is holomorphic on
`(D^loc ∪ D^out) × 𝕋_σ`. -/
theorem Eu_holo_joint {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 ≤ ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) {z : ℂ}
    (hz : ‖z‖ < R₀ + 1) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => Eu T p.1 p.2 z)
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
  obtain ⟨hGan, -, hEuG⟩ := e1Sol_sliceD hT hz
  set G : ℂ × ℂ → ℂ := fun x => T x.1 x.2 z with hG
  have hcD : ∀ x ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, Complex.cosh x ≠ 0 :=
    fun x hx => cosh_ne_zero_of_D hϱ₁ hκ₁h hx
  have hΩo : IsOpen ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := isOpen_D.prod (isOpen_strip σ)
  intro p hp
  have h1 : DifferentiableAt ℂ (fun y => partU G y) p :=
    ((hGan.fderiv p hp).differentiableAt).clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℂ (fun y : ℂ × ℂ => psi0 y.1 ^ 2) p :=
    ((hasDerivAt_psi0 (hcD p.1 hp.1)).differentiableAt.comp p differentiableAt_fst).pow 2
  have hne : psi0 p.1 ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero two_ne_zero (hcD p.1 hp.1))
  have hd : DifferentiableAt ℂ (fun y : ℂ × ℂ => partU G y * (psi0 y.1 ^ 2)⁻¹ - 1) p :=
    (h1.mul (h2.inv hne)).sub (differentiableAt_const _)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hΩo.mem_nhds hp] with y hy
  rw [hEuG y hy, div_eq_mul_inv]

/-- **Lipschitz continuity in the phase**: if `y ∈ D^loc ∪ D^out` and `|E^u(y, ϑ)| ≤ M` for all
`ϑ ∈ 𝕋_σ`, then `|E^u(y, ϑ) - E^u(y, ϑ')| ≤ (4M/(σ - σ'))|ϑ - ϑ'|` for `ϑ, ϑ' ∈ 𝕋_{σ'}`,
`0 ≤ σ' < σ`. -/
theorem Eu_phase_lip {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h σ' M : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 ≤ ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) {z : ℂ}
    (hz : ‖z‖ < R₀ + 1) (hσ' : σ' < σ) (hM : 0 ≤ M) {y : ℂ} (hy : y ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h)
    (hb : ∀ ϑ ∈ strip σ, ‖Eu T y ϑ z‖ ≤ M) :
    ∀ ϑ ∈ strip σ', ∀ ϑ' ∈ strip σ',
      ‖Eu T y ϑ z - Eu T y ϑ' z‖ ≤ 2 * M / ((σ - σ') / 2) * ‖ϑ - ϑ'‖ := by
  have hj := Eu_holo_joint hT hϱ₁ hκ₁h hz
  have hε : 0 < (σ - σ') / 2 := by linarith
  have hsub : ∀ x ∈ strip σ', closedBall x (2 * ((σ - σ') / 2)) ⊆ strip σ := by
    intro x hx w hw
    have hx' : |x.im| < σ' := hx
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := Complex.abs_im_le_norm (w - x)
    rw [Complex.sub_im] at h1
    have h2 := abs_sub_abs_le_abs_sub w.im x.im
    change |w.im| < σ
    linarith
  refine lipschitz_of_local_bound (F := fun ϑ => Eu T y ϑ z) hε hM (fun x hx => ?_)
    (fun x hx w hw => hb w (hsub x hx hw))
  have hmaps : MapsTo (fun ϑ : ℂ => ((y, ϑ) : ℂ × ℂ)) (closedBall x (2 * ((σ - σ') / 2)))
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := fun w hw => ⟨hy, hsub x hx hw⟩
  exact hj.comp ((differentiableOn_const y).prodMk differentiableOn_id) hmaps

/-- **Step A in the phase: holomorphy on `[-t_*, 0]`**. For a solution of (E1) with
`ϱ₂ = 2t_* + 1`, `κ ≥ 2κ₁`, a label `u₀ ∈ 𝒰^{1/8}_κ` and an open set `V ⊆ 𝕋_{σ'}`, `σ' < σ`, of
phases: a family of label trajectories `U_θ`, `θ ∈ V`, with `U_θ(0) = u₀` and
`|U_θ(t) - u₀ - t| ≤ d(t)/16` on `[-t_*, 0]` is holomorphic in `θ`. -/
theorem label_holo_phase_tube {g : TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS σ' : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁0 : 0 ≤ κ₁)
    (hκh : 0 < κ * h) (hκ2 : 2 * κ₁ ≤ κ) (hh : 0 < h) (htS0 : 0 ≤ tS) (hCE : 0 ≤ C_E)
    (hσ' : σ' < σ) {z : ℂ} (hz : ‖z‖ ≤ R₀) {u₀ : ℂ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    {V : Set ℂ} (hV : IsOpen V) (hVs : V ⊆ strip σ')
    {Uθ : ℂ → ℝ → ℂ} (hU0 : ∀ θ ∈ V, Uθ θ 0 = u₀)
    (hUd : ∀ θ ∈ V, ∀ t ∈ Icc (-tS) (0 : ℝ),
      HasDerivAt (Uθ θ) (1 + Eu T (Uθ θ t) (θ + t / h) z) t)
    (hUt : ∀ θ ∈ V, ∀ t ∈ Icc (-tS) (0 : ℝ), ‖Uθ θ t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 16) :
    ∀ t ∈ Icc (-tS) (0 : ℝ), DifferentiableOn ℂ (fun θ => Uθ θ t) V := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg hκ₁0 hh.le
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
  obtain ⟨hEd, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h hz1
  have hEj := Eu_holo_joint hT hϱ₁.le hκ₁h hz1
  have hstripV : ∀ ζ ∈ V, ∀ s : ℝ, ζ + (s : ℂ) / h ∈ strip σ' := by
    intro ζ hζ s
    have him : (ζ + (s : ℂ) / h).im = ζ.im := by simp [Complex.div_ofReal_im]
    change |(ζ + (s : ℂ) / h).im| < σ'
    rw [him]
    exact hVs hζ
  have hstrip : ∀ ζ ∈ V, ∀ s : ℝ, ζ + (s : ℂ) / h ∈ strip σ := by
    intro ζ hζ s
    have := hstripV ζ hζ s
    change |(ζ + (s : ℂ) / h).im| < σ
    have h' : |(ζ + (s : ℂ) / h).im| < σ' := this
    linarith
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hκ₁δ : κ₁ * h ≤ dltU u₀ / 2 := by
    have := hu₀.1
    nlinarith
  have hδ0 : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  -- the bound of the field near the line `u₀ + s`, for all phases
  obtain ⟨M₀, hM₀⟩ : ∃ x : ℝ, x = C₁ * R₀ * h / dltU u₀ := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  have hnear : ∀ s ∈ Icc (-tS) (0 : ℝ), ∀ y : ℂ, ‖y - (u₀ + s)‖ ≤ (dltU u₀ + |s|) / 8 →
      y ∈ Dout (2 * tS + 1) κ₁ h ∧ ∀ ϑ ∈ strip σ, ‖Eu T y ϑ z‖ ≤ M₀ := by
    intro s hs y hy
    have e : u₀ + (s : ℂ) + (y - (u₀ + s)) = y := by ring
    refine ⟨?_, fun ϑ hϑ => ?_⟩
    · have := lemma_5_1_step1 (ξ := y - (u₀ + s)) hu₀ hκh hκ₁δ hs.2 hs.1 hy
      rwa [e] at this
    · have h1 := lemma_5_1_item3_point' (ξ := y - (u₀ + s)) hT hu₀ hκh hκ₁δ hs.2
        hs.1 hy hϑ hz hCE hh.le
      rw [e, ← hC₁] at h1
      refine h1.trans ?_
      have hd0 : 0 < dltU u₀ + |s| := add_pos_of_pos_of_nonneg hδ0 (abs_nonneg s)
      have hd : dltU u₀ ≤ dltU u₀ + |s| := by linarith [abs_nonneg s]
      have hnum : C₁ * ‖z‖ * h ≤ C₁ * R₀ * h := by gcongr
      rw [hM₀]
      calc C₁ * ‖z‖ * h / (dltU u₀ + |s|) ≤ C₁ * R₀ * h / (dltU u₀ + |s|) :=
            div_le_div_of_nonneg_right hnum hd0.le
        _ ≤ C₁ * R₀ * h / dltU u₀ :=
            div_le_div_of_nonneg_left (by positivity) hδ0 hd
  -- the domain `D` around the line `u₀ + s`
  obtain ⟨D, hD⟩ : ∃ D : Set ℂ, D = ⋃ s ∈ Icc (-tS) (0 : ℝ),
      ball (u₀ + (s : ℂ)) ((dltU u₀ + |s|) / 8 - dltU u₀ / 64) := ⟨_, rfl⟩
  have hDo : IsOpen D := by
    rw [hD]
    exact isOpen_biUnion fun s _ => isOpen_ball
  have hDout : ∀ x ∈ D, ∀ y ∈ closedBall x (dltU u₀ / 64),
      y ∈ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h ∧ ∀ ϑ ∈ strip σ, ‖Eu T y ϑ z‖ ≤ M₀ := by
    intro x hx y hy
    rw [hD, mem_iUnion₂] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    rw [mem_ball, dist_eq_norm] at hxs
    rw [mem_closedBall, dist_eq_norm] at hy
    have hys : ‖y - (u₀ + s)‖ ≤ (dltU u₀ + |s|) / 8 :=
      calc ‖y - (u₀ + s)‖ = ‖(y - x) + (x - (u₀ + s))‖ := by
            rw [show y - (u₀ + s) = (y - x) + (x - (u₀ + s)) by ring]
        _ ≤ ‖y - x‖ + ‖x - (u₀ + s)‖ := norm_add_le _ _
        _ ≤ (dltU u₀ + |s|) / 8 := by linarith
    obtain ⟨h1, h2⟩ := hnear s hs y hys
    exact ⟨Or.inr h1, h2⟩
  have hDsub : D ⊆ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h := fun x hx =>
    (hDout x hx x (mem_closedBall_self (by positivity))).1
  have htube : ∀ θ ∈ V, ∀ τ ∈ Icc (0 : ℝ) tS, closedBall (Uθ θ (-τ)) (dltU u₀ / 64) ⊆ D := by
    intro θ hθ τ hτ y hy
    have hs : -τ ∈ Icc (-tS) (0 : ℝ) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have htb := hUt θ hθ (-τ) hs
    rw [mem_closedBall, dist_eq_norm] at hy
    have habs : |(-τ : ℝ)| = τ := by rw [abs_neg, abs_of_nonneg hτ.1]
    rw [habs] at htb
    rw [hD, mem_iUnion₂]
    refine ⟨-τ, hs, ?_⟩
    rw [mem_ball, dist_eq_norm, habs]
    calc ‖y - (u₀ + ((-τ : ℝ) : ℂ))‖
        = ‖(y - Uθ θ (-τ)) + (Uθ θ (-τ) - u₀ - ((-τ : ℝ) : ℂ))‖ := by
          rw [show y - (u₀ + ((-τ : ℝ) : ℂ))
            = (y - Uθ θ (-τ)) + (Uθ θ (-τ) - u₀ - ((-τ : ℝ) : ℂ)) by ring]
      _ ≤ ‖y - Uθ θ (-τ)‖ + ‖Uθ θ (-τ) - u₀ - ((-τ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < (dltU u₀ + τ) / 8 - dltU u₀ / 64 := by linarith [hτ.1]
  -- the field and its properties
  have hFc : ∀ ζ ∈ V, ContinuousOn (fun p : ℝ × ℂ =>
      -(1 + Eu T p.2 (ζ + ((-p.1 : ℝ) : ℂ) / h) z)) (Icc 0 tS ×ˢ D) := by
    intro ζ hζ
    have hcurve : Continuous fun p : ℝ × ℂ => ((p.2, ζ + ((-p.1 : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst.neg).div_const _))
    have hmaps : MapsTo (fun p : ℝ × ℂ => ((p.2, ζ + ((-p.1 : ℝ) : ℂ) / h) : ℂ × ℂ))
        (Icc 0 tS ×ˢ D) ((Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hDsub hp.2, hstrip ζ hζ (-p.1)⟩
    exact (continuousOn_const.add (hEc.comp hcurve.continuousOn hmaps)).neg
  have hFl : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D, ∀ w ∈ D,
      ‖-(1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z) - -(1 + Eu T w (ζ + ((-τ : ℝ) : ℂ) / h) z)‖
        ≤ 2 * M₀ / (dltU u₀ / 128) * ‖y - w‖ := by
    intro ζ hζ τ _ y hy w hw
    have e : -(1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z) - -(1 + Eu T w (ζ + ((-τ : ℝ) : ℂ) / h) z)
        = -(Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z - Eu T w (ζ + ((-τ : ℝ) : ℂ) / h) z) := by ring
    rw [e, norm_neg]
    refine lipschitz_of_local_bound (F := fun y => Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z)
      (ε := dltU u₀ / 128) (by positivity) hM₀0 (fun x hx => ?_) (fun x hx y hy => ?_) y hy w hw
    · refine (hEd _ (hstrip ζ hζ (-τ))).mono fun y hy => (hDout x hx y ?_).1
      rw [mem_closedBall] at hy ⊢
      linarith
    · refine (hDout x hx y ?_).2 _ (hstrip ζ hζ (-τ))
      rw [mem_closedBall] at hy ⊢
      linarith
  have hFM : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D,
      ‖-(1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z)‖ ≤ 1 + M₀ := by
    intro ζ hζ τ _ y hy
    rw [norm_neg]
    have h1 := (hDout y hy y (mem_closedBall_self (by positivity))).2 _ (hstrip ζ hζ (-τ))
    calc ‖1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z‖
        ≤ ‖(1 : ℂ)‖ + ‖Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z‖ := norm_add_le _ _
      _ ≤ 1 + M₀ := by rw [norm_one]; linarith
  have hFh : ∀ τ ∈ Icc (0 : ℝ) tS, DifferentiableOn ℂ
      (fun p : ℂ × ℂ => -(1 + Eu T p.2 (p.1 + ((-τ : ℝ) : ℂ) / h) z)) (V ×ˢ D) := by
    intro τ _
    have hmaps : MapsTo (fun p : ℂ × ℂ => ((p.2, p.1 + ((-τ : ℝ) : ℂ) / h) : ℂ × ℂ))
        (V ×ˢ D) ((Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hDsub hp.2, hstrip p.1 hp.1 (-τ)⟩
    have hcur : DifferentiableOn ℂ (fun p : ℂ × ℂ => ((p.2, p.1 + ((-τ : ℝ) : ℂ) / h) : ℂ × ℂ))
        (V ×ˢ D) :=
      (differentiable_snd.prodMk (differentiable_fst.add_const _)).differentiableOn
    exact ((hEj.comp hcur hmaps).const_add 1).neg
  obtain ⟨Lφ, hLφ⟩ : ∃ x : ℝ, x = 2 * M₀ / ((σ - σ') / 2) := ⟨_, rfl⟩
  have hLφ0 : 0 ≤ Lφ := by
    rw [hLφ]
    have : 0 < (σ - σ') / 2 := by linarith
    positivity
  have hFu : ∀ ζ₀ ∈ V, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀, ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D,
      ‖-(1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z) - -(1 + Eu T y (ζ₀ + ((-τ : ℝ) : ℂ) / h) z)‖
        ≤ ε := by
    intro ζ₀ hζ₀ ε hε
    have hr : 0 < ε / (Lφ + 1) := by positivity
    filter_upwards [hV.mem_nhds hζ₀, Metric.ball_mem_nhds ζ₀ hr] with ζ hζ hζb τ _ y hy
    rw [mem_ball, dist_eq_norm] at hζb
    have e : -(1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T y (ζ₀ + ((-τ : ℝ) : ℂ) / h) z)
        = -(Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z - Eu T y (ζ₀ + ((-τ : ℝ) : ℂ) / h) z) := by ring
    rw [e, norm_neg]
    obtain ⟨hyD, hyb⟩ := hDout y hy y (mem_closedBall_self (by positivity))
    have h1 := Eu_phase_lip hT hϱ₁.le hκ₁h hz1 hσ' hM₀0 hyD hyb _ (hstripV ζ hζ (-τ)) _
      (hstripV ζ₀ hζ₀ (-τ))
    rw [← hLφ, add_sub_add_right_eq_sub] at h1
    calc _ ≤ Lφ * ‖ζ - ζ₀‖ := h1
      _ ≤ Lφ * (ε / (Lφ + 1)) := by gcongr
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- the time reversal `τ = -t`
  have hA := ode_holomorphic_param (E := ℂ)
    (F := fun ζ τ y => -(1 + Eu T y (ζ + ((-τ : ℝ) : ℂ) / h) z))
    (x := fun θ τ => Uθ θ (-τ)) (x₀ := fun _ => u₀) (D := D) (U := V)
    (L := 2 * M₀ / (dltU u₀ / 128)) (M := 1 + M₀) (ρ := dltU u₀ / 64)
    htS0 hV hDo (by positivity) (by positivity) (differentiableOn_const u₀)
    (fun θ hθ => by simp [hU0 θ hθ])
    (fun θ hθ τ hτ => by
      have hd := (hUd θ hθ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).continuousAt
      exact (hd.comp continuous_neg.continuousAt).continuousWithinAt)
    (fun θ hθ τ hτ => by
      have h := (hUd θ hθ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).scomp τ
        (hasDerivAt_neg τ)
      rw [neg_one_smul] at h
      exact h)
    htube hFc hFl hFM hFh hFu
  intro t ht
  have h := hA (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using h

/-- **Step B in the phase: holomorphy for `t ≤ -t_*`**. For a solution of (E1), an open set
`V ⊆ 𝕋_{σ'}` of phases, `σ' < σ`, and label trajectories `U_θ` that stay in `Re U ≤ -ϱ₁ - 1` for
`t ≤ -t_*`, with `U_θ(-t_*)` holomorphic in `θ ∈ V`: then `U_θ(t)` is holomorphic in `θ ∈ V` for
every `t ≤ -t_*`. -/
theorem label_holo_phase_tail {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h tS σ' : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) (hh : 0 < h)
    (hCE : 0 ≤ C_E) (hσ' : σ' < σ) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {V : Set ℂ} (hV : IsOpen V) (hVs : V ⊆ strip σ') {Uθ : ℂ → ℝ → ℂ}
    (hUd : ∀ θ ∈ V, ∀ t ≤ -tS, HasDerivAt (Uθ θ) (1 + Eu T (Uθ θ t) (θ + t / h) z) t)
    (hUre : ∀ θ ∈ V, ∀ t ≤ -tS, (Uθ θ t).re ≤ -ϱ₁ - 1)
    (hUh : DifferentiableOn ℂ (fun θ => Uθ θ (-tS)) V) :
    ∀ t ≤ -tS, DifferentiableOn ℂ (fun θ => Uθ θ t) V := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
  obtain ⟨hEd, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h hz1
  have hEj := Eu_holo_joint hT hϱ₁.le hκ₁h hz1
  have hstripV : ∀ ζ ∈ V, ∀ s : ℝ, ζ + (s : ℂ) / h ∈ strip σ' := by
    intro ζ hζ s
    have him : (ζ + (s : ℂ) / h).im = ζ.im := by simp [Complex.div_ofReal_im]
    change |(ζ + (s : ℂ) / h).im| < σ'
    rw [him]
    exact hVs hζ
  have hstrip : ∀ ζ ∈ V, ∀ s : ℝ, ζ + (s : ℂ) / h ∈ strip σ := by
    intro ζ hζ s
    have h' : |(ζ + (s : ℂ) / h).im| < σ' := hstripV ζ hζ s
    change |(ζ + (s : ℂ) / h).im| < σ
    linarith
  obtain ⟨M₁, hM₁⟩ : ∃ x : ℝ, x = C_E * R₀ * h := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; positivity
  obtain ⟨H, hH⟩ : ∃ H : Set ℂ, H = {y : ℂ | y.re < -ϱ₁ - 1 / 2} := ⟨_, rfl⟩
  have hHo : IsOpen H := by
    rw [hH]
    exact isOpen_lt Complex.continuous_re continuous_const
  have hHnear : ∀ x ∈ H, ∀ y ∈ closedBall x (2 * (1 / 4 : ℝ)), y ∈ Dloc ϱ₁ := by
    intro x hx y hy
    rw [hH] at hx
    have hx' : x.re < -ϱ₁ - 1 / 2 := hx
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := Complex.re_le_norm (y - x)
    rw [Complex.sub_re] at h1
    change y.re < -ϱ₁
    linarith
  have hHbd : ∀ y ∈ Dloc ϱ₁, ∀ ϑ ∈ strip σ, ‖Eu T y ϑ z‖ ≤ M₁ := by
    intro y hy ϑ hϑ
    have hb := hT.bound_loc y hy ϑ hϑ z hz
    rw [hM₁]
    calc ‖Eu T y ϑ z‖ ≤ C_E * ‖z‖ * h := hb
      _ ≤ C_E * R₀ * h := by gcongr
  have hHsub : H ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := fun x hx =>
    Or.inl (hHnear x hx x (mem_closedBall_self (by norm_num)))
  intro t ht
  have hab : (0 : ℝ) ≤ -tS - t := by linarith
  have htube : ∀ θ ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t),
      closedBall (Uθ θ (-tS - τ)) (1 / 4) ⊆ H := by
    intro θ hθ τ hτ y hy
    have h1 := hUre θ hθ (-tS - τ) (by linarith [hτ.1])
    have h2 := Complex.re_le_norm (y - Uθ θ (-tS - τ))
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [Complex.sub_re] at h2
    rw [hH]
    change y.re < -ϱ₁ - 1 / 2
    linarith
  have hFc : ∀ ζ ∈ V, ContinuousOn (fun p : ℝ × ℂ =>
      -(1 + Eu T p.2 (ζ + ((-tS - p.1 : ℝ) : ℂ) / h) z)) (Icc 0 (-tS - t) ×ˢ H) := by
    intro ζ hζ
    have hcurve : Continuous fun p : ℝ × ℂ =>
        ((p.2, ζ + ((-tS - p.1 : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).div_const _))
    have hmaps : MapsTo (fun p : ℝ × ℂ => ((p.2, ζ + ((-tS - p.1 : ℝ) : ℂ) / h) : ℂ × ℂ))
        (Icc 0 (-tS - t) ×ˢ H) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hHsub hp.2, hstrip ζ hζ (-tS - p.1)⟩
    exact (continuousOn_const.add (hEc.comp hcurve.continuousOn hmaps)).neg
  have hFl : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H, ∀ w ∈ H,
      ‖-(1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T w (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)‖ ≤ 2 * M₁ / (1 / 4) * ‖y - w‖ := by
    intro ζ hζ τ _ y hy w hw
    have e : -(1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T w (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)
        = -(Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z
          - Eu T w (ζ + ((-tS - τ : ℝ) : ℂ) / h) z) := by ring
    rw [e, norm_neg]
    refine lipschitz_of_local_bound (F := fun y => Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)
      (ε := 1 / 4) (by norm_num) hM₁0 (fun x hx => ?_)
      (fun x hx y hy => hHbd y (hHnear x hx y hy) _ (hstrip ζ hζ (-tS - τ))) y hy w hw
    exact (hEd _ (hstrip ζ hζ (-tS - τ))).mono fun y hy => Or.inl (hHnear x hx y hy)
  have hFM : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H,
      ‖-(1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)‖ ≤ 1 + M₁ := by
    intro ζ hζ τ _ y hy
    rw [norm_neg]
    have h1 := hHbd y (hHnear y hy y (mem_closedBall_self (by norm_num))) _
      (hstrip ζ hζ (-tS - τ))
    calc ‖1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z‖
        ≤ ‖(1 : ℂ)‖ + ‖Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z‖ := norm_add_le _ _
      _ ≤ 1 + M₁ := by rw [norm_one]; linarith
  have hFh : ∀ τ ∈ Icc (0 : ℝ) (-tS - t), DifferentiableOn ℂ
      (fun p : ℂ × ℂ => -(1 + Eu T p.2 (p.1 + ((-tS - τ : ℝ) : ℂ) / h) z)) (V ×ˢ H) := by
    intro τ _
    have hmaps : MapsTo (fun p : ℂ × ℂ => ((p.2, p.1 + ((-tS - τ : ℝ) : ℂ) / h) : ℂ × ℂ))
        (V ×ˢ H) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hHsub hp.2, hstrip p.1 hp.1 (-tS - τ)⟩
    have hcur : DifferentiableOn ℂ
        (fun p : ℂ × ℂ => ((p.2, p.1 + ((-tS - τ : ℝ) : ℂ) / h) : ℂ × ℂ)) (V ×ˢ H) :=
      (differentiable_snd.prodMk (differentiable_fst.add_const _)).differentiableOn
    exact ((hEj.comp hcur hmaps).const_add 1).neg
  obtain ⟨Lφ, hLφ⟩ : ∃ x : ℝ, x = 2 * M₁ / ((σ - σ') / 2) := ⟨_, rfl⟩
  have hLφ0 : 0 ≤ Lφ := by
    rw [hLφ]
    have : 0 < (σ - σ') / 2 := by linarith
    positivity
  have hFu : ∀ ζ₀ ∈ V, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀, ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H,
      ‖-(1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T y (ζ₀ + ((-tS - τ : ℝ) : ℂ) / h) z)‖ ≤ ε := by
    intro ζ₀ hζ₀ ε hε
    have hr : 0 < ε / (Lφ + 1) := by positivity
    filter_upwards [hV.mem_nhds hζ₀, Metric.ball_mem_nhds ζ₀ hr] with ζ hζ hζb τ _ y hy
    rw [mem_ball, dist_eq_norm] at hζb
    have e : -(1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T y (ζ₀ + ((-tS - τ : ℝ) : ℂ) / h) z)
        = -(Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z
          - Eu T y (ζ₀ + ((-tS - τ : ℝ) : ℂ) / h) z) := by ring
    rw [e, norm_neg]
    have hyD : y ∈ Dloc ϱ₁ := hHnear y hy y (mem_closedBall_self (by norm_num))
    have h1 := Eu_phase_lip hT hϱ₁.le hκ₁h hz1 hσ' hM₁0 (Or.inl hyD) (hHbd y hyD) _
      (hstripV ζ hζ (-tS - τ)) _ (hstripV ζ₀ hζ₀ (-tS - τ))
    rw [← hLφ, add_sub_add_right_eq_sub] at h1
    calc _ ≤ Lφ * ‖ζ - ζ₀‖ := h1
      _ ≤ Lφ * (ε / (Lφ + 1)) := by gcongr
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hB := ode_holomorphic_param (E := ℂ)
    (F := fun ζ τ y => -(1 + Eu T y (ζ + ((-tS - τ : ℝ) : ℂ) / h) z))
    (x := fun θ τ => Uθ θ (-tS - τ)) (x₀ := fun θ => Uθ θ (-tS)) (D := H) (U := V)
    (L := 2 * M₁ / (1 / 4)) (M := 1 + M₁) (ρ := 1 / 4)
    hab hV hHo (by norm_num) (by positivity) hUh (fun θ _ => by simp)
    (fun θ hθ τ hτ => by
      have hd := (hUd θ hθ (-tS - τ) (by linarith [hτ.1])).continuousAt
      exact (hd.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt)
    (fun θ hθ τ hτ => by
      have h := (hUd θ hθ (-tS - τ) (by linarith [hτ.1])).scomp τ
        ((hasDerivAt_id' τ).const_sub (-tS))
      rw [neg_one_smul] at h
      exact h)
    htube hFc hFl hFM hFh hFu
  have h := hB (-tS - t) ⟨hab, le_rfl⟩
  simpa only [sub_sub_cancel] using h

/-- **The background label trajectory is holomorphic in the phase**: for `R₀ > 0`, a profile `g`
with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `κ_*` and `h₃ > 0` such that for
`κ ≥ κ_*`, `0 < h < h₃`, a label `u₀ ∈ 𝒰^{1/8}_κ` and `|z| ≤ R₀` there is a family `U_θ`,
`θ ∈ 𝕋_σ`, of label trajectories of `TSol` with `U_θ(0) = u₀` and the properties of
`label_traj_gen_TSol`, such that `θ ↦ U_θ(t)` is holomorphic on `𝕋_σ` for every `t ≤ 0`. -/
theorem label_traj_holo_phase_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uθ : ℂ → ℝ → ℂ, (∀ θ ∈ strip σ, Uθ θ 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (Uθ θ) (1 + Eu (TSol g h) (Uθ θ t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (Uθ θ t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (Uθ θ t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖Uθ θ t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
        ∀ t ≤ 0, DifferentiableOn ℂ (fun θ => Uθ θ t) (strip σ) := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  obtain ⟨κS₀, h₀, hh₀, htr⟩ := label_traj_gen_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  refine ⟨max κS₀ (2 * κ₁), min h₀ h₁, lt_min hh₀ hh₁, ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ z hz
  have hκ0 : κS₀ ≤ κ := (le_max_left _ _).trans hκ
  have hκ2 : 2 * κ₁ ≤ κ := (le_max_right _ _).trans hκ
  have hlt₀ : h < h₀ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt (min_le_right _ _)
  have hT := hsol h hh hlt₁
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκ₁0 : 0 ≤ κ₁ := by linarith
  -- the family
  have hex : ∀ θ : ℂ, ∃ U : ℝ → ℂ, θ ∈ strip σ → (U 0 = u₀ ∧
      (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
      (∀ t ∈ Icc (-tS) 0, ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
      (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
      ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) := by
    intro θ
    by_cases hθ : θ ∈ strip σ
    · obtain ⟨U, hU⟩ := htr κ hκ0 h hh hlt₀ u₀ hu₀ θ hθ z hz
      exact ⟨U, fun _ => hU⟩
    · exact ⟨fun _ => u₀, fun h' => absurd h' hθ⟩
  choose Uθ hUθ using hex
  refine ⟨Uθ, hUθ, ?_⟩
  -- holomorphy near a phase `θ₁`, on the smaller strip `𝕋_{σ'}`
  suffices hloc : ∀ θ₁ ∈ strip σ, ∃ σ' : ℝ, σ' < σ ∧ θ₁ ∈ strip σ' ∧ ∀ t ≤ 0,
      DifferentiableOn ℂ (fun θ => Uθ θ t) (strip σ') by
    intro t ht θ₁ hθ₁
    obtain ⟨σ', -, hθ₁', hd⟩ := hloc θ₁ hθ₁
    exact ((hd t ht).differentiableAt ((isOpen_strip σ').mem_nhds hθ₁')).differentiableWithinAt
  intro θ₁ hθ₁
  have hθ₁' : |θ₁.im| < σ := hθ₁
  refine ⟨(|θ₁.im| + σ) / 2, by linarith, ?_, ?_⟩
  · change |θ₁.im| < (|θ₁.im| + σ) / 2
    linarith
  have hσ' : (|θ₁.im| + σ) / 2 < σ := by linarith
  have hVs : strip ((|θ₁.im| + σ) / 2) ⊆ strip σ := fun θ hθ => by
    have h' : |θ.im| < (|θ₁.im| + σ) / 2 := hθ
    change |θ.im| < σ
    linarith
  have hAt := label_holo_phase_tube hT hϱ₁ hκ₁0 hκh hκ2 hh htS0 hCE.le hσ' hz hu₀
    (isOpen_strip _) subset_rfl (fun θ hθ => (hUθ θ (hVs hθ)).1)
    (fun θ hθ t ht => (hUθ θ (hVs hθ)).2.1 t ht.2)
    (fun θ hθ t ht => ((hUθ θ (hVs hθ)).2.2.2.2 t ht).trans (min_le_left _ _))
  have hBt := label_holo_phase_tail hT hϱ₁ (mul_nonneg hκ₁0 hh.le) hh hCE.le hσ' hz
    (isOpen_strip _) subset_rfl (fun θ hθ t ht => (hUθ θ (hVs hθ)).2.1 t (by linarith))
    (fun θ hθ t ht => by linarith [(hUθ θ (hVs hθ)).2.2.2.1 t ht])
    (hAt (-tS) ⟨le_rfl, by linarith⟩)
  intro t ht
  rcases le_or_gt (-tS) t with h1 | h1
  · exact hAt t ⟨h1, ht⟩
  · exact hBt t h1.le

end Separatrix.Dynamics
