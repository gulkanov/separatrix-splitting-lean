module

public import Separatrix.Dynamics.LabelHoloPhase

/-!
# The background label trajectory is holomorphic in the amplitude `z`

The amplitude `z` of the background `z g(θ)` enters the label trajectory
`U' = 1 + E^u(U, θ + t/h; z)`, `U(0) = u₀`, through the solution `T(u, θ, z)` of (E1), which is
analytic in `(u, θ, z)`. Here the trajectory is shown to be holomorphic in `z`, `|z| < R₀`, for a
fixed label `u₀ ∈ 𝒰^{1/8}_κ` and phase `θ ∈ 𝕋_σ`, for every `t ≤ 0`.

* `deriv_slice_eq_fderiv`: `∂_u T(y, φ, z)` is the derivative of the function of three variables
  in the direction `(1, 0, 0)`.
* `Eu_holo_z`: `(z, u) ↦ E^u(u, φ; z)` is holomorphic on `B(0, R₀ + 1) × (D^loc ∪ D^out)`.
* `Eu_z_lip`: Cauchy's estimate in `z`: `z ↦ E^u(y, φ; z)` is Lipschitz on `B(0, R')`, `R' < R₀`.
* `label_holo_z_tube`, `label_holo_z_tail`: Steps A and B in `z` (`ode_holomorphic_param`).
* `label_traj_holo_z_TSol`: **the background label trajectory is holomorphic in `z ∈ B(0, R₀)`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- `∂_u T(y, φ, z)` is the derivative of `(u, θ, z) ↦ T(u, θ, z)` in the direction `(1, 0, 0)`. -/
theorem deriv_slice_eq_fderiv {T : ℂ → ℂ → ℂ → ℂ} {Ω : Set (ℂ × ℂ × ℂ)}
    (hT : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) Ω) {y φ z : ℂ}
    (hp : ((y, φ, z) : ℂ × ℂ × ℂ) ∈ Ω) :
    deriv (fun u' => T u' φ z) y = fderiv ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (y, φ, z)
      ((1 : ℂ), (0 : ℂ), (0 : ℂ)) := by
  have hd : HasFDerivAt (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
      (fderiv ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (y, φ, z)) (y, φ, z) :=
    (hT _ hp).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun u' : ℂ => ((u', φ, z) : ℂ × ℂ × ℂ)) ((1 : ℂ), (0 : ℂ), (0 : ℂ)) y :=
    (hasDerivAt_id y).prodMk ((hasDerivAt_const y φ).prodMk (hasDerivAt_const y z))
  have h := hd.comp_hasDerivAt y hc
  exact h.deriv

/-- For a solution of (E1) the field `(z, u) ↦ E^u(u, φ; z)` is holomorphic on
`B(0, R₀ + 1) × (D^loc ∪ D^out)` for every `φ ∈ 𝕋_σ`. -/
theorem Eu_holo_z {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 ≤ ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) {φ : ℂ}
    (hφ : φ ∈ strip σ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => Eu T p.2 φ p.1)
      (ball (0 : ℂ) (R₀ + 1) ×ˢ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h)) := by
  have hcD : ∀ x ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, Complex.cosh x ≠ 0 :=
    fun x hx => cosh_ne_zero_of_D hϱ₁ hκ₁h hx
  intro p hp
  have hmem : ((p.2, φ, p.1) : ℂ × ℂ × ℂ) ∈
      (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1) := ⟨hp.2, hφ, hp.1⟩
  have hcur : DifferentiableAt ℂ (fun q : ℂ × ℂ => ((q.2, φ, q.1) : ℂ × ℂ × ℂ)) p := by
    fun_prop
  have h1' := ((hT.analytic.fderiv _ hmem).differentiableAt.comp p hcur).clm_apply
    (differentiableAt_const ((1 : ℂ), (0 : ℂ), (0 : ℂ)))
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      fderiv ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (q.2, φ, q.1)
        ((1 : ℂ), (0 : ℂ), (0 : ℂ))) p := h1'
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => psi0 q.2 ^ 2) p :=
    ((hasDerivAt_psi0 (hcD p.2 hp.2)).differentiableAt.comp p differentiableAt_snd).pow 2
  have hne : psi0 p.2 ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero two_ne_zero (hcD p.2 hp.2))
  have hd : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      fderiv ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (q.2, φ, q.1)
        ((1 : ℂ), (0 : ℂ), (0 : ℂ)) * (psi0 q.2 ^ 2)⁻¹ - 1) p :=
    (h1.mul (h2.inv hne)).sub (differentiableAt_const _)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_ball.prod isOpen_D).mem_nhds hp] with q hq
  have hq' : ((q.2, φ, q.1) : ℂ × ℂ × ℂ) ∈
      (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1) := ⟨hq.2, hφ, hq.1⟩
  unfold Eu
  rw [deriv_slice_eq_fderiv hT.analytic hq', div_eq_mul_inv]

/-- **Lipschitz continuity in `z`**: if `y ∈ D^loc ∪ D^out`, `φ ∈ 𝕋_σ` and `|E^u(y, φ; ζ)| ≤ M` for
`|ζ| ≤ R₀`, then `z ↦ E^u(y, φ; z)` is `4M/(R₀ - R')`-Lipschitz on `B(0, R')`, `R' < R₀`. -/
theorem Eu_z_lip {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h R' M : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 ≤ ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) (hR' : R' < R₀)
    (hM : 0 ≤ M) {y φ : ℂ} (hy : y ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hφ : φ ∈ strip σ)
    (hb : ∀ ζ : ℂ, ‖ζ‖ ≤ R₀ → ‖Eu T y φ ζ‖ ≤ M) :
    ∀ ζ ∈ ball (0 : ℂ) R', ∀ ζ' ∈ ball (0 : ℂ) R',
      ‖Eu T y φ ζ - Eu T y φ ζ'‖ ≤ 2 * M / ((R₀ - R') / 2) * ‖ζ - ζ'‖ := by
  have hj := Eu_holo_z hT hϱ₁ hκ₁h hφ
  have hε : 0 < (R₀ - R') / 2 := by linarith
  have hsub : ∀ x ∈ ball (0 : ℂ) R', ∀ w ∈ closedBall x (2 * ((R₀ - R') / 2)), ‖w‖ ≤ R₀ := by
    intro x hx w hw
    rw [mem_ball, dist_zero_right] at hx
    rw [mem_closedBall, dist_eq_norm] at hw
    have := norm_le_insert' w x
    linarith
  refine lipschitz_of_local_bound (F := fun ζ => Eu T y φ ζ) hε hM (fun x hx => ?_)
    (fun x hx w hw => hb w (hsub x hx w hw))
  have hmaps : MapsTo (fun ζ : ℂ => ((ζ, y) : ℂ × ℂ)) (closedBall x (2 * ((R₀ - R') / 2)))
      (ball (0 : ℂ) (R₀ + 1) ×ˢ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h)) := by
    intro w hw
    refine ⟨?_, hy⟩
    have := hsub x hx w hw
    rw [mem_ball, dist_zero_right]
    linarith
  exact hj.comp (differentiableOn_id.prodMk (differentiableOn_const y)) hmaps

/-- **Step A in `z`: holomorphy on `[-t_*, 0]`**. For a solution of (E1) with `ϱ₂ = 2t_* + 1`,
`κ ≥ 2κ₁`, a label `u₀ ∈ 𝒰^{1/8}_κ`, a phase `θ ∈ 𝕋_σ` and an open set `V ⊆ B(0, R')`,
`R' < R₀`, of amplitudes: a family of label trajectories `U_z`, `z ∈ V`, with `U_z(0) = u₀` and
`|U_z(t) - u₀ - t| ≤ d(t)/16` on `[-t_*, 0]` is holomorphic in `z`. -/
theorem label_holo_z_tube {g : TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS R' : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁0 : 0 ≤ κ₁)
    (hκh : 0 < κ * h) (hκ2 : 2 * κ₁ ≤ κ) (hh : 0 < h) (htS0 : 0 ≤ tS) (hCE : 0 ≤ C_E)
    (hR₀ : 0 < R₀) (hR' : R' < R₀) {θ : ℂ} (hθ : θ ∈ strip σ) {u₀ : ℂ}
    (hu₀ : u₀ ∈ Uset (1 / 8) κ h) {V : Set ℂ} (hV : IsOpen V) (hVs : V ⊆ ball (0 : ℂ) R')
    {Uz : ℂ → ℝ → ℂ} (hU0 : ∀ ζ ∈ V, Uz ζ 0 = u₀)
    (hUd : ∀ ζ ∈ V, ∀ t ∈ Icc (-tS) (0 : ℝ),
      HasDerivAt (Uz ζ) (1 + Eu T (Uz ζ t) (θ + t / h) ζ) t)
    (hUt : ∀ ζ ∈ V, ∀ t ∈ Icc (-tS) (0 : ℝ), ‖Uz ζ t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 16) :
    ∀ t ∈ Icc (-tS) (0 : ℝ), DifferentiableOn ℂ (fun ζ => Uz ζ t) V := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg hκ₁0 hh.le
  have hVn : ∀ ζ ∈ V, ‖ζ‖ < R₀ := by
    intro ζ hζ
    have := hVs hζ
    rw [mem_ball, dist_zero_right] at this
    linarith
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hκ₁δ : κ₁ * h ≤ dltU u₀ / 2 := by
    have := hu₀.1
    nlinarith
  have hδ0 : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  -- the bound of the field near the line `u₀ + s`, for all phases and amplitudes
  obtain ⟨M₀, hM₀⟩ : ∃ x : ℝ, x = C₁ * R₀ * h / dltU u₀ := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  have hnear : ∀ s ∈ Icc (-tS) (0 : ℝ), ∀ y : ℂ, ‖y - (u₀ + s)‖ ≤ (dltU u₀ + |s|) / 8 →
      y ∈ Dout (2 * tS + 1) κ₁ h ∧
        ∀ ϑ ∈ strip σ, ∀ ζ : ℂ, ‖ζ‖ ≤ R₀ → ‖Eu T y ϑ ζ‖ ≤ M₀ := by
    intro s hs y hy
    have e : u₀ + (s : ℂ) + (y - (u₀ + s)) = y := by ring
    refine ⟨?_, fun ϑ hϑ ζ hζ => ?_⟩
    · have := lemma_5_1_step1 (ξ := y - (u₀ + s)) hu₀ hκh hκ₁δ hs.2 hs.1 hy
      rwa [e] at this
    · have h1 := lemma_5_1_item3_point' (ξ := y - (u₀ + s)) hT hu₀ hκh hκ₁δ hs.2
        hs.1 hy hϑ hζ hCE hh.le
      rw [e, ← hC₁] at h1
      refine h1.trans ?_
      have hd0 : 0 < dltU u₀ + |s| := add_pos_of_pos_of_nonneg hδ0 (abs_nonneg s)
      have hd : dltU u₀ ≤ dltU u₀ + |s| := by linarith [abs_nonneg s]
      have hnum : C₁ * ‖ζ‖ * h ≤ C₁ * R₀ * h := by gcongr
      rw [hM₀]
      calc C₁ * ‖ζ‖ * h / (dltU u₀ + |s|) ≤ C₁ * R₀ * h / (dltU u₀ + |s|) :=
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
      y ∈ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h ∧
        ∀ ϑ ∈ strip σ, ∀ ζ : ℂ, ‖ζ‖ ≤ R₀ → ‖Eu T y ϑ ζ‖ ≤ M₀ := by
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
  have htube : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) tS, closedBall (Uz ζ (-τ)) (dltU u₀ / 64) ⊆ D := by
    intro ζ hζ τ hτ y hy
    have hs : -τ ∈ Icc (-tS) (0 : ℝ) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have htb := hUt ζ hζ (-τ) hs
    rw [mem_closedBall, dist_eq_norm] at hy
    have habs : |(-τ : ℝ)| = τ := by rw [abs_neg, abs_of_nonneg hτ.1]
    rw [habs] at htb
    rw [hD, mem_iUnion₂]
    refine ⟨-τ, hs, ?_⟩
    rw [mem_ball, dist_eq_norm, habs]
    calc ‖y - (u₀ + ((-τ : ℝ) : ℂ))‖
        = ‖(y - Uz ζ (-τ)) + (Uz ζ (-τ) - u₀ - ((-τ : ℝ) : ℂ))‖ := by
          rw [show y - (u₀ + ((-τ : ℝ) : ℂ))
            = (y - Uz ζ (-τ)) + (Uz ζ (-τ) - u₀ - ((-τ : ℝ) : ℂ)) by ring]
      _ ≤ ‖y - Uz ζ (-τ)‖ + ‖Uz ζ (-τ) - u₀ - ((-τ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < (dltU u₀ + τ) / 8 - dltU u₀ / 64 := by linarith [hτ.1]
  -- the field and its properties
  have hFc : ∀ ζ ∈ V, ContinuousOn (fun p : ℝ × ℂ =>
      -(1 + Eu T p.2 (θ + ((-p.1 : ℝ) : ℂ) / h) ζ)) (Icc 0 tS ×ˢ D) := by
    intro ζ hζ
    obtain ⟨-, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h (show ‖ζ‖ < R₀ + 1 by linarith [hVn ζ hζ])
    have hcurve : Continuous fun p : ℝ × ℂ => ((p.2, θ + ((-p.1 : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst.neg).div_const _))
    have hmaps : MapsTo (fun p : ℝ × ℂ => ((p.2, θ + ((-p.1 : ℝ) : ℂ) / h) : ℂ × ℂ))
        (Icc 0 tS ×ˢ D) ((Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hDsub hp.2, hstrip (-p.1)⟩
    exact (continuousOn_const.add (hEc.comp hcurve.continuousOn hmaps)).neg
  have hFl : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D, ∀ w ∈ D,
      ‖-(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ) - -(1 + Eu T w (θ + ((-τ : ℝ) : ℂ) / h) ζ)‖
        ≤ 2 * M₀ / (dltU u₀ / 128) * ‖y - w‖ := by
    intro ζ hζ τ _ y hy w hw
    obtain ⟨hEd, -⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h (show ‖ζ‖ < R₀ + 1 by linarith [hVn ζ hζ])
    have e : -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ) - -(1 + Eu T w (θ + ((-τ : ℝ) : ℂ) / h) ζ)
        = -(Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ - Eu T w (θ + ((-τ : ℝ) : ℂ) / h) ζ) := by ring
    rw [e, norm_neg]
    refine lipschitz_of_local_bound (F := fun y => Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ)
      (ε := dltU u₀ / 128) (by positivity) hM₀0 (fun x hx => ?_) (fun x hx y hy => ?_) y hy w hw
    · refine (hEd _ (hstrip (-τ))).mono fun y hy => (hDout x hx y ?_).1
      rw [mem_closedBall] at hy ⊢
      linarith
    · refine (hDout x hx y ?_).2 _ (hstrip (-τ)) ζ (hVn ζ hζ).le
      rw [mem_closedBall] at hy ⊢
      linarith
  have hFM : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D,
      ‖-(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ)‖ ≤ 1 + M₀ := by
    intro ζ hζ τ _ y hy
    rw [norm_neg]
    have h1 := (hDout y hy y (mem_closedBall_self (by positivity))).2 _ (hstrip (-τ)) ζ
      (hVn ζ hζ).le
    calc ‖1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ‖
        ≤ ‖(1 : ℂ)‖ + ‖Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ‖ := norm_add_le _ _
      _ ≤ 1 + M₀ := by rw [norm_one]; linarith
  have hFh : ∀ τ ∈ Icc (0 : ℝ) tS, DifferentiableOn ℂ
      (fun p : ℂ × ℂ => -(1 + Eu T p.2 (θ + ((-τ : ℝ) : ℂ) / h) p.1)) (V ×ˢ D) := by
    intro τ _
    have hsub : V ×ˢ D ⊆ ball (0 : ℂ) (R₀ + 1) ×ˢ (Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) := by
      intro p hp
      refine ⟨?_, hDsub hp.2⟩
      rw [mem_ball, dist_zero_right]
      linarith [hVn p.1 hp.1]
    exact (((Eu_holo_z hT hϱ₁.le hκ₁h (hstrip (-τ))).mono hsub).const_add 1).neg
  obtain ⟨Lz, hLz⟩ : ∃ x : ℝ, x = 2 * M₀ / ((R₀ - R') / 2) := ⟨_, rfl⟩
  have hLz0 : 0 ≤ Lz := by
    rw [hLz]
    have : 0 < (R₀ - R') / 2 := by linarith
    positivity
  have hFu : ∀ ζ₀ ∈ V, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀, ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D,
      ‖-(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ) - -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ₀)‖
        ≤ ε := by
    intro ζ₀ hζ₀ ε hε
    have hr : 0 < ε / (Lz + 1) := by positivity
    filter_upwards [hV.mem_nhds hζ₀, Metric.ball_mem_nhds ζ₀ hr] with ζ hζ hζb τ _ y hy
    rw [mem_ball, dist_eq_norm] at hζb
    have e : -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ)
        - -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ₀)
        = -(Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ - Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ₀) := by ring
    rw [e, norm_neg]
    obtain ⟨hyD, hyb⟩ := hDout y hy y (mem_closedBall_self (by positivity))
    have h1 := Eu_z_lip hT hϱ₁.le hκ₁h hR' hM₀0 hyD (hstrip (-τ)) (hyb _ (hstrip (-τ)))
      ζ (hVs hζ) ζ₀ (hVs hζ₀)
    rw [← hLz] at h1
    calc _ ≤ Lz * ‖ζ - ζ₀‖ := h1
      _ ≤ Lz * (ε / (Lz + 1)) := by gcongr
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- the time reversal `τ = -t`
  have hA := ode_holomorphic_param (E := ℂ)
    (F := fun ζ τ y => -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) ζ))
    (x := fun ζ τ => Uz ζ (-τ)) (x₀ := fun _ => u₀) (D := D) (U := V)
    (L := 2 * M₀ / (dltU u₀ / 128)) (M := 1 + M₀) (ρ := dltU u₀ / 64)
    htS0 hV hDo (by positivity) (by positivity) (differentiableOn_const u₀)
    (fun ζ hζ => by simp [hU0 ζ hζ])
    (fun ζ hζ τ hτ => by
      have hd := (hUd ζ hζ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).continuousAt
      exact (hd.comp continuous_neg.continuousAt).continuousWithinAt)
    (fun ζ hζ τ hτ => by
      have h := (hUd ζ hζ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).scomp τ
        (hasDerivAt_neg τ)
      rw [neg_one_smul] at h
      exact h)
    htube hFc hFl hFM hFh hFu
  intro t ht
  have h := hA (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using h

/-- **Step B in `z`: holomorphy for `t ≤ -t_*`**. For a solution of (E1), a phase `θ ∈ 𝕋_σ`, an
open set `V ⊆ B(0, R')`, `R' < R₀`, of amplitudes, and label trajectories `U_z` that stay in
`Re U ≤ -ϱ₁ - 1` for `t ≤ -t_*`, with `U_z(-t_*)` holomorphic in `z ∈ V`: then `U_z(t)` is
holomorphic in `z ∈ V` for every `t ≤ -t_*`. -/
theorem label_holo_z_tail {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h tS R' : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) (hh : 0 < h)
    (hCE : 0 ≤ C_E) (hR₀ : 0 < R₀) (hR' : R' < R₀) {θ : ℂ} (hθ : θ ∈ strip σ)
    {V : Set ℂ} (hV : IsOpen V) (hVs : V ⊆ ball (0 : ℂ) R') {Uz : ℂ → ℝ → ℂ}
    (hUd : ∀ ζ ∈ V, ∀ t ≤ -tS, HasDerivAt (Uz ζ) (1 + Eu T (Uz ζ t) (θ + t / h) ζ) t)
    (hUre : ∀ ζ ∈ V, ∀ t ≤ -tS, (Uz ζ t).re ≤ -ϱ₁ - 1)
    (hUh : DifferentiableOn ℂ (fun ζ => Uz ζ (-tS)) V) :
    ∀ t ≤ -tS, DifferentiableOn ℂ (fun ζ => Uz ζ t) V := by
  have hVn : ∀ ζ ∈ V, ‖ζ‖ < R₀ := by
    intro ζ hζ
    have := hVs hζ
    rw [mem_ball, dist_zero_right] at this
    linarith
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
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
  have hHbd : ∀ y ∈ Dloc ϱ₁, ∀ ϑ ∈ strip σ, ∀ ζ : ℂ, ‖ζ‖ ≤ R₀ → ‖Eu T y ϑ ζ‖ ≤ M₁ := by
    intro y hy ϑ hϑ ζ hζ
    have hb := hT.bound_loc y hy ϑ hϑ ζ hζ
    rw [hM₁]
    calc ‖Eu T y ϑ ζ‖ ≤ C_E * ‖ζ‖ * h := hb
      _ ≤ C_E * R₀ * h := by gcongr
  have hHsub : H ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := fun x hx =>
    Or.inl (hHnear x hx x (mem_closedBall_self (by norm_num)))
  intro t ht
  have hab : (0 : ℝ) ≤ -tS - t := by linarith
  have htube : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t),
      closedBall (Uz ζ (-tS - τ)) (1 / 4) ⊆ H := by
    intro ζ hζ τ hτ y hy
    have h1 := hUre ζ hζ (-tS - τ) (by linarith [hτ.1])
    have h2 := Complex.re_le_norm (y - Uz ζ (-tS - τ))
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [Complex.sub_re] at h2
    rw [hH]
    change y.re < -ϱ₁ - 1 / 2
    linarith
  have hFc : ∀ ζ ∈ V, ContinuousOn (fun p : ℝ × ℂ =>
      -(1 + Eu T p.2 (θ + ((-tS - p.1 : ℝ) : ℂ) / h) ζ)) (Icc 0 (-tS - t) ×ˢ H) := by
    intro ζ hζ
    obtain ⟨-, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h (show ‖ζ‖ < R₀ + 1 by linarith [hVn ζ hζ])
    have hcurve : Continuous fun p : ℝ × ℂ =>
        ((p.2, θ + ((-tS - p.1 : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).div_const _))
    have hmaps : MapsTo (fun p : ℝ × ℂ => ((p.2, θ + ((-tS - p.1 : ℝ) : ℂ) / h) : ℂ × ℂ))
        (Icc 0 (-tS - t) ×ˢ H) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hHsub hp.2, hstrip (-tS - p.1)⟩
    exact (continuousOn_const.add (hEc.comp hcurve.continuousOn hmaps)).neg
  have hFl : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H, ∀ w ∈ H,
      ‖-(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)
        - -(1 + Eu T w (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)‖ ≤ 2 * M₁ / (1 / 4) * ‖y - w‖ := by
    intro ζ hζ τ _ y hy w hw
    obtain ⟨hEd, -⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h (show ‖ζ‖ < R₀ + 1 by linarith [hVn ζ hζ])
    have e : -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)
        - -(1 + Eu T w (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)
        = -(Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ
          - Eu T w (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ) := by ring
    rw [e, norm_neg]
    refine lipschitz_of_local_bound (F := fun y => Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)
      (ε := 1 / 4) (by norm_num) hM₁0 (fun x hx => ?_)
      (fun x hx y hy => hHbd y (hHnear x hx y hy) _ (hstrip (-tS - τ)) ζ (hVn ζ hζ).le)
      y hy w hw
    exact (hEd _ (hstrip (-tS - τ))).mono fun y hy => Or.inl (hHnear x hx y hy)
  have hFM : ∀ ζ ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H,
      ‖-(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)‖ ≤ 1 + M₁ := by
    intro ζ hζ τ _ y hy
    rw [norm_neg]
    have h1 := hHbd y (hHnear y hy y (mem_closedBall_self (by norm_num))) _
      (hstrip (-tS - τ)) ζ (hVn ζ hζ).le
    calc ‖1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ‖
        ≤ ‖(1 : ℂ)‖ + ‖Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ‖ := norm_add_le _ _
      _ ≤ 1 + M₁ := by rw [norm_one]; linarith
  have hFh : ∀ τ ∈ Icc (0 : ℝ) (-tS - t), DifferentiableOn ℂ
      (fun p : ℂ × ℂ => -(1 + Eu T p.2 (θ + ((-tS - τ : ℝ) : ℂ) / h) p.1)) (V ×ˢ H) := by
    intro τ _
    have hsub : V ×ˢ H ⊆ ball (0 : ℂ) (R₀ + 1) ×ˢ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) := by
      intro p hp
      refine ⟨?_, hHsub hp.2⟩
      rw [mem_ball, dist_zero_right]
      linarith [hVn p.1 hp.1]
    exact (((Eu_holo_z hT hϱ₁.le hκ₁h (hstrip (-tS - τ))).mono hsub).const_add 1).neg
  obtain ⟨Lz, hLz⟩ : ∃ x : ℝ, x = 2 * M₁ / ((R₀ - R') / 2) := ⟨_, rfl⟩
  have hLz0 : 0 ≤ Lz := by
    rw [hLz]
    have : 0 < (R₀ - R') / 2 := by linarith
    positivity
  have hFu : ∀ ζ₀ ∈ V, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀, ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H,
      ‖-(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)
        - -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ₀)‖ ≤ ε := by
    intro ζ₀ hζ₀ ε hε
    have hr : 0 < ε / (Lz + 1) := by positivity
    filter_upwards [hV.mem_nhds hζ₀, Metric.ball_mem_nhds ζ₀ hr] with ζ hζ hζb τ _ y hy
    rw [mem_ball, dist_eq_norm] at hζb
    have e : -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ)
        - -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ₀)
        = -(Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ
          - Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ₀) := by ring
    rw [e, norm_neg]
    have hyD : y ∈ Dloc ϱ₁ := hHnear y hy y (mem_closedBall_self (by norm_num))
    have h1 := Eu_z_lip hT hϱ₁.le hκ₁h hR' hM₁0 (Or.inl hyD) (hstrip (-tS - τ))
      (hHbd y hyD _ (hstrip (-tS - τ))) ζ (hVs hζ) ζ₀ (hVs hζ₀)
    rw [← hLz] at h1
    calc _ ≤ Lz * ‖ζ - ζ₀‖ := h1
      _ ≤ Lz * (ε / (Lz + 1)) := by gcongr
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hB := ode_holomorphic_param (E := ℂ)
    (F := fun ζ τ y => -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) ζ))
    (x := fun ζ τ => Uz ζ (-tS - τ)) (x₀ := fun ζ => Uz ζ (-tS)) (D := H) (U := V)
    (L := 2 * M₁ / (1 / 4)) (M := 1 + M₁) (ρ := 1 / 4)
    hab hV hHo (by norm_num) (by positivity) hUh (fun ζ _ => by simp)
    (fun ζ hζ τ hτ => by
      have hd := (hUd ζ hζ (-tS - τ) (by linarith [hτ.1])).continuousAt
      exact (hd.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt)
    (fun ζ hζ τ hτ => by
      have h := (hUd ζ hζ (-tS - τ) (by linarith [hτ.1])).scomp τ
        ((hasDerivAt_id' τ).const_sub (-tS))
      rw [neg_one_smul] at h
      exact h)
    htube hFc hFl hFM hFh hFu
  have h := hB (-tS - t) ⟨hab, le_rfl⟩
  simpa only [sub_sub_cancel] using h

/-- **The background label trajectory is holomorphic in the amplitude**: for `R₀ > 0`, a profile
`g` with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `κ_*` and `h₃ > 0` such that for
`κ ≥ κ_*`, `0 < h < h₃`, a label `u₀ ∈ 𝒰^{1/8}_κ` and a phase `θ ∈ 𝕋_σ` there is a family `U_z`,
`|z| ≤ R₀`, of label trajectories of `TSol` with `U_z(0) = u₀` and the properties of
`label_traj_gen_TSol`, such that `z ↦ U_z(t)` is holomorphic on `B(0, R₀)` for every `t ≤ 0`. -/
theorem label_traj_holo_z_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ,
      ∃ Uz : ℂ → ℝ → ℂ, (∀ z : ℂ, ‖z‖ ≤ R₀ → Uz z 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (Uz z) (1 + Eu (TSol g h) (Uz z t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (Uz z t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (Uz z t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖Uz z t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
        ∀ t ≤ 0, DifferentiableOn ℂ (fun z => Uz z t) (ball (0 : ℂ) R₀) := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  obtain ⟨κS₀, h₀, hh₀, htr⟩ := label_traj_gen_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  refine ⟨max κS₀ (2 * κ₁), min h₀ h₁, lt_min hh₀ hh₁, ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ θ hθ
  have hκ0 : κS₀ ≤ κ := (le_max_left _ _).trans hκ
  have hκ2 : 2 * κ₁ ≤ κ := (le_max_right _ _).trans hκ
  have hlt₀ : h < h₀ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt (min_le_right _ _)
  have hT := hsol h hh hlt₁
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκ₁0 : 0 ≤ κ₁ := by linarith
  -- the family
  have hex : ∀ z : ℂ, ∃ U : ℝ → ℂ, ‖z‖ ≤ R₀ → (U 0 = u₀ ∧
      (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
      (∀ t ∈ Icc (-tS) 0, ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
      (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
      ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) := by
    intro z
    by_cases hz : ‖z‖ ≤ R₀
    · obtain ⟨U, hU⟩ := htr κ hκ0 h hh hlt₀ u₀ hu₀ θ hθ z hz
      exact ⟨U, fun _ => hU⟩
    · exact ⟨fun _ => u₀, fun h' => absurd h' hz⟩
  choose Uz hUz using hex
  refine ⟨Uz, hUz, ?_⟩
  suffices hloc : ∀ z₁ ∈ ball (0 : ℂ) R₀, ∃ R' : ℝ, R' < R₀ ∧ z₁ ∈ ball (0 : ℂ) R' ∧ ∀ t ≤ 0,
      DifferentiableOn ℂ (fun z => Uz z t) (ball (0 : ℂ) R') by
    intro t ht z₁ hz₁
    obtain ⟨R', -, hz₁', hd⟩ := hloc z₁ hz₁
    exact ((hd t ht).differentiableAt (isOpen_ball.mem_nhds hz₁')).differentiableWithinAt
  intro z₁ hz₁
  have hz₁' : ‖z₁‖ < R₀ := by rwa [mem_ball, dist_zero_right] at hz₁
  refine ⟨(‖z₁‖ + R₀) / 2, by linarith, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right]
    linarith
  have hR' : (‖z₁‖ + R₀) / 2 < R₀ := by linarith
  have hVn : ∀ z ∈ ball (0 : ℂ) ((‖z₁‖ + R₀) / 2), ‖z‖ ≤ R₀ := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    linarith
  have hAt := label_holo_z_tube hT hϱ₁ hκ₁0 hκh hκ2 hh htS0 hCE.le hR₀ hR' hθ hu₀
    isOpen_ball subset_rfl (fun z hz => (hUz z (hVn z hz)).1)
    (fun z hz t ht => (hUz z (hVn z hz)).2.1 t ht.2)
    (fun z hz t ht => ((hUz z (hVn z hz)).2.2.2.2 t ht).trans (min_le_left _ _))
  have hBt := label_holo_z_tail hT hϱ₁ (mul_nonneg hκ₁0 hh.le) hh hCE.le hR₀ hR' hθ
    isOpen_ball subset_rfl (fun z hz t ht => (hUz z (hVn z hz)).2.1 t (by linarith))
    (fun z hz t ht => by linarith [(hUz z (hVn z hz)).2.2.2.1 t ht])
    (hAt (-tS) ⟨le_rfl, by linarith⟩)
  intro t ht
  rcases le_or_gt (-tS) t with h1 | h1
  · exact hAt t ⟨h1, ht⟩
  · exact hBt t h1.le

end Separatrix.Dynamics
