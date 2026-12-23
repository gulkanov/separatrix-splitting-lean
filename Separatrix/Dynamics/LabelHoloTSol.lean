module

public import Separatrix.Dynamics.Lemma91Step1
public import Separatrix.Dynamics.LabelHolo

/-!
# The background label trajectory is holomorphic in its label

In Step 1 of the proof of Lemma 9.1 the paper applies Cauchy's inequality
to `𝒫^b(u, α)` as a function of the label `u`, and in Lemma 5.3 it uses that the endpoint is
analytic in the starting label. Both rest on the holomorphic dependence of the background label
trajectory `U(t; u₀)` (`U' = 1 + E^u(U, θ + t/h)`, `U(0) = u₀`) on `u₀`. Here this is proved for the
solution `TSol` of (E1), for every `t ≤ 0`, on the interior `𝒰°` of `𝒰^{1/8}_κ`.

* `UsetO`, `isOpen_UsetO`, `UsetO_subset`: the interior `{κh < δ(u), |Re u| < δ(u)/8}`.
* `Eu_holo_cont`: for a solution of (E1) the field `E^u(·, ϑ)` is holomorphic on `D^loc ∪ D^out`
  for `ϑ ∈ 𝕋_σ`, and `E^u` is continuous on `(D^loc ∪ D^out) × 𝕋_σ`.
* `lipschitz_of_local_bound`: a function holomorphic and bounded by `M` on the discs of radius
  `2ε` around the points of a set `D` is `(2M/ε)`-Lipschitz on `D` (`D` need not be convex).
* `label_traj_holo_TSol`: **the family of background label trajectories `U(t; u₀)`,
  `u₀ ∈ 𝒰^{1/8}_κ`, is holomorphic in `u₀` on `𝒰°` for every `t ≤ 0`**. On `[-t_*, 0]` the
  trajectories of the labels near `u₁` stay in the tube `|U - u - t| ≤ d/16` of Lemma 5.1, inside
  the domain `⋃_s B(u₁ + s, d₁(s)/8 - δ₁/64)`, where the field is Lipschitz by Cauchy's estimate
  (`ode_holomorphic_initial` after the time reversal `τ = -t`); for `t ≤ -t_*` they stay in
  `Re U ≤ -ϱ₁ - 1`, and the same theorem applies in the half-plane `Re u < -ϱ₁ - 1/2`, starting
  from the holomorphic value at `-t_*`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped NNReal

/-- The interior of `𝒰^{1/8}_κ`: `{κh < δ(u), |Re u| < δ(u)/8}`. -/
def UsetO (κ h : ℝ) : Set ℂ := {u | κ * h < dltU u ∧ |u.re| < dltU u / 8}

theorem continuous_dltU : Continuous dltU :=
  continuous_const.sub (continuous_abs.comp Complex.continuous_im)

theorem isOpen_UsetO (κ h : ℝ) : IsOpen (UsetO κ h) :=
  (isOpen_lt continuous_const continuous_dltU).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) (continuous_dltU.div_const _))

theorem UsetO_subset (κ h : ℝ) : UsetO κ h ⊆ Uset (1 / 8) κ h := fun u hu =>
  ⟨hu.1.le, by have := hu.2; linarith⟩

/-- For a solution of (E1) the field `E^u(·, ϑ)` is holomorphic on `D^loc ∪ D^out` for every
`ϑ ∈ 𝕋_σ`, and `(u, ϑ) ↦ E^u(u, ϑ)` is continuous on `(D^loc ∪ D^out) × 𝕋_σ`. -/
theorem Eu_holo_cont {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 ≤ ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) {z : ℂ}
    (hz : ‖z‖ < R₀ + 1) :
    (∀ ϑ ∈ strip σ, DifferentiableOn ℂ (fun x => Eu T x ϑ z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h)) ∧
    ContinuousOn (fun p : ℂ × ℂ => Eu T p.1 p.2 z) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
  obtain ⟨hGan, -, hEuG⟩ := e1Sol_sliceD hT hz
  set G : ℂ × ℂ → ℂ := fun x => T x.1 x.2 z with hG
  have hcD : ∀ x ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, Complex.cosh x ≠ 0 :=
    fun x hx => cosh_ne_zero_of_D hϱ₁ hκ₁h hx
  have hDG : ContinuousOn (fun y => partU G y) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) :=
    fun y hy => ((hGan.fderiv y hy).continuousAt.continuousWithinAt).clm_apply
      continuousWithinAt_const
  refine ⟨fun ϑ hϑ => ?_, ?_⟩
  · intro x hx
    have h1 : DifferentiableAt ℂ (fun x' => partU G (x', ϑ)) x := by
      have hslice : HasDerivAt (fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
      exact (hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', ϑ) : ℂ × ℂ)) hGan
        (show ((x, ϑ) : ℂ × ℂ) ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ from ⟨hx, hϑ⟩)
        hslice _).differentiableAt
    have h2 : DifferentiableAt ℂ psi0 x := (hasDerivAt_psi0 (hcD x hx)).differentiableAt
    have hP0 : psi0 x ≠ 0 := div_ne_zero two_ne_zero (hcD x hx)
    have hd : DifferentiableAt ℂ (fun x => partU G (x, ϑ) / psi0 x ^ 2 - 1) x :=
      (h1.div (h2.pow 2) (pow_ne_zero 2 hP0)).sub (differentiableAt_const _)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_D.mem_nhds hx] with y hy
    exact hEuG (y, ϑ) ⟨hy, hϑ⟩
  · refine ContinuousOn.congr (f := fun p : ℂ × ℂ => partU G p / psi0 p.1 ^ 2 - 1) ?_
      fun p hp => hEuG p hp
    have h2 : ContinuousOn (fun p : ℂ × ℂ => psi0 p.1 ^ 2)
        ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact (((hasDerivAt_psi0 (hcD p.1 hp.1)).continuousAt.comp
        continuous_fst.continuousAt).pow 2).continuousWithinAt
    exact (hDG.div h2 fun p hp => pow_ne_zero 2 (div_ne_zero two_ne_zero (hcD p.1 hp.1))).sub
      continuousOn_const

/-- **Lipschitz from local bounds**: if `F` is holomorphic and bounded by `M` on the closed disc
of radius `2ε` around every point of `D`, then `|F(x) - F(y)| ≤ (2M/ε)|x - y|` on `D`. Close
points: Cauchy's estimate on the disc of radius `ε`; distant points: `|F(x) - F(y)| ≤ 2M`. -/
theorem lipschitz_of_local_bound {F : ℂ → ℂ} {D : Set ℂ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hFd : ∀ x ∈ D, DifferentiableOn ℂ F (closedBall x (2 * ε)))
    (hFb : ∀ x ∈ D, ∀ y ∈ closedBall x (2 * ε), ‖F y‖ ≤ M) :
    ∀ x ∈ D, ∀ y ∈ D, ‖F x - F y‖ ≤ 2 * M / ε * ‖x - y‖ := by
  intro x hx y hy
  have hMε : M / ε ≤ 2 * M / ε := by
    rw [div_le_div_iff_of_pos_right hε]
    linarith
  rcases le_or_gt ‖x - y‖ ε with h | h
  · have hlip := lipschitz_disc_of_bound hε (hFd x hx) (hFb x hx)
    have hxm : x ∈ closedBall x ε := mem_closedBall_self hε.le
    have hym : y ∈ closedBall x ε := by
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      exact h
    have h1 := hlip.dist_le_mul x hxm y hym
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hM hε.le)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hMε (norm_nonneg _))
  · have h1 := hFb x hx x (mem_closedBall_self (by linarith))
    have h2 := hFb y hy y (mem_closedBall_self (by linarith))
    have h3 : 2 * M ≤ 2 * M / ε * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
    calc ‖F x - F y‖ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
      _ ≤ 2 * M / ε * ‖x - y‖ := h3

/-- **Step A: holomorphy on `[-t_*, 0]`**. For a solution of (E1) with `ϱ₂ = 2t_* + 1`, `κ ≥ 2κ₁`,
a label `u₁ ∈ 𝒰^{1/8}_κ` and a disc `B(u₁, r)`, `r ≤ δ(u₁)/64`: a family of label
trajectories `U(·; u)`, `u ∈ B(u₁, r)`, with `U(0; u) = u` and `|U(t; u) - u - t| ≤ d(t)/16` on
`[-t_*, 0]` is holomorphic in `u` there. All of them lie in the domain
`D = ⋃_s B(u₁ + s, d₁(s)/8 - δ₁/64)`, where the field is bounded and Lipschitz (Cauchy's estimate in
the tube of Lemma 5.1 around `u₁`); then `ode_holomorphic_initial` after the time reversal. -/
theorem label_holo_tube {g : TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁0 : 0 ≤ κ₁)
    (hκh : 0 < κ * h) (hκ2 : 2 * κ₁ ≤ κ) (hh : 0 < h) (htS0 : 0 ≤ tS) (hCE : 0 ≤ C_E)
    {θ z : ℂ} (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀)
    {u₁ : ℂ} (hu₁U : u₁ ∈ Uset (1 / 8) κ h) {r : ℝ} (hrδ : r ≤ dltU u₁ / 64)
    {Uf : ℂ → ℝ → ℂ} (hU0 : ∀ u ∈ ball u₁ r, Uf u 0 = u)
    (hUd : ∀ u ∈ ball u₁ r, ∀ t ∈ Icc (-tS) (0 : ℝ),
      HasDerivAt (Uf u) (1 + Eu T (Uf u t) (θ + t / h) z) t)
    (hUt : ∀ u ∈ ball u₁ r, ∀ t ∈ Icc (-tS) (0 : ℝ), ‖Uf u t - u - t‖ ≤ (dltU u + |t|) / 16) :
    ∀ t ∈ Icc (-tS) (0 : ℝ), DifferentiableOn ℂ (fun u => Uf u t) (ball u₁ r) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg hκ₁0 hh.le
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
  obtain ⟨hEd, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h hz1
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hκ₁δ : κ₁ * h ≤ dltU u₁ / 2 := by
    have := hu₁U.1
    nlinarith
  have hδ₁0 : 0 < dltU u₁ := lt_of_lt_of_le hκh hu₁U.1
  -- the bound of the field near the line `u₁ + s`
  obtain ⟨M₀, hM₀⟩ : ∃ x : ℝ, x = C₁ * R₀ * h / dltU u₁ := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  have hnear : ∀ s ∈ Icc (-tS) (0 : ℝ), ∀ y : ℂ, ‖y - (u₁ + s)‖ ≤ (dltU u₁ + |s|) / 8 →
      y ∈ Dout (2 * tS + 1) κ₁ h ∧ ∀ ϑ ∈ strip σ, ‖Eu T y ϑ z‖ ≤ M₀ := by
    intro s hs y hy
    have e : u₁ + (s : ℂ) + (y - (u₁ + s)) = y := by ring
    refine ⟨?_, fun ϑ hϑ => ?_⟩
    · have := lemma_5_1_step1 (ξ := y - (u₁ + s)) hu₁U hκh hκ₁δ hs.2 hs.1 hy
      rwa [e] at this
    · have h1 := lemma_5_1_item3_point' (ξ := y - (u₁ + s)) hT hu₁U hκh hκ₁δ hs.2
        hs.1 hy hϑ hz hCE hh.le
      rw [e, ← hC₁] at h1
      refine h1.trans ?_
      have hd0 : 0 < dltU u₁ + |s| := add_pos_of_pos_of_nonneg hδ₁0 (abs_nonneg s)
      have hd : dltU u₁ ≤ dltU u₁ + |s| := by linarith [abs_nonneg s]
      have hnum : C₁ * ‖z‖ * h ≤ C₁ * R₀ * h := by gcongr
      rw [hM₀]
      calc C₁ * ‖z‖ * h / (dltU u₁ + |s|) ≤ C₁ * R₀ * h / (dltU u₁ + |s|) :=
            div_le_div_of_nonneg_right hnum hd0.le
        _ ≤ C₁ * R₀ * h / dltU u₁ :=
            div_le_div_of_nonneg_left (by positivity) hδ₁0 hd
  -- the domain `D` around the line `u₁ + s`, `s ∈ [-t_*, 0]`
  obtain ⟨D, hD⟩ : ∃ D : Set ℂ, D = ⋃ s ∈ Icc (-tS) (0 : ℝ),
      ball (u₁ + (s : ℂ)) ((dltU u₁ + |s|) / 8 - dltU u₁ / 64) := ⟨_, rfl⟩
  have hDo : IsOpen D := by
    rw [hD]
    exact isOpen_biUnion fun s _ => isOpen_ball
  have hDout : ∀ x ∈ D, ∀ y ∈ closedBall x (dltU u₁ / 64),
      y ∈ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h ∧ ∀ ϑ ∈ strip σ, ‖Eu T y ϑ z‖ ≤ M₀ := by
    intro x hx y hy
    rw [hD, mem_iUnion₂] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    rw [mem_ball, dist_eq_norm] at hxs
    rw [mem_closedBall, dist_eq_norm] at hy
    have hys : ‖y - (u₁ + s)‖ ≤ (dltU u₁ + |s|) / 8 :=
      calc ‖y - (u₁ + s)‖ = ‖(y - x) + (x - (u₁ + s))‖ := by
            rw [show y - (u₁ + s) = (y - x) + (x - (u₁ + s)) by ring]
        _ ≤ ‖y - x‖ + ‖x - (u₁ + s)‖ := norm_add_le _ _
        _ ≤ (dltU u₁ + |s|) / 8 := by linarith
    obtain ⟨h1, h2⟩ := hnear s hs y hys
    exact ⟨Or.inr h1, h2⟩
  have hDsub : D ⊆ Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h := fun x hx =>
    (hDout x hx x (mem_closedBall_self (by positivity))).1
  -- the trajectories stay in `D` with the margin `δ₁/64`
  have htubeA : ∀ u ∈ ball u₁ r, ∀ τ ∈ Icc (0 : ℝ) tS,
      closedBall (Uf u (-τ)) (dltU u₁ / 64) ⊆ D := by
    intro u hu τ hτ y hy
    have hs : -τ ∈ Icc (-tS) (0 : ℝ) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have htb := hUt u hu (-τ) hs
    rw [mem_ball, dist_eq_norm] at hu
    rw [mem_closedBall, dist_eq_norm] at hy
    have hδu : dltU u ≤ dltU u₁ + ‖u - u₁‖ := by
      have h1 := Complex.abs_im_le_norm (u - u₁)
      rw [Complex.sub_im] at h1
      have h2 := abs_sub_abs_le_abs_sub u₁.im u.im
      rw [abs_sub_comm] at h2
      unfold dltU
      linarith
    have habs : |(-τ : ℝ)| = τ := by rw [abs_neg, abs_of_nonneg hτ.1]
    rw [habs] at htb
    rw [hD, mem_iUnion₂]
    refine ⟨-τ, hs, ?_⟩
    rw [mem_ball, dist_eq_norm, habs]
    calc ‖y - (u₁ + ((-τ : ℝ) : ℂ))‖
        = ‖(y - Uf u (-τ)) + (Uf u (-τ) - u - ((-τ : ℝ) : ℂ)) + (u - u₁)‖ := by
          rw [show y - (u₁ + ((-τ : ℝ) : ℂ))
            = (y - Uf u (-τ)) + (Uf u (-τ) - u - ((-τ : ℝ) : ℂ)) + (u - u₁) by ring]
      _ ≤ ‖y - Uf u (-τ)‖ + ‖Uf u (-τ) - u - ((-τ : ℝ) : ℂ)‖ + ‖u - u₁‖ := norm_add₃_le
      _ < (dltU u₁ + τ) / 8 - dltU u₁ / 64 := by linarith [hτ.1]
  -- the field on `D`
  have hFcA : ContinuousOn (fun p : ℝ × ℂ =>
      -(1 + Eu T p.2 (θ + ((-p.1 : ℝ) : ℂ) / h) z)) (Icc 0 tS ×ˢ D) := by
    have hcurve : Continuous fun p : ℝ × ℂ => ((p.2, θ + ((-p.1 : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst.neg).div_const _))
    have hmaps : MapsTo (fun p : ℝ × ℂ => ((p.2, θ + ((-p.1 : ℝ) : ℂ) / h) : ℂ × ℂ))
        (Icc 0 tS ×ˢ D) ((Dloc ϱ₁ ∪ Dout (2 * tS + 1) κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hDsub hp.2, hstrip (-p.1)⟩
    exact (continuousOn_const.add (hEc.comp hcurve.continuousOn hmaps)).neg
  have hFlA : ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D, ∀ w ∈ D,
      ‖-(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z) - -(1 + Eu T w (θ + ((-τ : ℝ) : ℂ) / h) z)‖
        ≤ 2 * M₀ / (dltU u₁ / 128) * ‖y - w‖ := by
    intro τ _ y hy w hw
    have e : -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z) - -(1 + Eu T w (θ + ((-τ : ℝ) : ℂ) / h) z)
        = -(Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z - Eu T w (θ + ((-τ : ℝ) : ℂ) / h) z) := by ring
    rw [e, norm_neg]
    refine lipschitz_of_local_bound (F := fun y => Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z)
      (ε := dltU u₁ / 128) (by positivity) hM₀0 (fun x hx => ?_) (fun x hx y hy => ?_) y hy w hw
    · refine (hEd _ (hstrip (-τ))).mono fun y hy => (hDout x hx y ?_).1
      rw [mem_closedBall] at hy ⊢
      linarith
    · refine (hDout x hx y ?_).2 _ (hstrip (-τ))
      rw [mem_closedBall] at hy ⊢
      linarith
  have hFMA : ∀ τ ∈ Icc (0 : ℝ) tS, ∀ y ∈ D,
      ‖-(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z)‖ ≤ 1 + M₀ := by
    intro τ _ y hy
    rw [norm_neg]
    have h1 := (hDout y hy y (mem_closedBall_self (by positivity))).2 _ (hstrip (-τ))
    calc ‖1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z‖
        ≤ ‖(1 : ℂ)‖ + ‖Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z‖ := norm_add_le _ _
      _ ≤ 1 + M₀ := by rw [norm_one]; linarith
  have hFhA : ∀ τ ∈ Icc (0 : ℝ) tS, DifferentiableOn ℂ
      (fun y => -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z)) D := by
    intro τ _
    exact (((hEd _ (hstrip (-τ))).mono hDsub).const_add 1).neg
  -- the time reversal `τ = -t`
  have hA := ode_holomorphic_initial (E := ℂ)
    (F := fun τ y => -(1 + Eu T y (θ + ((-τ : ℝ) : ℂ) / h) z))
    (x := fun u τ => Uf u (-τ)) (x₀ := id) (D := D) (U := ball u₁ r)
    (L := 2 * M₀ / (dltU u₁ / 128)) (M := 1 + M₀) (ρ := dltU u₁ / 64)
    htS0 isOpen_ball hDo (by positivity) (by positivity) differentiableOn_id
    (fun u hu => by simp [hU0 u hu])
    (fun u hu τ hτ => by
      have hd := (hUd u hu (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).continuousAt
      exact (hd.comp continuous_neg.continuousAt).continuousWithinAt)
    (fun u hu τ hτ => by
      have h := (hUd u hu (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).scomp τ
        (hasDerivAt_neg τ)
      rw [neg_one_smul] at h
      exact h)
    htubeA hFcA hFlA hFMA hFhA
  intro t ht
  have h := hA (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using h

/-- **Step B: holomorphy for `t ≤ -t_*`**. For a solution of (E1), an open set `V` of labels and a
family of label trajectories that stay in `Re U ≤ -ϱ₁ - 1` for `t ≤ -t_*`, with `U(-t_*; u)`
holomorphic in `u ∈ V`: then `U(t; u)` is holomorphic in `u ∈ V` for every `t ≤ -t_*` (the field
is Lipschitz and bounded in the half-plane `Re u < -ϱ₁ - 1/2`). -/
theorem label_holo_tail {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h tS : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hϱ₁ : 0 < ϱ₁) (hκ₁h : 0 ≤ κ₁ * h) (hh : 0 < h)
    (hCE : 0 ≤ C_E) {θ z : ℂ} (hθ : θ ∈ strip σ) (hz : ‖z‖ ≤ R₀)
    {V : Set ℂ} (hV : IsOpen V) {Uf : ℂ → ℝ → ℂ}
    (hUd : ∀ u ∈ V, ∀ t ≤ -tS, HasDerivAt (Uf u) (1 + Eu T (Uf u t) (θ + t / h) z) t)
    (hUre : ∀ u ∈ V, ∀ t ≤ -tS, (Uf u t).re ≤ -ϱ₁ - 1)
    (hUh : DifferentiableOn ℂ (fun u => Uf u (-tS)) V) :
    ∀ t ≤ -tS, DifferentiableOn ℂ (fun u => Uf u t) V := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  obtain ⟨hEd, hEc⟩ := Eu_holo_cont hT hϱ₁.le hκ₁h hz1
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  obtain ⟨M₁, hM₁⟩ : ∃ x : ℝ, x = C_E * R₀ * h := ⟨_, rfl⟩
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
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
  have hHbd : ∀ x ∈ H, ∀ y ∈ closedBall x (2 * (1 / 4 : ℝ)), ∀ ϑ ∈ strip σ,
      ‖Eu T y ϑ z‖ ≤ M₁ := by
    intro x hx y hy ϑ hϑ
    have hb := hT.bound_loc y (hHnear x hx y hy) ϑ hϑ z hz
    rw [hM₁]
    calc ‖Eu T y ϑ z‖ ≤ C_E * ‖z‖ * h := hb
      _ ≤ C_E * R₀ * h := by gcongr
  have hHsub : H ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := fun x hx =>
    Or.inl (hHnear x hx x (mem_closedBall_self (by norm_num)))
  intro t ht
  have hab : (0 : ℝ) ≤ -tS - t := by linarith
  have htubeB : ∀ u ∈ V, ∀ τ ∈ Icc (0 : ℝ) (-tS - t),
      closedBall (Uf u (-tS - τ)) (1 / 4) ⊆ H := by
    intro u hu τ hτ y hy
    have h1 := hUre u hu (-tS - τ) (by linarith [hτ.1])
    have h2 := Complex.re_le_norm (y - Uf u (-tS - τ))
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [Complex.sub_re] at h2
    rw [hH]
    change y.re < -ϱ₁ - 1 / 2
    linarith
  have hFcB : ContinuousOn (fun p : ℝ × ℂ =>
      -(1 + Eu T p.2 (θ + ((-tS - p.1 : ℝ) : ℂ) / h) z)) (Icc 0 (-tS - t) ×ˢ H) := by
    have hcurve : Continuous fun p : ℝ × ℂ =>
        ((p.2, θ + ((-tS - p.1 : ℝ) : ℂ) / h) : ℂ × ℂ) :=
      continuous_snd.prodMk (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).div_const _))
    have hmaps : MapsTo (fun p : ℝ × ℂ => ((p.2, θ + ((-tS - p.1 : ℝ) : ℂ) / h) : ℂ × ℂ))
        (Icc 0 (-tS - t) ×ˢ H) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
      intro p hp
      exact ⟨hHsub hp.2, hstrip (-tS - p.1)⟩
    exact (continuousOn_const.add (hEc.comp hcurve.continuousOn hmaps)).neg
  have hFlB : ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H, ∀ w ∈ H,
      ‖-(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T w (θ + ((-tS - τ : ℝ) : ℂ) / h) z)‖ ≤ 2 * M₁ / (1 / 4) * ‖y - w‖ := by
    intro τ _ y hy w hw
    have e : -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z)
        - -(1 + Eu T w (θ + ((-tS - τ : ℝ) : ℂ) / h) z)
        = -(Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z
          - Eu T w (θ + ((-tS - τ : ℝ) : ℂ) / h) z) := by ring
    rw [e, norm_neg]
    refine lipschitz_of_local_bound (F := fun y => Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z)
      (ε := 1 / 4) (by norm_num) hM₁0 (fun x hx => ?_)
      (fun x hx y hy => hHbd x hx y hy _ (hstrip (-tS - τ))) y hy w hw
    exact (hEd _ (hstrip (-tS - τ))).mono fun y hy => Or.inl (hHnear x hx y hy)
  have hFMB : ∀ τ ∈ Icc (0 : ℝ) (-tS - t), ∀ y ∈ H,
      ‖-(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z)‖ ≤ 1 + M₁ := by
    intro τ _ y hy
    rw [norm_neg]
    have h1 := hHbd y hy y (mem_closedBall_self (by norm_num)) _ (hstrip (-tS - τ))
    calc ‖1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z‖
        ≤ ‖(1 : ℂ)‖ + ‖Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z‖ := norm_add_le _ _
      _ ≤ 1 + M₁ := by rw [norm_one]; linarith
  have hFhB : ∀ τ ∈ Icc (0 : ℝ) (-tS - t), DifferentiableOn ℂ
      (fun y => -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z)) H := by
    intro τ _
    exact (((hEd _ (hstrip (-tS - τ))).mono hHsub).const_add 1).neg
  have hB := ode_holomorphic_initial (E := ℂ)
    (F := fun τ y => -(1 + Eu T y (θ + ((-tS - τ : ℝ) : ℂ) / h) z))
    (x := fun u τ => Uf u (-tS - τ)) (x₀ := fun u => Uf u (-tS)) (D := H) (U := V)
    (L := 2 * M₁ / (1 / 4)) (M := 1 + M₁) (ρ := 1 / 4)
    hab hV hHo (by norm_num) (by positivity) hUh (fun u _ => by simp)
    (fun u hu τ hτ => by
      have hd := (hUd u hu (-tS - τ) (by linarith [hτ.1])).continuousAt
      exact (hd.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt)
    (fun u hu τ hτ => by
      have h := (hUd u hu (-tS - τ) (by linarith [hτ.1])).scomp τ
        ((hasDerivAt_id' τ).const_sub (-tS))
      rw [neg_one_smul] at h
      exact h)
    htubeB hFcB hFlB hFMB hFhB
  have h := hB (-tS - t) ⟨hab, le_rfl⟩
  simpa only [sub_sub_cancel] using h

/-- **The background label trajectory is holomorphic in its label**: for `R₀ > 0`, a profile `g`
with zero mean, `σ, ϱ₁ > 0` and `t_* ≥ ϱ₁ + 2` there are `κ_*` and `h₃ > 0` such that for
`κ ≥ κ_*`, `0 < h < h₃`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀` there is a family `U(·; u₀)` of label
trajectories of `TSol`, `u₀ ∈ 𝒰^{1/8}_κ`, with the properties of `label_traj_gen_TSol`, such that
`u₀ ↦ U(t; u₀)` is holomorphic on the interior `𝒰°` for every `t ≤ 0` (Steps A and B). -/
theorem label_traj_holo_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uf : ℂ → ℝ → ℂ, (∀ u₀ ∈ Uset (1 / 8) κ h, Uf u₀ 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (Uf u₀) (1 + Eu (TSol g h) (Uf u₀ t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (Uf u₀ t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (Uf u₀ t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖Uf u₀ t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
        ∀ t ≤ 0, DifferentiableOn ℂ (fun u => Uf u t) (UsetO κ h) := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  obtain ⟨κS₀, h₀, hh₀, htr⟩ := label_traj_gen_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  refine ⟨max κS₀ (2 * κ₁), min h₀ h₁, lt_min hh₀ hh₁, ?_⟩
  intro κ hκ h hh hlt θ hθ z hz
  have hκ0 : κS₀ ≤ κ := (le_max_left _ _).trans hκ
  have hκ2 : 2 * κ₁ ≤ κ := (le_max_right _ _).trans hκ
  have hlt₀ : h < h₀ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt (min_le_right _ _)
  have hT := hsol h hh hlt₁
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκ₁0 : 0 ≤ κ₁ := by linarith
  -- the family
  have hex : ∀ u₀ : ℂ, ∃ U : ℝ → ℂ, u₀ ∈ Uset (1 / 8) κ h → (U 0 = u₀ ∧
      (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
      (∀ t ∈ Icc (-tS) 0, ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
      (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
      ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) := by
    intro u₀
    by_cases hu : u₀ ∈ Uset (1 / 8) κ h
    · obtain ⟨U, hU⟩ := htr κ hκ0 h hh hlt₀ u₀ hu θ hθ z hz
      exact ⟨U, fun _ => hU⟩
    · exact ⟨fun _ => u₀, fun h' => absurd h' hu⟩
  choose Uf hUf using hex
  refine ⟨Uf, hUf, ?_⟩
  -- holomorphy near a point `u₁`
  suffices hloc : ∀ u₁ ∈ UsetO κ h, ∃ r > 0, ∀ t ≤ 0,
      DifferentiableOn ℂ (fun u => Uf u t) (ball u₁ r) by
    intro t ht u₁ hu₁
    obtain ⟨r, hr, hd⟩ := hloc u₁ hu₁
    exact ((hd t ht).differentiableAt (ball_mem_nhds u₁ hr)).differentiableWithinAt
  intro u₁ hu₁
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp (isOpen_UsetO κ h) u₁ hu₁
  have hδ₁0 : 0 < dltU u₁ := lt_trans hκh hu₁.1
  have hu₁U : u₁ ∈ Uset (1 / 8) κ h := UsetO_subset κ h hu₁
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = min r₀ (dltU u₁ / 64) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min hr₀ (by positivity)
  have hrball : ball u₁ r ⊆ UsetO κ h :=
    (ball_subset_ball (by rw [hr]; exact min_le_left _ _)).trans hball₀
  have hrδ : r ≤ dltU u₁ / 64 := by rw [hr]; exact min_le_right _ _
  have hbU : ∀ u ∈ ball u₁ r, u ∈ Uset (1 / 8) κ h := fun u hu => UsetO_subset κ h (hrball hu)
  have hAt := label_holo_tube hT hϱ₁ hκ₁0 hκh hκ2 hh htS0 hCE.le hθ hz hu₁U hrδ
    (fun u hu => (hUf u (hbU u hu)).1) (fun u hu t ht => (hUf u (hbU u hu)).2.1 t ht.2)
    (fun u hu t ht => ((hUf u (hbU u hu)).2.2.2.2 t ht).trans (min_le_left _ _))
  have hBt := label_holo_tail hT hϱ₁ (mul_nonneg hκ₁0 hh.le) hh hCE.le hθ hz isOpen_ball
    (fun u hu t ht => (hUf u (hbU u hu)).2.1 t (by linarith))
    (fun u hu t ht => by linarith [(hUf u (hbU u hu)).2.2.2.1 t ht])
    (hAt (-tS) ⟨le_rfl, by linarith⟩)
  refine ⟨r, hr0, fun t ht => ?_⟩
  rcases le_or_gt (-tS) t with h1 | h1
  · exact hAt t ⟨h1, ht⟩
  · exact hBt t h1.le

end Separatrix.Dynamics
