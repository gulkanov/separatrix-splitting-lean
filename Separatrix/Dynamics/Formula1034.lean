module

public import Separatrix.Dynamics.Formula105
public import Separatrix.Dynamics.Prop21

/-!
# Formulas (10.3) and (10.4): the odd part of the first variation

Step 2 of Section 10.1. The paper:
* (10.3) `|H_O| ≤ C L_h`: by Lemma 9.1 the odd first variation `R_O(α)` is bounded by `C L_h`
  on `𝕋²_{σ/2}`, and Cauchy's inequality bounds its second derivatives at zero;
* (10.4) `(H_O)₂₂ = ∂²_θ R_{p_f}(0, 0) + O(h L_h) = -2 L_h (G_{M,p_f}(μ) + o(1))`: the sum over
  odd `ℓ` is analytic in complex `ν` in the disc `|ν| ≤ ν₁` and bounded there by `C L_h`
  (Lemma 9.1); by Cauchy's inequality its values at `ν` and at `0` differ by at most `C |ν| L_h`
  together with the derivatives in `θ`; at `ν = 0` it is `R_{p_f}(0, θ)`, and Lemma 9.2 gives
  `∂²_θ R_{p_f}(0, 0) = -2 L_h G_h`, `G_h → G`.

* `formula_10_3`: Cauchy's inequality for the Hessian of `R_O`.
* `analyticAt_partial_snd`: the partial derivative in the second variable of an analytic
  function of two variables is analytic.
* `norm_d2_snd_sub_le`: `|∂²_θ Φ(ν, 0) - ∂²_θ Φ(0, 0)| ≤ 4B |ν| / (r² ν₁)` for `Φ` analytic on
  `|ν| ≤ ν₁`, `|θ| ≤ r` and bounded by `B`.
* `formula_10_4`: **formula (10.4)** in the form of the hypothesis `hO22` of
  `prop_2_1_of_section_10`, from the bound of Lemma 9.1 and items 2–3 of Lemma 9.2.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- **Formula (10.3)**: if the odd first variation `R_O` is analytic on the closed bidisc of
radius `r` and bounded there by `B` (`B = C L_h` by Lemma 9.1), then the entries of its Hessian
at zero are at most `2B/r²`. -/
theorem formula_10_3 {R : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hR : AnalyticOnNhd ℂ R (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r))
    (hB : ∀ x θ : ℂ, ‖x‖ ≤ r → ‖θ‖ ≤ r → ‖R (x, θ)‖ ≤ B) :
    ‖hes11 R‖ ≤ 2 * B / r ^ 2 ∧ ‖hes12 R‖ ≤ 2 * B / r ^ 2 ∧ ‖hes22 R‖ ≤ 2 * B / r ^ 2 := by
  obtain ⟨h11, h12, h22⟩ := hessian_cauchy_bidisc hr hR hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 (by simp [hr.le]) (by simp [hr.le]))
  refine ⟨h11, h12.trans ?_, h22⟩
  have : 0 ≤ B / r ^ 2 := by positivity
  rw [mul_div_assoc]
  linarith

/-- The partial derivative in the second variable of an analytic function of two variables is
analytic. -/
theorem analyticAt_partial_snd {Φ : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : AnalyticAt ℂ Φ p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => deriv (fun θ => Φ (q.1, θ)) q.2) p := by
  have heq : (fun q : ℂ × ℂ => fderiv ℂ Φ q ((0 : ℂ), (1 : ℂ)))
      =ᶠ[𝓝 p] fun q : ℂ × ℂ => deriv (fun θ => Φ (q.1, θ)) q.2 := by
    filter_upwards [h.eventually_analyticAt] with q hq
    have hd : HasFDerivAt Φ (fderiv ℂ Φ q) (q.1, q.2) := hq.differentiableAt.hasFDerivAt
    have hc : HasDerivAt (fun θ : ℂ => ((q.1, θ) : ℂ × ℂ)) ((0 : ℂ), (1 : ℂ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (HasFDerivAt.comp_hasDerivAt (x := q.2) (f := fun θ : ℂ => ((q.1, θ) : ℂ × ℂ))
      hd hc).deriv.symm
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => fderiv ℂ Φ q ((0 : ℂ), (1 : ℂ))) p :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _ |>.comp h.fderiv
  exact ha.congr heq

/-- **The second derivative in `θ` is Lipschitz in `ν`**: if `Φ(ν, θ)` is analytic on
`|ν| ≤ ν₁`, `|θ| ≤ r` and `|Φ| ≤ B` there, then for `|ν| < ν₁`
`|∂²_θ Φ(ν, 0) - ∂²_θ Φ(0, 0)| ≤ 4B |ν| / (r² ν₁)`. -/
theorem norm_d2_snd_sub_le {Φ : ℂ × ℂ → ℂ} {ν₁ r B : ℝ} (hν₁ : 0 < ν₁) (hr : 0 < r)
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.closedBall 0 ν₁ ×ˢ Metric.closedBall 0 r))
    (hB : ∀ ν θ : ℂ, ‖ν‖ ≤ ν₁ → ‖θ‖ ≤ r → ‖Φ (ν, θ)‖ ≤ B) {ν : ℂ} (hν : ‖ν‖ < ν₁) :
    ‖deriv (deriv fun θ => Φ (ν, θ)) 0 - deriv (deriv fun θ => Φ (0, θ)) 0‖
      ≤ 4 * B / (r ^ 2 * ν₁) * ‖ν‖ := by
  set K : Set (ℂ × ℂ) := Metric.closedBall 0 ν₁ ×ˢ Metric.closedBall 0 r with hK
  -- the second partial derivative is analytic on `K`
  have hΦ2 : AnalyticOnNhd ℂ (fun q : ℂ × ℂ =>
      deriv (fun θ => deriv (fun θ' => Φ (q.1, θ')) θ) q.2) K := by
    intro q hq
    have h1 := analyticAt_partial_snd (hΦ q hq)
    have h2 := analyticAt_partial_snd h1
    exact h2
  set g : ℂ → ℂ := fun ν => deriv (deriv fun θ => Φ (ν, θ)) 0 with hg
  -- `g` is holomorphic on the disc `|ν| < ν₁`
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 ν₁) := by
    intro ν' hν'
    have hmem : ((ν', 0) : ℂ × ℂ) ∈ K :=
      ⟨Metric.ball_subset_closedBall hν', Metric.mem_closedBall_self hr.le⟩
    have hc : AnalyticAt ℂ (fun ν'' : ℂ => ((ν'', 0) : ℂ × ℂ)) ν' :=
      analyticAt_id.prod analyticAt_const
    exact ((hΦ2 _ hmem).comp_of_eq hc rfl).differentiableAt.differentiableWithinAt
  -- `|g| ≤ 2B/r²` on the disc (Cauchy's inequality in `θ`)
  have hgb : ∀ ν' ∈ Metric.ball (0 : ℂ) ν₁, ‖g ν'‖ ≤ 2 * B / r ^ 2 := by
    intro ν' hν'
    have hν'n : ‖ν'‖ ≤ ν₁ := (mem_ball_zero_iff.mp hν').le
    have hsl : DifferentiableOn ℂ (fun θ => Φ (ν', θ)) (Metric.closedBall 0 r) := by
      intro θ hθ
      have hmem : ((ν', θ) : ℂ × ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr hν'n, hθ⟩
      have hc : AnalyticAt ℂ (fun θ' : ℂ => ((ν', θ') : ℂ × ℂ)) θ :=
        analyticAt_const.prod analyticAt_id
      exact ((hΦ _ hmem).comp_of_eq hc rfl).differentiableAt.differentiableWithinAt
    exact norm_deriv_deriv_le hr (hsl.diffContOnCl_ball subset_rfl)
      (fun z hz => hB ν' z hν'n (mem_sphere_zero_iff_norm.mp hz).le)
  have h := norm_sub_le_of_bounded hgd hgb (mem_ball_zero_iff.mpr hν)
  rw [sub_zero] at h
  calc ‖g ν - g 0‖ ≤ 2 * (2 * B / r ^ 2) / ν₁ * ‖ν‖ := h
    _ = 4 * B / (r ^ 2 * ν₁) * ‖ν‖ := by
        field_simp
        ring

/-- `L_h > 0` for `h > 0`. -/
theorem Lh_pos {h : ℝ} (hh : 0 < h) : 0 < Lh h := by
  unfold Lh
  positivity

/-- **Formula (10.4)** (Step 2 of Section 10.1): let `Φ_{h,μ}(ν, θ)` be the sum over odd `ℓ` of the
first variation, analytic on `|ν| ≤ ν₁`, `|θ| ≤ r` and bounded there by `C L_h` (Lemma 9.1), with
`∂²_θ Φ_{h,μ}(0, 0) = -2 L_h G_h(μ)` (it is `∂²_θ R_{p_f}(0, 0)`, Lemma 9.2(2)), `G_h → G`
uniformly for `μ ∈ [-R₀, R₀]` (Lemma 9.2(3)), and `(H_O)₂₂ = ∂²_θ Φ_{h,μ}(ν, 0)`. Then
`(H_O)₂₂ = -2 L_h (G(μ) + o(1))` uniformly for `|ν| ≤ ν₀ h` and `μ ∈ [-R₀, R₀]`: the
hypothesis `hO22` of `prop_2_1_of_section_10`. -/
theorem formula_10_4 {Φ : ℝ → ℝ → ℂ × ℂ → ℂ} {O22 : ℝ → ℝ → ℝ → ℂ} {Gh : ℝ → ℝ → ℂ}
    {G : ℝ → ℂ} {ν₁ r : ℝ} (hν₁ : 0 < ν₁) (hr : 0 < r)
    (hΦ : ∀ R₀ : ℝ, 0 < R₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ μ ∈ Icc (-R₀) R₀,
        AnalyticOnNhd ℂ (Φ h μ) (Metric.closedBall 0 ν₁ ×ˢ Metric.closedBall 0 r) ∧
        (∀ ν θ : ℂ, ‖ν‖ ≤ ν₁ → ‖θ‖ ≤ r → ‖Φ h μ (ν, θ)‖ ≤ C * Lh h) ∧
        deriv (deriv fun θ => Φ h μ (0, θ)) 0 = -2 * Lh h * Gh h μ)
    (hG : ∀ R₀ : ℝ, 0 < R₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ‖Gh h μ - G μ‖ ≤ ε)
    (hO : ∀ h μ ν : ℝ, O22 h μ ν = deriv (deriv fun θ => Φ h μ ((ν : ℂ), θ)) 0) :
    ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖O22 h μ ν - (-2 * G μ) * Lh h‖ ≤ ε * Lh h := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨C, h₁, hh₁, hb⟩ := hΦ R₀ hR₀
  obtain ⟨h₂, hh₂, hg⟩ := hG R₀ hR₀ (ε / 4) (by positivity)
  set C' : ℝ := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  -- `ν₀ h < ν₁` and `4 C' ν₀ h / (r² ν₁) ≤ ε/2`
  set h₃ : ℝ := min (ν₁ / (2 * ν₀)) (ε * r ^ 2 * ν₁ / (8 * C' * ν₀)) with hh₃
  have hh₃0 : 0 < h₃ := lt_min (by positivity) (by positivity)
  refine ⟨min (min h₁ h₂) h₃, lt_min (lt_min hh₁ hh₂) hh₃0, fun h hh hlt μ hμ ν hν => ?_⟩
  have hlt1 : h < h₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : h < h₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt3 : h < h₃ := hlt.trans_le (min_le_right _ _)
  obtain ⟨han, hbd, hd0⟩ := hb h hh hlt1 μ hμ
  have hL : 0 < Lh h := Lh_pos hh
  have hbd' : ∀ ν' θ : ℂ, ‖ν'‖ ≤ ν₁ → ‖θ‖ ≤ r → ‖Φ h μ (ν', θ)‖ ≤ C' * Lh h := by
    intro ν' θ hν' hθ
    refine (hbd ν' θ hν' hθ).trans ?_
    have : C ≤ C' := by
      have := le_abs_self C
      linarith
    exact mul_le_mul_of_nonneg_right this hL.le
  -- `|ν| < ν₁`
  have hνn : ‖(ν : ℂ)‖ = |ν| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hν₁' : |ν| < ν₁ := by
    have h1 : h < ν₁ / (2 * ν₀) := hlt3.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have hlip := norm_d2_snd_sub_le hν₁ hr han hbd' (ν := (ν : ℂ)) (by rw [hνn]; exact hν₁')
  rw [hO, show (-2 * G μ) * (Lh h : ℂ) = -2 * (Lh h : ℂ) * Gh h μ
      + 2 * (Lh h : ℂ) * (Gh h μ - G μ) by ring, ← hd0]
  have e : ∀ a b c : ℂ, a - (b + c) = (a - b) - c := fun a b c => by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖2 * (Lh h : ℂ) * (Gh h μ - G μ)‖ ≤ ε / 2 * Lh h := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hL.le]
    have := hg h hh hlt2 μ hμ
    nlinarith
  have h1 : 4 * (C' * Lh h) / (r ^ 2 * ν₁) * ‖(ν : ℂ)‖ ≤ ε / 2 * Lh h := by
    rw [hνn]
    have hνh : |ν| ≤ ν₀ * h := hν
    have h3 : h < ε * r ^ 2 * ν₁ / (8 * C' * ν₀) := hlt3.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    have hpos : 0 < r ^ 2 * ν₁ := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have : 4 * (C' * Lh h) * |ν| ≤ 4 * (C' * Lh h) * (ν₀ * h) :=
      mul_le_mul_of_nonneg_left hνh (by positivity)
    nlinarith
  linarith [hlip.trans h1]

end Separatrix.Dynamics
