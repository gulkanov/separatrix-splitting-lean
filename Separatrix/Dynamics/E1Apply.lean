module

public import Separatrix.Dynamics.E1Proof
public import Separatrix.Dynamics.LocalGraph
public import Separatrix.Dynamics.Geometry
public import Separatrix.Dynamics.Remark62

/-!
# Lemmas 5.1(3), 5.2(4), 10.1 and Remark 6.2 for the solution of (E1)

Three results are known for a solution `T` with the properties of (E1) (hypothesis `E1Sol`):
`e1Sol_slice`, Lemma 5.2(4) (`lemma_5_2_item4`) and Lemma 5.1(3) at the points of Steps 1–2
(`lemma_5_1_item3_point`). With (E1) proved (`E1_solution`), they hold for the solution
`TSol g h` itself, without the hypothesis.

* `E1_exists`: (E1) in the form used here: for every `σ, ϱ₁ > 0` (the proof works for all of
  them, not only for some) and every `ϱ₂ > ϱ₁` there are `κ₁ ≥ 1`, `h₁ > 0`, `C_E > 0` with
  `C_E R₀ h₁ ≤ 1/10` such that `TSol g h` has the properties `E1Sol` for `0 < h < h₁`.
* `e1Sol_slice_TSol`, `lemma_5_2_item4_TSol`, `lemma_5_1_item3_point_TSol`: the three results
  for `TSol g h`; the condition `C_E R₀ h ≤ 1/10` of Lemma 5.2(4) is part of the choice of `h₁`.
* `e1Sol_sliceD`: the slice `G(u, θ) = T(u, θ, z)` on all of `D × 𝕋_σ`: analytic, equation (3.5)
  in terms of its partial derivatives, and `E^u = ∂_uG/ψ₀² - 1`.
* `remark_6_2_TSol`: Remark 6.2 with `T₁ = T^u` from (E1), on `Ω ⊆ (D^loc ∪ D^out) × 𝕋_σ`: its
  holomorphy and equation (3.5) are no longer hypotheses.
* `lemma_10_1_TSol`: the unstable half of (10.1) for the field `E^u` of (E1): the bounds of the
  field along the label trajectory (Lemma 5.1(3) on `[-t_*, 0]`, the first estimate (3.9) in
  `D^loc`) are no longer hypotheses, and the result is `≤ 500 C_Ψ C h`. The label trajectory
  itself (a solution of `U' = 1 + E^u(U, θ + t/h)`, `U(0) = 0`, in the tube on `[-t_*, 0]` and in
  `D^loc` for `t ≤ -t_*`) is a hypothesis here; its existence is proved in
  `Dynamics/LabelTraj.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace

/-- **(E1) for every `σ, ϱ₁ > 0`**: for `R₀ > 0`, a profile `g` with zero mean and `ϱ₂ > ϱ₁`
there are `κ₁ ≥ 1`, `h₁ > 0` and `C_E > 0` with `C_E R₀ h₁ ≤ 1/10` such that for `0 < h < h₁`
the function `TSol g h` has the properties `E1Sol`. -/
theorem E1_exists {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) {σ ϱ₁ ϱ₂ : ℝ}
    (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ κ₁ h₁ C_E : ℝ, 1 ≤ κ₁ ∧ 0 < h₁ ∧ 0 < C_E ∧ C_E * R₀ * h₁ ≤ 1 / 10 ∧
      ∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h) := by
  obtain ⟨K₀, CP, C₄, hK₀, hCP, hC₄, hsol⟩ := E1_solution hϱ₁ hϱ g hg
  have hGs := gNorm_nonneg g σ
  have hs : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ₁
  obtain ⟨κ₁, hκ₁⟩ : ∃ x : ℝ, x = max 1 (K₀ * (R₀ + 1) * gNorm g σ) := ⟨_, rfl⟩
  obtain ⟨C_E, hCE⟩ : ∃ x : ℝ, x = (2 + 1 / Real.sinh ϱ₁ + C₄) * (2 * CP * gNorm g σ) + 1 :=
    ⟨_, rfl⟩
  have hκ₁1 : 1 ≤ κ₁ := hκ₁ ▸ le_max_left _ _
  have hκ₁K : K₀ * (R₀ + 1) * gNorm g σ ≤ κ₁ := hκ₁ ▸ le_max_right _ _
  have hκ₁0 : 0 < κ₁ := by linarith
  have hCE0 : 0 < C_E := by rw [hCE]; positivity
  have hD : 0 < 10 * C_E * R₀ := by positivity
  refine ⟨κ₁, min (1 / κ₁) (1 / (10 * C_E * R₀)), C_E, hκ₁1,
    lt_min (by positivity) (by positivity), hCE0, ?_, fun h hh hh₁ => ?_⟩
  · calc C_E * R₀ * min (1 / κ₁) (1 / (10 * C_E * R₀))
        ≤ C_E * R₀ * (1 / (10 * C_E * R₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 10 := by field_simp
  · have hk : h < 1 / κ₁ := lt_of_lt_of_le hh₁ (min_le_left _ _)
    rw [lt_div_iff₀ hκ₁0] at hk
    have := hsol κ₁ h σ R₀ hh hκ₁1 (by linarith) hσ hR₀ hκ₁K
    rw [← hCE] at this
    exact this

/-- **`e1Sol_slice` for the solution of (E1)**: for `0 < h < h₁` and `|z| ≤ R₀` the function
`G(u, θ) = TSol g h u θ z` is analytic on `Ω = D^loc × 𝕋_σ`, solves (3.5) there in terms of its
partial derivatives, and `E = ∂_uG/ψ₀² - 1`. -/
theorem e1Sol_slice_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) {σ ϱ₁ : ℝ}
    (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      IsOpen (Dloc ϱ₁ ×ˢ strip σ) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) (Dloc ϱ₁ ×ˢ strip σ) ∧
      (∀ x ∈ Dloc ϱ₁ ×ˢ strip σ, 1 / (h : ℂ) * partTh (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) x
        + partU (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) x ^ 2 / (2 * psi0 x.1 ^ 2)
        - (1 + z * g.evalC x.2) * psi0 x.1 ^ 2 / 2 = 0) ∧
      ∀ x ∈ Dloc ϱ₁ ×ˢ strip σ, Eu (TSol g h) x.1 x.2 z
        = partU (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) x / psi0 x.1 ^ 2 - 1 := by
  obtain ⟨κ₁, h₁, C_E, -, hh₁, -, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ (lt_add_one ϱ₁)
  exact ⟨h₁, hh₁, fun h hh hlt z hz => e1Sol_slice (hsol h hh hlt) hz⟩

/-- **Lemma 5.2, item 4 for the solution of (E1)**: for `R₀ > 0`, a profile `g` with zero mean,
`σ, ϱ₁ > 0` and `ϱ₂ > ϱ₁` there is `h₁ > 0` such that for `0 < h < h₁` the solution `TSol g h`
satisfies the conclusion of `lemma_5_2_item4` (formula (5.7)) under the remaining conditions of
item 1 on `r` and `P̄` (the condition `C_E R₀ h ≤ 1/10` is met by the choice of `h₁`). -/
theorem lemma_5_2_item4_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ r PB : ℝ, 0 < r → r ≤ 1 → (∀ θ ∈ strip σ, ‖g.primC θ‖ ≤ PB) →
      h * R₀ * PB ≤ 1 / 2 → 2 * r ^ 2 + 9 * (h * R₀ * PB) ≤ 1 / 20 →
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ θ ∈ strip σ, ∀ u : ℂ, u.re ≤ -rho1' ϱ₁ r →
        ‖q0C u‖ ≤ r / 8 ∧
          psi0 u * (1 + Eu (TSol g h) u θ z)
            = GammaLoc (Nconc (fun s : ℝ => (h : ℂ) * z * g.primC (θ + s / h)) fun _ => 0)
                (q0C u)
              + (h : ℂ) * z * g.primC θ * Complex.sin (q0C u) := by
  obtain ⟨κ₁, h₁, C_E, -, hh₁, hCE, hCEh, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  refine ⟨h₁, hh₁, fun h hh hlt r PB hr0 hr hPb hϖ₀ hsmall z hz θ hθ u hu => ?_⟩
  have hhE : C_E * R₀ * h ≤ 1 / 10 :=
    le_trans (mul_le_mul_of_nonneg_left hlt.le (by positivity)) hCEh
  exact lemma_5_2_item4 hg (hsol h hh hlt) hϱ₁ hh hCE.le hhE hr0 hr hPb hϖ₀ hsmall hz hθ hu

/-- **Lemma 5.1, item 3 for the solution of (E1)** at the points `u = u₀ + t + ξ` of Steps 1–2
(`ϱ₂ = 2t_* + 1`): for `R₀ > 0`, a profile `g` with zero mean, `σ, ϱ₁ > 0` and `t_*` with
`2t_* + 1 > ϱ₁` there are `κ₁ ≥ 1`, `h₁ > 0` and `C_E > 0` such that for `0 < h < h₁` the
solution `TSol g h` satisfies `|E^u(u, θ)| ≤ C₁ |z| h/d(t)`, `C₁ = 24 C_E C_Π²/(5a)`. -/
theorem lemma_5_1_item3_point_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ < 2 * tS + 1) :
    ∃ κ₁ h₁ C_E : ℝ, 1 ≤ κ₁ ∧ 0 < h₁ ∧ 0 < C_E ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ (κ t : ℝ) (u₀ ξ θ z : ℂ), u₀ ∈ Uset (1 / 8) κ h → 0 < κ * h →
        κ₁ * h ≤ dltU u₀ / 2 → 0 ≤ u₀.im → t ≤ 0 → -tS ≤ t → ‖ξ‖ ≤ (dltU u₀ + |t|) / 8 →
        θ ∈ strip σ → ‖z‖ ≤ R₀ →
        ‖Eu (TSol g h) (u₀ + t + ξ) θ z‖
          ≤ 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) * ‖z‖ * h
            / (dltU u₀ + |t|) := by
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS
  refine ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE,
    fun h hh hlt κ t u₀ ξ θ z hu₀ hκh hκ₁h him ht0 htS' hξ hθ hz => ?_⟩
  exact lemma_5_1_item3_point (hsol h hh hlt) hu₀ hκh hκ₁h him ht0 htS' hξ hθ hz hCE.le hh.le

/-- The slice `G(u, θ) = T(u, θ, z)` of a solution of (E1) on all of `D × 𝕋_σ`: analytic,
equation (3.5) holds there in terms of its partial derivatives, and `E^u = ∂_uG/ψ₀² - 1`. -/
theorem e1Sol_sliceD {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) {z : ℂ} (hz : ‖z‖ < R₀ + 1) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ => T x.1 x.2 z) ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) ∧
      (∀ x ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ,
        1 / (h : ℂ) * partTh (fun x : ℂ × ℂ => T x.1 x.2 z) x
          + partU (fun x : ℂ × ℂ => T x.1 x.2 z) x ^ 2 / (2 * psi0 x.1 ^ 2)
          - (1 + z * g.evalC x.2) * psi0 x.1 ^ 2 / 2 = 0) ∧
      ∀ x ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ,
        Eu T x.1 x.2 z = partU (fun x : ℂ × ℂ => T x.1 x.2 z) x / psi0 x.1 ^ 2 - 1 := by
  have hz1 : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball, dist_zero_right]
    exact hz
  have hGan : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => T x.1 x.2 z)
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) := by
    have hmaps : MapsTo (fun x : ℂ × ℂ => ((x.1, x.2, z) : ℂ × ℂ × ℂ))
        ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ)
        ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) :=
      fun x hx => ⟨hx.1, hx.2, hz1⟩
    have hf : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => ((x.1, x.2, z) : ℂ × ℂ × ℂ))
        ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ) :=
      fun x _ => analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    exact hT.analytic.comp hf hmaps
  have hTu : ∀ x ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ,
      deriv (fun u' => T u' x.2 z) x.1 = partU (fun x : ℂ × ℂ => T x.1 x.2 z) x := fun x hx =>
    (hasDerivAt_slice_fst (hGan x hx).differentiableAt).deriv
  have hTθ : ∀ x ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ,
      deriv (fun θ' => T x.1 θ' z) x.2 = partTh (fun x : ℂ × ℂ => T x.1 x.2 z) x := fun x hx =>
    (hasDerivAt_slice_snd (hGan x hx).differentiableAt).deriv
  refine ⟨hGan, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hT.hj x.1 hx.1 x.2 hx.2 z hz1
    unfold HJ at h1
    rw [hTu x hx, hTθ x hx] at h1
    exact h1
  · rw [Eu, hTu x hx]

/-- **Remark 6.2 for the function of (E1)**: for `R₀ > 0`, a profile `g` with zero mean,
`σ, ϱ₁ > 0` and `ϱ₂ > ϱ₁` there are `κ₁` and `h₁ > 0` such that for `0 < h < h₁` and `|z| ≤ R₀`
a function `T₂` holomorphic on a connected open set `Ω ⊆ (D^loc ∪ D^out) × 𝕋_σ`, solving
`(1/h) ∂_θ T₂ + (∂_u T₂)²/(2ψ₀²) - (1 + z g(θ)) ψ₀²/2 = 0` there and with the same derivative in
`u` as `T^u = TSol g h`, differs from `T^u` by a constant on `Ω`. -/
theorem remark_6_2_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) {σ ϱ₁ ϱ₂ : ℝ}
    (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ κ₁ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ (T₂ : ℂ × ℂ → ℂ) (Ω : Set (ℂ × ℂ)), IsOpen Ω → IsPreconnected Ω →
        Ω ⊆ (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ → DifferentiableOn ℂ T₂ Ω →
        (∀ x ∈ Ω, partU (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) x = partU T₂ x) →
        (∀ x ∈ Ω, partTh T₂ x / h + partU T₂ x ^ 2 / (2 * psi0 x.1 ^ 2)
          - (1 + z * g.evalC x.2) * psi0 x.1 ^ 2 / 2 = 0) →
        ∃ c, ∀ x ∈ Ω, TSol g h x.1 x.2 z = T₂ x + c := by
  obtain ⟨κ₁, h₁, C_E, -, hh₁, -, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  refine ⟨κ₁, h₁, hh₁, fun h hh hlt z hz T₂ Ω hΩ hΩc hsub hT₂ hu hj₂ => ?_⟩
  obtain ⟨hGan, hHJ, -⟩ := e1Sol_sliceD (hsol h hh hlt) (z := z) (by linarith)
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hj₁ : ∀ x ∈ Ω, partTh (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) x / h
      + partU (fun x : ℂ × ℂ => TSol g h x.1 x.2 z) x ^ 2 / (2 * psi0 x.1 ^ 2)
      - (1 + z * g.evalC x.2) * psi0 x.1 ^ 2 / 2 = 0 := by
    intro x hx
    have := hHJ x (hsub hx)
    rw [one_div_mul_eq_div] at this
    exact this
  exact remark_6_2 (K := fun θ => 1 + z * g.evalC θ) hh0 hΩ hΩc
    (hGan.differentiableOn.mono hsub) hT₂ hu hj₁ hj₂

/-- **The label bound of Lemma 10.1 for the field of (E1)**: for `R₀ > 0`, a profile `g` with zero
mean, `σ, ϱ₁ > 0` and `t_* ≥ 0` with `2t_* + 1 > ϱ₁` there are `h₁ > 0` and `C ≥ 0` such that for
`0 < h < h₁`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀` and a label trajectory `U` of `T^u = TSol g h`
(`U' = 1 + E^u(U, θ + t/h)` for `t ≤ 0`, `U(0) = 0`, `|U(t) - t| ≤ (a + |t|)/8` on `[-t_*, 0]`,
`U(t) ∈ D^loc` for `t ≤ -t_*`) one has `Ch ≤ 1/10` and `|U(t) - t| ≤ Ch (1 + |t|)` for `t ≤ 0`.
The bounds of the field come from Lemma 5.1(3) and the first estimate (3.9). -/
theorem label_bound_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ < 2 * tS + 1) (htS0 : 0 ≤ tS) :
    ∃ h₁ C : ℝ, 0 < h₁ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ (θ z : ℂ) (U : ℝ → ℂ), θ ∈ strip σ → ‖z‖ ≤ R₀ → U 0 = 0 →
        (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) →
        (∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ (aSing + |t|) / 8) →
        (∀ t ≤ -tS, U t ∈ Dloc ϱ₁) →
        C * h ≤ 1 / 10 ∧ ∀ t ≤ 0, ‖U t - t‖ ≤ C * h * (1 + |t|) := by
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS
  have ha : 0 < aSing := lt_of_lt_of_le one_pos one_le_aSing
  obtain ⟨C₁, hC₁⟩ : ∃ x : ℝ,
      x = 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hlog : 0 ≤ Real.log (1 + tS / aSing) := Real.log_nonneg (by
    have : 0 ≤ tS / aSing := div_nonneg htS0 ha.le
    linarith)
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = max (C₁ * R₀ * Real.log (1 + tS / aSing)) (C_E * R₀) :=
    ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact le_max_of_le_right (by positivity)
  have hκ₁0 : 0 < κ₁ := by linarith
  refine ⟨min h₁ (min (aSing / (2 * κ₁)) (1 / (10 * C + 1))), C,
    lt_min hh₁ (lt_min (by positivity) (by positivity)), hC0, ?_⟩
  intro h hh hlt θ z U hθ hz hU0 hd htube hloc
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₂ : h < aSing / (2 * κ₁) :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₃ : h < 1 / (10 * C + 1) :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  have hT := hsol h hh hlt₁
  have hz0 := norm_nonneg z
  have hκh : κ₁ * h ≤ aSing / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hlt₂
    linarith
  have hd0 : dltU (0 : ℂ) = aSing := by simp [dltU]
  have hstrip : ∀ t : ℝ, θ + (t : ℂ) / h ∈ strip σ := by
    intro t
    have him : (θ + (t : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (t : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  -- the bounds of the field
  have he1 : ∀ t ∈ Icc (-tS) 0, ‖Eu (TSol g h) (U t) (θ + t / h) z‖
      ≤ C₁ * ‖z‖ * h / (aSing + |t|) := by
    intro t ht
    have hu₀ : (0 : ℂ) ∈ Uset (1 / 8) κ₁ h := by
      refine ⟨?_, ?_⟩
      · rw [hd0]
        linarith
      · rw [hd0, Complex.zero_re, abs_zero]
        positivity
    have hξ : ‖U t - t‖ ≤ (dltU 0 + |t|) / 8 := by rw [hd0]; exact htube t ht
    have h1 := lemma_5_1_item3_point hT hu₀ (mul_pos hκ₁0 hh) (by rw [hd0]; exact hκh)
      (by simp) ht.2 ht.1 hξ (hstrip t) hz hCE.le hh.le
    rw [show (0 : ℂ) + t + (U t - t) = U t by ring, hd0, ← hC₁] at h1
    exact h1
  have he2 : ∀ t ≤ -tS, ‖Eu (TSol g h) (U t) (θ + t / h) z‖ ≤ C_E * R₀ * h := by
    intro t ht
    have h1 := hT.bound_loc (U t) (hloc t ht) _ (hstrip t) z hz
    calc _ ≤ C_E * ‖z‖ * h := h1
      _ ≤ C_E * R₀ * h := by gcongr
  have hK : 0 ≤ C₁ * ‖z‖ * h := by positivity
  have hK' : 0 ≤ C_E * R₀ * h := by positivity
  have hmax : max (C₁ * ‖z‖ * h * Real.log (1 + tS / aSing)) (C_E * R₀ * h) ≤ C * h := by
    refine max_le ?_ ?_
    · have h1 : C₁ * ‖z‖ * h * Real.log (1 + tS / aSing)
          ≤ C₁ * R₀ * h * Real.log (1 + tS / aSing) := by gcongr
      have h2 : C₁ * R₀ * Real.log (1 + tS / aSing) ≤ C := hC ▸ le_max_left _ _
      nlinarith
    · have h2 : C_E * R₀ ≤ C := hC ▸ le_max_right _ _
      nlinarith
  refine ⟨?_, fun t ht => ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at hlt₃
    nlinarith
  · have hlb := lemma_10_1_label_bound (e := fun t => Eu (TSol g h) (U t) (θ + t / h) z) ha htS0
      hK hK' hU0 hd he1 he2 t ht
    exact hlb.trans (mul_le_mul_of_nonneg_right hmax (by positivity))

/-- **Lemma 10.1, the unstable branch, for the field of (E1)**: for `R₀ > 0`, a profile `g` with
zero mean, `σ, ϱ₁ > 0` and `t_* ≥ 0` with `2t_* + 1 > ϱ₁` there are `h₁ > 0` and `C` such that
for `0 < h < h₁`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀` and a label trajectory `U` of `T^u = TSol g h`
(`U' = 1 + E^u(U, θ + t/h)` for `t ≤ 0`, `U(0) = 0`, `|U(t) - t| ≤ (a + |t|)/8` on `[-t_*, 0]`,
`U(t) ∈ D^loc` for `t ≤ -t_*`) one has
`|∫_{-∞}^0 Ψ (2 cosh^{-2} U - 2 cosh^{-2} t) dt| ≤ 500 C_Ψ C h` if `|Ψ| ≤ C_Ψ`. The bounds of the
field come from Lemma 5.1(3) and the first estimate (3.9). -/
theorem lemma_10_1_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ < 2 * tS + 1) (htS0 : 0 ≤ tS) :
    ∃ h₁ C : ℝ, 0 < h₁ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ (θ z : ℂ) (U Ψ : ℝ → ℂ) (CΨ : ℝ), θ ∈ strip σ → ‖z‖ ≤ R₀ → U 0 = 0 →
        (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) →
        (∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ (aSing + |t|) / 8) →
        (∀ t ≤ -tS, U t ∈ Dloc ϱ₁) → (∀ t, ‖Ψ t‖ ≤ CΨ) →
        ‖∫ t in Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (U t))⁻¹ ^ 2
            - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 500 * CΨ * (C * h) := by
  obtain ⟨h₁, C, hh₁, hC, hlb⟩ := label_bound_TSol hR₀ hg hσ hϱ₁ htS htS0
  refine ⟨h₁, C, hh₁, hC, fun h hh hlt θ z U Ψ CΨ hθ hz hU0 hd htube hloc hΨ => ?_⟩
  obtain ⟨hε, hU⟩ := hlb h hh hlt θ z U hθ hz hU0 hd htube hloc
  exact lemma_10_1_branch hε hΨ hU

end Separatrix.Dynamics
