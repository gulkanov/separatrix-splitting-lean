module

public import Separatrix.Dynamics.FourierDecay
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The change of angles `𝔟_y` (Lemma 7.2, item 4)

Item 4 of the straightening lemma: for a small analytic
`g = ω (W - W₀)(y, ·)` the map `𝔟_y : α ↦ β = α - g(α)` is injective on `𝕋²_{ρ₁}`, `ρ₁ = ρ - ς`,
and its image contains `𝕋²_{ρ₂}`, `ρ₂ = ρ - 3ς`. The angles are points of the covering space
`ℂ²` with the norm `max(|α₁|, |α₂|)`.

* `polyStrip r`: `𝕋²_r = {|Im α₁| < r, |Im α₂| < r}`.
* `norm_deriv_le_strip`: Cauchy's inequality `|f'| ≤ 2ε/ς` on the strip `|Im w| < ρ - ς` for
  `|f| ≤ ε` on the strip `|Im w| < ρ`.
* `lipschitz_polyStrip`: `|g(α) - g(α')| ≤ (4ε/ς) |α - α'|` on `𝕋²_{ρ₁}`.
* `angle_change`: **Lemma 7.2, item 4**: for `sup |g| ≤ ε ≤ ς/8` on `𝕋²_ρ` the map `𝔟_y` is
  injective on `𝕋²_{ρ₁}`, and every `β ∈ 𝕋²_{ρ₂}` equals `𝔟_y(α)` for some `α ∈ 𝕋²_{ρ₁}` with
  `|α - β| ≤ 2ε` (the fixed point of the contraction `α ↦ β + g(α)` of the closed ball of
  radius `2ε` about `β`). The analyticity of the inverse map `𝔞_y` in `β` and its smoothness in
  `y` are not formalized here.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- The polystrip `𝕋²_r = {|Im α₁| < r, |Im α₂| < r}` in the covering space `ℂ²`. -/
def polyStrip (r : ℝ) : Set (ℂ × ℂ) := {α | |α.1.im| < r ∧ |α.2.im| < r}

theorem convex_strip (r : ℝ) : Convex ℝ {w : ℂ | |w.im| < r} := by
  have : {w : ℂ | |w.im| < r} = Complex.imLm ⁻¹' Ioo (-r) r := by
    ext w
    simp [abs_lt]
  rw [this]
  exact (convex_Ioo (-r) r).linear_preimage Complex.imLm

theorem abs_im_lt_of_dist {z w : ℂ} {r s : ℝ} (hw : |w.im| < r) (hz : dist z w ≤ s) :
    |z.im| < r + s := by
  have h1 : |z.im - w.im| ≤ s := by
    have := Complex.abs_im_le_norm (z - w)
    rw [Complex.sub_im] at this
    exact this.trans (by rwa [← dist_eq_norm])
  have h2 := abs_sub_abs_le_abs_sub z.im w.im
  linarith

/-- **Cauchy's inequality on a strip**: if `|f| ≤ ε` on the strip `|Im w| < ρ`, then
`|f'| ≤ ε/(ς/2)` on the strip `|Im w| < ρ - ς`. -/
theorem norm_deriv_le_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {ρ ς ε : ℝ} (hς : 0 < ς)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < ρ}) (hb : ∀ w : ℂ, |w.im| < ρ → ‖f w‖ ≤ ε)
    {w : ℂ} (hw : |w.im| < ρ - ς) : ‖deriv f w‖ ≤ ε / (ς / 2) := by
  have hR : 0 < ς / 2 := by positivity
  have hsub : closedBall w (ς / 2) ⊆ {w' : ℂ | |w'.im| < ρ} := fun z hz => by
    have := abs_im_lt_of_dist hw (mem_closedBall.mp hz)
    change |z.im| < ρ
    linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hf.diffContOnCl_ball hsub)
    fun z hz => hb z (hsub (sphere_subset_closedBall hz))

/-- The mean value inequality on the strip `|Im w| < ρ - ς`. -/
theorem norm_sub_le_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {ρ ς ε : ℝ} (hς : 0 < ς)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < ρ}) (hb : ∀ w : ℂ, |w.im| < ρ → ‖f w‖ ≤ ε)
    {w w' : ℂ} (hw : |w.im| < ρ - ς) (hw' : |w'.im| < ρ - ς) :
    ‖f w' - f w‖ ≤ ε / (ς / 2) * ‖w' - w‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := {w : ℂ | |w.im| < ρ - ς})
    (fun x hx => ?_) (fun x hx => norm_deriv_le_strip hς hf hb hx) (convex_strip _) hw hw'
  have hx' : |x.im| < ρ := by
    have : |x.im| < ρ - ς := hx
    linarith
  exact (hf x hx').differentiableAt ((isOpen_strip ρ).mem_nhds hx')

/-- **The Lipschitz bound on `𝕋²_{ρ - ς}`**: `|g(α) - g(α')| ≤ (4ε/ς) |α - α'|` if `g` is
analytic in each angle and `|g| ≤ ε` on `𝕋²_ρ`. -/
theorem lipschitz_polyStrip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ × ℂ → E} {ρ ς ε : ℝ} (hς : 0 < ς)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => g (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => g (α₁, w)) {w : ℂ | |w.im| < ρ})
    (hb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ ε) {α α' : ℂ × ℂ} (hα : α ∈ polyStrip (ρ - ς))
    (hα' : α' ∈ polyStrip (ρ - ς)) :
    ‖g α - g α'‖ ≤ 4 * ε / ς * ‖α - α'‖ := by
  have hlt : ∀ {x : ℝ}, x < ρ - ς → x < ρ := fun h => by linarith
  have h1 : ‖g (α.1, α.2) - g (α'.1, α.2)‖ ≤ ε / (ς / 2) * ‖α.1 - α'.1‖ :=
    norm_sub_le_strip (f := fun w => g (w, α.2)) hς (hg1 α.2 (hlt hα.2))
      (fun w hw => hb (w, α.2) ⟨hw, hlt hα.2⟩) hα'.1 hα.1
  have h2 : ‖g (α'.1, α.2) - g (α'.1, α'.2)‖ ≤ ε / (ς / 2) * ‖α.2 - α'.2‖ :=
    norm_sub_le_strip (f := fun w => g (α'.1, w)) hς (hg2 α'.1 (hlt hα'.1))
      (fun w hw => hb (α'.1, w) ⟨hlt hα'.1, hw⟩) hα'.2 hα.2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hb α ⟨hlt hα.1, hlt hα.2⟩)
  have hn1 : ‖α.1 - α'.1‖ ≤ ‖α - α'‖ := by
    have := norm_fst_le (α - α')
    simpa using this
  have hn2 : ‖α.2 - α'.2‖ ≤ ‖α - α'‖ := by
    have := norm_snd_le (α - α')
    simpa using this
  have hc : 0 ≤ ε / (ς / 2) := by positivity
  calc ‖g α - g α'‖ = ‖(g (α.1, α.2) - g (α'.1, α.2)) + (g (α'.1, α.2) - g (α'.1, α'.2))‖ := by
        simp
    _ ≤ ‖g (α.1, α.2) - g (α'.1, α.2)‖ + ‖g (α'.1, α.2) - g (α'.1, α'.2)‖ := norm_add_le _ _
    _ ≤ ε / (ς / 2) * ‖α - α'‖ + ε / (ς / 2) * ‖α - α'‖ := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = 4 * ε / ς * ‖α - α'‖ := by
        field_simp
        ring

/-- **Lemma 7.2, item 4: the change of angles.** Let `g` be analytic in each angle on `𝕋²_ρ`
with `|g| ≤ ε ≤ ς/8` there. Then `|g(α) - g(α')| ≤ |α - α'|/2` on `𝕋²_{ρ - ς}`, the map
`𝔟(α) = α - g(α)` is injective on `𝕋²_{ρ - ς}`, and every `β ∈ 𝕋²_{ρ - 3ς}` equals `𝔟(α)` for
some `α ∈ 𝕋²_{ρ - ς}` with `|α - β| ≤ 2ε`. -/
theorem angle_change {g : ℂ × ℂ → ℂ × ℂ} {ρ ς ε : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => g (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => g (α₁, w)) {w : ℂ | |w.im| < ρ})
    (hb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ ε) :
    (∀ α ∈ polyStrip (ρ - ς), ∀ α' ∈ polyStrip (ρ - ς), ‖g α - g α'‖ ≤ 1 / 2 * ‖α - α'‖) ∧
      (∀ α ∈ polyStrip (ρ - ς), ∀ α' ∈ polyStrip (ρ - ς), α - g α = α' - g α' → α = α') ∧
      ∀ β ∈ polyStrip (ρ - 3 * ς), ∃ α ∈ polyStrip (ρ - ς), ‖α - β‖ ≤ 2 * ε ∧ α - g α = β := by
  -- the Lipschitz bound with constant `1/2`
  have hL : ∀ α ∈ polyStrip (ρ - ς), ∀ α' ∈ polyStrip (ρ - ς),
      ‖g α - g α'‖ ≤ 1 / 2 * ‖α - α'‖ := fun α hα α' hα' => by
    have hq : 4 * ε / ς ≤ 1 / 2 := by
      rw [div_le_iff₀ hς]
      linarith
    exact (lipschitz_polyStrip hς hg1 hg2 hb hα hα').trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  refine ⟨hL, fun α hα α' hα' heq => ?_, fun β hβ => ?_⟩
  · -- injectivity
    have h1 : α - α' = g α - g α' := by
      rw [sub_eq_sub_iff_sub_eq_sub] at heq
      exact heq
    have h2 := hL α hα α' hα'
    rw [← h1] at h2
    have h3 : ‖α - α'‖ ≤ 0 := by linarith [norm_nonneg (α - α')]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  · -- existence: the fixed point of `α ↦ β + g(α)` in the closed ball of radius `2ε`
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hb β ⟨by linarith [hβ.1, hς], by
      linarith [hβ.2, hς]⟩)
    set K := closedBall β (2 * ε) with hK
    have hKs : ∀ α ∈ K, α ∈ polyStrip (ρ - ς) := fun α hα => by
      have hn : ‖α - β‖ ≤ 2 * ε := by
        have := mem_closedBall.mp hα
        rwa [dist_eq_norm] at this
      have hd1 : dist α.1 β.1 ≤ 2 * ε := by
        rw [dist_eq_norm]
        have := norm_fst_le (α - β)
        simp only [Prod.fst_sub] at this
        linarith
      have hd2 : dist α.2 β.2 ≤ 2 * ε := by
        rw [dist_eq_norm]
        have := norm_snd_le (α - β)
        simp only [Prod.snd_sub] at this
        linarith
      have e1 := abs_im_lt_of_dist hβ.1 hd1
      have e2 := abs_im_lt_of_dist hβ.2 hd2
      exact ⟨by linarith, by linarith⟩
    have hKρ : ∀ α ∈ K, α ∈ polyStrip ρ := fun α hα =>
      ⟨by linarith [(hKs α hα).1], by linarith [(hKs α hα).2]⟩
    have hmaps : ∀ α ∈ K, β + g α ∈ K := fun α hα => by
      rw [hK, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      linarith [hb α (hKρ α hα)]
    have : CompleteSpace K := isClosed_closedBall.completeSpace_coe
    have : Nonempty K := ⟨⟨β, mem_closedBall_self (by linarith)⟩⟩
    let T : K → K := fun α => ⟨β + g α, hmaps α α.property⟩
    have hT : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, ?_⟩
      refine LipschitzWith.of_dist_le_mul fun α α' => ?_
      rw [Subtype.dist_eq, Subtype.dist_eq]
      change dist (β + g α) (β + g α') ≤ ((1 / 2 : NNReal) : ℝ) * dist (α : ℂ × ℂ) α'
      rw [dist_add_left, dist_eq_norm, dist_eq_norm]
      push_cast
      exact hL α (hKs α α.property) α' (hKs α' α'.property)
    set α₀ := ContractingWith.fixedPoint T hT with hα₀
    have hfix : T α₀ = α₀ := ContractingWith.fixedPoint_isFixedPt (f := T) hT
    have hfix' : β + g α₀ = α₀ := congrArg Subtype.val hfix
    refine ⟨α₀, hKs α₀ α₀.property, ?_, ?_⟩
    · have := mem_closedBall.mp α₀.property
      rwa [dist_eq_norm] at this
    · exact (eq_sub_of_add_eq hfix').symm

end Separatrix.Dynamics
