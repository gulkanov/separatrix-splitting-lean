module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# A quantitative inverse function theorem for holomorphic functions

The proof of Lemma 5.3, item 2, solves `q⁰(u₀ + ξ) = q_end` and
`u₀ + ξ(u₀) = u` by contractions in discs. Both are instances of the following statement.

* `exists_unique_preimage`: **the quantitative inverse function theorem**: if `f` is complex
  differentiable on the closed disc `|u - u₀| ≤ r`, `|f'(u₀)| ≥ m > 0` and
  `|f'(u) - f'(u₀)| ≤ m/2` there, then every `w` with `|w - f(u₀)| ≤ mr/2` has a unique preimage
  in the disc, and it lies in the disc of radius `2|w - f(u₀)|/m` (the contraction
  `u ↦ u - (f(u) - w)/f'(u₀)`).
* `exists_holomorphic_inverse`: the preimage, as a function of `w`, is `2/m`-Lipschitz and
  holomorphic in the open disc `|w - f(u₀)| < mr/2` (the derivative of the inverse function).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric

/-- The mean value bound for `f(u) - L u` on a disc where `|f' - L| ≤ C`. -/
theorem norm_sub_linear_le {f : ℂ → ℂ} {u₀ : ℂ} {r C : ℝ} {Lc : ℂ}
    (hf : ∀ u ∈ closedBall u₀ r, DifferentiableAt ℂ f u)
    (hf' : ∀ u ∈ closedBall u₀ r, ‖deriv f u - Lc‖ ≤ C) {u v : ℂ} (hu : u ∈ closedBall u₀ r)
    (hv : v ∈ closedBall u₀ r) :
    ‖(f v - f u) - Lc * (v - u)‖ ≤ C * ‖v - u‖ := by
  have hg : ∀ x ∈ closedBall u₀ r, DifferentiableAt ℂ (fun y => f y - Lc * y) x := fun x hx =>
    (hf x hx).sub ((differentiableAt_id).const_mul Lc)
  have hg' : ∀ x ∈ closedBall u₀ r, ‖deriv (fun y => f y - Lc * y) x‖ ≤ C := by
    intro x hx
    have h1 : HasDerivAt (fun y => f y - Lc * y) (deriv f x - Lc) x := by
      have := (hf x hx).hasDerivAt.sub ((hasDerivAt_id x).const_mul Lc)
      simpa using! this
    rw [h1.deriv]
    exact hf' x hx
  have h := (convex_closedBall u₀ r).norm_image_sub_le_of_norm_deriv_le hg hg' hu hv
  have e : (f v - Lc * v) - (f u - Lc * u) = (f v - f u) - Lc * (v - u) := by ring
  rwa [e] at h

/-- **The quantitative inverse function theorem** for a holomorphic function on a disc. -/
theorem exists_unique_preimage {f : ℂ → ℂ} {u₀ w : ℂ} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ u ∈ closedBall u₀ r, DifferentiableAt ℂ f u) (hf0 : m ≤ ‖deriv f u₀‖)
    (hf' : ∀ u ∈ closedBall u₀ r, ‖deriv f u - deriv f u₀‖ ≤ m / 2)
    (hw : ‖w - f u₀‖ ≤ m * r / 2) :
    ∃ u ∈ closedBall u₀ (2 * ‖w - f u₀‖ / m), f u = w ∧
      ∀ v ∈ closedBall u₀ r, f v = w → v = u := by
  set L := deriv f u₀ with hL
  have hL0 : L ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf0
    linarith
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  set ρ := 2 * ‖w - f u₀‖ / m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρr : ρ ≤ r := by
    rw [hρ, div_le_iff₀ hm]
    linarith
  set Φ : ℂ → ℂ := fun u => u - (f u - w) / L with hΦ
  -- `Φ(v) - Φ(u) = ((L(v - u) - (f v - f u))/L`
  have hΦdiff : ∀ u v : ℂ, Φ v - Φ u = -(((f v - f u) - L * (v - u)) / L) := by
    intro u v
    simp only [hΦ]
    field_simp
    ring
  have hlip : ∀ u ∈ closedBall u₀ r, ∀ v ∈ closedBall u₀ r, ‖Φ v - Φ u‖ ≤ 1 / 2 * ‖v - u‖ := by
    intro u hu v hv
    rw [hΦdiff, norm_neg, norm_div]
    have h := norm_sub_linear_le hf hf' hu hv
    rw [div_le_iff₀ hLn]
    have : m / 2 * ‖v - u‖ ≤ 1 / 2 * ‖v - u‖ * ‖L‖ := by
      have := norm_nonneg (v - u)
      nlinarith
    linarith
  -- `Φ` maps the disc of radius `ρ` into itself
  have hmaps : MapsTo Φ (closedBall u₀ ρ) (closedBall u₀ ρ) := by
    intro u hu
    have hu' : u ∈ closedBall u₀ r := closedBall_subset_closedBall hρr hu
    have hu0 : u₀ ∈ closedBall u₀ r := mem_closedBall_self hr.le
    rw [mem_closedBall, dist_eq_norm] at hu ⊢
    have h1 := hlip u₀ hu0 u hu'
    have hΦ0 : Φ u₀ - u₀ = -((f u₀ - w) / L) := by simp only [hΦ]; ring
    have h2 : ‖Φ u₀ - u₀‖ ≤ ρ / 2 := by
      rw [hΦ0, norm_neg, norm_div, norm_sub_rev, div_le_iff₀ hLn, hρ]
      have := norm_nonneg (w - f u₀)
      have : ‖w - f u₀‖ ≤ 2 * ‖w - f u₀‖ / m / 2 * m := by
        field_simp
        linarith
      nlinarith
    calc ‖Φ u - u₀‖ = ‖(Φ u - Φ u₀) + (Φ u₀ - u₀)‖ := by ring_nf
      _ ≤ ‖Φ u - Φ u₀‖ + ‖Φ u₀ - u₀‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖u - u₀‖ + ρ / 2 := add_le_add h1 h2
      _ ≤ ρ := by linarith
  -- the contraction on the complete disc
  have : CompleteSpace (closedBall u₀ ρ) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall u₀ ρ) := ⟨⟨u₀, mem_closedBall_self hρ0⟩⟩
  have hcon : ContractingWith (1 / 2 : NNReal)
      (hmaps.restrict Φ (closedBall u₀ ρ) (closedBall u₀ ρ)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : (x : ℂ) ∈ closedBall u₀ r := closedBall_subset_closedBall hρr x.property
    have hy : (y : ℂ) ∈ closedBall u₀ r := closedBall_subset_closedBall hρr y.property
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    have := hlip y hy x hx
    push_cast
    exact this
  set y := ContractingWith.fixedPoint _ hcon with hydef
  have hy : (hmaps.restrict Φ (closedBall u₀ ρ) (closedBall u₀ ρ)) y = y :=
    ContractingWith.fixedPoint_isFixedPt hcon
  have hΦy : Φ y = y := congrArg Subtype.val hy
  have hyr : (y : ℂ) ∈ closedBall u₀ r := closedBall_subset_closedBall hρr y.property
  refine ⟨y, y.property, ?_, ?_⟩
  · have h1 : (f y - w) / L = 0 := by
      simp only [hΦ] at hΦy
      linear_combination -hΦy
    rcases div_eq_zero_iff.mp h1 with h | h
    · linear_combination h
    · exact absurd h hL0
  · intro v hv hfv
    have hΦv : Φ v = v := by simp only [hΦ, hfv, sub_self, zero_div, sub_zero]
    have h1 := hlip y hyr v hv
    rw [hΦv, hΦy] at h1
    have h2 : ‖v - y‖ = 0 := by
      have := norm_nonneg (v - y)
      linarith
    rw [norm_eq_zero] at h2
    linear_combination h2

/-- **The holomorphic local inverse**: under the assumptions of `exists_unique_preimage` there is a
map `g` from the disc `|w - f(u₀)| ≤ mr/2` into the disc `|u - u₀| ≤ r` with `f(g(w)) = w`; it is
`2/m`-Lipschitz there and complex differentiable in the open disc. -/
theorem exists_holomorphic_inverse {f : ℂ → ℂ} {u₀ : ℂ} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ u ∈ closedBall u₀ r, DifferentiableAt ℂ f u) (hf0 : m ≤ ‖deriv f u₀‖)
    (hf' : ∀ u ∈ closedBall u₀ r, ‖deriv f u - deriv f u₀‖ ≤ m / 2) :
    ∃ g : ℂ → ℂ, (∀ w ∈ closedBall (f u₀) (m * r / 2),
        g w ∈ closedBall u₀ (2 * ‖w - f u₀‖ / m) ∧ f (g w) = w ∧
          ∀ v ∈ closedBall u₀ r, f v = w → v = g w) ∧
      (∀ w ∈ closedBall (f u₀) (m * r / 2), ∀ w' ∈ closedBall (f u₀) (m * r / 2),
        ‖g w - g w'‖ ≤ 2 / m * ‖w - w'‖) ∧
      DifferentiableOn ℂ g (ball (f u₀) (m * r / 2)) := by
  have hex : ∀ w : ℂ, ∃ u : ℂ, ‖w - f u₀‖ ≤ m * r / 2 →
      u ∈ closedBall u₀ (2 * ‖w - f u₀‖ / m) ∧ f u = w ∧
        ∀ v ∈ closedBall u₀ r, f v = w → v = u := by
    intro w
    by_cases hw : ‖w - f u₀‖ ≤ m * r / 2
    · obtain ⟨u, hu, hfu, huniq⟩ := exists_unique_preimage hr hm hf hf0 hf' hw
      exact ⟨u, fun _ => ⟨hu, hfu, huniq⟩⟩
    · exact ⟨u₀, fun h => absurd h hw⟩
  choose g hg using hex
  have hmem : ∀ w ∈ closedBall (f u₀) (m * r / 2), ‖w - f u₀‖ ≤ m * r / 2 := fun w hw => by
    rwa [mem_closedBall, dist_eq_norm] at hw
  have hgr : ∀ w ∈ closedBall (f u₀) (m * r / 2), g w ∈ closedBall u₀ r := by
    intro w hw
    have h1 := (hg w (hmem w hw)).1
    refine closedBall_subset_closedBall ?_ h1
    rw [div_le_iff₀ hm]
    linarith [hmem w hw]
  set L := deriv f u₀ with hL
  have hLn : m ≤ ‖L‖ := hf0
  -- the Lipschitz bound of the inverse
  have hlip : ∀ w ∈ closedBall (f u₀) (m * r / 2), ∀ w' ∈ closedBall (f u₀) (m * r / 2),
      ‖g w - g w'‖ ≤ 2 / m * ‖w - w'‖ := by
    intro w hw w' hw'
    have h1 := norm_sub_linear_le hf hf' (hgr w' hw') (hgr w hw)
    rw [(hg w (hmem w hw)).2.1, (hg w' (hmem w' hw')).2.1] at h1
    -- `|L| |g w - g w'| - |w - w'| ≤ (m/2) |g w - g w'|`
    have h2 : ‖L * (g w - g w')‖ - ‖w - w'‖ ≤ m / 2 * ‖g w - g w'‖ := by
      have := norm_sub_norm_le (L * (g w - g w')) (w - w')
      rw [norm_sub_rev (L * (g w - g w')) (w - w')] at this
      linarith
    rw [norm_mul] at h2
    have h3 : m * ‖g w - g w'‖ ≤ ‖L‖ * ‖g w - g w'‖ :=
      mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith [norm_nonneg (g w - g w')]
  refine ⟨g, fun w hw => hg w (hmem w hw), hlip, fun w hw => ?_⟩
  -- the derivative of the inverse
  have hw' : w ∈ closedBall (f u₀) (m * r / 2) := ball_subset_closedBall hw
  have hgw := hgr w hw'
  have hfd := (hf (g w) hgw).hasDerivAt
  have hne : deriv f (g w) ≠ 0 := by
    intro h0
    have := hf' (g w) hgw
    rw [h0, zero_sub, norm_neg] at this
    linarith
  have hcont : ContinuousAt g w := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    refine ⟨min δ₁ (m * ε / 2 / 2 + m * ε / 4), by positivity, fun y hy => ?_⟩
    have hy1 : y ∈ closedBall (f u₀) (m * r / 2) :=
      ball_subset_closedBall (hball (lt_of_lt_of_le hy (min_le_left _ _)))
    rw [dist_eq_norm] at hy ⊢
    have := hlip y hy1 w hw'
    have h4 : ‖y - w‖ < m * ε / 2 / 2 + m * ε / 4 := lt_of_lt_of_le hy (min_le_right _ _)
    calc ‖g y - g w‖ ≤ 2 / m * ‖y - w‖ := this
      _ < 2 / m * (m * ε / 2 / 2 + m * ε / 4) := by gcongr
      _ = ε := by field_simp; ring
  have hev : ∀ᶠ y in 𝓝 w, f (g y) = y := by
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    exact (hg y (hmem y (ball_subset_closedBall hy))).2.1
  exact (HasDerivAt.of_local_left_inverse hcont hfd hne hev).differentiableAt
    |>.differentiableWithinAt

end Separatrix.Dynamics
