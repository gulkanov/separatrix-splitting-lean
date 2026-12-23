module

public import Separatrix.Dynamics.Geometry
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Lemma 5.1: the existence of the label trajectory

The ODE of Lemma 5.1 is `U' = 1 + Φ(t, U)`, `U(0) = u₀`,
considered on `[-t_*, 0]`, where the field `Φ` is defined in the tube
`|u - u₀ - t| ≤ ρ(t)` and satisfies `|Φ| ≤ K/(δ + |t|)` there. We cut the field off by the
radial retraction onto the tube, solve the cut-off problem by the Picard–Lindelöf theorem of
Mathlib, and show by the a priori bound of Step 4 (`lemma_5_1_step4`) that the solution stays
strictly inside the tube, so it solves the original problem.

* `discRetr`, `discRetr_mem`, `discRetr_of_mem`, `discRetr_lip`, `continuous_discRetr`: the
  radial retraction onto a closed disc; it is `2`-Lipschitz.
* `lemma_5_1_existence`: **the existence of the solution in Lemma 5.1**: if `Φ` is continuous on
  the tube, Lipschitz in `u` on every slice, bounded by `K/(δ + |t|)` and
  `K log(1 + |t|/δ) < ρ(t)`, then the solution exists on `[-t_*, 0]` and satisfies
  `|U(t) - u₀ - t| ≤ K log(1 + |t|/δ)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric
open scoped NNReal

/-- The radial retraction onto the closed disc `|u - c| ≤ ρ`. -/
def discRetr (c : ℂ) (ρ : ℝ) (u : ℂ) : ℂ := c + ((ρ / max ρ ‖u - c‖ : ℝ) : ℂ) * (u - c)

theorem discRetr_mem {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) : ‖discRetr c ρ u - c‖ ≤ ρ := by
  have hm : 0 < max ρ ‖u - c‖ := lt_max_of_lt_left hρ
  simp only [discRetr, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

theorem discRetr_of_mem {c u : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hu : ‖u - c‖ ≤ ρ) :
    discRetr c ρ u = u := by
  simp only [discRetr, max_eq_left hu, div_self hρ.ne', Complex.ofReal_one, one_mul]
  ring

/-- The radial retraction onto a disc is `2`-Lipschitz. -/
theorem discRetr_lip {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (u v : ℂ) :
    ‖discRetr c ρ u - discRetr c ρ v‖ ≤ 2 * ‖u - v‖ := by
  have hmx0 : 0 < max ρ ‖u - c‖ := lt_max_of_lt_left hρ
  have hmy0 : 0 < max ρ ‖v - c‖ := lt_max_of_lt_left hρ
  have hs0 : 0 ≤ ρ / max ρ ‖u - c‖ := by positivity
  have hs1 : ρ / max ρ ‖u - c‖ ≤ 1 := (div_le_one hmx0).mpr (le_max_left _ _)
  have heq : discRetr c ρ u - discRetr c ρ v =
      ((ρ / max ρ ‖u - c‖ : ℝ) : ℂ) * (u - v) +
        ((ρ / max ρ ‖u - c‖ - ρ / max ρ ‖v - c‖ : ℝ) : ℂ) * (v - c) := by
    simp only [discRetr]
    push_cast
    ring
  rw [heq]
  have h1 : ‖((ρ / max ρ ‖u - c‖ : ℝ) : ℂ) * (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    calc ρ / max ρ ‖u - c‖ * ‖u - v‖ ≤ 1 * ‖u - v‖ := by gcongr
      _ = ‖u - v‖ := one_mul _
  have h2 : ‖((ρ / max ρ ‖u - c‖ - ρ / max ρ ‖v - c‖ : ℝ) : ℂ) * (v - c)‖ ≤ ‖u - v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hy : ‖v - c‖ ≤ max ρ ‖v - c‖ := le_max_right _ _
    have hdiff : ρ / max ρ ‖u - c‖ - ρ / max ρ ‖v - c‖ =
        ρ * (max ρ ‖v - c‖ - max ρ ‖u - c‖) / (max ρ ‖u - c‖ * max ρ ‖v - c‖) := by
      field_simp
    have hmm : |max ρ ‖v - c‖ - max ρ ‖u - c‖| ≤ |‖v - c‖ - ‖u - c‖| := by
      have := abs_max_sub_max_le_abs ‖v - c‖ ‖u - c‖ ρ
      rwa [max_comm ‖v - c‖, max_comm ‖u - c‖] at this
    have hn : |‖v - c‖ - ‖u - c‖| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]
      have := abs_norm_sub_norm_le (u - c) (v - c)
      rwa [sub_sub_sub_cancel_right] at this
    rw [hdiff, abs_div, abs_mul, abs_of_pos hρ, abs_of_pos (mul_pos hmx0 hmy0)]
    calc ρ * |max ρ ‖v - c‖ - max ρ ‖u - c‖| / (max ρ ‖u - c‖ * max ρ ‖v - c‖) * ‖v - c‖
        ≤ ρ * |max ρ ‖v - c‖ - max ρ ‖u - c‖| / (max ρ ‖u - c‖ * max ρ ‖v - c‖) *
            max ρ ‖v - c‖ := by gcongr
      _ = ρ / max ρ ‖u - c‖ * |max ρ ‖v - c‖ - max ρ ‖u - c‖| := by
          field_simp
      _ ≤ 1 * |max ρ ‖v - c‖ - max ρ ‖u - c‖| := by gcongr
      _ ≤ ‖u - v‖ := by linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add h1 h2
    _ = 2 * ‖u - v‖ := by ring

theorem continuous_discRetr {X : Type*} [TopologicalSpace X] {c : X → ℂ} {ρ : X → ℝ}
    {u : X → ℂ} (hc : Continuous c) (hρ : Continuous ρ) (hu : Continuous u)
    (hρ0 : ∀ x, 0 < ρ x) : Continuous fun x => discRetr (c x) (ρ x) (u x) := by
  have hmax : Continuous fun x => max (ρ x) ‖u x - c x‖ := hρ.max (hu.sub hc).norm
  have hdiv : Continuous fun x => ρ x / max (ρ x) ‖u x - c x‖ :=
    hρ.div hmax (fun x => (lt_max_of_lt_left (hρ0 x)).ne')
  exact hc.add ((Complex.continuous_ofReal.comp hdiv).mul (hu.sub hc))

/-- **Lemma 5.1: the existence of the label trajectory.** Let `Φ` be continuous on the tube
`|u - u₀ - t| ≤ ρ(t)`, `t ∈ [-t_*, 0]`, Lipschitz in `u` on every slice of the tube, and
`|Φ| ≤ K/(δ + |t|)` there. If `K log(1 + |t|/δ) < ρ(t)`, then the problem `U' = 1 + Φ(t, U)`,
`U(0) = u₀`, has a solution on `[-t_*, 0]`, and `|U(t) - u₀ - t| ≤ K log(1 + |t|/δ)`. -/
theorem lemma_5_1_existence {Φ : ℝ → ℂ → ℂ} {ρ : ℝ → ℝ} {u₀ : ℂ} {δ K tS : ℝ} {Lip : ℝ≥0}
    (hδ : 0 < δ) (hK : 0 ≤ K) (htS : 0 ≤ tS) (hρc : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t)
    (hΦc : ContinuousOn (Function.uncurry Φ)
      {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ ρ p.1})
    (hΦlip : ∀ t ∈ Icc (-tS) 0, LipschitzOnWith Lip (Φ t) (closedBall (u₀ + t) (ρ t)))
    (hΦb : ∀ t ∈ Icc (-tS) 0, ∀ u : ℂ, ‖u - (u₀ + t)‖ ≤ ρ t → ‖Φ t u‖ ≤ K / (δ + |t|))
    (hstrict : ∀ t ∈ Icc (-tS) 0, K * Real.log (1 + |t| / δ) < ρ t) :
    ∃ U : ℝ → ℂ, U 0 = u₀ ∧ ∀ t ∈ Icc (-tS) 0,
      HasDerivAt U (1 + Φ t (U t)) t ∧ ‖U t - u₀ - t‖ ≤ K * Real.log (1 + |t| / δ) := by
  -- the clamped time and the cut-off field
  set τ : ℝ → ℝ := fun t => max (-tS) (min 0 t) with hτ
  have hτc : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτmem : ∀ t, τ t ∈ Icc (-tS) 0 := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hτid : ∀ t ∈ Icc (-tS) 0, τ t = t := fun t ht => by
    simp only [hτ, min_eq_right ht.2, max_eq_right ht.1]
  set P : ℝ → ℂ → ℂ := fun t x => discRetr (u₀ + τ t) (ρ (τ t)) x with hP
  have hPmem : ∀ t x, ‖P t x - (u₀ + τ t)‖ ≤ ρ (τ t) := fun t x => discRetr_mem (hρ0 _) x
  set f : ℝ → ℂ → ℂ := fun t x => 1 + Φ (τ t) (P t x) with hf
  have hfb : ∀ t x, ‖f t x‖ ≤ 1 + K / δ := by
    intro t x
    have h1 := hΦb (τ t) (hτmem t) (P t x) (hPmem t x)
    have h2 : K / (δ + |τ t|) ≤ K / δ := by
      apply div_le_div_of_nonneg_left hK hδ
      linarith [abs_nonneg (τ t)]
    calc ‖f t x‖ ≤ ‖(1 : ℂ)‖ + ‖Φ (τ t) (P t x)‖ := norm_add_le _ _
      _ ≤ 1 + K / δ := by rw [norm_one]; linarith
  have hflip : ∀ t, LipschitzWith (2 * Lip) (f t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hx : P t x ∈ closedBall (u₀ + τ t) (ρ (τ t)) := mem_closedBall_iff_norm.mpr (hPmem t x)
    have hy : P t y ∈ closedBall (u₀ + τ t) (ρ (τ t)) := mem_closedBall_iff_norm.mpr (hPmem t y)
    have h1 := (hΦlip (τ t) (hτmem t)).dist_le_mul _ hx _ hy
    have h2 := discRetr_lip (c := u₀ + τ t) (hρ0 (τ t)) x y
    simp only [hf, dist_eq_norm, add_sub_add_left_eq_sub] at h1 ⊢
    calc ‖Φ (τ t) (P t x) - Φ (τ t) (P t y)‖ ≤ Lip * ‖P t x - P t y‖ := h1
      _ ≤ Lip * (2 * ‖x - y‖) := by gcongr
      _ = ((2 * Lip : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hfc : ∀ x, Continuous fun t => f t x := by
    intro x
    have hg : Continuous fun t => (τ t, P t x) :=
      hτc.prodMk (continuous_discRetr (continuous_const.add (Complex.continuous_ofReal.comp hτc))
        (hρc.comp hτc) continuous_const (fun t => hρ0 _))
    have := hΦc.comp_continuous hg (fun t => ⟨hτmem t, hPmem t x⟩)
    exact continuous_const.add this
  -- the Picard–Lindelöf theorem on `[-tS - 1, 1]`
  set L : ℝ≥0 := ⟨1 + K / δ, by positivity⟩ with hL
  set a : ℝ≥0 := ⟨(1 + K / δ) * (tS + 1), by positivity⟩ with ha
  have ht₀ : (0 : ℝ) ∈ Icc (-tS - 1) 1 := ⟨by linarith, by norm_num⟩
  have hPL : IsPicardLindelof f (⟨0, ht₀⟩ : Icc (-tS - 1) 1) u₀ a 0 L (2 * Lip) := by
    refine ⟨fun t _ => (hflip t).lipschitzOnWith, fun x _ => (hfc x).continuousOn,
      fun t _ x _ => hfb t x, ?_⟩
    have hLv : (L : ℝ) = 1 + K / δ := rfl
    have hav : (a : ℝ) = (1 + K / δ) * (tS + 1) := rfl
    have h0 : ((⟨0, ht₀⟩ : Icc (-tS - 1) 1) : ℝ) = 0 := rfl
    rw [hLv, hav, NNReal.coe_zero, sub_zero, h0, max_eq_right (by linarith)]
    exact le_of_eq (by ring)
  obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α 0 = u₀ := hα0
  have hd : ∀ t ∈ Icc (-tS) 0, HasDerivAt α (1 + Φ t (discRetr (u₀ + t) (ρ t) (α t))) t := by
    intro t ht
    have h1 := hαd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := h1.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    simp only [hf, hP, hτid t ht] at h2
    exact h2
  have he : ∀ t ∈ Icc (-tS) 0, ‖Φ t (discRetr (u₀ + t) (ρ t) (α t))‖ ≤ K / (δ + |t|) :=
    fun t ht => hΦb t ht _ (discRetr_mem (hρ0 t) _)
  have hbound : ∀ t ∈ Icc (-tS) 0, ‖α t - u₀ - t‖ ≤ K * Real.log (1 + |t| / δ) :=
    fun t ht => lemma_5_1_step4 (e := fun s => Φ s (discRetr (u₀ + s) (ρ s) (α s))) hδ hα0'
      hd he ht
  refine ⟨α, hα0', fun t ht => ⟨?_, hbound t ht⟩⟩
  have hin : ‖α t - (u₀ + t)‖ ≤ ρ t := by
    rw [sub_add_eq_sub_sub]
    exact (hbound t ht).trans (hstrict t ht).le
  have := hd t ht
  rwa [discRetr_of_mem (hρ0 t) hin] at this

end Separatrix.Dynamics
