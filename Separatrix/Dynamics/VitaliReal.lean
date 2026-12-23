module

public import Separatrix.Dynamics.Osgood

/-!
# Vitali's theorem with convergence at the real points

A uniformly bounded family of holomorphic functions on the disc `|z| < R` that converges at every
real point of the disc converges for `|z| < R/2`. The proof is elementary: if the limits at the real
points are zero, then the same holds for the difference quotient `(F(z) - F(0))/z`, which is bounded
by `2C/R`; after `n` steps `limsup |F(z)| ≤ C (2|z|/R)^n`.

* `second_order_le`: the lemma of Schwarz for the second term of the Taylor series.
* `dslope_le`: the bound of the difference quotient.
* `vitali_real_zero`, `vitali_real`: **the theorem**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex Filter Topology Metric

/-- If `|φ| ≤ B` for `|z| < r` and `φ(0) = 0`, then `|φ(z) - φ'(0) z| ≤ (4B/r²) |z|²`. -/
theorem second_order_le {φ : ℂ → ℂ} {r B : ℝ} {d : ℂ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ φ (ball 0 r)) (hB : ∀ z ∈ ball (0 : ℂ) r, ‖φ z‖ ≤ B) (h0 : φ 0 = 0)
    (hder : HasDerivAt φ d 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ‖φ z - d * z‖ ≤ 4 * B / r ^ 2 * ‖z‖ ^ 2 := by
  have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hnh : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds hm0
  have hds : ∀ z : ℂ, z ≠ 0 → dslope φ 0 z = φ z / z := fun z hz => by
    rw [dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]
  have hd1 : DifferentiableOn ℂ (dslope φ 0) (ball 0 r) := (differentiableOn_dslope hnh).mpr hd
  have hB1 : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ‖dslope φ 0 z‖ ≤ 2 * B / r := by
    intro z hz hz0
    have h1 := norm_sub_le_of_bounded hd hB hz
    rw [h0, sub_zero, sub_zero] at h1
    rw [hds z hz0, norm_div, div_le_iff₀ (norm_pos_iff.mpr hz0)]
    exact h1
  have hB2 : ∀ z ∈ ball (0 : ℂ) r, ‖dslope φ 0 z‖ ≤ 2 * B / r := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h1
    · have h2 : Tendsto (fun z => ‖dslope φ 0 z‖) (𝓝[≠] 0) (𝓝 ‖dslope φ 0 0‖) :=
        ((hd1.continuousOn.continuousAt hnh).norm).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h2 ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with z h3 h4
      exact hB1 z h4 h3
    · exact hB1 z hz h1
  have h1 := norm_sub_le_of_bounded hd1 hB2 hz
  have h2 : dslope φ 0 0 = d := by rw [dslope_same, hder.deriv]
  rw [h2, sub_zero] at h1
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [h0]
    simp
  · have h3 : φ z - d * z = z * (dslope φ 0 z - d) := by
      rw [hds z hz0]
      field_simp
    rw [h3, norm_mul]
    calc ‖z‖ * ‖dslope φ 0 z - d‖ ≤ ‖z‖ * (2 * (2 * B / r) / r * ‖z‖) := by gcongr
      _ = _ := by field_simp; ring

/-- If `|φ| ≤ B` for `|z| < r`, then `|(φ(z) - φ(0))/z| ≤ 2B/r`. -/
theorem dslope_le {φ : ℂ → ℂ} {r B : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ φ (ball 0 r))
    (hB : ∀ z ∈ ball (0 : ℂ) r, ‖φ z‖ ≤ B) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ‖dslope φ 0 z‖ ≤ 2 * B / r := by
  have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hnh : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds hm0
  have hd1 : DifferentiableOn ℂ (dslope φ 0) (ball 0 r) := (differentiableOn_dslope hnh).mpr hd
  have hB1 : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ‖dslope φ 0 z‖ ≤ 2 * B / r := by
    intro z hz hz0
    have h1 := norm_sub_le_of_bounded hd hB hz
    rw [sub_zero] at h1
    rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hz0)]
    exact h1
  rcases eq_or_ne z 0 with rfl | h1
  · have h2 : Tendsto (fun z => ‖dslope φ 0 z‖) (𝓝[≠] 0) (𝓝 ‖dslope φ 0 0‖) :=
      ((hd1.continuousOn.continuousAt hnh).norm).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with z h3 h4
    exact hB1 z h4 h3
  · exact hB1 z hz h1

/-- A uniformly bounded family of holomorphic functions on `|z| < R` that tends to zero at the real
points satisfies `limsup |F(z)| ≤ C (2|z|/R)^n` for every `n`. -/
theorem vitali_real_zero {ι : Type*} {l : Filter ι} {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∀ (C : ℝ) (F : ι → ℂ → ℂ),
      (∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖F i z‖ ≤ C) →
      (∀ t : ℝ, |t| < R → Tendsto (fun i => F i t) l (𝓝 0)) →
      ∀ z ∈ ball (0 : ℂ) R, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ‖F i z‖ ≤ C * (2 * ‖z‖ / R) ^ n + ε := by
  induction n with
  | zero =>
    intro C F hF _ z hz ε hε
    filter_upwards [hF] with i hi
    have := hi.2 z hz
    rw [pow_zero, mul_one]
    linarith
  | succ n ih =>
    intro C F hF hlim z hz ε hε
    have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    have hnh : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds hm0
    have hreal : ∀ t : ℝ, |t| < R → ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) R := fun t ht => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have h00 : Tendsto (fun i => F i 0) l (𝓝 0) := by
      have := hlim 0 (by rwa [abs_zero])
      simpa using this
    -- the difference quotient
    have hG : ∀ᶠ i in l, DifferentiableOn ℂ (dslope (F i) 0) (ball 0 R) ∧
        ∀ z ∈ ball (0 : ℂ) R, ‖dslope (F i) 0 z‖ ≤ 2 * C / R := by
      filter_upwards [hF] with i hi
      exact ⟨(differentiableOn_dslope hnh).mpr hi.1, fun z hz => dslope_le hR hi.1 hi.2 hz⟩
    have hne : ∀ t : ℝ, |t| < R → t ≠ 0 →
        Tendsto (fun i => dslope (F i) 0 (t : ℂ)) l (𝓝 0) := by
      intro t ht ht0
      have ht1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have h1 : (fun i => dslope (F i) 0 (t : ℂ)) = fun i => (F i t - F i 0) / t := by
        funext i
        rw [dslope_of_ne _ ht1, slope_def_field, sub_zero]
      rw [h1]
      have h2 := ((hlim t ht).sub h00).div_const (t : ℂ)
      rwa [sub_zero, zero_div] at h2
    have hG0 : ∀ t : ℝ, |t| < R → Tendsto (fun i => dslope (F i) 0 (t : ℂ)) l (𝓝 0) := by
      intro t ht
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [Metric.tendsto_nhds]
        intro δ hδ
        obtain ⟨B, hBd⟩ : ∃ B, B = 2 * (2 * C / R) / R := ⟨_, rfl⟩
        obtain ⟨s, hs0, hsR, hsB⟩ : ∃ s : ℝ, 0 < s ∧ s < R ∧ |B| * s < δ / 2 := by
          refine ⟨min (R / 2) (δ / (4 * (|B| + 1))), by positivity,
            (min_le_left _ _).trans_lt (by linarith), ?_⟩
          have h1 : |B| * min (R / 2) (δ / (4 * (|B| + 1)))
              ≤ (|B| + 1) * (δ / (4 * (|B| + 1))) :=
            mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
          have h2 : (|B| + 1) * (δ / (4 * (|B| + 1))) = δ / 4 := by field_simp
          linarith
        have hs : |s| < R := by rwa [abs_of_pos hs0]
        have h3 := (Metric.tendsto_nhds.mp (hne s hs hs0.ne')) (δ / 2) (half_pos hδ)
        filter_upwards [hG, h3] with i hi h4
        rw [dist_zero_right] at h4 ⊢
        have h5 := norm_sub_le_of_bounded hi.1 hi.2 (hreal s hs)
        rw [← hBd, sub_zero, Complex.norm_real, Real.norm_of_nonneg hs0.le] at h5
        have h6 : B * s ≤ |B| * s := mul_le_mul_of_nonneg_right (le_abs_self B) hs0.le
        have h7 := norm_sub_norm_le (dslope (F i) 0 0) (dslope (F i) 0 (s : ℂ))
        rw [norm_sub_rev] at h7
        rw [Complex.ofReal_zero]
        linarith
      · exact hne t ht ht0
    have hz1 : 0 < ‖z‖ + 1 := by positivity
    have h1 := ih (2 * C / R) (fun i => dslope (F i) 0) hG hG0 z hz (ε / (2 * (‖z‖ + 1)))
      (by positivity)
    have h2 := (Metric.tendsto_nhds.mp h00) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with i h3 h4
    rw [dist_zero_right] at h4
    have h5 : F i z = F i 0 + z * dslope (F i) 0 z := by
      have := sub_smul_dslope (F i) 0 z
      rw [sub_zero, smul_eq_mul] at this
      rw [this]
      ring
    have h6 : ‖z‖ * ‖dslope (F i) 0 z‖
        ≤ ‖z‖ * (2 * C / R * (2 * ‖z‖ / R) ^ n + ε / (2 * (‖z‖ + 1))) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have h7 : ‖z‖ * (ε / (2 * (‖z‖ + 1))) ≤ ε / 2 := by
      have h8 : ε / 2 = (‖z‖ + 1) * (ε / (2 * (‖z‖ + 1))) := by field_simp
      rw [h8]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 : ‖z‖ * (2 * C / R * (2 * ‖z‖ / R) ^ n) = C * (2 * ‖z‖ / R) ^ (n + 1) := by
      rw [pow_succ]
      ring
    have h9 : ‖F i z‖ ≤ ‖F i 0‖ + ‖z‖ * ‖dslope (F i) 0 z‖ := by
      rw [h5, ← norm_mul]
      exact norm_add_le _ _
    rw [mul_add, h8] at h6
    linarith

/-- **Vitali's theorem**: a family of holomorphic functions on `|z| < R`, eventually bounded by `C`,
that converges at every real point of the disc converges at every point with `|z| < R/2`. -/
theorem vitali_real {l : Filter ℝ} [l.NeBot] {R C : ℝ} (hR : 0 < R) {F : ℝ → ℂ → ℂ}
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖F i z‖ ≤ C)
    (hlim : ∀ t : ℝ, |t| < R → ∃ w : ℂ, Tendsto (fun i => F i t) l (𝓝 w)) {z : ℂ}
    (hz : ‖z‖ < R / 2) : ∃ w : ℂ, Tendsto (fun i => F i z) l (𝓝 w) := by
  have h1 : ∀ᶠ p in l ×ˢ l, DifferentiableOn ℂ (fun z => F p.1 z - F p.2 z) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, ‖F p.1 z - F p.2 z‖ ≤ 2 * C := by
    filter_upwards [hF.prod_inl l, hF.prod_inr l] with p h2 h3
    refine ⟨h2.1.sub h3.1, fun z hz => ?_⟩
    have := norm_sub_le (F p.1 z) (F p.2 z)
    linarith [h2.2 z hz, h3.2 z hz]
  have h2 : ∀ t : ℝ, |t| < R → Tendsto (fun p : ℝ × ℝ => F p.1 t - F p.2 t) (l ×ˢ l) (𝓝 0) := by
    intro t ht
    obtain ⟨w, hw⟩ := hlim t ht
    have h3 := (hw.comp tendsto_fst).sub (hw.comp (tendsto_snd (f := l) (g := l)))
    rwa [sub_self] at h3
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    linarith [norm_nonneg z]
  have hq0 : 0 ≤ 2 * ‖z‖ / R := by positivity
  have hq1 : 2 * ‖z‖ / R < 1 := by
    rw [div_lt_one hR]
    linarith
  have h3 : Tendsto (fun p : ℝ × ℝ => dist (F p.1 z) (F p.2 z)) (l ×ˢ l) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h4 : Tendsto (fun n : ℕ => 2 * C * (2 * ‖z‖ / R) ^ n) atTop (𝓝 (2 * C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _
    rw [mul_zero] at h4
    obtain ⟨n, hn⟩ := (h4.eventually_lt_const (half_pos hε)).exists
    filter_upwards [vitali_real_zero hR n (2 * C) (fun (p : ℝ × ℝ) z => F p.1 z - F p.2 z) h1 h2 z
      hzR (ε / 4) (by positivity)] with p h5
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    linarith
  have h4 : Cauchy (l.map fun i => F i z) :=
    cauchy_map_iff'.mpr (tendsto_uniformity_iff_dist_tendsto_zero.mpr h3)
  exact CompleteSpace.complete h4

end Separatrix.Dynamics
