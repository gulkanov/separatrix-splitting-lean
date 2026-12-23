module

public import Separatrix.Dynamics.SharpProp22
public import Separatrix.Dynamics.SharpRange

/-!
# Two independent weak amplitudes of order `o(h)`, in the original variables

An addition to the paper. Proposition 2.2 and Remark 2.4 for `|s|, |r| = o(h)`.

* `prop_2_2_splitDet_sharp`: Proposition 2.2 for the splitting determinant (2.5) (the proof is that
  of `prop_2_2_splitDet`).
* `Main.remark_2_4_sharp`: **Remark 2.4 in this range**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-- **Proposition 2.2 for the splitting determinant (2.5) and `s, r = o(h)`**: the statement of
`prop_2_2_splitDet` for real `s ≠ 0`, `r` with `|s|, |r| ≤ ρh`, `ρ = ρ(ε)`, `|r| ≥ e^{-2a/h}`. -/
theorem prop_2_2_splitDet_sharp (μ : ℝ) {ν₀ ε : ℝ} (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ ρ : ℝ, 0 < h₀ ∧ 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ s r : ℝ, s ≠ 0 → |s| ≤ ρ * h → |r| ≤ ρ * h → Real.exp (-(2 * aSing / h)) ≤ |r| →
        SplitAtDim (V22 μ s r) (ν, 1 / h)
          (8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ * s * r * Lh h) (ε * |s| * |r| * Lh h) := by
  obtain ⟨h₁, δ, hh₁, hδ, hmain⟩ := prop_2_2_sharp μ ν₀ hν₀ ε hε
  obtain ⟨h₂, hh₂, hsmall⟩ := Two.exists_gen_small (M := TrigPoly.cos 4) (b := b22)
    (R₀ := ‖(μ : ℂ)‖) cos4_meanZero b22_nonneg b22_summable (norm_nonneg _)
  obtain ⟨e, h₃, B, he, hh₃, -, hent⟩ := entries_joint μ
  obtain ⟨h₄, hh₄, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le 2 he))
  refine ⟨min (min h₁ h₂) (min h₃ h₄), min δ 1, by positivity, by positivity,
    fun h hh hlt ν hν s r hs0 hs hr hr0 => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  obtain ⟨s1, s2⟩ := hsm h hh l4
  have hρ1 : min δ 1 * h ≤ h :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le).trans (le_of_eq (one_mul h))
  have hρδ : min δ 1 * h ≤ δ * h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
  have ns : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have nr : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have H := hsmall h hh l2 ν (c22 μ s r) (c22_bd le_rfl (by rw [ns]; linarith)
    (by rw [nr]; linarith))
  have hKe := Kc_c22 μ s r
  have hKV : ∀ β, Two.Kc (c22 μ s r) (Two.toC β) = ((1 + V22 μ s r β : ℝ) : ℂ) := by
    intro β
    rw [hKe, Two.KMf_real, Vpert_combTP]
  have hKan : AnalyticOnNhd ℂ (Two.Kc (c22 μ s r)) (polyStrip 1) := by
    rw [hKe]
    exact Two.analyticOnNhd_KMf _ _ _ _ _
  have hKb := Two.norm_KMf_le (dilate2 (TrigPoly.cos 2)) (combTP s r) μ ((1 : ℝ) : ℂ)
  rw [← hKe] at hKb
  have hK : ∀ α ∈ polyStrip 1, conj (Two.Kc (c22 μ s r) (conj α.1, conj α.2))
      = Two.Kc (c22 μ s r) α := fun α _ => by
    rw [hKe]
    exact Two.conj_KMf _ _ _ _ _
  have hVe : ∀ β, V22 μ s r (-β) = V22 μ s r β := fun β => by
    rw [← Vpert_combTP]
    exact Two.Vpert_neg _ _ _ _ _
  refine H.splitAtDim hKan hKb hK hKV hVe ?_
  have h3 : (hessM (Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0) 0).det = F22 μ h ν s r :=
    (hent h hh l3 ν).2.2 s (by rw [mem_ball_zero_iff, ns]; linarith) r
      (by rw [mem_ball_zero_iff, nr]; linarith)
  have h4 := hmain h hh l1 ν hν (s : ℂ) (r : ℂ) (Complex.ofReal_ne_zero.mpr hs0)
    (by rw [ns]; exact hs.trans hρδ) (by rw [nr]; exact hr.trans hρδ) (by rw [nr]; exact hr0)
  simp only at h4
  rw [ns, nr, ← h3] at h4
  refine le_trans (le_of_eq ?_) h4
  congr 1
  push_cast
  ring

/-- Remark 2.4 for amplitudes of order `o(h)` and `ω̄₂ > 0`. -/
theorem remark_2_4_sharp_pos {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (ε' : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ ρ * (g * √η / ω₂) → |ε₂| / (J * g ^ 2) ≤ ρ * (g * √η / ω₂) →
      Real.exp (-(π / (g * √η / ω₂))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (V22 ε' ε₁ ε₂) (omegaH ω₁ ω₂ η)
          (8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))))
          (δ * (|ε₁| * |ε₂| / √η * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨h₀, ρ, hh₀, hρ, hmain⟩ := prop_2_2_splitDet_sharp (ε' / (J * g ^ 2))
    (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (ε := δ * g ^ 3 / ω₂) (by positivity) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ hh₀] with η hη ε₁ ε₂ h0 h1 h2 h2'
  obtain ⟨hη0, hh0, hlt, hν⟩ := hη
  have e₁ : |ε₁ / (J * g ^ 2)| = |ε₁| / (J * g ^ 2) := by rw [abs_div, abs_of_pos hJg]
  have e₂ : |ε₂ / (J * g ^ 2)| = |ε₂| / (J * g ^ 2) := by rw [abs_div, abs_of_pos hJg]
  have ea : 2 * aSing / (g * √η / ω₂) = π / (g * √η / ω₂) := by
    rw [aSing]
    congr 1
    ring
  have h0dim := hmain (g * √η / ω₂) hh0 hlt (ω₁ * √η / g) hν (ε₁ / (J * g ^ 2))
    (ε₂ / (J * g ^ 2)) (div_ne_zero h0 hJg.ne') (by rw [e₁]; exact h1) (by rw [e₂]; exact h2)
    (by rw [e₂, ea]; exact h2')
  have h3 := splitAt_of_dimless hJ hg (V22_scale hJ hg ε' ε₁ ε₂)
    (omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne') (V22_neg ε' ε₁ ε₂) h0dim
  have e4 : (J * g) ^ 2 * (8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
        * (ε₁ / (J * g ^ 2)) * (ε₂ / (J * g ^ 2)) * Lh (g * √η / ω₂))
      = 8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
        * (ε₁ * ε₂ / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    calc _ = 8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) * ((J * g) ^ 2
          * (ε₁ / (J * g ^ 2) * (ε₂ / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [Lh_original hJ hg hω₂ hη0 ε₁ ε₂]
          ring
  have e5 : (J * g) ^ 2 * (δ * g ^ 3 / ω₂ * |ε₁ / (J * g ^ 2)| * |ε₂ / (J * g ^ 2)|
        * Lh (g * √η / ω₂))
      = δ * (|ε₁| * |ε₂| / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    rw [e₁, e₂]
    calc _ = δ * g ^ 3 / ω₂ * ((J * g) ^ 2
          * (|ε₁| / (J * g ^ 2) * (|ε₂| / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [Lh_original hJ hg hω₂ hη0 |ε₁| |ε₂|]
          field_simp
  rw [e4, e5] at h3
  exact h3

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Remark 2.4 for amplitudes of order `o(h)`.** For the strong term `ε' cos 4α₂` and the weak
perturbation `ε₁ cos α₁ + ε₂ cos α₂`, for a fixed `ε'` and every `δ > 0` there is `ρ > 0` such that
for small `η` the formula
`Δ = (8|ω̄₂|/g³) G(μ) ε₁ ε₂ η^{-1/2} exp[-π|ω̄₂|/(2g√η)]` holds with a relative error of at most `δ`
for all `ε₁ ≠ 0`, `ε₂` with `|ε₁|/(Jg²), |ε₂|/(Jg²) ≤ ρh`, `|ε₂|/(Jg²) ≥ e^{-π/h}`,
`h = g√η/|ω̄₂|`; the trajectories exist and are unique. -/
theorem remark_2_4_sharp {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (ε' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
      |ε₂| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
      Real.exp (-(π / (g * √η / |ω₂|))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (fun α => ε₁ * Real.cos α.1 + ε₂ * Real.cos α.2 + ε' * Real.cos (4 * α.2))
          (omegaH ω₁ ω₂ η)
          (8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * |8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))|) := by
  have hω0 : 0 < |ω₂| := abs_pos.mpr hω₂
  obtain ⟨-, -, hG, ⟨-, hT, -⟩, -⟩ := theorem_2 (ω₁ := ω₁) hJ hg hω₂ (c := 5) (by norm_num) one_pos
  obtain ⟨G, hGdef⟩ : ∃ G, G = Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) :=
    ⟨_, rfl⟩
  have hG0 : 0 < G := by
    have h1 := (hG (ε' / (J * g ^ 2))).2.2
    rw [← hGdef] at h1
    have h2 : 0 ≤ Tex 1 * (ε' / (J * g ^ 2)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 := Real.pi_pos
    nlinarith
  have hc : 0 < 8 * |ω₂| / g ^ 3 * G := by positivity
  have key : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) → |ε₂| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
      Real.exp (-(π / (g * √η / |ω₂|))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (V22 ε' ε₁ ε₂) (omegaH ω₁ ω₂ η)
          (8 * |ω₂| / g ^ 3 * G * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (8 * |ω₂| / g ^ 3 * G)
            * (|ε₁| * |ε₂| / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
    rw [hGdef] at hc ⊢
    rcases lt_or_gt_of_ne hω₂ with h | h
    · rw [abs_of_neg h] at hc ⊢
      obtain ⟨ρ, hρ, hev⟩ := remark_2_4_sharp_pos (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) ε'
        (mul_pos hδ hc)
      refine ⟨ρ, hρ, ?_⟩
      filter_upwards [hev] with η hη ε₁ ε₂ h0 h1 h2 h3
      have h4 := hη ε₁ ε₂ h0 h1 h2 h3
      rw [omegaH_reflect, ← V22_reflect] at h4
      exact h4.of_reflect
    · rw [abs_of_pos h] at hc ⊢
      exact remark_2_4_sharp_pos hJ hg h ε' (mul_pos hδ hc)
  rw [← hGdef]
  obtain ⟨ρ, hρ, hkey⟩ := key
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hkey, self_mem_nhdsWithin] with η hη hη0 ε₁ ε₂ h0 h1 h2 h3
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have h4 := hη ε₁ ε₂ h0 h1 h2 h3
  have e : |8 * |ω₂| / g ^ 3 * G * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
      = 8 * |ω₂| / g ^ 3 * G
        * (|ε₁| * |ε₂| / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))) := by
    rw [abs_mul, abs_of_pos hc, abs_mul, abs_div, abs_mul, abs_of_pos hs,
      abs_of_pos (Real.exp_pos _)]
  rw [e]
  rw [mul_assoc δ] at h4
  exact h4

end Separatrix.Main
