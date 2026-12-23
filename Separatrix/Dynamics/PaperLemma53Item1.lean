module

public import Separatrix.Dynamics.PaperLemma53
public import Separatrix.Dynamics.Existence56

/-!
# Lemma 5.3, item 1, in the form of the paper

Section 5.3. For a label `u₀ ∈ 𝒰^{1/8}_κ` and `|ε| ≤ c₃ δ(u₀)^Λ`, `Λ = 2C_S + 1 = 93`, the
perturbed solution exists on `[-t_*, 0]` and deviates from the background solution
`q_B = q⁰(U)`, `v_B = ψ₀(U)(1 + E^u) - ϖ sin q⁰(U)` by at most `C₃|ε|δ(u₀)^{-Λ}` (estimate (5.15)).

* `bg_solution`: the background solution solves system (5.6) with `V = 0`, starts on the local
  manifold, and satisfies the bounds of Lemma 5.1 (`|v_B| ≤ 8/d`, `S_B ≤ 46/d²` for `d ≤ 1`).
* `lemma_5_3_item1_paper`: **Lemma 5.3, item 1**, from the abstract form in
  `Dynamics/Continuation.lean`, `Dynamics/Existence56.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

section

variable {ι : Type*} [Fintype ι]

/-- The background solution `v_B` of Section 5.3 (formula (5.13)). -/
def vBg (M : TrigPoly) (h : ℝ) (z θ : ℂ) (U : ℝ → ℂ) (t : ℝ) : ℂ :=
  psi0 (U t) * (1 + Eu (TSol M h) (U t) (θ + t / h) z)
    - varpi M h z θ t * Complex.sin (q0C (U t))

/-- `S₁`, a bound of `S_B` for `d(t) > 1`. -/
def S1b : ℝ := (33 + 32 * Real.cosh (2 * tStar + 1)) * (aSing + tStar) ^ 2

/-- `V₁`, a bound of `|v_B|` for `d(t) > 1`. -/
def V1b : ℝ := 9 * (aSing + tStar) + S1b

theorem S1b_pos : 0 < S1b := by
  have h1 := aSing_pos
  have h2 := tStar_pos
  have h3 := Real.cosh_pos (2 * tStar + 1)
  unfold S1b
  positivity

/-- The bounds of `S_B` and `v_B` in the tube of Lemma 5.1, if `|E^u| ≤ 1/10` and
`|ϖ| ≤ w ≤ min(d/40, 1)`. -/
theorem bg_bounds {M : TrigPoly} {h κ : ℝ} {z θ u₀ : ℂ} {U : ℝ → ℂ} {t w : ℝ}
    (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh0 : 0 < κ * h) (ht : t ∈ Icc (-tStar) 0)
    (hU : ‖U t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8)
    (hst : (U t).re < 0 ∨ |(U t).im| < π / 2)
    (hEb : ‖Eu (TSol M h) (U t) (θ + t / h) z‖ ≤ 1 / 10) (hϖt : ‖varpi M h z θ t‖ ≤ w)
    (hw : w ≤ (dltU u₀ + |t|) / 40) (hw1 : w ≤ 1) :
    (dltU u₀ + |t| ≤ 1 → SB (fun s => q0C (U s)) t ≤ 46 / (dltU u₀ + |t|) ^ 2 ∧
      ‖vBg M h z θ U t‖ ≤ 8 / (dltU u₀ + |t|)) ∧
    (1 < dltU u₀ + |t| → SB (fun s => q0C (U s)) t ≤ S1b ∧ ‖vBg M h z θ U t‖ ≤ V1b) := by
  have hδ : 0 < dltU u₀ := lt_of_lt_of_le hκh0 hu₀.1
  have hd : 0 < dltU u₀ + |t| := by positivity
  have hw0 : 0 ≤ w := (norm_nonneg _).trans hϖt
  have hsin : Complex.sin (q0C (U t)) = sinq0 (U t) := by
    rcases hst with h5 | h5
    · exact sin_q0C h5
    · exact sin_q0C_strip h5
  have hcos : Complex.cos (q0C (U t)) = cosq0 (U t) := by
    rcases hst with h5 | h5
    · exact cos_q0C h5
    · exact cos_q0C_strip h5
  have hSB : SB (fun s => q0C (U s)) t = ‖sinq0 (U t)‖ + ‖cosq0 (U t)‖ := by
    unfold SB
    rw [hsin, hcos]
  have hvn : ‖vBg M h z θ U t‖
      ≤ 11 / 10 * ‖psi0 (U t)‖ + w * (‖sinq0 (U t)‖ + ‖cosq0 (U t)‖) := by
    unfold vBg
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one]
      linarith
    · rw [norm_mul, hsin]
      exact mul_le_mul hϖt (by linarith [norm_nonneg (cosq0 (U t))]) (norm_nonneg _) hw0
  have e5 : u₀ + (t : ℂ) + (U t - u₀ - t) = U t := by ring
  rw [hSB]
  refine ⟨fun hd1 => ?_, fun hd1 => ?_⟩
  · have h6 := lemma_5_1_item4_point' (ξ := U t - u₀ - t) hu₀ hκh0.le ht.2 hU hd hd1
    rw [e5] at h6
    refine ⟨h6.2, hvn.trans ?_⟩
    calc 11 / 10 * ‖psi0 (U t)‖ + w * (‖sinq0 (U t)‖ + ‖cosq0 (U t)‖)
        ≤ 11 / 10 * (6 / (dltU u₀ + |t|))
          + (dltU u₀ + |t|) / 40 * (46 / (dltU u₀ + |t|) ^ 2) := by
          gcongr
          · exact h6.1
          · exact h6.2
      _ = (31 / 4) / (dltU u₀ + |t|) := by
          field_simp
          norm_num
      _ ≤ 8 / (dltU u₀ + |t|) := by
          gcongr
          norm_num
  · have h6 := lemma_5_1_item4_far' (ξ := U t - u₀ - t) hu₀ hκh0 ht.2 ht.1 hU hd1
    rw [e5] at h6
    have hT0' := aSing_pos
    have hT := tStar_pos
    have h7 : ‖sinq0 (U t)‖ + ‖cosq0 (U t)‖ ≤ S1b := by
      refine h6.2.trans ?_
      exact div_le_self S1b_pos.le (one_le_pow₀ hd1.le)
    have h8 : ‖psi0 (U t)‖ ≤ 8 * (aSing + tStar) := by
      refine h6.1.trans ?_
      exact div_le_self (by positivity) hd1.le
    refine ⟨h7, hvn.trans ?_⟩
    have h9 : w * (‖sinq0 (U t)‖ + ‖cosq0 (U t)‖) ≤ 1 * S1b := by gcongr
    unfold V1b
    nlinarith

/-- **The background solution** over a background label trajectory `U`: it solves system (5.6) with
`V = 0`, `v_B(-t_*) = Γ(q_B(-t_*), α - ωt_*; z, 0)`, and with `d(t) = δ + |t|`:
`S_B ≤ 46/d²`, `|v_B| ≤ 8/d` for `d ≤ 1` and `S_B ≤ S₁`, `|v_B| ≤ V₁` for `d > 1`. -/
theorem bg_solution {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ κS : ℝ, 0 < κS ∧ ∀ κ : ℝ, κS ≤ κ → ∃ h₄ : ℝ, 0 < h₄ ∧ ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ,
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ α ∈ polyStrip 1, ∀ u₀ ∈ Uset (1 / 8) κ h,
        (∃ U, IsBgLabel M h z α.2 u₀ U) ∧ ∀ U, IsBgLabel M h z α.2 u₀ U →
          vBg M h z α.2 U (-tStar)
            = Gam M f h ν (q0C (U (-tStar))) (Two.shiftA α (ν, 1 / h) (-tStar)) z 0 ∧
          ‖q0C (U (-tStar))‖ ≤ 1 / 20 ∧
          ∀ t ∈ Icc (-tStar) 0,
            HasDerivAt (fun s => q0C (U s)) (vBg M h z α.2 U t
              + varpi M h z α.2 t * Complex.sin (q0C (U t))) t ∧
            HasDerivAt (vBg M h z α.2 U) (Complex.sin (q0C (U t))
              - varpi M h z α.2 t * Complex.cos (q0C (U t)) * (vBg M h z α.2 U t
                + varpi M h z α.2 t * Complex.sin (q0C (U t)))) t ∧
            (dltU u₀ + |t| ≤ 1 → SB (fun s => q0C (U s)) t ≤ 46 / (dltU u₀ + |t|) ^ 2 ∧
              ‖vBg M h z α.2 U t‖ ≤ 8 / (dltU u₀ + |t|)) ∧
            (1 < dltU u₀ + |t| → SB (fun s => q0C (U s)) t ≤ S1b ∧
              ‖vBg M h z α.2 U t‖ ≤ V1b) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  obtain ⟨K₁, h₁, hK₁, hh₁, hzero⟩ := Efun_zero_eq_TSol hM f hR₀
  have hT := tStar_pos
  have hCT := Two.CT_pos hT.le
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hg0 : 0 ≤ gNorm M 1 := gNorm_nonneg M 1
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = Two.CT tStar * C := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTd]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = R₀ * gNorm M 1 := ⟨_, rfl⟩
  have hg1 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨2 * K₀ + 2 * K₁ + 40 * T * (1 + tStar) + 40 * g, by positivity, fun κ hκ => ?_⟩
  have b1 : 0 ≤ 40 * T * (1 + tStar) := by positivity
  have hκ1 : 2 * K₀ ≤ κ := by linarith
  have hκ2 : 2 * K₁ ≤ κ := by linarith
  have hκ3 : 40 * T * (1 + tStar) ≤ κ := by linarith
  have hκ4 : 40 * g ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  refine ⟨min (min h₁ (1 / (2 * κ))) (min (1 / (450 * (g + 1)))
    (1 / (10 * (2 + 1 / Real.sinh 1) * C))), by positivity, ?_⟩
  intro h hh hlt ν z hz α hα u₀ hu₀
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  have hκh : κ * h ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at l2
    linarith
  have hκh0 : 0 < κ * h := by positivity
  have hδκ : κ * h ≤ dltU u₀ := hu₀.1
  have hδ : 0 < dltU u₀ := by linarith
  have hh1 : h ≤ 1 := by nlinarith
  have hρ : 0 < κ * h / 2 := by positivity
  have hF₀ := (hsol (κ * h / 2) h 0 hh hh1 hρ (by linarith) le_rfl (by nlinarith) ν).1 z hz
    (0 : ι → ℂ) (by simp [epsN])
  have hfar : Two.HJfar (KzV M f z (0 : ι → ℂ)) (ν, 1 / h) 1 (FW M f h ν z (0 : ι → ℂ)) := by
    refine hF₀.far subset_union_left (by positivity) ?_
    have h2 : 0 < 10 * (2 + 1 / Real.sinh 1) * C := by positivity
    rw [lt_div_iff₀ h2] at l4
    rw [add_zero]
    linarith
  have hE0 : ∀ u ∈ Two.Drho (κ * h / 2), ∀ β ∈ polyStrip 1,
      Two.Efun (FW M f h ν z (0 : ι → ℂ)) (u, β) = Eu (TSol M h) u β.2 z := fun u hu β hβ =>
    hzero (κ * h / 2) h hh l1 (by nlinarith) (by linarith) z hz ν u hu β hβ
  have hshift : ∀ t : ℝ, (Two.shiftA α (ν, 1 / h) t).2 = α.2 + t / h := fun t => by
    unfold Two.shiftA
    push_cast
    ring
  have hTh : 0 ≤ T * h := by positivity
  have hTt : 0 ≤ T * h * tStar := by positivity
  have k3 : 40 * (T * h) + 40 * (T * h * tStar) ≤ dltU u₀ := by
    calc _ = 40 * T * (1 + tStar) * h := by ring
      _ ≤ κ * h := by gcongr
      _ ≤ _ := hδκ
  have e1 : Two.CT tStar * (C * (h + 0)) = T * h := by rw [hTd]; ring
  have hϖh : h * R₀ * gNorm M 1 = g * h := by rw [hg]; ring
  have hgh : 40 * (g * h) ≤ κ * h := by
    calc 40 * (g * h) = 40 * g * h := by ring
      _ ≤ κ * h := by gcongr
  have hgh2 : g * h ≤ 1 / 450 := by
    rw [lt_div_iff₀ (by positivity)] at l3
    nlinarith
  constructor
  · -- the existence of the background label trajectory
    obtain ⟨U, hU0, hU⟩ := hF₀.exists_label hρ.le (by positivity) hT.le hδ (by linarith) hu₀.2 hα
      (by rw [e1]; linarith) (by rw [e1]; linarith)
    refine ⟨U, hU0, fun t ht => ⟨?_, ?_⟩⟩
    · have h2 := (hU t ht).2.2.1.trans (min_le_left _ _)
      have h3 := (Two.tube_mem (ρ := κ * h / 2) hδ (by linarith) hu₀.2 ht.2 ht.1 (x := U t) (by
        rw [← sub_sub]
        linarith [abs_nonneg t])).1
      refine (hU t ht).1.congr_deriv ?_
      rw [hE0 _ h3 _ (Two.shiftA_mem hα _ t), hshift]
    · have h2 := (hU t ht).2.2.1.trans (min_le_left _ _)
      linarith [abs_nonneg t]
  rintro U ⟨hU0, hU⟩
  have hmem : ∀ t ∈ Icc (-tStar) 0, U t ∈ Two.Drho (κ * h / 2) ∧
      ((U t).re < 0 ∨ |(U t).im| < π / 2) := fun t ht =>
    Two.tube_mem hδ (by linarith) hu₀.2 ht.2 ht.1 (by
      rw [← sub_sub]
      exact (hU t ht).2)
  -- `v_B` through the solution `F` with `ε = 0`
  have hvB' : ∀ t : ℝ, U t ∈ Two.Drho (κ * h / 2) → vBg M h z α.2 U t
      = pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z 0
        - varpi M h z α.2 t * Complex.sin (q0C (U t)) := by
    intro t ht
    have h1 := Two.Pgr_eq' (F := FW M f h ν z (0 : ι → ℂ)) hρ.le
      (p := (U t, Two.shiftA α (ν, 1 / h) t)) ht
    unfold vBg pU
    rw [h1, hE0 _ ht _ (Two.shiftA_mem hα _ t), hshift]
  have hvB : ∀ t ∈ Icc (-tStar) 0, vBg M h z α.2 U t
      = pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z 0
        - varpi M h z α.2 t * Complex.sin (q0C (U t)) := fun t ht => hvB' t (hmem t ht).1
  have hmot : ∀ t ∈ Icc (-tStar) 0,
      HasDerivAt (fun s => q0C (U s)) (pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z 0) t ∧
      HasDerivAt (fun s => pU M f h ν (U s) (Two.shiftA α (ν, 1 / h) s) z 0)
        ((1 + z * M.evalC (α.2 + t / h)) * Complex.sin (q0C (U t))) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hF₀.hasDerivAt_graph hρ.le hα (hmem t ht).1 (hmem t ht).2
      ((hU t ht).1.congr_deriv (by
        rw [hE0 _ (hmem t ht).1 _ (Two.shiftA_mem hα _ t), hshift]))
    refine ⟨h1, h2.congr_deriv ?_⟩
    unfold KzV
    rw [hshift]
    simp [Vweak]
  have hmT : -tStar ∈ Icc (-tStar) 0 := ⟨le_rfl, by linarith⟩
  have hreT : (U (-tStar)).re ≤ -rho1' 1 (1 / 10) := by
    have h1 := (hU _ hmT).2
    have h3 := (Complex.abs_re_le_norm _).trans h1
    have h4 : (U (-tStar) - u₀ - ((-tStar : ℝ) : ℂ)).re = (U (-tStar)).re - u₀.re + tStar := by
      simp
    rw [h4, abs_neg, abs_of_pos hT] at h3
    have h5 := abs_le.mp h3
    have h6 := abs_le.mp hu₀.2
    have h7 : dltU u₀ ≤ aSing := by
      unfold dltU
      linarith [abs_nonneg u₀.im]
    have h8 := aSing_lt_two
    have h9 := two_le_rho1'
    have h10 : tStar = 8 / 7 * (rho1' 1 (1 / 10) + 2) := rfl
    linarith
  obtain ⟨hq0, hG⟩ := graph_far_eq_Gam hM f hh hz hρ.le hF₀ hfar (by rw [hϖh]; exact hgh2)
    (by simp [epsN]) (Two.shiftA_mem hα (ν, 1 / h) (-tStar)) hreT
  refine ⟨?_, by linarith, fun t ht => ?_⟩
  · rw [hvB _ hmT]
    unfold pU
    rw [hG, varpi_shift, add_zero]
    ring
  obtain ⟨h1, h2⟩ := hmot t ht
  have h3 := hasDerivAt_varpi hM hh.ne' z α.2 t
  have h4 := (Complex.hasDerivAt_sin (q0C (U t))).comp t h1
  have hd : 0 < dltU u₀ + |t| := by positivity
  have hdκ : κ * h ≤ dltU u₀ + |t| := by linarith [abs_nonneg t]
  have hEb : ‖Eu (TSol M h) (U t) (α.2 + t / h) z‖ ≤ 1 / 10 := by
    have h5 := hF₀.norm_Efun_tube hρ.le (by positivity) hδ (by linarith) hu₀.2 ht.2 ht.1
      (x := U t) (by rw [← sub_sub]; exact (hU t ht).2) (Two.shiftA_mem hα (ν, 1 / h) t)
    rw [hE0 _ (hmem t ht).1 _ (Two.shiftA_mem hα _ t), hshift, e1] at h5
    refine h5.trans ?_
    rw [div_le_div_iff₀ hd (by norm_num)]
    linarith [abs_nonneg t]
  have hϖt : ‖varpi M h z α.2 t‖ ≤ g * h := by
    have h5 := norm_varpi_le M hh.le hz hα.2 t
    rwa [hϖh] at h5
  refine ⟨?_, ?_, bg_bounds hu₀ hκh0 ht (hU t ht).2 (hmem t ht).2 hEb hϖt (by linarith)
    (by linarith)⟩
  · refine h1.congr_deriv ?_
    rw [hvB t ht]
    ring
  · have h5 := h2.sub (h3.mul h4)
    have h6 : HasDerivAt (fun s => pU M f h ν (U s) (Two.shiftA α (ν, 1 / h) s) z 0
        - varpi M h z α.2 s * Complex.sin (q0C (U s))) (Complex.sin (q0C (U t))
          - varpi M h z α.2 t * Complex.cos (q0C (U t))
            * pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z 0) t := by
      refine h5.congr_deriv ?_
      simp only [Function.comp_apply]
      ring
    have hev : vBg M h z α.2 U =ᶠ[𝓝 t] fun s =>
        pU M f h ν (U s) (Two.shiftA α (ν, 1 / h) s) z 0
          - varpi M h z α.2 s * Complex.sin (q0C (U s)) := by
      have hUc : ContinuousAt U t := (hU t ht).1.continuousAt
      filter_upwards [hUc.preimage_mem_nhds ((Two.isOpen_Drho _).mem_nhds (hmem t ht).1)] with s hs
      exact hvB' s hs
    refine (h6.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hvB t ht]
    ring

/-- The exponent `Λ'(t_*)` of the estimate for `d(t) > 1`. -/
theorem exists_LamFar : ∃ L : ℕ, ∀ ϖ₀ D : ℝ, 0 ≤ ϖ₀ → ϖ₀ ≤ 1 → 0 ≤ D → D ≤ 1 + tStar →
    D * (2 * ϖ₀ * S1b) + D ^ 2 * (2 * S1b + 2 * ϖ₀ * S1b * V1b + 7 * ϖ₀ ^ 2 * S1b ^ 2) ≤ L ∧
      3 * ϖ₀ * S1b * D ≤ L ∧ 3 * S1b * D ^ 2 ≤ 2 * L := by
  have hS := S1b_pos
  have hT := tStar_pos
  have hV : 0 < V1b := by
    have := aSing_pos
    unfold V1b
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + tStar) * (2 * 1 * S1b) + (1 + tStar) ^ 2 * (2 * S1b
      + 2 * 1 * S1b * V1b + 7 * 1 ^ 2 * S1b ^ 2) + 3 * 1 * S1b * (1 + tStar)
      + 3 * S1b * (1 + tStar) ^ 2 := ⟨_, rfl⟩
  refine ⟨⌈X⌉₊, fun ϖ₀ D h0 h1 hD0 hD => ?_⟩
  have hle := Nat.le_ceil X
  have x1 : D * (2 * ϖ₀ * S1b) + D ^ 2 * (2 * S1b + 2 * ϖ₀ * S1b * V1b + 7 * ϖ₀ ^ 2 * S1b ^ 2)
      ≤ (1 + tStar) * (2 * 1 * S1b) + (1 + tStar) ^ 2 * (2 * S1b + 2 * 1 * S1b * V1b
        + 7 * 1 ^ 2 * S1b ^ 2) := by gcongr
  have x2 : 3 * ϖ₀ * S1b * D ≤ 3 * 1 * S1b * (1 + tStar) := by gcongr
  have x3 : 3 * S1b * D ^ 2 ≤ 3 * S1b * (1 + tStar) ^ 2 := by gcongr
  have y1 : 0 ≤ (1 + tStar) * (2 * 1 * S1b) + (1 + tStar) ^ 2 * (2 * S1b + 2 * 1 * S1b * V1b
        + 7 * 1 ^ 2 * S1b ^ 2) := by positivity
  have y2 : 0 ≤ 3 * 1 * S1b * (1 + tStar) := by positivity
  have y3 : 0 ≤ 3 * S1b * (1 + tStar) ^ 2 := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The estimate of Lemma 5.3, item 1, for all `δ₀ = δ(u₀) < 2`** (the abstract form, with
`δ' = min(δ₀, 1)` in place of `δ`): the perturbed solution exists and satisfies (5.15). -/
theorem perturbed_estimate {L : ℕ} (hL : ∀ ϖ₀ D : ℝ, 0 ≤ ϖ₀ → ϖ₀ ≤ 1 → 0 ≤ D → D ≤ 1 + tStar →
      D * (2 * ϖ₀ * S1b) + D ^ 2 * (2 * S1b + 2 * ϖ₀ * S1b * V1b + 7 * ϖ₀ ^ 2 * S1b ^ 2) ≤ L ∧
        3 * ϖ₀ * S1b * D ≤ L ∧ 3 * S1b * D ^ 2 ≤ 2 * L)
    {qB vB ϖ V : ℝ → ℂ} {δ₀ ϖ₀ ϑ cV c₂ c₃ e D : ℝ} {v₁ : ℂ} (hδ : 0 < δ₀) (hδ2 : δ₀ < 2)
    (hϖ0 : 0 ≤ ϖ₀) (hϖ1 : ϖ₀ ≤ 1) (hcV : 0 ≤ cV) (hc₂ : 0 ≤ c₂) (he : 0 ≤ e) (hc₃ : 0 ≤ c₃)
    (hD : D = ((1 + tStar) * c₂ + 2 * cV) * (1 + tStar) ^ L) (hc2 : D * c₃ * 2 ^ LamP ≤ 1 / 4)
    (hec : e ≤ c₃ * δ₀ ^ LamP) (hϖc : Continuous ϖ) (hVc : Continuous V)
    (hϖb : ∀ t, ‖ϖ t‖ ≤ ϖ₀) (hVb : ∀ t, ‖V t‖ ≤ cV * e)
    (hdev : ‖v₁ - vB (-tStar)‖ ≤ c₂ * e)
    (hbd : ∀ t ∈ Icc (-tStar) 0, HasDerivAt qB (vB t + ϖ t * Complex.sin (qB t)) t ∧
      HasDerivAt vB (Complex.sin (qB t)
        - ϖ t * Complex.cos (qB t) * (vB t + ϖ t * Complex.sin (qB t))) t ∧
      (δ₀ + |t| ≤ 1 → SB qB t ≤ 46 / (δ₀ + |t|) ^ 2 ∧ ‖vB t‖ ≤ 8 / (δ₀ + |t|)) ∧
      (1 < δ₀ + |t| → SB qB t ≤ S1b ∧ ‖vB t‖ ≤ V1b))
    (hϑ : ϖ₀ ≤ ϑ * min δ₀ 1) (hϑ1 : ϑ ≤ 1)
    (hϑκ : ϑ * (18 * ((46 : ℕ) : ℝ) + 7 * ((46 : ℕ) : ℝ) ^ 2) ≤ 1) :
    (∃ q v : ℝ → ℂ, q (-tStar) = qB (-tStar) ∧ v (-tStar) = v₁ ∧ ∀ t ∈ Icc (-tStar) 0,
      HasDerivAt q (v t + ϖ t * Complex.sin (q t)) t ∧ HasDerivAt v ((1 + V t) * Complex.sin (q t)
        - ϖ t * Complex.cos (q t) * (v t + ϖ t * Complex.sin (q t))) t) ∧
    ∀ q v : ℝ → ℂ, q (-tStar) = qB (-tStar) → v (-tStar) = v₁ → (∀ t ∈ Icc (-tStar) 0,
      HasDerivAt q (v t + ϖ t * Complex.sin (q t)) t ∧ HasDerivAt v ((1 + V t) * Complex.sin (q t)
        - ϖ t * Complex.cos (q t) * (v t + ϖ t * Complex.sin (q t))) t) → ∀ t ∈ Icc (-tStar) 0,
          ‖q t - qB t‖ ≤ (2 * (D * 2 ^ LamP) + 1) * e * (1 / δ₀) ^ LamP ∧
          ‖v t - vB t‖ ≤ (2 * (D * 2 ^ LamP) + 1) * e * (1 / δ₀) ^ LamP / (δ₀ + |t|) := by
  have hT := tStar_pos
  have hT2 : 1 ≤ tStar := by linarith [two_le_rho1', tStar_ge]
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = min δ₀ 1 := ⟨_, rfl⟩
  rw [← hδd] at hϑ
  have d1 : δ ≤ 1 := hδd ▸ min_le_right _ _
  have d2 : δ ≤ δ₀ := hδd ▸ min_le_left _ _
  have d4 : 0 < δ := by rw [hδd]; exact lt_min hδ one_pos
  have d5 : δ₀ / 2 ≤ δ := by rw [hδd]; exact le_min (by linarith) (by linarith)
  have hinv : (1 / δ) ^ LamP ≤ 2 ^ LamP * (1 / δ₀) ^ LamP := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [mul_one_div, div_le_div_iff₀ d4 hδ]
    linarith
  obtain ⟨L1, L2, L3⟩ := hL ϖ₀ (δ + tStar) hϖ0 hϖ1 (by linarith) (by linarith)
  have hsm : ((δ + tStar) * ‖v₁ - vB (-tStar)‖ + 2 * (cV * e)) * (δ + tStar) ^ L
      * (1 / δ) ^ (2 * 46 + 1) ≤ D * e * (1 / δ) ^ LamP := by
    have h1 : (2 * 46 + 1 : ℕ) = LamP := rfl
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ((δ + tStar) * ‖v₁ - vB (-tStar)‖ + 2 * (cV * e)) * (δ + tStar) ^ L
        ≤ ((1 + tStar) * (c₂ * e) + 2 * (cV * e)) * (1 + tStar) ^ L := by gcongr
      _ = D * e := by rw [hD]; ring
  have hsmall : ((δ + tStar) * ‖v₁ - vB (-tStar)‖ + 2 * (cV * e)) * (δ + tStar) ^ L
      * (1 / δ) ^ (2 * 46 + 1) - 2 * (cV * e) < 1 / 2 := by
    have h1 : D * e * (1 / δ) ^ LamP ≤ 1 / 4 := by
      calc D * e * (1 / δ) ^ LamP
          ≤ D * (c₃ * δ₀ ^ LamP) * (2 ^ LamP * (1 / δ₀) ^ LamP) := by gcongr
        _ = D * c₃ * 2 ^ LamP * (δ₀ * (1 / δ₀)) ^ LamP := by rw [mul_pow]; ring
        _ = D * c₃ * 2 ^ LamP := by rw [mul_one_div_cancel hδ.ne', one_pow, mul_one]
        _ ≤ 1 / 4 := hc2
    have h2 : 0 ≤ cV * e := by positivity
    linarith
  have hdt : ∀ t ∈ Icc (-tStar) 0, δ₀ + |t| = δ₀ - t := fun t ht => by
    rw [abs_of_nonpos ht.2]
    ring
  have hcq : ContinuousOn qB (Icc (-tStar) 0) := fun t ht =>
    (hbd t ht).1.continuousAt.continuousWithinAt
  have hcv : ContinuousOn vB (Icc (-tStar) 0) := fun t ht =>
    (hbd t ht).2.1.continuousAt.continuousWithinAt
  have hfar : ∀ t ∈ Ico (-tStar) (δ - 1), SB qB t ≤ S1b ∧ ‖vB t‖ ≤ V1b := by
    intro t ht
    have ht' : t ∈ Icc (-tStar) 0 := ⟨ht.1, by linarith [ht.2]⟩
    exact (hbd t ht').2.2.2 (by rw [hdt t ht']; linarith [ht.2])
  have hnear : ∀ t ∈ Ico (δ - 1) 0, SB qB t ≤ ((46 : ℕ) : ℝ) / (δ - t) ^ 2 ∧
      ‖vB t‖ ≤ 8 / (δ - t) := by
    intro t ht
    have ht' : t ∈ Icc (-tStar) 0 := ⟨by linarith [ht.1], ht.2.le⟩
    have h1 : δ = δ₀ := by
      rw [hδd]
      refine min_eq_left ?_
      by_contra h2
      push Not at h2
      have h3 : δ = 1 := by rw [hδd]; exact min_eq_right h2.le
      linarith [ht.1, ht.2]
    have h2 := (hbd t ht').2.2.1 (by rw [hdt t ht', ← h1]; linarith [ht.1])
    rw [hdt t ht', ← h1] at h2
    push_cast
    exact h2
  constructor
  · obtain ⟨q, v, hq, hv, hode, -⟩ := perturbed_exists (tS := tStar) (δ := δ) (ϖ₀ := ϖ₀)
      (v₀ := cV * e) (ϑ := ϑ) (S₁ := S1b) (V₁ := V1b) (CS := 46) (Λ' := L)
      (v₁ := v₁) d4 d1 (by linarith) hϖc hVc hcq hcv
      (fun t ht => (hbd t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hbd t (Ico_subset_Icc_self ht)).2.1.hasDerivWithinAt) hϖb hVb hfar L1 L2 L3
      hnear hϑ hϑ1 hϑκ hsmall
    exact ⟨q, v, hq, hv, hode⟩
  · intro q v hq hv hode t ht
    have hW := lemma_5_3_item1 (tS := tStar) (δ := δ) (ϖ₀ := ϖ₀) (v₀ := cV * e) (ϑ := ϑ)
      (S₁ := S1b) (V₁ := V1b) (CS := 46) (Λ' := L) d4 d1 (by linarith) hcq hcv
      (fun t ht => (hode t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hode t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (hbd t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hbd t (Ico_subset_Icc_self ht)).2.1.hasDerivWithinAt)
      (fun t ht => (hode t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hode t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt) hq
      (fun t _ => hϖb t) (fun t _ => hVb t) hϖ0 (by positivity) hfar L1 L2 L3 hnear
      hϑ hϑ1 hϑκ (by rw [hv]; exact hsmall) t ht
    rw [hv] at hW
    have h1 := hW.trans hsm
    have h2 : D * e * (1 / δ) ^ LamP ≤ D * 2 ^ LamP * e * (1 / δ₀) ^ LamP := by
      calc D * e * (1 / δ) ^ LamP ≤ D * e * (2 ^ LamP * (1 / δ₀) ^ LamP) := by gcongr
        _ = _ := by ring
    have h3 : 0 ≤ cV * e := by positivity
    have h4 : 0 ≤ D * 2 ^ LamP * e * (1 / δ₀) ^ LamP := by positivity
    have h5 : 0 ≤ e * (1 / δ₀) ^ LamP := by positivity
    have hdpos : 0 < δ - t := by linarith [ht.2]
    have hn1 := norm_nonneg (q t - qB t)
    have hn2 := norm_nonneg (v t - vB t)
    have e6 : (2 * (D * 2 ^ LamP) + 1) * e * (1 / δ₀) ^ LamP
        = 2 * (D * 2 ^ LamP * e * (1 / δ₀) ^ LamP) + e * (1 / δ₀) ^ LamP := by ring
    constructor
    · rw [e6]
      nlinarith [mul_nonneg hdpos.le hn2]
    · rw [e6, le_div_iff₀ (by positivity), hdt t ht]
      have h7 : δ₀ - t ≤ 2 * (δ - t) := by linarith [ht.2]
      have h8 : ‖v t - vB t‖ * (δ₀ - t) ≤ 2 * ((δ - t) * ‖v t - vB t‖) := by nlinarith
      linarith

/-- **Lemma 5.3, item 1**: there is `κ_*` such that for every `κ ≥ κ_*` there are
`C₃, c₃, h₄ > 0` such that for `0 < h < h₄`, every `ν`, `|z| ≤ R₀`, `α ∈ 𝕋²_σ` (`σ = 1`),
`u₀ ∈ 𝒰^{1/8}_κ` and `|ε| ≤ c₃ δ(u₀)^Λ`, `Λ = 93`: the background label trajectory `U` with
`U(0) = u₀` exists, and over it the perturbed solution `(q, v)` exists and satisfies, for
`t ∈ [-t_*, 0]` and `d(t) = δ(u₀) + |t|` (estimate (5.15)),
`|q - q_B| ≤ C₃|ε|δ(u₀)^{-Λ}`, `|v - v_B| ≤ C₃|ε|δ(u₀)^{-Λ}/d(t)`. -/
theorem lemma_5_3_item1_paper {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ κS : ℝ, 0 < κS ∧ ∀ κ : ℝ, κS ≤ κ → ∃ C₃ c₃ h₄ : ℝ, 0 < C₃ ∧ 0 < c₃ ∧ 0 < h₄ ∧
      ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, ∀ α ∈ polyStrip 1,
        ∀ u₀ ∈ Uset (1 / 8) κ h, epsN ε ≤ c₃ * dltU u₀ ^ LamP →
          (∃ U, IsBgLabel M h z α.2 u₀ U) ∧ ∀ U, IsBgLabel M h z α.2 u₀ U →
            (∃ q v, IsPerturbedOver M f h ν z ε α U q v) ∧
            ∀ q v, IsPerturbedOver M f h ν z ε α U q v → ∀ t ∈ Icc (-tStar) 0,
              ‖q t - q0C (U t)‖ ≤ C₃ * epsN ε * (1 / dltU u₀) ^ LamP ∧
              ‖v t - vBg M h z α.2 U t‖
                ≤ C₃ * epsN ε * (1 / dltU u₀) ^ LamP / (dltU u₀ + |t|) := by
  obtain ⟨κ₁, hκ₁, hbg⟩ := bg_solution hM f hR₀
  obtain ⟨q₁, e₁, h₃, C₂, hq₁, he₁, hh₃, hC₂, hloc⟩ := lemma_5_2 hM f hR₀ 1
  obtain ⟨L, hL⟩ := exists_LamFar
  have hT := tStar_pos
  have hg0 : 0 ≤ gNorm M 1 := gNorm_nonneg M 1
  have hV0 : 0 ≤ CVw f 1 := CVw_nonneg f 1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = R₀ * gNorm M 1 := ⟨_, rfl⟩
  have hg1 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨κ₁ + 15640 * g + 1, by positivity, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h₂, hh₂, hbg'⟩ := hbg κ (by linarith)
  -- the constants
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((1 + tStar) * C₂ + 2 * CVw f 1) * (1 + tStar) ^ L := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨c₃, hc₃⟩ : ∃ c : ℝ, c = min (e₁ / 2 ^ LamP) (1 / (4 * (D + 1) * 2 ^ LamP)) := ⟨_, rfl⟩
  have hc0 : 0 < c₃ := by rw [hc₃]; positivity
  have hc1 : c₃ * 2 ^ LamP ≤ e₁ := by
    have h1 : c₃ ≤ e₁ / 2 ^ LamP := hc₃ ▸ min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hc2 : D * c₃ * 2 ^ LamP ≤ 1 / 4 := by
    have h1 : c₃ ≤ 1 / (4 * (D + 1) * 2 ^ LamP) := hc₃ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ c₃ * 2 ^ LamP := by positivity
    nlinarith
  refine ⟨2 * (D * 2 ^ LamP) + 1, c₃, min (min h₂ h₃) (min (1 / (2 * κ)) (1 / (g + 1))),
    by positivity, hc0, by positivity, ?_⟩
  intro h hh hlt ν z hz ε α hα u₀ hu₀ hε
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  obtain ⟨hexU, hbgU⟩ := hbg' h hh l1 ν z hz α hα u₀ hu₀
  refine ⟨hexU, fun U hUb => ?_⟩
  obtain ⟨hstart, hqst, hbd⟩ := hbgU U hUb
  have hκh : κ * h ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at l3
    linarith
  have hκh0 : 0 < κ * h := by positivity
  have hδκ : κ * h ≤ dltU u₀ := hu₀.1
  have hδ : 0 < dltU u₀ := by linarith
  have hδ2 : dltU u₀ < 2 := by
    have := aSing_lt_two
    unfold dltU
    linarith [abs_nonneg u₀.im]
  have hε0 := epsN_nonneg ε
  have hεe : epsN ε ≤ e₁ := by
    refine hε.trans (le_trans ?_ hc1)
    gcongr
  -- the bounds of `ϖ` and `V`
  have hϖh : h * R₀ * gNorm M 1 = g * h := by rw [hg]; ring
  have hgh1 : g * h ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at l4
    nlinarith
  have hdev : ‖Gam M f h ν (q0C (U (-tStar))) (Two.shiftA α (ν, 1 / h) (-tStar)) z ε
      - vBg M h z α.2 U (-tStar)‖ ≤ C₂ * epsN ε := by
    rw [hstart]
    refine ((hloc h hh l2 ν).2 z hz ε hεe _ (Two.shiftA_mem hα _ _) _
      (by rw [hq₁]; exact hqst)).2.trans ?_
    calc C₂ * epsN ε * ‖q0C (U (-tStar))‖ ≤ C₂ * epsN ε * 1 := by
          gcongr
          linarith
      _ = C₂ * epsN ε := mul_one _
  have hϑ : g * h ≤ g / κ * min (dltU u₀) 1 := by
    have h1 : κ * h ≤ min (dltU u₀) 1 := le_min hδκ (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
    calc g * h * κ = g * (κ * h) := by ring
      _ ≤ g * min (dltU u₀) 1 := by gcongr
  have hϑ1 : g / κ ≤ 1 := by
    rw [div_le_one hκ0]
    linarith
  have hϑκ : g / κ * (18 * ((46 : ℕ) : ℝ) + 7 * ((46 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hκ0]
    push_cast
    linarith
  obtain ⟨hex, hest⟩ := perturbed_estimate hL hδ hδ2 (by positivity) hgh1 hV0 hC₂ hε0 hc0.le hD hc2
    hε (continuous_varpi hM h z α.2) ((continuous_Vweak f ε).comp (continuous_shiftA α (ν, 1 / h)))
    (fun t => by
      have h5 := norm_varpi_le M hh.le hz hα.2 t
      rwa [hϖh] at h5)
    (fun t => norm_Vweak_le f ε (Two.shiftA_mem hα _ t)) hdev hbd hϑ hϑ1 hϑκ
  exact ⟨hex, fun q v hqv => hest q v hqv.1 hqv.2.1 hqv.2.2⟩

end

end Separatrix.Dynamics
