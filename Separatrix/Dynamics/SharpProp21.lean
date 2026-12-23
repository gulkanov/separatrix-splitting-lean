module

public import Separatrix.Dynamics.SharpHalf
public import Separatrix.Dynamics.Main

/-!
# Proposition 2.1 for all `τ = o(h)`

An addition to the paper. In the paper Theorem 1 is proved for `c > 148`, and with the direct
solution of equation (6.4) (`Dynamics/Main.lean`) it holds for `c > 4`. Here the bound of the
determinant from `Dynamics/SharpHalf.lean` is used on the circle `|τ| = c₁h`, where it gives
`|F| ≤ C h² L_h`. The rest of the proof of Section 10.1 is the same, and the asymptotic formula of
Proposition 2.1 holds uniformly for `e^{-a/(2h)} ≤ |τ| = o(h)`. Hence Theorem 1 holds for every
`c > 1/2`. According to the heuristic argument in the discussion of the paper this range is the
largest possible.

* `Prop21ConclO F A G`: the conclusion of Proposition 2.1 in the range
  `e^{-a/(2h)} ≤ |τ| ≤ δh`, `δ = δ(ε)`.
* `prop_2_1_of_circle`: Step 6 of Section 10.1 with the bound on the circle `|τ| = c₁h`.
* `Two.D11_le`: `|∂²_x 𝒟(0, 0)| ≤ C|τ|`; `Two.half_circle`: `|F| ≤ C h² L_h` for `|τ| = c₁h`.
* `prop_2_1_sharp`: **Proposition 2.1 for `τ = o(h)`**.
* `theorem_1_of_prop_2_1_O`: the reduction of Section 2.2 for this range.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Nat

/-- **The conclusion of Proposition 2.1 in the range `e^{-a/(2h)} ≤ |τ| = o(h)`**: for all
`R₀, ν₀ > 0` and `ε > 0` there are `h₀, δ > 0` such that for `0 < h < h₀`, `μ ∈ [-R₀, R₀]`,
`|ν| ≤ ν₀ h` and complex `τ` with `e^{-a/(2h)} ≤ |τ| ≤ δh`,
`|F - (-8 A G(μ)) τ² L_h| ≤ ε |τ|² L_h`. -/
def Prop21ConclO (F : ℝ → ℝ → ℝ → ℂ → ℂ) (A : ℝ) (G : ℝ → ℂ) : Prop :=
  ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ δ : ℝ, 0 < h₀ ∧ 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ,
      Real.exp (-(aSing / (2 * h))) ≤ ‖τ‖ → ‖τ‖ ≤ δ * h →
        ‖F h μ ν τ - (-8 * A * G μ) * τ ^ 2 * Lh h‖ ≤ ε * ‖τ‖ ^ 2 * Lh h

/-- **Step 6 of Section 10.1 with the bound on the circle `|τ| = c₁h`**: as `prop_2_1_of_coeffs`,
but with `|F| ≤ C h² L_h` for `|τ| = c₁h`. The remainder of order three is then at most
`2C |τ|³ L_h/(c₁³ h)`, which is `o(|τ|² L_h)` for `τ = o(h)`. -/
theorem prop_2_1_of_circle {F : ℝ → ℝ → ℝ → ℂ → ℂ} {A : ℝ} {G : ℝ → ℂ}
    (hF : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 < h₁ ∧
      ∀ h : ℝ, 0 < h → h < h₁ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        DiffContOnCl ℂ (F h μ ν) (ball 0 (c₁ * h)) ∧
        (∀ τ ∈ sphere (0 : ℂ) (c₁ * h), ‖F h μ ν τ‖ ≤ C * h ^ 2 * Lh h) ∧
        F h μ ν 0 = 0 ∧
        ‖deriv (F h μ ν) 0‖ ≤ C / h * Real.exp (-(2 * aSing / h)))
    (hquad : ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h‖ ≤ ε * Lh h) :
    Prop21ConclO F A G := by
  intro R₀ ν₀ hR₀ hν₀ ε hε
  obtain ⟨c₁, C, h₁, hc₁, hh₁, hb⟩ := hF R₀ ν₀ hR₀ hν₀
  obtain ⟨h₂, hh₂, hq⟩ := hquad R₀ ν₀ hR₀ hν₀ (ε / 3) (by positivity)
  have ha : 0 < aSing := aSing_pos
  obtain ⟨C', hC'⟩ : ∃ x : ℝ, x = |C| + 1 := ⟨_, rfl⟩
  have hC'pos : 0 < C' := by rw [hC']; positivity
  have hCC' : C ≤ C' := by
    have := le_abs_self C
    linarith
  refine ⟨min (min h₁ h₂) (ε * aSing / (6 * C')), min (c₁ / 2) (ε * c₁ ^ 3 / (6 * C')),
    by positivity, by positivity, ?_⟩
  intro h hh hlt μ hμ ν hν τ hτ1 hτ2
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨hlt1, hlt2⟩, hlt5⟩ := hlt
  obtain ⟨hdc, hsph, hF0, hd1⟩ := hb h hh hlt1 μ hμ ν hν
  have hq' := hq h hh hlt2 μ hμ ν hν
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(aSing / h)) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = Real.exp (-(aSing / (2 * h))) := ⟨_, rfl⟩
  rw [← he2] at hτ1
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have he20 : 0 < e2 := he2 ▸ Real.exp_pos _
  have hEe : E = e2 ^ 2 := by
    rw [hE, he2, sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hE2 : Real.exp (-(2 * aSing / h)) = E ^ 2 := by
    rw [hE, sq, ← Real.exp_add]
    congr 1
    ring
  have hL : Lh h = E / h := by
    rw [Lh, hE]
    ring
  have hL0 : 0 < Lh h := Lh_pos hh
  have ht0 : 0 < ‖τ‖ := lt_of_lt_of_le he20 hτ1
  have hτa : ‖τ‖ ≤ c₁ / 2 * h := hτ2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hτb : ‖τ‖ ≤ ε * c₁ ^ 3 / (6 * C') * h :=
    hτ2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
  -- `C' e^{-a/(2h)} ≤ ε/3`
  have he2le : C' * e2 ≤ ε / 3 := by
    have h1 : e2 ≤ (aSing / (2 * h))⁻¹ := he2 ▸ exp_neg_le_inv (by positivity)
    have h2 : (aSing / (2 * h))⁻¹ = 2 * h / aSing := by
      field_simp
    rw [h2] at h1
    have h3 : h * (6 * C') ≤ ε * aSing := by
      have := hlt5
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    calc C' * e2 ≤ C' * (2 * h / aSing) := by gcongr
      _ = (h * (6 * C')) / (3 * aSing) := by field_simp; ring
      _ ≤ (ε * aSing) / (3 * aSing) := by gcongr
      _ = ε / 3 := by field_simp
  -- (1) the Taylor remainder
  have hsmall : ‖τ‖ ≤ c₁ * h / 2 := by linarith
  have hrem := taylor_two_remainder (by positivity : 0 < c₁ * h) hdc hsph hsmall
  have b1 : 2 * (C * h ^ 2 * Lh h) * (‖τ‖ / (c₁ * h)) ^ 3 ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
    have h7 : 2 * C' * (‖τ‖ / (c₁ ^ 3 * h)) ≤ ε / 3 := by
      calc 2 * C' * (‖τ‖ / (c₁ ^ 3 * h))
          ≤ 2 * C' * (ε * c₁ ^ 3 / (6 * C') * h / (c₁ ^ 3 * h)) := by gcongr
        _ = ε / 3 := by field_simp; ring
    calc 2 * (C * h ^ 2 * Lh h) * (‖τ‖ / (c₁ * h)) ^ 3
        ≤ 2 * (C' * h ^ 2 * Lh h) * (‖τ‖ / (c₁ * h)) ^ 3 := by gcongr
      _ = 2 * C' * (‖τ‖ / (c₁ ^ 3 * h)) * (‖τ‖ ^ 2 * Lh h) := by field_simp
      _ ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := mul_le_mul_of_nonneg_right h7 (by positivity)
  -- (2) the linear term
  have b2 : ‖deriv (F h μ ν) 0 * τ‖ ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul]
    rw [hE2] at hd1
    have hEle : E ≤ e2 * ‖τ‖ := by
      rw [hEe, sq]
      exact mul_le_mul_of_nonneg_left hτ1 he20.le
    calc ‖deriv (F h μ ν) 0‖ * ‖τ‖ ≤ C' / h * E ^ 2 * ‖τ‖ := by
          gcongr
          exact hd1.trans (by gcongr)
      _ ≤ C' / h * (E * (e2 * ‖τ‖)) * ‖τ‖ := by
          gcongr
          rw [sq]
          exact mul_le_mul_of_nonneg_left hEle hE0.le
      _ = (C' * e2) * (‖τ‖ ^ 2 * (E / h)) := by ring
      _ ≤ ε / 3 * (‖τ‖ ^ 2 * (E / h)) := by gcongr
      _ = ε / 3 * (‖τ‖ ^ 2 * Lh h) := by rw [hL]
  -- (3) the quadratic term
  have b3 : ‖τ ^ 2 * (iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h)‖
      ≤ ε / 3 * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul, norm_pow]
    calc ‖τ‖ ^ 2 * ‖iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h‖
        ≤ ‖τ‖ ^ 2 * (ε / 3 * Lh h) := by gcongr
      _ = ε / 3 * (‖τ‖ ^ 2 * Lh h) := by ring
  -- assembly
  have hdec : F h μ ν τ - (-8 * A * G μ) * τ ^ 2 * Lh h
      = (F h μ ν τ - F h μ ν 0 - deriv (F h μ ν) 0 * τ - iteratedDeriv 2 (F h μ ν) 0 / 2 * τ ^ 2)
        + deriv (F h μ ν) 0 * τ
        + τ ^ 2 * (iteratedDeriv 2 (F h μ ν) 0 / 2 - (-8 * A * G μ) * Lh h) := by
    rw [hF0]
    ring
  rw [hdec]
  refine norm_add₃_le.trans ?_
  have h1 := hrem.trans b1
  have h2 : ε / 3 * (‖τ‖ ^ 2 * Lh h) + ε / 3 * (‖τ‖ ^ 2 * Lh h) + ε / 3 * (‖τ‖ ^ 2 * Lh h)
      = ε * ‖τ‖ ^ 2 * Lh h := by ring
  linarith

namespace Two

/-- **`|∂²_x 𝒟(0, 0)| ≤ C|τ|`** for `|τ| < r`, uniformly in `h`, `|z| ≤ R₀` and `ν`: the entry `D₁₁`
is analytic and bounded in a disc that does not depend on `h`, and vanishes at `τ = 0`. -/
theorem D11_le {M : TrigPoly} (hM0 : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C r h₁ : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ (ν : ℝ) (τ : ℂ), ‖τ‖ < r → ‖D11 M f h z ν τ‖ ≤ C * ‖τ‖ := by
  obtain ⟨e₂, h₁, C₀, he₂, hh₁, hC₀, hreal⟩ := exists_real_sol hM0 f hR₀
  refine ⟨2 * (64 * C₀) / e₂, e₂ / 2, h₁, by positivity, by positivity, hh₁,
    fun h hh hlt z hz ν τ hτ => ?_⟩
  obtain ⟨d11, -, -, hb⟩ := entries_tau (hreal h hh hlt ν) hz
  have h1 := norm_sub_zero_le he₂ d11 (fun τ hτ => (hb τ hτ).1) hτ
  rw [(entries_zero M f h z ν).1, sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **The bound on the circle `|τ| = c₁h`**: `|F| ≤ C h² L_h`. -/
theorem half_circle {M : TrigPoly} (hM0 : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2)
    {R₀ ν₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        DiffContOnCl ℂ (fun τ => D11 M f h z ν τ * D22 M f h z ν τ - D12 M f h z ν τ ^ 2)
          (ball 0 (c₁ * h)) ∧
        ∀ τ ∈ sphere (0 : ℂ) (c₁ * h),
          ‖D11 M f h z ν τ * D22 M f h z ν τ - D12 M f h z ν τ ^ 2‖ ≤ C * h ^ 2 * Lh h := by
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, hC₀, hreal⟩ := exists_real_sol hM0 f (R₀ := R₀) hR₀
  obtain ⟨c₁, C₁, h₁, hc₁, hC₁, hh₁, hdet⟩ := half_bound hM0 hM2 f (R₀ := R₀) (ν₀ := ν₀) hR₀
  obtain ⟨C₂, r, h₃, hC₂, hr, hh₃, h11⟩ := D11_le hM0 f hR₀
  obtain ⟨h₄, hh₄, hsm⟩ := exists_threshold ((eventually_mul_le c₁ (half_pos he₂)).and
    (eventually_mul_le c₁ (half_pos hr)))
  refine ⟨c₁, C₁ * (C₂ * c₁ + (c₁ + 1)) * (c₁ + 1), min (min h₁ h₂) (min h₃ h₄), hc₁,
    by positivity, by positivity, fun h hh hlt z hz ν hν => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  obtain ⟨s2, s3⟩ := hsm h hh l4
  have H : RealFacts M f R₀ e₂ C₀ h ν := hreal h hh l2 ν
  have hsub : closedBall (0 : ℂ) (c₁ * h) ⊆ ball 0 e₂ := closedBall_subset_ball (by linarith)
  obtain ⟨d11, d12, d22, -⟩ := entries_tau H hz
  refine ⟨((d11.mul d22).sub (d12.pow 2)).diffContOnCl_ball hsub, fun τ hτ => ?_⟩
  have hτn : ‖τ‖ = c₁ * h := mem_sphere_zero_iff_norm.mp hτ
  have hτb : τ ∈ ball (0 : ℂ) e₂ := hsub (sphere_subset_closedBall hτ)
  have h1 := hdet h hh l1 z τ hz hτn.le ν hν
  rw [det_entries H hz hτb] at h1
  have h2 : ‖hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0 0 0‖ ≤ C₂ * (c₁ * h) := by
    have := h11 h hh l3 z hz ν τ (by rw [hτn]; linarith)
    rw [hτn] at this
    obtain ⟨S, S', -, -, hone, -⟩ := H
    rwa [(hessM_diag (Dsym_analyticAt (hone z τ hz (mem_ball_zero_iff.mp hτb).le).2.1
      zero_mem_Dreal (by rw [neg_zero]; exact zero_mem_Dreal) 0 (zero_mem_polyStrip one_pos))).1]
  have hL0 : 0 ≤ Lh h := (Lh_pos hh).le
  have hL : Lh h ≤ 1 := by
    have h3 := exp_neg_le_inv (x := aSing / h) (by have := aSing_pos; positivity)
    have h4 : (aSing / h)⁻¹ ≤ h := by
      rw [inv_div]
      exact div_le_self hh.le one_le_aSing
    unfold Lh
    calc h⁻¹ * Real.exp (-(aSing / h)) ≤ h⁻¹ * h := by
          gcongr
          exact h3.trans h4
      _ = 1 := inv_mul_cancel₀ hh.ne'
  -- the small quantity `e = |τ| L_h + h L_h²`
  have he : ‖τ‖ * Lh h + h * Lh h ^ 2 ≤ (c₁ + 1) * (h * Lh h) := by
    rw [hτn]
    have : h * Lh h ^ 2 ≤ h * (Lh h * 1) := by
      rw [sq]
      gcongr
    linarith
  have he0 : 0 ≤ ‖τ‖ * Lh h + h * Lh h ^ 2 := by positivity
  have he' : (c₁ + 1) * (h * Lh h) ≤ (c₁ + 1) * h := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_right hh.le hL
  calc _ ≤ C₁ * (‖hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0 0 0‖
        + (‖τ‖ * Lh h + h * Lh h ^ 2)) * (‖τ‖ * Lh h + h * Lh h ^ 2) := h1
    _ ≤ C₁ * (C₂ * (c₁ * h) + (c₁ + 1) * h) * ((c₁ + 1) * (h * Lh h)) := by
        have h5 := he.trans he'
        gcongr
    _ = C₁ * (C₂ * c₁ + (c₁ + 1)) * (c₁ + 1) * h ^ 2 * Lh h := by ring

end Two

open Two in
/-- **Proposition 2.1 for `e^{-a/(2h)} ≤ |τ| = o(h)`** (the paper: `|τ| ≤ h^{296}`): for
`F(h, μ, ν, τ) = det ∂²_α 𝒟(0, 0)` and complex `τ` in this range
`F = (-8 A_f G_{M, p_f}(μ) + o(1)) τ² L_h` as `h → 0+`, uniformly in `|μ| ≤ R₀`, `|ν| ≤ ν₀ h`. -/
theorem prop_2_1_sharp {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    Prop21ConclO (fun h μ ν τ => D11 M f h μ ν τ * D22 M f h μ ν τ - D12 M f h μ ν τ ^ 2)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ)) := by
  have hM2 := periodN_two hM
  have hc : ∀ {R₀ : ℝ} {μ : ℝ}, μ ∈ Icc (-R₀) R₀ → ‖(μ : ℂ)‖ ≤ R₀ := fun hμ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hμ
  refine prop_2_1_of_circle (fun R₀ ν₀ hR₀ hν₀ => ?_)
    (tau2_coeff (c₂ := fun h μ ν => iteratedDeriv 2 (fun τ => D11 M f h μ ν τ * D22 M f h μ ν τ
        - D12 M f h μ ν τ ^ 2) 0 / 2)
      (dB := fun h μ ν => D22 M f h μ ν 0)
      (K11 := fun h μ ν => iteratedDeriv 2 (D11 M f h μ ν) 0 / 2)
      (E11 := fun h μ ν => deriv (D11 M (evenPart f) h μ ν) 0)
      (E12 := fun h μ ν => deriv (D12 M (evenPart f) h μ ν) 0)
      (E22 := fun h μ ν => deriv (D22 M (evenPart f) h μ ν) 0) (P := 2)
      (O11 := fun h μ ν => deriv (D11 M f h μ ν) 0 - deriv (D11 M (evenPart f) h μ ν) 0)
      (O12 := fun h μ ν => deriv (D12 M f h μ ν) 0 - deriv (D12 M (evenPart f) h μ ν) 0)
      (O22 := fun h μ ν => deriv (D22 M f h μ ν) 0 - deriv (D22 M (evenPart f) h μ ν) 0)
      (fun R₀ ν₀ hR₀ hν₀ => ?_)
      (fun R₀ ν₀ hR₀ hν₀ ε hε => formula_10_4_TSol E2_holds hM0 hM f hR₀ hν₀ hε))
  · obtain ⟨C, h₁, hh₁, hb⟩ := section_10_inputs hM0 hM2 f hR₀ hν₀
    obtain ⟨c₁, C₂, h₂, hc₁, hC₂, hh₂, hs⟩ := half_circle hM0 hM2 f (R₀ := R₀) (ν₀ := ν₀) hR₀.le
    obtain ⟨C', hC'⟩ : ∃ x : ℝ, x = |C| + 1 := ⟨_, rfl⟩
    have hCC' : C ≤ C' := by
      have := le_abs_self C
      linarith
    have hC'1 : 1 ≤ C' := by
      have := abs_nonneg C
      linarith
    refine ⟨c₁, C' * C' + C₂, min h₁ h₂, hc₁, by positivity, fun h hh hlt μ hμ ν hν => ?_⟩
    obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
    obtain ⟨hc11, hc12, hc22, -, h0₁₁, h0₁₂, hdB, hH11, -⟩ := hb h hh l1 μ (hc hμ) ν hν
    have hpos : 0 < h ^ 2 := by positivity
    obtain ⟨hF0, hF1, -⟩ := det_coeffs hpos hc11.differentiableOn hc12.differentiableOn
      hc22.differentiableOn h0₁₁ h0₁₂
    obtain ⟨hs1, hs2⟩ := hs h hh l2 μ (hc hμ) ν hν
    refine ⟨hs1, fun τ hτ => (hs2 τ hτ).trans ?_, hF0, ?_⟩
    · have h1 : C₂ ≤ C' * C' + C₂ := le_add_of_nonneg_left (by positivity)
      have h2 := (Lh_pos hh).le
      gcongr
    · rw [hF1, norm_mul]
      calc ‖D22 M f h μ ν 0‖ * ‖deriv (D11 M f h μ ν) 0‖
          ≤ (C' / h * Real.exp (-(2 * aSing / h))) * C' := by
            gcongr
            · exact hdB.trans (by gcongr)
            · exact hH11.trans hCC'
        _ = C' * C' / h * Real.exp (-(2 * aSing / h)) := by ring
        _ ≤ (C' * C' + C₂) / h * Real.exp (-(2 * aSing / h)) := by
            gcongr
            linarith
  · obtain ⟨C, h₁, hh₁, hb⟩ := section_10_inputs hM0 hM2 f hR₀ hν₀
    refine ⟨C, h₁, hh₁, fun h hh hlt μ hμ ν hν => ?_⟩
    obtain ⟨hc11, hc12, hc22, -, h0₁₁, h0₁₂, hdB, -, hK, b11, b12, b22, e11, e12, e22, hdetE⟩ :=
      hb h hh hlt μ (hc hμ) ν hν
    have hpos : 0 < h ^ 2 := by positivity
    obtain ⟨-, -, hF2⟩ := det_coeffs hpos hc11.differentiableOn hc12.differentiableOn
      hc22.differentiableOn h0₁₁ h0₁₂
    refine ⟨?_, b11, b12, b22, e11, e12, e22, hdetE, hdB, hK⟩
    rw [hF2]
    ring

/-- **The reduction of Section 2.2** for the range `|τ| = o(h)`: formula (1.7) holds for `ε = η^c`
with `c > 1/2` (the proof is that of `theorem_1_of_prop_2_1`). -/
theorem theorem_1_of_prop_2_1_O {F : ℝ → ℝ → ℝ → ℂ → ℂ} {A : ℝ} {G : ℝ → ℂ}
    (hF : Prop21ConclO F A G) {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : 1 / 2 < c) {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      ‖((J * g) ^ 2 : ℂ) * F (g * √η / ω₂) (ε' / (J * g ^ 2)) (ω₁ * √η / g)
          ((η ^ c / (J * g ^ 2) : ℝ) : ℂ)
        - (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) *
            ((η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η))) : ℝ) : ℂ)‖
        ≤ ε * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
  set R₀ := K / (J * g ^ 2) + 1 with hR₀
  set ν₀ := |ω₁| * ω₂ / g ^ 2 + 1 with hν₀
  obtain ⟨h₀, δ, hh₀, hδ, hmain⟩ := hF R₀ ν₀ (by positivity) (by positivity) (ε * g ^ 3 / ω₂)
    (by positivity)
  have hcont : Tendsto (fun η : ℝ => g * √η / ω₂) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun η : ℝ => g * √η / ω₂ := by fun_prop
    have := hc'.tendsto (0 : ℝ)
    simpa using this
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), g * √η / ω₂ < h₀ :=
    (hcont.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hh₀)
  filter_upwards [self_mem_nhdsWithin, hsmall,
    eventually_tau_le (J := J * δ) (n := 1) (by positivity) hg hω₂ (by push_cast; exact hc),
    eventually_exp_le_tau (c := c) hJ hg hω₂] with η hη h1 h2 h3
  intro ε' hε'
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  set h := g * √η / ω₂ with hh
  have hh0 : 0 < h := by positivity
  set τ := η ^ c / (J * g ^ 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hnorm : ‖((τ : ℝ) : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  -- the parameters lie in the ranges of Proposition 2.1
  have hμ : ε' / (J * g ^ 2) ∈ Icc (-R₀) R₀ := by
    have hJg : 0 < J * g ^ 2 := by positivity
    constructor
    · rw [hR₀, le_div_iff₀ hJg]
      have := hε'.1
      have : -(K / (J * g ^ 2) + 1) * (J * g ^ 2) = -K - J * g ^ 2 := by field_simp; ring
      nlinarith
    · rw [hR₀, div_le_iff₀ hJg]
      have := hε'.2
      have : (K / (J * g ^ 2) + 1) * (J * g ^ 2) = K + J * g ^ 2 := by field_simp
      nlinarith
  have hν : |ω₁ * √η / g| ≤ ν₀ * h := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hg, hν₀, hh]
    have e : (|ω₁| * ω₂ / g ^ 2 + 1) * (g * √η / ω₂) = |ω₁| * √η / g + g * √η / ω₂ := by
      field_simp
    rw [e]
    have : 0 ≤ g * √η / ω₂ := by positivity
    linarith
  have key := hmain h hh0 h1 _ hμ _ hν ((τ : ℝ) : ℂ) (by rw [hnorm]; exact h3)
    (by
      rw [hnorm, hτ]
      rw [pow_one, div_le_iff₀ (by positivity)] at h2
      rw [div_le_iff₀ (by positivity)]
      calc η ^ c ≤ g * √η / ω₂ * (J * δ * g ^ 2) := h2
        _ = δ * h * (J * g ^ 2) := by rw [hh]; ring)
  rw [hnorm] at key
  -- `(Jg)² τ² L_h = (ω₂/g³) η^{2c - 1/2} exp[-πω₂/(2g√η)]`
  set X := η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hid : (J * g) ^ 2 * (τ ^ 2 * Lh h) = ω₂ / g ^ 3 * X := by
    have e1 : τ ^ 2 = η ^ (2 * c) / (J * g ^ 2) ^ 2 := by
      rw [hτ, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]
      congr 2
      push_cast
      ring
    have e2 : η ^ (2 * c - 1 / 2) = η ^ (2 * c) / √η := by
      rw [Real.rpow_sub hη0, Real.sqrt_eq_rpow]
    have e3 : aSing / h = π * ω₂ / (2 * g * √η) := by
      rw [aSing, hh]
      field_simp
    rw [Lh, e1, hX, e2, e3, hh]
    field_simp
  -- conclude
  have hdiff : ((J * g) ^ 2 : ℂ) * F h (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((τ : ℝ) : ℂ)
        - (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) * ((X : ℝ) : ℂ)
      = ((J * g) ^ 2 : ℂ) * (F h (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((τ : ℝ) : ℂ)
        - (-8 * A * G (ε' / (J * g ^ 2))) * ((τ : ℝ) : ℂ) ^ 2 * (Lh h : ℂ)) := by
    have hidC : ((J * g) ^ 2 : ℂ) * (((τ : ℝ) : ℂ) ^ 2 * (Lh h : ℂ))
        = ((ω₂ / g ^ 3 : ℝ) : ℂ) * ((X : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hid
    have e : (-(8 * ω₂ / g ^ 3) * A * G (ε' / (J * g ^ 2))) * ((X : ℝ) : ℂ)
        = (-8 * A * G (ε' / (J * g ^ 2))) * (((ω₂ / g ^ 3 : ℝ) : ℂ) * ((X : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [e, ← hidC]
    ring
  rw [hdiff, norm_mul]
  have hJg2 : ‖((J * g) ^ 2 : ℂ)‖ = (J * g) ^ 2 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hJ.le,
      Real.norm_of_nonneg hg.le]
  rw [hJg2]
  calc (J * g) ^ 2 * ‖F h (ε' / (J * g ^ 2)) (ω₁ * √η / g) ((τ : ℝ) : ℂ)
        - (-8 * A * G (ε' / (J * g ^ 2))) * ((τ : ℝ) : ℂ) ^ 2 * (Lh h : ℂ)‖
      ≤ (J * g) ^ 2 * (ε * g ^ 3 / ω₂ * τ ^ 2 * Lh h) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = ε * g ^ 3 / ω₂ * ((J * g) ^ 2 * (τ ^ 2 * Lh h)) := by ring
    _ = ε * X := by
        rw [hid]
        field_simp

end Separatrix.Dynamics
