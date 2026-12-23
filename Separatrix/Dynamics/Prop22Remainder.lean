module

public import Separatrix.Dynamics.Prop22
public import Separatrix.Dynamics.Osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Step 4 of Section 10.2: the remainder in two variables

The paper, proof of Proposition 2.2, Step 4: in the bidisc `|s|, |r| ≤ h^P/2` the function `F` is
analytic, bounded by `C₆ h^{-2} e^{-a/h}` (Step 3) and vanishes for `s = 0` (Step 1). By Cauchy's
inequality `|F(s, r) - F(s, 0) - c₁₁ s r| ≤ C h^{-2-3P} e^{-a/h} |s r| (|s| + |r|)` for
`|s|, |r| ≤ h^P/8`, where `c₁₁ = ∂_r ∂_s F(0, 0)`, and by Schwarz's lemma
`|F(s, 0)| ≤ C₆ h^{-2} e^{-4a/h} · 2|s|/h^P`. In `prop_2_2_of_steps` both bounds were hypotheses.

The double power series of the paper is replaced by one-variable Cauchy estimates: with
`b(r) = ∂_s F(0, r)` one has `F(s, r) - F(s, 0) - c₁₁ s r = g(s) + s (b(r) - b(0) - b'(0) r)`, where
`g(s) = F(s, r) - F(s, 0) - s (b(r) - b(0))` vanishes at `s = 0` together with its derivative and is
bounded by `4B|r|/ρ` on `|s| = ρ` (Schwarz's lemma in `r`).

* `taylor_one_remainder`: `|f(τ) - f(0) - f'(0) τ| ≤ 2M (|τ|/r)²` for `|τ| ≤ r/2`.
* `norm_le_of_zero_bounded`: Schwarz's lemma on a closed disc, `|f(z)| ≤ (2M/R) |z|`.
* `bidisc_slice_s`, `bidisc_slice_r`, `bidisc_dsF_differentiableOn`: the slices of a function
  analytic on a closed bidisc and `r ↦ ∂_s F(0, r)` are holomorphic.
* `bidisc_remainder`: **the bound of Step 4**,
  `|F(s, r) - F(s, 0) - c₁₁ s r| ≤ 8B ρ^{-3} |s| |r| (|s| + |r|)` for `|s|, |r| ≤ ρ/2`.
* `prop_2_2_of_analytic`: **Proposition 2.2 from Steps 1, 3 and formula (10.10)**: the bound of
  the remainder and Schwarz's bound are no longer hypotheses.
* `mixed_deriv_of_product`: Step 2, `∂_r ∂_s F(0, 0) = -K'(0) D(0) - K(0) D'(0)` from
  `∂_s F(0, r) = -K(r) D(r)` (formulas (10.8), (10.9)).
* `prop_2_2_of_section_10_2`: **Proposition 2.2 from the inputs of Section 10.2** (Steps 1–3:
  analyticity, `F(0, r) = 0`, formulas (10.8)–(10.9), Lemma 7.3 with `N = 1, 4`, and the bounds of
  Step 2 for `D^{per}_{22}(0)`, `𝒦_h'(0)`, `𝒦_h(0)`, `∂_r D^{per}_{22}(0) = -2 L_h G_h`, `G_h → G`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric
open scoped Real Nat

/-! ## One-variable estimates -/

/-- **The first-order Taylor remainder by Cauchy's inequality**: if `f` is holomorphic on the disc
`|τ| < r`, continuous on its closure and `|f| ≤ M` on the circle `|τ| = r`, then
`|f(τ) - f(0) - f'(0) τ| ≤ 2M (|τ|/r)²` for `|τ| ≤ r/2`. -/
theorem taylor_one_remainder {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) {τ : ℂ}
    (hτ : ‖τ‖ ≤ r / 2) :
    ‖f τ - f 0 - deriv f 0 * τ‖ ≤ 2 * M * (‖τ‖ / r) ^ 2 := by
  have hτb : τ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    linarith
  have hs := hasSum_taylorSeries_on_ball hf.differentiableOn hτb
  have hM0 : 0 ≤ M := by
    have h := hM (r : ℂ) (by simp [abs_of_pos hr])
    exact (norm_nonneg _).trans h
  set q := ‖τ‖ / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hr]
    linarith
  have hgn : ∀ n : ℕ, ‖(n ! : ℂ)⁻¹ • (τ - 0) ^ n • iteratedDeriv n f 0‖ ≤ M * q ^ n := by
    intro n
    have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hM
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_inv, norm_pow, sub_zero,
      Complex.norm_natCast, hq, div_pow]
    calc (n ! : ℝ)⁻¹ * (‖τ‖ ^ n * ‖iteratedDeriv n f 0‖)
        ≤ (n ! : ℝ)⁻¹ * (‖τ‖ ^ n * (n ! * M / r ^ n)) := by gcongr
      _ = M * (‖τ‖ ^ n / r ^ n) := by
          field_simp
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  have hgeom : HasSum (fun n : ℕ => M * q ^ 2 * q ^ n) (M * q ^ 2 * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (M * q ^ 2)
  have htail := hs2.norm_le_of_bounded hgeom fun n => by
    calc ‖((n + 2) ! : ℂ)⁻¹ • (τ - 0) ^ (n + 2) • iteratedDeriv (n + 2) f 0‖
        ≤ M * q ^ (n + 2) := hgn (n + 2)
      _ = M * q ^ 2 * q ^ n := by ring
  have hsum2 : ∑ i ∈ Finset.range 2, (i ! : ℂ)⁻¹ • (τ - 0) ^ i • iteratedDeriv i f 0
      = f 0 + deriv f 0 * τ := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, smul_eq_mul,
      sub_zero, iteratedDeriv_zero, iteratedDeriv_one]
    norm_num
    ring
  rw [hsum2] at htail
  have h1q : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ‖f τ - f 0 - deriv f 0 * τ‖
      = ‖f τ - (f 0 + deriv f 0 * τ)‖ := by ring_nf
    _ ≤ M * q ^ 2 * (1 - q)⁻¹ := htail
    _ ≤ M * q ^ 2 * 2 := by gcongr
    _ = 2 * M * q ^ 2 := by ring

/-- **Schwarz's lemma on a closed disc**: if `f` is holomorphic on `|z| < R`, `|f| ≤ M` on
`|z| ≤ R` and `f(0) = 0`, then `|f(z)| ≤ (2M/R) |z|` for `|z| ≤ R`. -/
theorem norm_le_of_zero_bounded {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) (hf0 : f 0 = 0)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖f z‖ ≤ 2 * M / R * ‖z‖ := by
  rcases hz.lt_or_eq with hlt | heq
  · have h := norm_sub_le_of_bounded hd (fun w hw => hM w (mem_ball_zero_iff.mp hw).le)
      (mem_ball_zero_iff.mpr hlt)
    simpa [hf0] using h
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
    rw [heq, div_mul_cancel₀ _ hR.ne']
    linarith [hM z hz]

/-! ## Functions analytic on a closed bidisc -/

/-- The slice `s ↦ F(s, r)` of a function analytic on the closed bidisc is holomorphic on the
closed disc. -/
theorem bidisc_slice_s {F : ℂ → ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F p.1 p.2) (closedBall 0 ρ ×ˢ closedBall 0 ρ))
    {r : ℂ} (hr : ‖r‖ ≤ ρ) : DifferentiableOn ℂ (fun s => F s r) (closedBall 0 ρ) := by
  intro s hs
  have hmem : ((s, r) : ℂ × ℂ) ∈ closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ :=
    ⟨hs, mem_closedBall_zero_iff.mpr hr⟩
  have hc : AnalyticAt ℂ (fun s' : ℂ => ((s', r) : ℂ × ℂ)) s :=
    analyticAt_id.prod analyticAt_const
  exact ((hF _ hmem).comp_of_eq hc rfl).differentiableAt.differentiableWithinAt

/-- The slice `r ↦ F(s, r)` of a function analytic on the closed bidisc is holomorphic on the
closed disc. -/
theorem bidisc_slice_r {F : ℂ → ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F p.1 p.2) (closedBall 0 ρ ×ˢ closedBall 0 ρ))
    {s : ℂ} (hs : ‖s‖ ≤ ρ) : DifferentiableOn ℂ (fun r => F s r) (closedBall 0 ρ) := by
  intro r hr
  have hmem : ((s, r) : ℂ × ℂ) ∈ closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ :=
    ⟨mem_closedBall_zero_iff.mpr hs, hr⟩
  have hc : AnalyticAt ℂ (fun r' : ℂ => ((s, r') : ℂ × ℂ)) r :=
    analyticAt_const.prod analyticAt_id
  exact ((hF _ hmem).comp_of_eq hc rfl).differentiableAt.differentiableWithinAt

/-- `b(r) = ∂_s F(0, r)` is holomorphic on the closed disc. -/
theorem bidisc_dsF_differentiableOn {F : ℂ → ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F p.1 p.2) (closedBall 0 ρ ×ˢ closedBall 0 ρ)) :
    DifferentiableOn ℂ (fun r => deriv (fun s => F s r) 0) (closedBall 0 ρ) := by
  set F' : ℂ × ℂ → ℂ := fun p => F p.1 p.2 with hF'
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ
  have heq : ∀ r ∈ closedBall (0 : ℂ) ρ,
      deriv (fun s => F s r) 0 = fderiv ℂ F' ((0 : ℂ), r) ((1 : ℂ), (0 : ℂ)) := by
    intro r hr
    have hd : HasFDerivAt F' (fderiv ℂ F' ((0 : ℂ), r)) ((0 : ℂ), r) :=
      (hF _ ⟨h0, hr⟩).differentiableAt.hasFDerivAt
    have hc : HasDerivAt (fun s : ℂ => ((s, r) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) r)
    exact (HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) (f := fun s : ℂ => ((s, r) : ℂ × ℂ))
      hd hc).deriv
  intro r hr
  have hA : AnalyticAt ℂ (fderiv ℂ F') ((0 : ℂ), r) := (hF _ ⟨h0, hr⟩).fderiv
  have h1 : DifferentiableAt ℂ (fun r' : ℂ => fderiv ℂ F' ((0 : ℂ), r')) r :=
    hA.differentiableAt.comp (f := fun r' : ℂ => ((0 : ℂ), r')) r
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h2 : DifferentiableAt ℂ (fun r' : ℂ => fderiv ℂ F' ((0 : ℂ), r') ((1 : ℂ), (0 : ℂ))) r :=
    h1.clm_apply (differentiableAt_const _)
  exact h2.differentiableWithinAt.congr (fun r' hr' => heq r' hr') (heq r hr)

/-- **The remainder in two variables (Step 4 of Section 10.2)**: let `F` be analytic on the
closed bidisc `|s|, |r| ≤ ρ`, `|F| ≤ B` there, and `F(0, r) = 0`. Then for `|s|, |r| ≤ ρ/2`
`|F(s, r) - F(s, 0) - c₁₁ s r| ≤ 8B ρ^{-3} |s| |r| (|s| + |r|)`, where
`c₁₁ = ∂_r ∂_s F(0, 0)`. -/
theorem bidisc_remainder {F : ℂ → ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F p.1 p.2) (closedBall 0 ρ ×ˢ closedBall 0 ρ))
    (hB : ∀ s r : ℂ, ‖s‖ ≤ ρ → ‖r‖ ≤ ρ → ‖F s r‖ ≤ B)
    (h0 : ∀ r : ℂ, ‖r‖ ≤ ρ → F 0 r = 0) {s r : ℂ} (hs : ‖s‖ ≤ ρ / 2) (hr : ‖r‖ ≤ ρ / 2) :
    ‖F s r - F s 0 - deriv (fun r => deriv (fun s => F s r) 0) 0 * s * r‖
      ≤ 8 * B / ρ ^ 3 * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖) := by
  have hz0 : ‖(0 : ℂ)‖ ≤ ρ := by rw [norm_zero]; exact hρ.le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 hz0 hz0)
  have hsρ : ‖s‖ ≤ ρ := by linarith [norm_nonneg s]
  have hrρ : ‖r‖ ≤ ρ := by linarith [norm_nonneg r]
  have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, ‖z‖ = ρ := fun z hz => mem_sphere_zero_iff_norm.mp hz
  set b : ℂ → ℂ := fun r => deriv (fun s => F s r) 0 with hb
  set c₁₁ : ℂ := deriv b 0 with hc₁₁
  -- `|b| ≤ B/ρ` (Cauchy's inequality in `s`)
  have hbB : ∀ r' : ℂ, ‖r'‖ ≤ ρ → ‖b r'‖ ≤ B / ρ := by
    intro r' hr'
    have hd : DiffContOnCl ℂ (fun s => F s r') (ball 0 ρ) :=
      (bidisc_slice_s hF hr').diffContOnCl_ball subset_rfl
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd
      (fun z hz => hB z r' (hsph z hz).le hr')
  have hbd : DifferentiableOn ℂ b (closedBall 0 ρ) := bidisc_dsF_differentiableOn hρ.le hF
  -- the Taylor remainder of `b` in `r`
  have hc : ‖b r - b 0 - c₁₁ * r‖ ≤ 2 * (B / ρ) * (‖r‖ / ρ) ^ 2 :=
    taylor_one_remainder hρ (hbd.diffContOnCl_ball subset_rfl)
      (fun z hz => hbB z (hsph z hz).le) hr
  -- the function `g(s) = F(s, r) - F(s, 0) - s (b(r) - b(0))`
  set g : ℂ → ℂ := fun s' => F s' r - F s' 0 - s' * (b r - b 0) with hg
  have hgd : DifferentiableOn ℂ g (closedBall 0 ρ) :=
    ((bidisc_slice_s hF hrρ).sub (bidisc_slice_s hF hz0)).sub
      (differentiableOn_id.mul_const _)
  have hgM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖g z‖ ≤ 4 * B * ‖r‖ / ρ := by
    intro z hz
    have hzρ := hsph z hz
    have hrb : r ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (by linarith)
    have h1 : ‖F z r - F z 0‖ ≤ 2 * B / ρ * ‖r‖ := by
      have h := norm_sub_le_of_bounded (c := 0) (z := r) (R := ρ) (M := B)
        ((bidisc_slice_r hF hzρ.le).mono ball_subset_closedBall)
        (fun w hw => hB z w hzρ.le (mem_ball_zero_iff.mp hw).le) hrb
      simpa using h
    have h2 : ‖b r - b 0‖ ≤ 2 * (B / ρ) / ρ * ‖r‖ := by
      have h := norm_sub_le_of_bounded (c := 0) (z := r) (R := ρ) (M := B / ρ)
        (hbd.mono ball_subset_closedBall) (fun w hw => hbB w (mem_ball_zero_iff.mp hw).le) hrb
      simpa using h
    have e : 2 * B / ρ * ‖r‖ + ρ * (2 * (B / ρ) / ρ * ‖r‖) = 4 * B * ‖r‖ / ρ := by
      field_simp
      ring
    calc ‖g z‖ = ‖(F z r - F z 0) - z * (b r - b 0)‖ := rfl
      _ ≤ ‖F z r - F z 0‖ + ‖z * (b r - b 0)‖ := norm_sub_le _ _
      _ ≤ 2 * B / ρ * ‖r‖ + ρ * (2 * (B / ρ) / ρ * ‖r‖) := by
          rw [norm_mul, hzρ]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hρ.le)
      _ = 4 * B * ‖r‖ / ρ := e
  have hg0 : g 0 = 0 := by
    simp only [hg, h0 r hrρ, h0 0 hz0, zero_mul, sub_self]
  have hgd0 : deriv g 0 = 0 := by
    have e1 : HasDerivAt (fun s' => F s' r) (b r) 0 :=
      ((bidisc_slice_s hF hrρ).differentiableAt (closedBall_mem_nhds 0 hρ)).hasDerivAt
    have e2 : HasDerivAt (fun s' => F s' 0) (b 0) 0 :=
      ((bidisc_slice_s hF hz0).differentiableAt (closedBall_mem_nhds 0 hρ)).hasDerivAt
    have e3 : HasDerivAt g (b r - b 0 - 1 * (b r - b 0)) 0 :=
      (e1.sub e2).sub ((hasDerivAt_id' (0 : ℂ)).mul_const (b r - b 0))
    rw [e3.deriv]
    ring
  have ha : ‖g s‖ ≤ 2 * (4 * B * ‖r‖ / ρ) * (‖s‖ / ρ) ^ 2 := by
    have h := taylor_one_remainder hρ (hgd.diffContOnCl_ball subset_rfl) hgM hs
    rwa [hg0, hgd0, zero_mul, sub_zero, sub_zero] at h
  -- assembly
  have hdecomp : F s r - F s 0 - c₁₁ * s * r = g s + s * (b r - b 0 - c₁₁ * r) := by
    simp only [hg]
    ring
  rw [hdecomp]
  have hA : 0 ≤ B / ρ ^ 3 * ‖s‖ * ‖r‖ := by positivity
  calc ‖g s + s * (b r - b 0 - c₁₁ * r)‖ ≤ ‖g s‖ + ‖s‖ * ‖b r - b 0 - c₁₁ * r‖ := by
        rw [← norm_mul]
        exact norm_add_le _ _
    _ ≤ 2 * (4 * B * ‖r‖ / ρ) * (‖s‖ / ρ) ^ 2 + ‖s‖ * (2 * (B / ρ) * (‖r‖ / ρ) ^ 2) :=
        add_le_add ha (mul_le_mul_of_nonneg_left hc (norm_nonneg s))
    _ = 8 * (B / ρ ^ 3 * ‖s‖ * ‖r‖) * ‖s‖ + 2 * (B / ρ ^ 3 * ‖s‖ * ‖r‖) * ‖r‖ := by
        ring
    _ ≤ 8 * (B / ρ ^ 3 * ‖s‖ * ‖r‖) * ‖s‖ + 8 * (B / ρ ^ 3 * ‖s‖ * ‖r‖) * ‖r‖ := by
        have := mul_nonneg hA (norm_nonneg r)
        linarith
    _ = 8 * B / ρ ^ 3 * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖) := by ring

/-! ## Proposition 2.2 -/

/-- **Proposition 2.2 from Steps 1, 3 and formula (10.10)** (proof of the paper, Section 10.2):
assume that for `|ν| ≤ ν₀ h` and small `h` the function `F(s, r) = F(h, ν, s, r)` is analytic on
`|s| + |r| ≤ h^P`, `F(0, r) = 0` (Step 1), `|F| ≤ C h^{-2} e^{-a/h}` there and
`|F(s, 0)| ≤ C h^{-2} e^{-4a/h}` for `|s| ≤ h^P` (Step 3, Lemma 7.3 with `N = 1` and `N = 4`), and
that `c₁₁ = ∂_r ∂_s F(0, 0)` satisfies (10.10), `c₁₁ = (8 G + o(1)) L_h`. Then `F` satisfies
(2.11)–(2.12). The bound of the remainder and Schwarz's bound of Step 4 are proved
(`bidisc_remainder`, `norm_le_of_zero_bounded`). -/
theorem prop_2_2_of_analytic {F : ℝ → ℝ → ℂ → ℂ → ℂ} {G : ℂ} {P : ℕ}
    (hstep : ∀ ν₀ : ℝ, 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F h ν p.1 p.2) {p | ‖p.1‖ + ‖p.2‖ ≤ h ^ P} ∧
        (∀ r : ℂ, ‖r‖ ≤ h ^ P → F h ν 0 r = 0) ∧
        (∀ s r : ℂ, ‖s‖ + ‖r‖ ≤ h ^ P → ‖F h ν s r‖ ≤ C / h ^ 2 * Real.exp (-(aSing / h))) ∧
        (∀ s : ℂ, ‖s‖ ≤ h ^ P → ‖F h ν s 0‖ ≤ C / h ^ 2 * Real.exp (-(4 * aSing / h))))
    (hc : ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖deriv (fun r => deriv (fun s => F h ν s r) 0) 0 - 8 * G * Lh h‖ ≤ ε * Lh h) :
    Prop22Concl F G P := by
  refine prop_2_2_of_steps (c₁₁ := fun h ν => deriv (fun r => deriv (fun s => F h ν s r) 0) 0)
    ?_ hc
  intro ν₀ hν₀
  obtain ⟨C, h₁, hh₁, hb⟩ := hstep ν₀ hν₀
  refine ⟨64 * |C|, h₁, hh₁, fun h hh hlt ν hν => ?_⟩
  obtain ⟨hA, h0, hB1, hB4⟩ := hb h hh hlt ν hν
  have hP : 0 < h ^ P := pow_pos hh P
  have hC : C ≤ |C| := le_abs_self C
  have hE1 : 0 < Real.exp (-(aSing / h)) := Real.exp_pos _
  have hE4 : 0 < Real.exp (-(4 * aSing / h)) := Real.exp_pos _
  constructor
  · intro s r hs hr
    set ρ : ℝ := h ^ P / 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hsub : closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ
        ⊆ {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ ≤ h ^ P} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [mem_closedBall_zero_iff] at hx hy
      change ‖x‖ + ‖y‖ ≤ h ^ P
      linarith
    have hrem := bidisc_remainder hρ0 (hA.mono hsub)
      (fun s' r' hs' hr' => hB1 s' r' (by linarith)) (fun r' hr' => h0 r' (by linarith))
      (by linarith : ‖s‖ ≤ ρ / 2) (by linarith : ‖r‖ ≤ ρ / 2)
    have e : 8 * (C / h ^ 2 * Real.exp (-(aSing / h))) / ρ ^ 3
        = 64 * C / h ^ (2 + 3 * P) * Real.exp (-(aSing / h)) := by
      rw [hρ, show h ^ (2 + 3 * P) = h ^ 2 * (h ^ P) ^ 3 by ring]
      field_simp
      ring
    calc _ ≤ 8 * (C / h ^ 2 * Real.exp (-(aSing / h))) / ρ ^ 3 * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖) :=
          hrem
      _ = 64 * C / h ^ (2 + 3 * P) * Real.exp (-(aSing / h)) * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖) := by
          rw [e]
      _ ≤ 64 * |C| / h ^ (2 + 3 * P) * Real.exp (-(aSing / h)) * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖) := by
          gcongr
  · intro s hs
    have hd : DifferentiableOn ℂ (fun s' => F h ν s' 0) (ball 0 (h ^ P)) := by
      intro x hx
      have hmem : ((x, 0) : ℂ × ℂ) ∈ {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ ≤ h ^ P} := by
        change ‖x‖ + ‖(0 : ℂ)‖ ≤ h ^ P
        rw [norm_zero, add_zero]
        exact (mem_ball_zero_iff.mp hx).le
      have hcomp : AnalyticAt ℂ (fun s' : ℂ => ((s', 0) : ℂ × ℂ)) x :=
        analyticAt_id.prod analyticAt_const
      exact ((hA _ hmem).comp_of_eq hcomp rfl).differentiableAt.differentiableWithinAt
    have h00 : F h ν 0 0 = 0 := h0 0 (by rw [norm_zero]; exact hP.le)
    have hS := norm_le_of_zero_bounded (f := fun s' => F h ν s' 0) hP hd hB4 h00 hs
    refine hS.trans ?_
    have e : 2 * (C / h ^ 2 * Real.exp (-(4 * aSing / h))) / h ^ P * ‖s‖
        = 2 * C / h ^ (2 + P) * Real.exp (-(4 * aSing / h)) * ‖s‖ := by
      rw [pow_add]
      ring
    rw [e]
    have h2C : 2 * C ≤ 64 * |C| := by linarith [abs_nonneg C]
    gcongr

/-- **Step 2 of Section 10.2**: if `∂_s F(0, r) = -K(r) D(r)` near `r = 0` (formulas (10.8),
(10.9)) with `K`, `D` differentiable at `0`, then
`∂_r ∂_s F(0, 0) = -K'(0) D(0) - K(0) D'(0)`. -/
theorem mixed_deriv_of_product {F : ℂ → ℂ → ℂ} {K D : ℂ → ℂ}
    (hprod : (fun r => deriv (fun s => F s r) 0) =ᶠ[𝓝 (0 : ℂ)] fun r => -K r * D r)
    (hK : DifferentiableAt ℂ K 0) (hD : DifferentiableAt ℂ D 0) :
    deriv (fun r => deriv (fun s => F s r) 0) 0 = -deriv K 0 * D 0 - K 0 * deriv D 0 := by
  have h : HasDerivAt (fun r => -K r * D r) (-deriv K 0 * D 0 + -K 0 * deriv D 0) 0 :=
    hK.hasDerivAt.neg.mul hD.hasDerivAt
  rw [Filter.EventuallyEq.deriv_eq hprod, h.deriv]
  ring

/-- **Proposition 2.2 from the inputs of Section 10.2**: assume that for `|ν| ≤ ν₀ h` and small `h`
(Step 1) `F(s, r) = F(h, ν, s, r)` is analytic on `|s| + |r| ≤ h^P`, `F(0, r) = 0` and
`∂_s F(0, r) = -K(r) D(r)` near `r = 0` with `K = 𝒦_h`, `D = D^{per}_{22}` differentiable at `0`
(formulas (10.8), (10.9)); (Step 3) `|F| ≤ C h^{-2} e^{-a/h}` on `|s| + |r| ≤ h^P` and
`|F(s, 0)| ≤ C h^{-2} e^{-4a/h}` for `|s| ≤ h^P`; (Step 2) `|D(0)| ≤ C h^{-1} e^{-4a/h}`,
`|K'(0)| ≤ C`, `|K(0) - 4| ≤ C h`, `D'(0) = -2 L_h G_h` and `G_h → G`. Then `F` satisfies
(2.11)–(2.12). -/
theorem prop_2_2_of_section_10_2 {F : ℝ → ℝ → ℂ → ℂ → ℂ} {K D : ℝ → ℝ → ℂ → ℂ}
    {Gh : ℝ → ℝ → ℂ} {G : ℂ} {P : ℕ}
    (hstep : ∀ ν₀ : ℝ, 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F h ν p.1 p.2) {p | ‖p.1‖ + ‖p.2‖ ≤ h ^ P} ∧
        (∀ r : ℂ, ‖r‖ ≤ h ^ P → F h ν 0 r = 0) ∧
        (∀ s r : ℂ, ‖s‖ + ‖r‖ ≤ h ^ P → ‖F h ν s r‖ ≤ C / h ^ 2 * Real.exp (-(aSing / h))) ∧
        (∀ s : ℂ, ‖s‖ ≤ h ^ P → ‖F h ν s 0‖ ≤ C / h ^ 2 * Real.exp (-(4 * aSing / h))) ∧
        ((fun r => deriv (fun s => F h ν s r) 0) =ᶠ[𝓝 (0 : ℂ)] fun r => -K h ν r * D h ν r) ∧
        DifferentiableAt ℂ (K h ν) 0 ∧ DifferentiableAt ℂ (D h ν) 0 ∧
        ‖D h ν 0‖ ≤ C / h * Real.exp (-(4 * aSing / h)) ∧ ‖deriv (K h ν) 0‖ ≤ C ∧
        ‖K h ν 0 - 4‖ ≤ C * h ∧ deriv (D h ν) 0 = -2 * Lh h * Gh h ν)
    (hG : ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ‖Gh h ν - G‖ ≤ ε) :
    Prop22Concl F G P := by
  -- formula (10.10) for `c₁₁ = -K'(0) D(0) - K(0) D'(0)`
  have hmix := mixed_coeff
    (c₁₁ := fun h ν => -deriv (K h ν) 0 * D h ν 0 - K h ν 0 * deriv (D h ν) 0)
    (Kp := fun h ν => deriv (K h ν) 0) (D0 := fun h ν => D h ν 0) (K0 := fun h ν => K h ν 0)
    (Dp := fun h ν => deriv (D h ν) 0) (Gh := Gh) (G := G) (fun _ _ => rfl)
    (fun ν₀ hν₀ => by
      obtain ⟨C, h₁, hh₁, hb⟩ := hstep ν₀ hν₀
      exact ⟨C, h₁, hh₁, fun h hh hlt ν hν => by
        obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4⟩ := hb h hh hlt ν hν
        exact ⟨h1, h2, h3, h4⟩⟩) hG
  refine prop_2_2_of_analytic (fun ν₀ hν₀ => ?_) (fun ν₀ hν₀ ε hε => ?_)
  · obtain ⟨C, h₁, hh₁, hb⟩ := hstep ν₀ hν₀
    exact ⟨C, h₁, hh₁, fun h hh hlt ν hν => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hb h hh hlt ν hν
      exact ⟨h1, h2, h3, h4⟩⟩
  · obtain ⟨C, h₁, hh₁, hb⟩ := hstep ν₀ hν₀
    obtain ⟨h₀, hh₀, hm⟩ := hmix ν₀ hν₀ ε hε
    refine ⟨min h₀ h₁, lt_min hh₀ hh₁, fun h hh hlt ν hν => ?_⟩
    obtain ⟨-, -, -, -, hprod, hK, hD, -⟩ := hb h hh (hlt.trans_le (min_le_right _ _)) ν hν
    rw [mixed_deriv_of_product hprod hK hD]
    exact hm h hh (hlt.trans_le (min_le_left _ _)) ν hν

end Separatrix.Dynamics
