module

public import Separatrix.Dynamics.Prop21
public import Separatrix.Dynamics.Geometry

/-!
# Proposition 2.2 from the estimates of Section 10.2

Proposition 2.2 (two independent weak amplitudes `s`, `r`) for a
fixed real `μ`: `F = (8 G(μ) + o(1)) s r L_h` uniformly in `|ν| ≤ ν₀ h` and in
`s ≠ 0`, `|s|, |r| ≤ h^{3P+2}`, `|r| ≥ e^{-2a/h}` (formulas (2.11), (2.12)).

* `Prop22Concl`: the conclusion (2.11)–(2.12) for a function `F(h, ν, s, r)` and a number
  `G = G(μ)`.
* `mixed_coeff`: **Step 2 of Section 10.2**, formula (10.10): from
  `c₁₁ = -K_h'(0) D^{per}_{22}(0) - K_h(0) ∂_r D^{per}_{22}(0)`,
  `|D^{per}_{22}(0)| ≤ C h^{-1} e^{-4a/h}` (Lemma 7.3 with `N = 4`), `|K_h'(0)| ≤ C`,
  `K_h(0) = 4 + O(h)` (Lemma 10.1) and
  `∂_r D^{per}_{22}(0) = -2 L_h G_h(μ)` with `G_h(μ) → G(μ)` (Lemma 9.2) it follows that
  `c₁₁ = (8 G(μ) + o(1)) L_h`. The equality for `c₁₁` itself is formula (10.8) with Step 1;
  the exact equality (10.8) for a fixed `r` is `det_coeffs`.
* `prop_2_2_of_steps`: **Steps 3–4 of Section 10.2**: from the bound of the remainder
  `|F(s, r) - F(s, 0) - c₁₁ s r| ≤ C h^{-2-3P} e^{-a/h} |s r| (|s| + |r|)` for `|s|, |r| ≤ h^P/8`
  (Cauchy's inequality in two variables; a hypothesis here), Schwarz's bound
  `|F(s, 0)| ≤ C h^{-2-P} e^{-4a/h} |s|` and formula (10.10) the conclusion (2.11)–(2.12) follows.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- **The conclusion (2.11)–(2.12) of Proposition 2.2** for a function `F(h, ν, s, r)` (fixed `μ`)
and `G = G(μ)`: for `ν₀ > 0` and `ε > 0` there is `h₀ > 0` such that for `0 < h < h₀`, `|ν| ≤ ν₀ h`
and complex `s ≠ 0`, `r` with `|s|, |r| ≤ h^{3P+2}`, `|r| ≥ e^{-2a/h}`,
`|F - 8 G s r L_h| ≤ ε |s| |r| L_h`. -/
def Prop22Concl (F : ℝ → ℝ → ℂ → ℂ → ℂ) (G : ℂ) (P : ℕ) : Prop :=
  ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℂ, s ≠ 0 →
      ‖s‖ ≤ h ^ (3 * P + 2) → ‖r‖ ≤ h ^ (3 * P + 2) → Real.exp (-(2 * aSing / h)) ≤ ‖r‖ →
        ‖F h ν s r - 8 * G * s * r * Lh h‖ ≤ ε * ‖s‖ * ‖r‖ * Lh h

/-- **Step 2 of Section 10.2, formula (10.10)**: `c₁₁ = (8 G(μ) + o(1)) L_h`. -/
theorem mixed_coeff {c₁₁ D0 Kp K0 Dp Gh : ℝ → ℝ → ℂ} {G : ℂ}
    (hc : ∀ h ν, c₁₁ h ν = -Kp h ν * D0 h ν - K0 h ν * Dp h ν)
    (hbd : ∀ ν₀ : ℝ, 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖D0 h ν‖ ≤ C / h * Real.exp (-(4 * aSing / h)) ∧ ‖Kp h ν‖ ≤ C ∧
        ‖K0 h ν - 4‖ ≤ C * h ∧ Dp h ν = -2 * Lh h * Gh h ν)
    (hG : ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ‖Gh h ν - G‖ ≤ ε) :
    ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖c₁₁ h ν - 8 * G * Lh h‖ ≤ ε * Lh h := by
  intro ν₀ hν₀ ε hε
  obtain ⟨C, h₁, hh₁, hb⟩ := hbd ν₀ hν₀
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hCC' : C ≤ C' := by
    have := le_abs_self C
    linarith
  set Q : ℝ := C' * C' + 2 * C' * (‖G‖ + 1) + 8 with hQ
  have hQpos : 0 < Q := by positivity
  set ε' := min (ε / (4 * Q)) 1 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'Q : ε' * Q ≤ ε / 4 := by
    have := min_le_left (ε / (4 * Q)) 1
    calc ε' * Q ≤ ε / (4 * Q) * Q := by gcongr
      _ = ε / 4 := by field_simp
  obtain ⟨h₂, hh₂, hg⟩ := hG ν₀ hν₀ ε' hε'0
  refine ⟨min (min h₁ h₂) (min 1 ε'), by positivity, ?_⟩
  intro h hh hlt ν hν
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hlt1, hlt2⟩, hlt3, hlt4⟩ := hlt
  obtain ⟨bD, bKp, bK0, hDp⟩ := hb h hh hlt1 ν hν
  have bG := hg h hh hlt2 ν hν
  set L := Lh h with hL
  set S := Real.exp (-(aSing / h)) with hS
  have hS0 : 0 < S := Real.exp_pos _
  have hLS : L = S / h := by rw [hL, Lh, hS]; ring
  have hL0 : 0 < L := by rw [hLS]; positivity
  have hE4 : Real.exp (-(4 * aSing / h)) ≤ S * h := by
    -- `e^{-4a/h} = S⁴ ≤ S · S ≤ S · (h/a)`-type bound: `e^{-3a/h} ≤ h`
    have h3 : Real.exp (-(3 * aSing / h)) ≤ h := by
      have := exp_neg_le_inv (x := 3 * aSing / h) (by have := aSing_pos; positivity)
      calc Real.exp (-(3 * aSing / h)) ≤ (3 * aSing / h)⁻¹ := this
        _ = h / (3 * aSing) := by field_simp
        _ ≤ h := by
            rw [div_le_iff₀ (by have := aSing_pos; positivity)]
            nlinarith [one_le_aSing]
    have e : Real.exp (-(4 * aSing / h)) = S * Real.exp (-(3 * aSing / h)) := by
      rw [hS, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 hS0.le
  have hdec : c₁₁ h ν - 8 * G * L
      = -Kp h ν * D0 h ν - (K0 h ν - 4) * Dp h ν - 4 * (Dp h ν + 2 * L * G) := by
    rw [hc]
    ring
  rw [hdec]
  have t1 : ‖-Kp h ν * D0 h ν‖ ≤ C' * C' * h * L := by
    rw [norm_mul, norm_neg]
    calc ‖Kp h ν‖ * ‖D0 h ν‖ ≤ C' * (C' / h * (S * h)) := by
          gcongr
          · exact bKp.trans hCC'
          · exact bD.trans (by gcongr)
      _ = C' * C' * h * L := by rw [hLS]; field_simp
  have t2 : ‖(K0 h ν - 4) * Dp h ν‖ ≤ C' * h * (2 * L * (‖G‖ + ε')) := by
    rw [norm_mul, hDp]
    have hGh : ‖Gh h ν‖ ≤ ‖G‖ + ε' := by
      have := norm_sub_norm_le (Gh h ν) G
      linarith
    have h1 : ‖K0 h ν - 4‖ ≤ C' * h := bK0.trans (by gcongr)
    have h2 : ‖-2 * (L : ℂ) * Gh h ν‖ ≤ 2 * L * (‖G‖ + ε') := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hL0.le]
      gcongr
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC'pos.le hh.le)
  have t3 : ‖(4 : ℂ) * (Dp h ν + 2 * L * G)‖ ≤ 8 * ε' * L := by
    rw [hDp, norm_mul, Complex.norm_ofNat]
    have e : -2 * (L : ℂ) * Gh h ν + 2 * L * G = -(2 * L) * (Gh h ν - G) := by ring
    rw [e, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hL0.le]
    calc 4 * (2 * L * ‖Gh h ν - G‖) ≤ 4 * (2 * L * ε') := by
          gcongr
      _ = 8 * ε' * L := by ring
  have hhε : h ≤ ε' := hlt4.le
  have hh1 : h ≤ 1 := hlt3.le
  calc ‖-Kp h ν * D0 h ν - (K0 h ν - 4) * Dp h ν - 4 * (Dp h ν + 2 * L * G)‖
      ≤ ‖-Kp h ν * D0 h ν‖ + ‖(K0 h ν - 4) * Dp h ν‖ + ‖(4 : ℂ) * (Dp h ν + 2 * L * G)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ C' * C' * h * L + C' * h * (2 * L * (‖G‖ + ε')) + 8 * ε' * L := by
        gcongr
    _ ≤ C' * C' * ε' * L + C' * ε' * (2 * L * (‖G‖ + 1)) + 8 * ε' * L := by
        gcongr
    _ = ε' * Q * L := by rw [hQ]; ring
    _ ≤ ε / 4 * L := by
        gcongr
    _ ≤ ε * L := by
        nlinarith

/-- **Steps 3–4 of Section 10.2: Proposition 2.2 from the estimates.** Assume that for
`|ν| ≤ ν₀ h` and small `h`: the remainder bound
`|F(s, r) - F(s, 0) - c₁₁ s r| ≤ C h^{-2-3P} e^{-a/h} |s| |r| (|s| + |r|)` for
`|s|, |r| ≤ h^P/8` (Cauchy's inequality in two variables), Schwarz's bound
`|F(s, 0)| ≤ C h^{-2-P} e^{-4a/h} |s|` for `|s| ≤ h^P` (Lemma 7.3 with `N = 4`), and
`c₁₁ = (8 G + o(1)) L_h` (formula (10.10), `mixed_coeff`). Then `F` satisfies (2.11)–(2.12). -/
theorem prop_2_2_of_steps {F : ℝ → ℝ → ℂ → ℂ → ℂ} {c₁₁ : ℝ → ℝ → ℂ} {G : ℂ} {P : ℕ}
    (hrem : ∀ ν₀ : ℝ, 0 < ν₀ → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        (∀ s r : ℂ, ‖s‖ ≤ h ^ P / 8 → ‖r‖ ≤ h ^ P / 8 →
          ‖F h ν s r - F h ν s 0 - c₁₁ h ν * s * r‖
            ≤ C / h ^ (2 + 3 * P) * Real.exp (-(aSing / h)) * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖)) ∧
        (∀ s : ℂ, ‖s‖ ≤ h ^ P →
          ‖F h ν s 0‖ ≤ C / h ^ (2 + P) * Real.exp (-(4 * aSing / h)) * ‖s‖))
    (hc : ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖c₁₁ h ν - 8 * G * Lh h‖ ≤ ε * Lh h) :
    Prop22Concl F G P := by
  intro ν₀ hν₀ ε hε
  obtain ⟨C, h₁, hh₁, hb⟩ := hrem ν₀ hν₀
  obtain ⟨h₂, hh₂, hq⟩ := hc ν₀ hν₀ (ε / 3) (by positivity)
  have ha := aSing_pos
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hCC' : C ≤ C' := by
    have := le_abs_self C
    linarith
  set K : ℝ := (2 * P + 2).factorial / aSing ^ (2 * P + 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (min h₁ h₂) (min (1 / 3) (min (ε / (6 * C')) (ε / (3 * C' * K + 1)))),
    by positivity, ?_⟩
  intro h hh hlt ν hν s r hs0 hs hr hr0
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hlt1, hlt2⟩, hlt3, hlt4, hlt5⟩ := hlt
  obtain ⟨bR, bS⟩ := hb h hh hlt1 ν hν
  have bq := hq h hh hlt2 ν hν
  set L := Lh h with hL
  set S := Real.exp (-(aSing / h)) with hS
  have hS0 : 0 < S := Real.exp_pos _
  have hLS : L = S / h := by rw [hL, Lh, hS]; ring
  have hL0 : 0 < L := by rw [hLS]; positivity
  have hh1 : h ≤ 1 := by linarith
  have hsn := norm_nonneg s
  have hrn := norm_nonneg r
  -- `|s|, |r| ≤ h^P/8`
  have hsmall : h ^ (3 * P + 2) ≤ h ^ P / 8 := by
    have hhP : h ^ (2 * P) ≤ 1 := pow_le_one₀ hh.le hh1
    have hh2 : h ^ 2 ≤ 1 / 9 := by nlinarith
    calc h ^ (3 * P + 2) = h ^ P * (h ^ (2 * P) * h ^ 2) := by ring
      _ ≤ h ^ P * (1 * (1 / 9)) := by gcongr
      _ ≤ h ^ P / 8 := by have := pow_pos hh P; nlinarith
  -- (1) the remainder
  have b1 : ‖F h ν s r - F h ν s 0 - c₁₁ h ν * s * r‖ ≤ ε / 3 * (‖s‖ * ‖r‖ * L) := by
    refine (bR s r (hs.trans hsmall) (hr.trans hsmall)).trans ?_
    have hsr : ‖s‖ + ‖r‖ ≤ 2 * h ^ (3 * P + 2) := by linarith
    have h6 : h * (6 * C') ≤ ε := by
      have := hlt4
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    calc C / h ^ (2 + 3 * P) * S * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖)
        ≤ C' / h ^ (2 + 3 * P) * S * ‖s‖ * ‖r‖ * (2 * h ^ (3 * P + 2)) := by gcongr
      _ = (2 * C' * h) * (‖s‖ * ‖r‖ * (S / h)) := by
          have : h ^ (3 * P + 2) = h ^ (2 + 3 * P) := by ring_nf
          rw [this]
          field_simp
      _ ≤ ε / 3 * (‖s‖ * ‖r‖ * (S / h)) := by
          gcongr
          linarith
      _ = ε / 3 * (‖s‖ * ‖r‖ * L) := by rw [hLS]
  -- (2) the term `F(s, 0)`
  have b2 : ‖F h ν s 0‖ ≤ ε / 3 * (‖s‖ * ‖r‖ * L) := by
    refine (bS s (hs.trans (hsmall.trans (by have := pow_pos hh P; linarith)))).trans ?_
    -- `e^{-4a/h} ≤ S · e^{-2a/h} · e^{-a/h}` and `e^{-2a/h} ≤ |r|`
    have e4 : Real.exp (-(4 * aSing / h))
        = S * Real.exp (-(2 * aSing / h)) * Real.exp (-(aSing / h)) := by
      rw [hS, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hsm := exp_div_pow_le hh P
    rw [← hS] at hsm
    have h5 : C' * K * h ≤ ε / 3 := by
      have := hlt5
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith
    have hpow1 : h ^ (2 * P + 1) ≤ h := by
      calc h ^ (2 * P + 1) = h ^ (2 * P) * h := by ring
        _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le hh1
        _ = h := one_mul h
    have hS1 : S / h ^ (2 * P + 1) ≤ K * h := hsm
    calc C / h ^ (2 + P) * Real.exp (-(4 * aSing / h)) * ‖s‖
        ≤ C' / h ^ (2 + P) * (S * ‖r‖ * S) * ‖s‖ := by
          rw [e4]
          gcongr
      _ = C' * (S / h ^ (2 * P + 1)) * (h ^ P) * (‖s‖ * ‖r‖ * (S / h)) := by
          field_simp
          ring
      _ ≤ C' * (K * h) * 1 * (‖s‖ * ‖r‖ * (S / h)) := by
          gcongr
          exact pow_le_one₀ hh.le hh1
      _ ≤ ε / 3 * (‖s‖ * ‖r‖ * (S / h)) := by
          gcongr
          nlinarith
      _ = ε / 3 * (‖s‖ * ‖r‖ * L) := by rw [hLS]
  -- (3) the main term
  have b3 : ‖(c₁₁ h ν - 8 * G * L) * s * r‖ ≤ ε / 3 * (‖s‖ * ‖r‖ * L) := by
    rw [norm_mul, norm_mul]
    calc ‖c₁₁ h ν - 8 * G * L‖ * ‖s‖ * ‖r‖ ≤ ε / 3 * L * ‖s‖ * ‖r‖ := by
          gcongr
      _ = ε / 3 * (‖s‖ * ‖r‖ * L) := by ring
  have hdec : F h ν s r - 8 * G * s * r * L
      = (F h ν s r - F h ν s 0 - c₁₁ h ν * s * r) + F h ν s 0
        + (c₁₁ h ν - 8 * G * L) * s * r := by ring
  rw [hdec]
  calc ‖(F h ν s r - F h ν s 0 - c₁₁ h ν * s * r) + F h ν s 0 + (c₁₁ h ν - 8 * G * L) * s * r‖
      ≤ ‖F h ν s r - F h ν s 0 - c₁₁ h ν * s * r‖ + ‖F h ν s 0‖
        + ‖(c₁₁ h ν - 8 * G * L) * s * r‖ := norm_add₃_le
    _ ≤ ε / 3 * (‖s‖ * ‖r‖ * L) + ε / 3 * (‖s‖ * ‖r‖ * L) + ε / 3 * (‖s‖ * ‖r‖ * L) := by
        gcongr
    _ = ε * ‖s‖ * ‖r‖ * L := by ring

end Separatrix.Dynamics
