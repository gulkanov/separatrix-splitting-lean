module

public import Separatrix.Dynamics.FixedPoint

/-!
# The straightening lemma: the full problem (Lemma 7.2, item 2)

The second paragraph of the proof of Lemma 7.2: given the
background `E_B`, `H_B` with `‖E_B‖_ρ ≤ A`, `‖H_B‖_ρ ≤ 1/2` and the weak part `E_1` with
`‖E_1‖_ρ ≤ ε`, `2(A + ε) ≤ 1/4`, the equation
`H₁ = ∂_u 𝒢[-E_B H₁ - E_1 (1 + H_B + H₁)]`
has a solution with `‖H₁‖_ρ ≤ 4ε` (contraction in `‖·‖_ρ` with constant `1/4`).

* Linearity: `gMode_sub`, `dUgOp_sub`, `convF_sub_right`, `convF_zero_right`; the unit family
  `oneF`; `normR_add_le`, `normR_neg`.
* `straightening_full`: **the full problem of Lemma 7.2** (the bound `‖H_1‖_ρ ≤ 4ε_E` of
  item 2).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-! ## Linearity of `𝒢` and of the product -/

theorem gMode_sub {lam yS : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    gMode lam yS (f - g) y = gMode lam yS f y - gMode lam yS g y := by
  have h1 : Continuous fun v : ℝ => cexp (lam * (y - v)) * f v := by fun_prop
  have h2 : Continuous fun v : ℝ => cexp (lam * (y - v)) * g v := by fun_prop
  unfold gMode
  have e : ∀ v : ℝ, cexp (lam * (y - v)) * (f - g) v
      = cexp (lam * (y - v)) * f v - cexp (lam * (y - v)) * g v := fun v => by
    rw [Pi.sub_apply, mul_sub]
  simp_rw [e]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    mul_sub]

theorem dUgOp_sub {ω : ℝ × ℝ} {yS : ℝ} {f g : ℤ × ℤ → ℝ → ℂ} (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k)) : dUgOp ω yS (f - g) = dUgOp ω yS f - dUgOp ω yS g := by
  funext k y
  simp only [dUgOp, gOp, Pi.sub_apply]
  rw [gMode_sub (hf k) (hg k)]
  ring

theorem normR_nonneg {ρ yS : ℝ} (hyS : 0 ≤ yS) {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    0 ≤ normR ρ yS f :=
  tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hf.cont k))

/-- The terms of the product series are absolutely summable. -/
theorem summable_convF_terms {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS)
    {E A : ℤ × ℤ → ℝ → ℂ} (hE : FinNorm ρ yS E) (hA : FinNorm ρ yS A) (k : ℤ × ℤ) (y : ℝ) :
    Summable fun l => E l (clampY yS y) * A (k - l) (clampY yS y) := by
  have hexp1 : ∀ m : ℤ × ℤ, 1 ≤ Real.exp (ρ * kabs m) := fun m =>
    Real.one_le_exp (mul_nonneg hρ (kabs_nonneg m))
  have ha0 : ∀ l, 0 ≤ supY yS (E l) := fun l => supY_nonneg hyS (hE.cont l)
  have hb0 : ∀ m, 0 ≤ supY yS (A m) := fun m => supY_nonneg hyS (hA.cont m)
  have hsa : Summable fun l => supY yS (E l) :=
    hE.summable.of_nonneg_of_le ha0 fun l => le_mul_of_one_le_left (ha0 l) (hexp1 l)
  set SB := ∑' m, Real.exp (ρ * kabs m) * supY yS (A m)
  have hbS : ∀ m, supY yS (A m) ≤ SB := fun m =>
    (le_mul_of_one_le_left (hb0 m) (hexp1 m)).trans
      (hA.summable.le_tsum m fun j _ => mul_nonneg (Real.exp_pos _).le (hb0 j))
  have hy := clampY_mem hyS y
  refine Summable.of_norm ((hsa.mul_right SB).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun l => ?_)
  rw [norm_mul]
  exact mul_le_mul (le_supY (hE.cont l) hy) ((le_supY (hA.cont (k - l)) hy).trans (hbS _))
    (norm_nonneg _) (ha0 l)

theorem convF_sub_right {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) {E A B : ℤ × ℤ → ℝ → ℂ}
    (hE : FinNorm ρ yS E) (hA : FinNorm ρ yS A) (hB : FinNorm ρ yS B) :
    convF yS E A - convF yS E B = convF yS E (A - B) := by
  funext k y
  simp only [Pi.sub_apply, convF]
  rw [← (summable_convF_terms hρ hyS hE hA k y).tsum_sub
    (summable_convF_terms hρ hyS hE hB k y)]
  congr 1
  funext l
  ring

theorem convF_zero_right {yS : ℝ} (E : ℤ × ℤ → ℝ → ℂ) : convF yS E 0 = 0 := by
  funext k y
  simp [convF]

/-- The unit family: the function `1`. -/
def oneF : ℤ × ℤ → ℝ → ℂ := fun k _ => if k = 0 then 1 else 0

theorem finNorm_oneF {ρ yS : ℝ} (hyS : 0 ≤ yS) :
    FinNorm ρ yS oneF ∧ normR ρ yS oneF ≤ 1 := by
  have hc : ∀ k, Continuous (oneF k) := fun k => continuous_const
  have hz : ∀ k ∉ ({0} : Finset (ℤ × ℤ)), Real.exp (ρ * kabs k) * supY yS (oneF k) = 0 :=
    fun k hk => by
    have hk0 : k ≠ 0 := by simpa using hk
    have : supY yS (oneF k) = 0 := by
      refine le_antisymm (supY_le hyS fun y _ => ?_) (supY_nonneg hyS (hc k))
      simp [oneF, hk0]
    rw [this, mul_zero]
  refine ⟨⟨hc, summable_of_ne_finset_zero hz⟩, ?_⟩
  rw [normR, tsum_eq_sum hz, Finset.sum_singleton]
  have h0 : supY yS (oneF 0) ≤ 1 := supY_le hyS fun y _ => by simp [oneF]
  simpa [kabs] using h0

theorem FinNorm.add {ρ yS : ℝ} (hyS : 0 ≤ yS) {f g : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    (hg : FinNorm ρ yS g) :
    FinNorm ρ yS (f + g) ∧ normR ρ yS (f + g) ≤ normR ρ yS f + normR ρ yS g := by
  have hc : ∀ k, Continuous ((f + g) k) := fun k => (hf.cont k).add (hg.cont k)
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS ((f + g) k)
      ≤ Real.exp (ρ * kabs k) * supY yS (f k) + Real.exp (ρ * kabs k) * supY yS (g k) :=
    fun k => by
    rw [← mul_add]
    gcongr
    refine supY_le hyS fun y hy => ?_
    calc ‖(f + g) k y‖ = ‖f k y + g k y‖ := rfl
      _ ≤ ‖f k y‖ + ‖g k y‖ := norm_add_le _ _
      _ ≤ supY yS (f k) + supY yS (g k) :=
          add_le_add (le_supY (hf.cont k) hy) (le_supY (hg.cont k) hy)
  have hs : Summable fun k => Real.exp (ρ * kabs k) * supY yS ((f + g) k) :=
    (hf.summable.add hg.summable).of_nonneg_of_le
      (fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hc k))) hle
  refine ⟨⟨hc, hs⟩, ?_⟩
  rw [normR, normR, normR, ← hf.summable.tsum_add hg.summable]
  exact hs.tsum_le_tsum hle (hf.summable.add hg.summable)

theorem FinNorm.neg {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    FinNorm ρ yS (-f) ∧ normR ρ yS (-f) = normR ρ yS f := by
  have hs : ∀ k, supY yS ((-f) k) = supY yS (f k) := fun k => by
    simp only [supY, Pi.neg_apply, norm_neg]
  refine ⟨⟨fun k => (hf.cont k).neg, ?_⟩, ?_⟩
  · simpa only [hs] using hf.summable
  · simp only [normR, hs]

/-! ## The full problem -/

/-- The right-hand side `-E_B H - E_1 (1 + H_B + H)` of the full problem. -/
def rhsFull (yS : ℝ) (EB E1 HB H : ℤ × ℤ → ℝ → ℂ) : ℤ × ℤ → ℝ → ℂ :=
  -convF yS EB H - convF yS E1 (oneF + HB + H)

/-- **The full problem of Lemma 7.2** (second paragraph of its proof): if `‖E_B‖_ρ ≤ A`,
`‖E_1‖_ρ ≤ ε`, `2(A + ε) ≤ 1/4` and `‖H_B‖_ρ ≤ 1/2`, then the equation
`H₁ = ∂_u 𝒢[-E_B H₁ - E_1 (1 + H_B + H₁)]` has a solution on the segment with
`‖H₁‖_ρ ≤ 4ε`. -/
theorem straightening_full {ρ yS A ε : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) (ω : ℝ × ℝ)
    {EB E1 HB : ℤ × ℤ → ℝ → ℂ} (hEB : FinNorm ρ yS EB) (hE1 : FinNorm ρ yS E1)
    (hHB : FinNorm ρ yS HB) (hA : normR ρ yS EB ≤ A) (hε : normR ρ yS E1 ≤ ε)
    (hq : 2 * (A + ε) ≤ 1 / 4) (hHB' : normR ρ yS HB ≤ 1 / 2) :
    ∃ H1, FinNorm ρ yS H1 ∧
      (∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (rhsFull yS EB E1 HB H1) k y = H1 k y) ∧
      normR ρ yS H1 ≤ 4 * ε := by
  obtain ⟨hone, hone'⟩ := finNorm_oneF (ρ := ρ) hyS
  have hε0 : 0 ≤ ε := (normR_nonneg hyS hE1).trans hε
  have hA0 : 0 ≤ A := (normR_nonneg hyS hEB).trans hA
  -- finiteness of the right-hand side
  have hR : ∀ H, FinNorm ρ yS H → FinNorm ρ yS (rhsFull yS EB E1 HB H) := fun H hH => by
    have h1 := (lemma_7_1_prod hρ hyS hEB hH).1
    have h2 := (FinNorm.add hyS (FinNorm.add hyS hone hHB).1 hH).1
    have h3 := (lemma_7_1_prod hρ hyS hE1 h2).1
    exact FinNorm.sub hyS (FinNorm.neg h1).1 h3
  have hT : ∀ H, FinNorm ρ yS H → FinNorm ρ yS (dUgOp ω yS (rhsFull yS EB E1 HB H)) :=
    fun H hH => (lemma_7_1_i hyS ω (hR H hH)).2.2.1
  -- the difference of the right-hand sides
  have hdiff : ∀ H H', FinNorm ρ yS H → FinNorm ρ yS H' →
      rhsFull yS EB E1 HB H - rhsFull yS EB E1 HB H'
        = -convF yS EB (H - H') - convF yS E1 (H - H') := fun H H' hH hH' => by
    have hB1 := (FinNorm.add hyS (FinNorm.add hyS hone hHB).1 hH).1
    have hB2 := (FinNorm.add hyS (FinNorm.add hyS hone hHB).1 hH').1
    have e1 := convF_sub_right hρ hyS hEB hH hH'
    have e2 := convF_sub_right hρ hyS hE1 hB1 hB2
    have e3 : oneF + HB + H - (oneF + HB + H') = H - H' := by abel
    rw [e3] at e2
    simp only [rhsFull]
    rw [← e1, ← e2]
    abel
  refine exists_fixed_family (T := fun H => dUgOp ω yS (rhsFull yS EB E1 HB H)) hyS
    (q := 2 * (A + ε)) (by positivity) (by linarith) (fun H hH => hT H hH)
    (fun H H' hH hH' => ?_) |>.imp fun H1 hH1 => ⟨hH1.1, hH1.2.1, ?_⟩
  · -- the contraction
    have hsub := FinNorm.sub hyS hH hH'
    rw [← dUgOp_sub (hR H hH).cont (hR H' hH').cont, hdiff H H' hH hH']
    have p1 := lemma_7_1_prod hρ hyS hEB hsub
    have p2 := lemma_7_1_prod hρ hyS hE1 hsub
    have hn := FinNorm.neg p1.1
    have hs := FinNorm.sub hyS hn.1 p2.1
    have hsn : normR ρ yS (-convF yS EB (H - H') - convF yS E1 (H - H'))
        ≤ normR ρ yS (convF yS EB (H - H')) + normR ρ yS (convF yS E1 (H - H')) := by
      have h := (FinNorm.add hyS hn.1 (FinNorm.neg p2.1).1).2
      rw [hn.2, (FinNorm.neg p2.1).2, ← sub_eq_add_neg] at h
      exact h
    calc normR ρ yS (dUgOp ω yS (-convF yS EB (H - H') - convF yS E1 (H - H')))
        ≤ 2 * normR ρ yS (-convF yS EB (H - H') - convF yS E1 (H - H')) :=
          (lemma_7_1_i hyS ω hs).2.2.2
      _ ≤ 2 * (normR ρ yS EB * normR ρ yS (H - H') + normR ρ yS E1 * normR ρ yS (H - H')) := by
          gcongr
          exact hsn.trans (add_le_add p1.2 p2.2)
      _ ≤ 2 * (A * normR ρ yS (H - H') + ε * normR ρ yS (H - H')) := by
          have h0 := normR_nonneg hyS hsub
          gcongr
      _ = 2 * (A + ε) * normR ρ yS (H - H') := by ring
  · -- the bound `‖H₁‖ ≤ 4ε`
    have h0 : FinNorm ρ yS (0 : ℤ × ℤ → ℝ → ℂ) :=
      ⟨fun k => continuous_const, by simp [supY]⟩
    have hR0 := hR 0 h0
    have hT0 : normR ρ yS (dUgOp ω yS (rhsFull yS EB E1 HB 0)) ≤ 2 * (ε * (3 / 2)) := by
      have hB := FinNorm.add hyS hone hHB
      have hp := lemma_7_1_prod hρ hyS hE1 hB.1
      have hr : rhsFull yS EB E1 HB 0 = -convF yS E1 (oneF + HB) := by
        simp only [rhsFull, convF_zero_right, neg_zero, zero_sub, add_zero]
      calc normR ρ yS (dUgOp ω yS (rhsFull yS EB E1 HB 0))
          ≤ 2 * normR ρ yS (rhsFull yS EB E1 HB 0) := (lemma_7_1_i hyS ω hR0).2.2.2
        _ = 2 * normR ρ yS (convF yS E1 (oneF + HB)) := by rw [hr, (FinNorm.neg hp.1).2]
        _ ≤ 2 * (normR ρ yS E1 * normR ρ yS (oneF + HB)) := by gcongr; exact hp.2
        _ ≤ 2 * (ε * (3 / 2)) := by
            have hb : normR ρ yS (oneF + HB) ≤ 3 / 2 := by linarith [hB.2]
            have := normR_nonneg hyS hB.1
            gcongr
    calc normR ρ yS H1 ≤ normR ρ yS (dUgOp ω yS (rhsFull yS EB E1 HB 0)) / (1 - 2 * (A + ε)) :=
          hH1.2.2
      _ ≤ 2 * (ε * (3 / 2)) / (3 / 4) := by
          apply div_le_div₀ (by positivity) hT0 (by norm_num) (by linarith)
      _ = 4 * ε := by ring

end Separatrix.Dynamics
