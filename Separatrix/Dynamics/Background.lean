module

public import Separatrix.Dynamics.Straightening

/-!
# The straightening lemma: the background (Lemma 7.2, item 2)

The first paragraph of the proof of Lemma 7.2: the equation
`H_B = ∂_u 𝒢[-E_B (1 + H_B)]` for functions of one angle on `|y| ≤ y_* = a - κ₀ h` has a solution
with `‖H_B‖_{ρ,1} ≤ 20 A_E` if `‖E_B‖_{ρ,1} ≤ A_E` and `20 A_E/κ₀ ≤ 1` (the map is a contraction in
`‖·‖_{ρ,1}` with constant `10 A_E/κ₀ ≤ 1/2`).

* The contraction principle in the weighted norm `‖·‖_{ρ,j}` for functions of one angle
  (`toY1`, `ofY1`, `exists_fixed_family1`), as in `FixedPoint.lean` with the weight
  `(δ(y)/h)^j`, which is at least `κ₀^j > 0` on the segment.
* Linearity: `dUgOp1_sub`, `convF1_sub_right`.
* `straightening_background`: **the background part of Lemma 7.2, item 2**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology
open scoped ENNReal NNReal

section OneAngle

variable {a h κ₀ : ℝ}

theorem continuous_wpow (a h : ℝ) (j : ℕ) : Continuous fun y : ℝ => (dlt a y / h) ^ j := by
  unfold dlt
  fun_prop

theorem wpow_pos (hh : 0 < h) (hκ : 0 < κ₀) {j : ℕ} {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) : 0 < (dlt a y / h) ^ j := by
  have hd := dlt_pos_of_mem hy
  have : 0 < dlt a y := lt_of_lt_of_le (by positivity) hd
  positivity

/-- The space `ℓ¹(ℤ, CI yS)`. -/
abbrev LY1 (yS : ℝ) := lp (fun _ : ℤ => CI yS) 1

theorem norm_LY1 {yS : ℝ} (g : LY1 yS) : ‖g‖ = ∑' k, ‖g k‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

theorem summable_LY1 {yS : ℝ} (g : LY1 yS) : Summable fun k => ‖g k‖ := by
  have h := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).mp (lp.memℓp g)
  simpa using h

/-- The weighted restriction `(δ(y)/h)^j u(y)` to the segment. -/
def resYw (a h : ℝ) (j : ℕ) (yS : ℝ) {u : ℝ → ℂ} (hu : Continuous u) : CI yS :=
  ⟨fun y => ((dlt a y / h) ^ j : ℝ) • u y,
    ((continuous_wpow a h j).smul hu).comp continuous_subtypeVal⟩

theorem norm_resYw (hh : 0 < h) (hκ : 0 < κ₀) {j : ℕ} {u : ℝ → ℂ} (hu : Continuous u) :
    ‖resYw a h j (a - κ₀ * h) hu‖ = supYw a h j (a - κ₀ * h) u := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  congr 1
  funext p
  change ‖((dlt a p / h) ^ j : ℝ) • u p‖ = (dlt a p / h) ^ j * ‖u p‖
  rw [norm_smul, Real.norm_of_nonneg (wpow_pos hh hκ p.property).le]

/-- `f ↦ (e^{ρ|k|} (δ/h)^j f_k)_k`. -/
def toY1 (hh : 0 < h) (hκ : 0 < κ₀) {ρ : ℝ} {j : ℕ} {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j (a - κ₀ * h) f) : LY1 (a - κ₀ * h) :=
  ⟨fun k => Real.exp (ρ * |(k : ℝ)|) • resYw a h j (a - κ₀ * h) (hf.cont k),
    (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).mpr (by
      simp only [ENNReal.toReal_one, Real.rpow_one, norm_smul, norm_resYw hh hκ,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hf.summable)⟩

theorem norm_toY1 (hh : 0 < h) (hκ : 0 < κ₀) {ρ : ℝ} {j : ℕ} {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j (a - κ₀ * h) f) :
    ‖toY1 hh hκ hf‖ = normRj ρ a h j (a - κ₀ * h) f := by
  rw [norm_LY1, normRj]
  congr 1
  funext k
  change ‖Real.exp (ρ * |(k : ℝ)|) • resYw a h j (a - κ₀ * h) (hf.cont k)‖ = _
  rw [norm_smul, norm_resYw hh hκ, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem FinNormj.sub {ρ : ℝ} {j : ℕ} {yS : ℝ} (hyS : 0 ≤ yS) (hw : ∀ y ∈ Icc (-yS) yS,
    0 ≤ (dlt a y / h) ^ j) {f g : ℤ → ℝ → ℂ} (hf : FinNormj ρ a h j yS f)
    (hg : FinNormj ρ a h j yS g) : FinNormj ρ a h j yS (f - g) := by
  have hc : ∀ k, Continuous ((f - g) k) := fun k => (hf.cont k).sub (hg.cont k)
  have hnn : ∀ k, 0 ≤ supYw a h j yS ((f - g) k) := fun k =>
    le_trans (mul_nonneg (hw 0 ⟨by linarith, hyS⟩) (norm_nonneg _))
      (le_supYw (hc k) (y := 0) ⟨by linarith, hyS⟩)
  refine ⟨hc, ?_⟩
  have hle : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS ((f - g) k)
      ≤ Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS (f k)
        + Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS (g k) := fun k => by
    rw [← mul_add]
    gcongr
    refine supYw_le hyS fun y hy => ?_
    calc (dlt a y / h) ^ j * ‖(f - g) k y‖ = (dlt a y / h) ^ j * ‖f k y - g k y‖ := rfl
      _ ≤ (dlt a y / h) ^ j * (‖f k y‖ + ‖g k y‖) := by
          gcongr
          · exact hw y hy
          · exact norm_sub_le _ _
      _ = (dlt a y / h) ^ j * ‖f k y‖ + (dlt a y / h) ^ j * ‖g k y‖ := by ring
      _ ≤ supYw a h j yS (f k) + supYw a h j yS (g k) :=
          add_le_add (le_supYw (hf.cont k) hy) (le_supYw (hg.cont k) hy)
  exact (hf.summable.add hg.summable).of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_pos _).le (hnn k)) hle

theorem FinNormj.neg {ρ : ℝ} {j : ℕ} {yS : ℝ} {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j yS f) :
    FinNormj ρ a h j yS (-f) ∧ normRj ρ a h j yS (-f) = normRj ρ a h j yS f := by
  have hs : ∀ k, supYw a h j yS ((-f) k) = supYw a h j yS (f k) := fun k => by
    simp only [supYw, Pi.neg_apply, norm_neg]
  refine ⟨⟨fun k => (hf.cont k).neg, ?_⟩, ?_⟩
  · simpa only [hs] using hf.summable
  · simp only [normRj, hs]

theorem norm_toY1_sub (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) {ρ : ℝ} {j : ℕ}
    {f g : ℤ → ℝ → ℂ} (hf : FinNormj ρ a h j (a - κ₀ * h) f)
    (hg : FinNormj ρ a h j (a - κ₀ * h) g) :
    ‖toY1 hh hκ hf - toY1 hh hκ hg‖ = normRj ρ a h j (a - κ₀ * h) (f - g) := by
  have hsub := FinNormj.sub (by linarith) (fun y hy => (wpow_pos hh hκ hy).le) hf hg
  have e : toY1 hh hκ hf - toY1 hh hκ hg = toY1 hh hκ hsub := by
    ext k p
    change Real.exp (ρ * |(k : ℝ)|) • (((dlt a p / h) ^ j : ℝ) • f k p)
        - Real.exp (ρ * |(k : ℝ)|) • (((dlt a p / h) ^ j : ℝ) • g k p)
      = Real.exp (ρ * |(k : ℝ)|) • (((dlt a p / h) ^ j : ℝ) • (f k p - g k p))
    rw [smul_sub, smul_sub]
  rw [e, norm_toY1]

/-- `g ↦ (e^{-ρ|k|} (δ/h)^{-j} g_k(clamp y))_k`. -/
def ofY1 (ρ : ℝ) (a h : ℝ) (j : ℕ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY1 yS) : ℤ → ℝ → ℂ :=
  fun k y => Real.exp (-(ρ * |(k : ℝ)|)) •
    (((dlt a (clampY yS y) / h) ^ j)⁻¹ : ℝ) • g k ⟨clampY yS y, clampY_mem hyS y⟩

theorem continuous_ofY1 (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (ρ : ℝ) (j : ℕ)
    (g : LY1 (a - κ₀ * h)) (k : ℤ) :
    Continuous (ofY1 ρ a h j (by linarith : (0 : ℝ) ≤ a - κ₀ * h) g k) := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  unfold ofY1
  have h1 : Continuous fun y : ℝ =>
      g k ⟨clampY (a - κ₀ * h) y, clampY_mem hyS0 y⟩ :=
    (g k).continuous.comp ((continuous_clampY _).subtype_mk _)
  have h2 : Continuous fun y : ℝ => ((dlt a (clampY (a - κ₀ * h) y) / h) ^ j)⁻¹ := by
    refine Continuous.inv₀ ((continuous_wpow a h j).comp (continuous_clampY _)) fun y => ?_
    exact (wpow_pos hh hκ (clampY_mem hyS0 y)).ne'
  exact (h2.smul h1).const_smul (Real.exp (-(ρ * |(k : ℝ)|)))

theorem supYw_ofY1_le (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (ρ : ℝ) (j : ℕ)
    (g : LY1 (a - κ₀ * h)) (k : ℤ) :
    supYw a h j (a - κ₀ * h) (ofY1 ρ a h j (by linarith : (0 : ℝ) ≤ a - κ₀ * h) g k)
      ≤ Real.exp (-(ρ * |(k : ℝ)|)) * ‖g k‖ := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  refine supYw_le hyS0 fun y hy => ?_
  have hw := wpow_pos (j := j) hh hκ hy
  have hcl : clampY (a - κ₀ * h) y = y := clampY_of_mem hy
  change (dlt a y / h) ^ j * ‖Real.exp (-(ρ * |(k : ℝ)|)) •
      (((dlt a (clampY (a - κ₀ * h) y) / h) ^ j)⁻¹ : ℝ) •
        g k ⟨clampY (a - κ₀ * h) y, clampY_mem hyS0 y⟩‖ ≤ _
  have hp : (⟨clampY (a - κ₀ * h) y, clampY_mem hyS0 y⟩ : Icc (-(a - κ₀ * h)) (a - κ₀ * h))
      = ⟨y, hy⟩ := Subtype.ext hcl
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hp, hcl,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
  have hgk := (g k).norm_coe_le_norm ⟨y, hy⟩
  calc (dlt a y / h) ^ j * (Real.exp (-(ρ * |(k : ℝ)|)) * (((dlt a y / h) ^ j)⁻¹
        * ‖g k ⟨y, hy⟩‖))
      = Real.exp (-(ρ * |(k : ℝ)|)) * ‖g k ⟨y, hy⟩‖ := by
        field_simp
    _ ≤ Real.exp (-(ρ * |(k : ℝ)|)) * ‖g k‖ := by gcongr

theorem finNorm_ofY1 (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (ρ : ℝ) (j : ℕ)
    (g : LY1 (a - κ₀ * h)) :
    FinNormj ρ a h j (a - κ₀ * h) (ofY1 ρ a h j (by linarith : (0 : ℝ) ≤ a - κ₀ * h) g) ∧
      normRj ρ a h j (a - κ₀ * h) (ofY1 ρ a h j (by linarith : (0 : ℝ) ≤ a - κ₀ * h) g)
        ≤ ‖g‖ := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hle : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|)
      * supYw a h j (a - κ₀ * h) (ofY1 ρ a h j hyS0 g k) ≤ ‖g k‖ := fun k => by
    calc Real.exp (ρ * |(k : ℝ)|) * supYw a h j (a - κ₀ * h) (ofY1 ρ a h j hyS0 g k)
        ≤ Real.exp (ρ * |(k : ℝ)|) * (Real.exp (-(ρ * |(k : ℝ)|)) * ‖g k‖) := by
          gcongr
          exact supYw_ofY1_le hh hκ hyS ρ j g k
      _ = ‖g k‖ := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hnn : ∀ k : ℤ, 0 ≤ Real.exp (ρ * |(k : ℝ)|)
      * supYw a h j (a - κ₀ * h) (ofY1 ρ a h j hyS0 g k) := fun k =>
    mul_nonneg (Real.exp_pos _).le (le_trans (mul_nonneg
      (wpow_pos hh hκ (y := 0) ⟨by linarith, hyS0⟩).le (norm_nonneg _))
      (le_supYw (continuous_ofY1 hh hκ hyS ρ j g k) (y := 0) ⟨by linarith, hyS0⟩))
  have hs := (summable_LY1 g).of_nonneg_of_le hnn hle
  refine ⟨⟨continuous_ofY1 hh hκ hyS ρ j g, hs⟩, ?_⟩
  rw [norm_LY1, normRj]
  exact hs.tsum_le_tsum hle (summable_LY1 g)

theorem ofY1_sub (ρ : ℝ) (a h : ℝ) (j : ℕ) {yS : ℝ} (hyS : 0 ≤ yS) (g g' : LY1 yS) :
    ofY1 ρ a h j hyS g - ofY1 ρ a h j hyS g' = ofY1 ρ a h j hyS (g - g') := by
  funext k y
  change Real.exp (-(ρ * |(k : ℝ)|)) • (((dlt a (clampY yS y) / h) ^ j)⁻¹ : ℝ) • g k _
      - Real.exp (-(ρ * |(k : ℝ)|)) • (((dlt a (clampY yS y) / h) ^ j)⁻¹ : ℝ) • g' k _
    = Real.exp (-(ρ * |(k : ℝ)|)) • (((dlt a (clampY yS y) / h) ^ j)⁻¹ : ℝ) • (g k _ - g' k _)
  rw [smul_sub, smul_sub]

theorem ofY1_zero (ρ : ℝ) (a h : ℝ) (j : ℕ) {yS : ℝ} (hyS : 0 ≤ yS) :
    ofY1 ρ a h j hyS (0 : LY1 yS) = 0 := by
  funext k y
  simp [ofY1]

theorem toY1_ofY1 (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (ρ : ℝ) (j : ℕ)
    (g : LY1 (a - κ₀ * h)) :
    toY1 hh hκ (finNorm_ofY1 hh hκ hyS ρ j g).1 = g := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  ext k p
  have hw := wpow_pos (j := j) hh hκ p.property
  have hcl : clampY (a - κ₀ * h) p = p := clampY_of_mem p.property
  change Real.exp (ρ * |(k : ℝ)|) • (((dlt a p / h) ^ j : ℝ) • (Real.exp (-(ρ * |(k : ℝ)|)) •
      (((dlt a (clampY (a - κ₀ * h) p) / h) ^ j)⁻¹ : ℝ) •
        g k ⟨clampY (a - κ₀ * h) p, clampY_mem hyS0 p⟩)) = g k p
  have hp : (⟨clampY (a - κ₀ * h) p, clampY_mem hyS0 p⟩ : Icc (-(a - κ₀ * h)) (a - κ₀ * h))
      = p := Subtype.ext hcl
  rw [hp, hcl, smul_smul, smul_smul, smul_smul]
  have hE : Real.exp (ρ * |(k : ℝ)|) * Real.exp (-(ρ * |(k : ℝ)|)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have : Real.exp (ρ * |(k : ℝ)|) * (dlt a p / h) ^ j * Real.exp (-(ρ * |(k : ℝ)|))
      * ((dlt a p / h) ^ j)⁻¹ = 1 := by
    calc _ = (Real.exp (ρ * |(k : ℝ)|) * Real.exp (-(ρ * |(k : ℝ)|)))
          * ((dlt a p / h) ^ j * ((dlt a p / h) ^ j)⁻¹) := by ring
      _ = 1 := by rw [hE, mul_inv_cancel₀ hw.ne', one_mul]
  rw [this, one_smul]

/-- **The contraction principle in the weighted norm `‖·‖_{ρ,j}`** for functions of one angle
on `|y| ≤ a - κ₀ h`. -/
theorem exists_fixed_family1 (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) {ρ q : ℝ} {j : ℕ}
    (hq0 : 0 ≤ q) (hq : q < 1) {T : (ℤ → ℝ → ℂ) → (ℤ → ℝ → ℂ)}
    (hT : ∀ f, FinNormj ρ a h j (a - κ₀ * h) f → FinNormj ρ a h j (a - κ₀ * h) (T f))
    (hL : ∀ f g, FinNormj ρ a h j (a - κ₀ * h) f → FinNormj ρ a h j (a - κ₀ * h) g →
      normRj ρ a h j (a - κ₀ * h) (T f - T g) ≤ q * normRj ρ a h j (a - κ₀ * h) (f - g)) :
    ∃ H, FinNormj ρ a h j (a - κ₀ * h) H ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), T H k y = H k y) ∧
      normRj ρ a h j (a - κ₀ * h) H ≤ normRj ρ a h j (a - κ₀ * h) (T 0) / (1 - q) := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  set T' : LY1 (a - κ₀ * h) → LY1 (a - κ₀ * h) :=
    fun g => toY1 hh hκ (hT _ (finNorm_ofY1 hh hκ hyS ρ j g).1) with hT'
  have hC : ContractingWith ⟨q, hq0⟩ T' := by
    refine ⟨NNReal.coe_lt_coe.mp (by change q < ((1 : ℝ≥0) : ℝ); simpa using hq),
      LipschitzWith.of_dist_le_mul fun g g' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hT', norm_toY1_sub hh hκ hyS]
    calc normRj ρ a h j (a - κ₀ * h) (T (ofY1 ρ a h j hyS0 g) - T (ofY1 ρ a h j hyS0 g'))
        ≤ q * normRj ρ a h j (a - κ₀ * h) (ofY1 ρ a h j hyS0 g - ofY1 ρ a h j hyS0 g') :=
          hL _ _ (finNorm_ofY1 hh hκ hyS ρ j g).1 (finNorm_ofY1 hh hκ hyS ρ j g').1
      _ ≤ q * ‖g - g'‖ := by
          gcongr
          rw [ofY1_sub]
          exact (finNorm_ofY1 hh hκ hyS ρ j (g - g')).2
      _ = ((⟨q, hq0⟩ : ℝ≥0) : ℝ) * ‖g - g'‖ := rfl
  set g₀ := ContractingWith.fixedPoint T' hC with hg₀
  have hfix : T' g₀ = g₀ := ContractingWith.fixedPoint_isFixedPt (f := T') hC
  refine ⟨ofY1 ρ a h j hyS0 g₀, (finNorm_ofY1 hh hκ hyS ρ j g₀).1, fun k y hy => ?_, ?_⟩
  · have h1 : T' g₀ = toY1 hh hκ (finNorm_ofY1 hh hκ hyS ρ j g₀).1 := by
      rw [hfix, toY1_ofY1 hh hκ hyS]
    have h2 := congrArg (fun g : LY1 (a - κ₀ * h) => g k ⟨y, hy⟩) h1
    change Real.exp (ρ * |(k : ℝ)|) • (((dlt a y / h) ^ j : ℝ) • T (ofY1 ρ a h j hyS0 g₀) k y)
      = Real.exp (ρ * |(k : ℝ)|) • (((dlt a y / h) ^ j : ℝ) • ofY1 ρ a h j hyS0 g₀ k y) at h2
    have hne : Real.exp (ρ * |(k : ℝ)|) ≠ 0 := (Real.exp_pos _).ne'
    have hne' : (dlt a y / h) ^ j ≠ 0 := (wpow_pos hh hκ hy).ne'
    exact smul_right_injective ℂ hne' (smul_right_injective ℂ hne h2)
  · have hd := ContractingWith.dist_fixedPoint_le hC (0 : LY1 (a - κ₀ * h))
    rw [← hg₀, dist_comm, dist_eq_norm, sub_zero, dist_eq_norm, zero_sub, norm_neg] at hd
    have h0 : ‖T' 0‖ = normRj ρ a h j (a - κ₀ * h) (T 0) := by
      have h1 : ‖T' 0‖ = normRj ρ a h j (a - κ₀ * h) (T (ofY1 ρ a h j hyS0 0)) := norm_toY1 _ _ _
      rw [h1, ofY1_zero]
    calc normRj ρ a h j (a - κ₀ * h) (ofY1 ρ a h j hyS0 g₀) ≤ ‖g₀‖ :=
          (finNorm_ofY1 hh hκ hyS ρ j g₀).2
      _ ≤ ‖T' 0‖ / (1 - ((⟨q, hq0⟩ : ℝ≥0) : ℝ)) := hd
      _ = normRj ρ a h j (a - κ₀ * h) (T 0) / (1 - q) := by rw [h0]

/-! ## Linearity for functions of one angle -/

theorem dUgOp1_sub {h yS : ℝ} {f g : ℤ → ℝ → ℂ} (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k)) : dUgOp1 h yS (f - g) = dUgOp1 h yS f - dUgOp1 h yS g := by
  funext k y
  simp only [dUgOp1, Pi.sub_apply]
  rw [gMode_sub (hf k) (hg k)]
  ring

theorem continuous_dUgOp1 {h yS : ℝ} {f : ℤ → ℝ → ℂ} (hf : ∀ k, Continuous (f k)) (k : ℤ) :
    Continuous (dUgOp1 h yS f k) :=
  (hf k).sub (continuous_const.mul (continuous_gMode (hf k)))

theorem summable_convF1_terms {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS)
    {E A : ℤ → ℝ → ℂ} (hE : FinNormj ρ a h 0 yS E) (hA : FinNormj ρ a h 0 yS A) (k : ℤ)
    (y : ℝ) : Summable fun l => E l (clampY yS y) * A (k - l) (clampY yS y) := by
  have hexp1 : ∀ m : ℤ, 1 ≤ Real.exp (ρ * |(m : ℝ)|) := fun m =>
    Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))
  have hle0 : ∀ {u : ℝ → ℂ}, Continuous u → ∀ y ∈ Icc (-yS) yS, ‖u y‖ ≤ supYw a h 0 yS u :=
    fun hu y hy => by simpa using le_supYw (a := a) (h := h) (j := 0) hu hy
  have ha0 : ∀ l, 0 ≤ supYw a h 0 yS (E l) := fun l =>
    (norm_nonneg _).trans (hle0 (hE.cont l) 0 ⟨by linarith, hyS⟩)
  have hb0 : ∀ m, 0 ≤ supYw a h 0 yS (A m) := fun m =>
    (norm_nonneg _).trans (hle0 (hA.cont m) 0 ⟨by linarith, hyS⟩)
  have hsa : Summable fun l => supYw a h 0 yS (E l) :=
    hE.summable.of_nonneg_of_le ha0 fun l => le_mul_of_one_le_left (ha0 l) (hexp1 l)
  set SB := ∑' m : ℤ, Real.exp (ρ * |(m : ℝ)|) * supYw a h 0 yS (A m)
  have hbS : ∀ m, supYw a h 0 yS (A m) ≤ SB := fun m =>
    (le_mul_of_one_le_left (hb0 m) (hexp1 m)).trans
      (hA.summable.le_tsum m fun j _ => mul_nonneg (Real.exp_pos _).le (hb0 j))
  have hy := clampY_mem hyS y
  refine Summable.of_norm ((hsa.mul_right SB).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun l => ?_)
  rw [norm_mul]
  exact mul_le_mul (hle0 (hE.cont l) _ hy) ((hle0 (hA.cont (k - l)) _ hy).trans (hbS _))
    (norm_nonneg _) (ha0 l)

theorem convF1_sub_right {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) {E A B : ℤ → ℝ → ℂ}
    (hE : FinNormj ρ a h 0 yS E) (hA : FinNormj ρ a h 0 yS A) (hB : FinNormj ρ a h 0 yS B) :
    convF1 yS E A - convF1 yS E B = convF1 yS E (A - B) := by
  funext k y
  simp only [Pi.sub_apply, convF1]
  rw [← (summable_convF1_terms hρ hyS hE hA k y).tsum_sub
    (summable_convF1_terms hρ hyS hE hB k y)]
  congr 1
  funext l
  ring

theorem convF1_zero_right {yS : ℝ} (E : ℤ → ℝ → ℂ) : convF1 yS E 0 = 0 := by
  funext k y
  simp [convF1]

theorem normRj_nonneg {ρ yS : ℝ} {j : ℕ} (hyS : 0 ≤ yS)
    (hw : ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j) {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j yS f) : 0 ≤ normRj ρ a h j yS f :=
  tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le
    (le_trans (mul_nonneg (hw 0 ⟨by linarith, hyS⟩) (norm_nonneg _))
      (le_supYw (hf.cont k) (y := 0) ⟨by linarith, hyS⟩))

/-! ## The background -/

/-- **The background part of Lemma 7.2** (first paragraph of its proof): for functions of one
angle on `|y| ≤ a - κ₀ h`, `κ₀ ≥ 2`, if `‖E_B‖_{ρ,1} ≤ A_E` and `20 A_E ≤ κ₀`, then the equation
`H_B = ∂_u 𝒢[-E_B (1 + H_B)] = ∂_u 𝒢[-E_B - E_B H_B]` has a solution on the segment with
`‖H_B‖_{ρ,1} ≤ 20 A_E`. -/
theorem straightening_background {ρ AE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ} (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB)
    (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE) (hAκ : 20 * AE ≤ κ₀) :
    ∃ HB, FinNormj ρ a h 1 (a - κ₀ * h) HB ∧
      (∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
        dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) ∧
      normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  set yS := a - κ₀ * h with hySdef
  have hEB0 := (normRj_le_weighted hh hκ0 hyS hEB).1
  -- the right-hand side
  have hR : ∀ H, FinNormj ρ a h 1 yS H → FinNormj ρ a h 1 yS (-EB - convF1 yS EB H) :=
    fun H hH => by
    have hH0 := (normRj_le_weighted hh hκ0 hyS hH).1
    have hp := (prod_weighted hρ hh hκ0 hyS hEB hH0).1
    exact FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 hp
  have hT : ∀ H, FinNormj ρ a h 1 yS H →
      FinNormj ρ a h 1 yS (dUgOp1 h yS (-EB - convF1 yS EB H)) := fun H hH =>
    ⟨continuous_dUgOp1 (hR H hH).cont, (lemma_7_1_ii hh hκ hyS (by norm_num) (hR H hH)).2.2.1⟩
  set q : ℝ := 10 * AE / κ₀ with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := by
    rw [hqdef, div_le_iff₀ hκ0]
    linarith
  obtain ⟨HB, hHB, hfix, hbound⟩ := exists_fixed_family1 hh hκ0 hyS (j := 1) hq0 (by linarith)
    (T := fun H => dUgOp1 h yS (-EB - convF1 yS EB H)) (fun H hH => hT H hH)
    (fun H H' hH hH' => by
      have hH0 := (normRj_le_weighted hh hκ0 hyS hH).1
      have hH0' := (normRj_le_weighted hh hκ0 hyS hH').1
      have hsub := FinNormj.sub hyS0 hw hH hH'
      have hsub0 := normRj_le_weighted hh hκ0 hyS hsub
      have hdiff : (-EB - convF1 yS EB H) - (-EB - convF1 yS EB H')
          = -convF1 yS EB (H - H') := by
        rw [← convF1_sub_right hρ hyS0 hEB0 hH0 hH0']
        abel
      have hp := prod_weighted hρ hh hκ0 hyS hEB hsub0.1
      have hn := FinNormj.neg hp.1
      rw [← dUgOp1_sub (hR H hH).cont (hR H' hH').cont, hdiff]
      calc normRj ρ a h 1 yS (dUgOp1 h yS (-convF1 yS EB (H - H')))
          ≤ 10 * normRj ρ a h 1 yS (-convF1 yS EB (H - H')) :=
            (lemma_7_1_ii hh hκ hyS (by norm_num) hn.1).2.2.2
        _ = 10 * normRj ρ a h (1 + 0) yS (convF1 yS EB (H - H')) := by rw [hn.2]
        _ ≤ 10 * (normRj ρ a h 1 yS EB * normRj ρ a h 0 yS (H - H')) := by
            gcongr
            exact hp.2
        _ ≤ 10 * (AE * ((κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS (H - H'))) := by
            have h0 := normRj_nonneg hyS0 hw hsub0.1
            have h1 := normRj_nonneg hyS0 hw hEB
            gcongr
            exact hsub0.2
        _ = q * normRj ρ a h 1 yS (H - H') := by
            rw [hqdef, pow_one]
            field_simp)
  refine ⟨HB, hHB, hfix, ?_⟩
  have hT0 : normRj ρ a h 1 yS (dUgOp1 h yS (-EB - convF1 yS EB 0)) ≤ 10 * AE := by
    rw [convF1_zero_right, sub_zero]
    calc normRj ρ a h 1 yS (dUgOp1 h yS (-EB)) ≤ 10 * normRj ρ a h 1 yS (-EB) :=
          (lemma_7_1_ii hh hκ hyS (by norm_num) (FinNormj.neg hEB).1).2.2.2
      _ = 10 * normRj ρ a h 1 yS EB := by rw [(FinNormj.neg hEB).2]
      _ ≤ 10 * AE := by gcongr
  calc normRj ρ a h 1 yS HB
      ≤ normRj ρ a h 1 yS (dUgOp1 h yS (-EB - convF1 yS EB 0)) / (1 - q) := hbound
    _ ≤ 10 * AE / (1 / 2) := by
        apply div_le_div₀ (by positivity) hT0 (by norm_num) (by linarith)
    _ = 20 * AE := by ring

end OneAngle

end Separatrix.Dynamics
