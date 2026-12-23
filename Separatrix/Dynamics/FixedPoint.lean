module

public import Separatrix.Dynamics.NormsProps
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The contraction principle for families of modes (Section 7)

The proofs of Lemmas 5.2 and 7.2 find fixed points of contractions
in the norm `‖·‖_ρ`. Here this is done once for all: the families `f` of finite norm `‖f‖_ρ` are
identified (on the segment `[-y_*, y_*]`) with the space `ℓ¹(ℤ², C([-y_*, y_*]))` by
`f ↦ (e^{ρ|k|} f_k)_k`, which is complete.

* `CI yS`: continuous functions on the segment with the sup norm; `LY yS = ℓ¹(ℤ², CI yS)`.
* `toY`, `ofY`: the two identifications; `norm_toY_sub`: `‖toY f - toY g‖ = ‖f - g‖_ρ`;
  `normR_ofY_sub_le`: `‖ofY g - ofY g'‖_ρ ≤ ‖g - g'‖`; `toY_ofY`: `toY (ofY g) = g`.
* `exists_fixed_family`: **the contraction principle**: if `T` maps families of finite norm to
  families of finite norm and `‖T f - T g‖_ρ ≤ q ‖f - g‖_ρ` with `q < 1`, then there is a family
  `H` of finite norm with `T H = H` on the segment and `‖H‖_ρ ≤ ‖T 0‖_ρ/(1 - q)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology
open scoped ENNReal NNReal

/-- Continuous functions on the segment `[-y_*, y_*]` with the sup norm. -/
abbrev CI (yS : ℝ) := C(Icc (-yS) yS, ℂ)

/-- The space `ℓ¹(ℤ², CI yS)` of families of continuous functions on the segment with
`Σ_k ‖g_k‖ < ∞`. -/
abbrev LY (yS : ℝ) := lp (fun _ : ℤ × ℤ => CI yS) 1

theorem norm_LY {yS : ℝ} (g : LY yS) : ‖g‖ = ∑' k, ‖g k‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

theorem summable_LY {yS : ℝ} (g : LY yS) : Summable fun k => ‖g k‖ := by
  have h := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).mp (lp.memℓp g)
  simpa using h

/-- The restriction of a continuous function to the segment. -/
def resY (yS : ℝ) {u : ℝ → ℂ} (hu : Continuous u) : CI yS :=
  ⟨fun y => u y, hu.comp continuous_subtypeVal⟩

theorem norm_resY {yS : ℝ} {u : ℝ → ℂ} (hu : Continuous u) : ‖resY yS hu‖ = supY yS u := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  rfl

theorem FinNorm.sub {ρ yS : ℝ} (hyS : 0 ≤ yS) {f g : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    (hg : FinNorm ρ yS g) : FinNorm ρ yS (f - g) := by
  have hc : ∀ k, Continuous ((f - g) k) := fun k => (hf.cont k).sub (hg.cont k)
  refine ⟨hc, ?_⟩
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS ((f - g) k)
      ≤ Real.exp (ρ * kabs k) * supY yS (f k) + Real.exp (ρ * kabs k) * supY yS (g k) :=
    fun k => by
    rw [← mul_add]
    gcongr
    refine supY_le hyS fun y hy => ?_
    calc ‖(f - g) k y‖ = ‖f k y - g k y‖ := rfl
      _ ≤ ‖f k y‖ + ‖g k y‖ := norm_sub_le _ _
      _ ≤ supY yS (f k) + supY yS (g k) :=
          add_le_add (le_supY (hf.cont k) hy) (le_supY (hg.cont k) hy)
  exact (hf.summable.add hg.summable).of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hc k))) hle

/-- `f ↦ (e^{ρ|k|} f_k)_k`. -/
def toY {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) : LY yS :=
  ⟨fun k => Real.exp (ρ * kabs k) • resY yS (hf.cont k),
    (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).mpr (by
      simp only [ENNReal.toReal_one, Real.rpow_one, norm_smul, norm_resY,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hf.summable)⟩

theorem toY_apply {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) (k : ℤ × ℤ)
    (p : Icc (-yS) yS) : toY hf k p = Real.exp (ρ * kabs k) • f k p := rfl

theorem norm_toY {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    ‖toY hf‖ = normR ρ yS f := by
  rw [norm_LY, normR]
  congr 1
  funext k
  change ‖Real.exp (ρ * kabs k) • resY yS (hf.cont k)‖ = _
  rw [norm_smul, norm_resY, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_toY_sub {ρ yS : ℝ} {f g : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    (hg : FinNorm ρ yS g) : ‖toY hf - toY hg‖ = normR ρ yS (f - g) := by
  rw [norm_LY, normR]
  congr 1
  funext k
  have hres : (toY hf - toY hg) k
      = Real.exp (ρ * kabs k) • resY yS ((hf.cont k).sub (hg.cont k)) := by
    ext p
    change Real.exp (ρ * kabs k) • f k p - Real.exp (ρ * kabs k) • g k p
      = Real.exp (ρ * kabs k) • (f k p - g k p)
    rw [smul_sub]
  rw [hres, norm_smul, norm_resY, Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

/-- `g ↦ (e^{-ρ|k|} g_k(clamp y))_k`. -/
def ofY (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY yS) : ℤ × ℤ → ℝ → ℂ :=
  fun k y => Real.exp (-(ρ * kabs k)) • g k ⟨clampY yS y, clampY_mem hyS y⟩

theorem continuous_ofY (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY yS) (k : ℤ × ℤ) :
    Continuous (ofY ρ hyS g k) := by
  unfold ofY
  have h : Continuous fun y : ℝ => g k ⟨clampY yS y, clampY_mem hyS y⟩ :=
    (g k).continuous.comp ((continuous_clampY yS).subtype_mk _)
  exact h.const_smul (Real.exp (-(ρ * kabs k)))

theorem supY_ofY_le (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY yS) (k : ℤ × ℤ) :
    supY yS (ofY ρ hyS g k) ≤ Real.exp (-(ρ * kabs k)) * ‖g k‖ :=
  supY_le hyS fun y _ => by
    change ‖Real.exp (-(ρ * kabs k)) • g k ⟨clampY yS y, clampY_mem hyS y⟩‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((g k).norm_coe_le_norm _) (Real.exp_pos _).le

theorem finNorm_ofY (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY yS) :
    FinNorm ρ yS (ofY ρ hyS g) := by
  refine ⟨continuous_ofY ρ hyS g, ?_⟩
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS (ofY ρ hyS g k) ≤ ‖g k‖ := fun k => by
    calc Real.exp (ρ * kabs k) * supY yS (ofY ρ hyS g k)
        ≤ Real.exp (ρ * kabs k) * (Real.exp (-(ρ * kabs k)) * ‖g k‖) := by
          gcongr
          exact supY_ofY_le ρ hyS g k
      _ = ‖g k‖ := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (summable_LY g).of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (continuous_ofY ρ hyS g k))) hle

theorem ofY_sub (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g g' : LY yS) :
    ofY ρ hyS g - ofY ρ hyS g' = ofY ρ hyS (g - g') := by
  funext k y
  change Real.exp (-(ρ * kabs k)) • g k _ - Real.exp (-(ρ * kabs k)) • g' k _
    = Real.exp (-(ρ * kabs k)) • (g k _ - g' k _)
  rw [smul_sub]

theorem normR_ofY_le (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY yS) :
    normR ρ yS (ofY ρ hyS g) ≤ ‖g‖ := by
  rw [norm_LY, normR]
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS (ofY ρ hyS g k) ≤ ‖g k‖ := fun k => by
    calc Real.exp (ρ * kabs k) * supY yS (ofY ρ hyS g k)
        ≤ Real.exp (ρ * kabs k) * (Real.exp (-(ρ * kabs k)) * ‖g k‖) := by
          gcongr
          exact supY_ofY_le ρ hyS g k
      _ = ‖g k‖ := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (finNorm_ofY ρ hyS g).summable.tsum_le_tsum hle (summable_LY g)

theorem normR_ofY_sub_le (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g g' : LY yS) :
    normR ρ yS (ofY ρ hyS g - ofY ρ hyS g') ≤ ‖g - g'‖ := by
  rw [ofY_sub]
  exact normR_ofY_le ρ hyS (g - g')

theorem toY_ofY (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) (g : LY yS) :
    toY (finNorm_ofY ρ hyS g) = g := by
  ext k p
  rw [toY_apply, ofY, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  congr 1
  exact Subtype.ext (clampY_of_mem p.property)

theorem ofY_zero (ρ : ℝ) {yS : ℝ} (hyS : 0 ≤ yS) : ofY ρ hyS (0 : LY yS) = 0 := by
  funext k y
  simp [ofY]

/-- **The contraction principle for families of modes.** If `T` maps families of finite norm
`‖·‖_ρ` to families of finite norm and `‖T f - T g‖_ρ ≤ q ‖f - g‖_ρ` with `0 ≤ q < 1`, then
there is a family `H` of finite norm with `T H = H` on the segment `[-y_*, y_*]` and
`‖H‖_ρ ≤ ‖T 0‖_ρ/(1 - q)`. -/
theorem exists_fixed_family {ρ yS q : ℝ} (hyS : 0 ≤ yS) (hq0 : 0 ≤ q) (hq : q < 1)
    {T : (ℤ × ℤ → ℝ → ℂ) → (ℤ × ℤ → ℝ → ℂ)}
    (hT : ∀ f, FinNorm ρ yS f → FinNorm ρ yS (T f))
    (hL : ∀ f g, FinNorm ρ yS f → FinNorm ρ yS g →
      normR ρ yS (T f - T g) ≤ q * normR ρ yS (f - g)) :
    ∃ H, FinNorm ρ yS H ∧ (∀ k, ∀ y ∈ Icc (-yS) yS, T H k y = H k y) ∧
      normR ρ yS H ≤ normR ρ yS (T 0) / (1 - q) := by
  set T' : LY yS → LY yS := fun g => toY (hT _ (finNorm_ofY ρ hyS g)) with hT'
  have hC : ContractingWith ⟨q, hq0⟩ T' := by
    refine ⟨NNReal.coe_lt_coe.mp (by change q < ((1 : ℝ≥0) : ℝ); simpa using hq),
      LipschitzWith.of_dist_le_mul fun g g' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hT', norm_toY_sub]
    calc normR ρ yS (T (ofY ρ hyS g) - T (ofY ρ hyS g'))
        ≤ q * normR ρ yS (ofY ρ hyS g - ofY ρ hyS g') :=
          hL _ _ (finNorm_ofY ρ hyS g) (finNorm_ofY ρ hyS g')
      _ ≤ q * ‖g - g'‖ := by
          gcongr
          exact normR_ofY_sub_le ρ hyS g g'
      _ = ((⟨q, hq0⟩ : ℝ≥0) : ℝ) * ‖g - g'‖ := rfl
  set g₀ := ContractingWith.fixedPoint T' hC with hg₀
  have hfix : T' g₀ = g₀ := ContractingWith.fixedPoint_isFixedPt (f := T') hC
  refine ⟨ofY ρ hyS g₀, finNorm_ofY ρ hyS g₀, fun k y hy => ?_, ?_⟩
  · -- `T H = H` on the segment
    have h1 : T' g₀ = toY (finNorm_ofY ρ hyS g₀) := by rw [hfix, toY_ofY]
    have h2 := congrArg (fun g : LY yS => g k ⟨y, hy⟩) h1
    simp only [hT', toY_apply] at h2
    have hne : Real.exp (ρ * kabs k) ≠ 0 := (Real.exp_pos _).ne'
    exact smul_right_injective ℂ hne h2
  · -- the bound
    have hd := ContractingWith.dist_fixedPoint_le hC (0 : LY yS)
    rw [← hg₀, dist_comm, dist_eq_norm, sub_zero, dist_eq_norm, zero_sub, norm_neg] at hd
    have h0 : ‖T' 0‖ = normR ρ yS (T 0) := by
      have h1 : ‖T' 0‖ = normR ρ yS (T (ofY ρ hyS 0)) := norm_toY _
      rw [h1, ofY_zero]
    calc normR ρ yS (ofY ρ hyS g₀) ≤ ‖g₀‖ := normR_ofY_le ρ hyS g₀
      _ ≤ ‖T' 0‖ / (1 - ((⟨q, hq0⟩ : ℝ≥0) : ℝ)) := hd
      _ = normR ρ yS (T 0) / (1 - q) := by rw [h0]

end Separatrix.Dynamics
