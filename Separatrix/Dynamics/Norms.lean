module

public import Separatrix.Dynamics.GOperator
public import Mathlib.Topology.Order.Compact

/-!
# The norms (7.1) and Lemma 7.1 (Section 7.1)

Functions `f(y, α) = Σ_k f_k(y) e^{ik·α}` on `[-y_*, y_*] × 𝕋²_ρ` are represented by the
families of their Fourier coefficients `k ↦ f_k`, `k ∈ ℤ²` (or `k ∈ ℤ` for functions of one
angle). Each `f_k` is taken continuous on `ℝ`; a function continuous on `[-y_*, y_*]` extends.

* `supY`: `sup_{|y| ≤ y_*} |u(y)|`; `normR`: `‖f‖_ρ = Σ_k e^{ρ|k|} sup_y |f_k(y)|`;
  `supYw`, `normRj`: the weighted norms `‖f‖_{ρ,j}` with the weight `(δ(y)/h)^j` (formula (7.1)).
* `gOp`, `dUgOp`: the operator `𝒢` of (7.2) and `∂_u 𝒢 = 1 - iλ 𝒢` on the families.
* `lemma_7_1_i`: **Lemma 7.1(i)**, `‖𝒢f‖_ρ ≤ 2y_* ‖f‖_ρ`, `‖∂_u 𝒢f‖_ρ ≤ 2‖f‖_ρ`.
* `lemma_7_1_ii`: **Lemma 7.1(ii)** for functions of one angle (`λ_k = k/h`, `κ₀ ≥ 2`, `j ≤ 2`):
  `‖𝒢f - (𝒢f)_0‖_{ρ,j} ≤ 9h ‖f‖_{ρ,j}`, `‖∂_u 𝒢f‖_{ρ,j} ≤ 10 ‖f‖_{ρ,j}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-! ## Suprema over the segment -/

/-- `sup_{|y| ≤ y_*} |u(y)|`. -/
def supY (yS : ℝ) (u : ℝ → ℂ) : ℝ := ⨆ y : Icc (-yS) yS, ‖u y‖

theorem bddAbove_supY {yS : ℝ} {u : ℝ → ℂ} (hu : Continuous u) :
    BddAbove (range fun y : Icc (-yS) yS => ‖u y‖) := by
  have h := (isCompact_Icc (a := -yS) (b := yS)).bddAbove_image
    (f := fun y => ‖u y‖) (continuous_norm.comp hu).continuousOn
  rwa [Set.image_eq_range] at h

theorem le_supY {yS : ℝ} {u : ℝ → ℂ} (hu : Continuous u) {y : ℝ} (hy : y ∈ Icc (-yS) yS) :
    ‖u y‖ ≤ supY yS u :=
  le_ciSup (bddAbove_supY hu) ⟨y, hy⟩

theorem supY_le {yS : ℝ} (hyS : 0 ≤ yS) {u : ℝ → ℂ} {N : ℝ}
    (h : ∀ y ∈ Icc (-yS) yS, ‖u y‖ ≤ N) : supY yS u ≤ N := by
  have : Nonempty (Icc (-yS) yS) := ⟨⟨0, by linarith, hyS⟩⟩
  exact ciSup_le fun y => h y y.property

theorem supY_nonneg {yS : ℝ} (hyS : 0 ≤ yS) {u : ℝ → ℂ} (hu : Continuous u) : 0 ≤ supY yS u :=
  (norm_nonneg _).trans (le_supY hu (y := 0) ⟨by linarith, hyS⟩)

/-! ## The norm `‖·‖_ρ` and Lemma 7.1(i) -/

/-- `|k| = |k₁| + |k₂|`. -/
def kabs (k : ℤ × ℤ) : ℝ := |(k.1 : ℝ)| + |(k.2 : ℝ)|

/-- **The norm (7.1)**: `‖f‖_ρ = Σ_k e^{ρ|k|} sup_y |f_k(y)|`. -/
def normR (ρ yS : ℝ) (f : ℤ × ℤ → ℝ → ℂ) : ℝ := ∑' k, Real.exp (ρ * kabs k) * supY yS (f k)

/-- `f` has continuous modes and finite norm `‖f‖_ρ`. -/
structure FinNorm (ρ yS : ℝ) (f : ℤ × ℤ → ℝ → ℂ) : Prop where
  cont : ∀ k, Continuous (f k)
  summable : Summable fun k => Real.exp (ρ * kabs k) * supY yS (f k)

/-- `λ_k = k · ω`. -/
def lamK (ω : ℝ × ℝ) (k : ℤ × ℤ) : ℝ := k.1 * ω.1 + k.2 * ω.2

/-- **The operator `𝒢`** (formula (7.2)) on the family of modes. -/
def gOp (ω : ℝ × ℝ) (yS : ℝ) (f : ℤ × ℤ → ℝ → ℂ) (k : ℤ × ℤ) : ℝ → ℂ :=
  gMode (lamK ω k) yS (f k)

/-- `∂_u 𝒢f = f - iλ 𝒢f` on the family of modes. -/
def dUgOp (ω : ℝ × ℝ) (yS : ℝ) (f : ℤ × ℤ → ℝ → ℂ) (k : ℤ × ℤ) (y : ℝ) : ℂ :=
  f k y - I * lamK ω k * gOp ω yS f k y

theorem continuous_gMode {lam yS : ℝ} {u : ℝ → ℂ} (hu : Continuous u) :
    Continuous (gMode lam yS u) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_gMode hu y).continuousAt

/-- Summation of per-mode bounds. -/
theorem summable_and_tsum_le {ρ : ℝ} {a b : ℤ × ℤ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, a k ≤ C * b k)
    (hb : Summable fun k => Real.exp (ρ * kabs k) * b k) :
    Summable (fun k => Real.exp (ρ * kabs k) * a k) ∧
      ∑' k, Real.exp (ρ * kabs k) * a k ≤ C * ∑' k, Real.exp (ρ * kabs k) * b k := by
  have hle : ∀ k, Real.exp (ρ * kabs k) * a k ≤ C * (Real.exp (ρ * kabs k) * b k) := fun k => by
    have := mul_le_mul_of_nonneg_left (hab k) (Real.exp_pos (ρ * kabs k)).le
    linarith [this]
  have hs : Summable fun k => Real.exp (ρ * kabs k) * a k :=
    (hb.mul_left C).of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (ha k)) hle
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hle (hb.mul_left C)

/-- **Lemma 7.1(i)**: `‖𝒢f‖_ρ ≤ 2y_* ‖f‖_ρ` and `‖∂_u 𝒢f‖_ρ ≤ 2‖f‖_ρ`. -/
theorem lemma_7_1_i {ρ yS : ℝ} (hyS : 0 ≤ yS) (ω : ℝ × ℝ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) :
    FinNorm ρ yS (gOp ω yS f) ∧ normR ρ yS (gOp ω yS f) ≤ 2 * yS * normR ρ yS f ∧
      FinNorm ρ yS (dUgOp ω yS f) ∧ normR ρ yS (dUgOp ω yS f) ≤ 2 * normR ρ yS f := by
  have hcG : ∀ k, Continuous (gOp ω yS f k) := fun k => continuous_gMode (hf.cont k)
  have hcD : ∀ k, Continuous (dUgOp ω yS f k) := fun k =>
    (hf.cont k).sub (continuous_const.mul (hcG k))
  have hbound : ∀ k, ∀ v ∈ Icc (-yS) yS, ‖f k v‖ ≤ supY yS (f k) := fun k v hv =>
    le_supY (hf.cont k) hv
  have hG : ∀ k, supY yS (gOp ω yS f k) ≤ 2 * yS * supY yS (f k) := fun k =>
    supY_le hyS fun y hy => norm_gMode_le hyS (hbound k) hy
  have hD : ∀ k, supY yS (dUgOp ω yS f k) ≤ 2 * supY yS (f k) := fun k =>
    supY_le hyS fun y hy => norm_dU_gMode_le hyS (hbound k) hy
  obtain ⟨hsG, hleG⟩ := summable_and_tsum_le
    (fun k => supY_nonneg hyS (hcG k)) hG hf.summable
  obtain ⟨hsD, hleD⟩ := summable_and_tsum_le
    (fun k => supY_nonneg hyS (hcD k)) hD hf.summable
  exact ⟨⟨hcG, hsG⟩, hleG, ⟨hcD, hsD⟩, hleD⟩

/-! ## The weighted norms `‖·‖_{ρ,j}` and Lemma 7.1(ii) -/

/-- `sup_{|y| ≤ y_*} (δ(y)/h)^j |u(y)|`. -/
def supYw (a h : ℝ) (j : ℕ) (yS : ℝ) (u : ℝ → ℂ) : ℝ :=
  ⨆ y : Icc (-yS) yS, (dlt a y / h) ^ j * ‖u y‖

/-- **The weighted norm (7.1)** for functions of one angle:
`‖f‖_{ρ,j} = Σ_k e^{ρ|k|} sup_y (δ(y)/h)^j |f_k(y)|`. -/
def normRj (ρ a h : ℝ) (j : ℕ) (yS : ℝ) (f : ℤ → ℝ → ℂ) : ℝ :=
  ∑' k : ℤ, Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS (f k)

theorem bddAbove_supYw {a h : ℝ} {j : ℕ} {yS : ℝ} {u : ℝ → ℂ} (hu : Continuous u) :
    BddAbove (range fun y : Icc (-yS) yS => (dlt a y / h) ^ j * ‖u y‖) := by
  have hc : Continuous fun y : ℝ => (dlt a y / h) ^ j * ‖u y‖ := by
    unfold dlt
    fun_prop
  have hb := (isCompact_Icc (a := -yS) (b := yS)).bddAbove_image hc.continuousOn
  rwa [Set.image_eq_range] at hb

theorem le_supYw {a h : ℝ} {j : ℕ} {yS : ℝ} {u : ℝ → ℂ} (hu : Continuous u) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) : (dlt a y / h) ^ j * ‖u y‖ ≤ supYw a h j yS u :=
  le_ciSup (bddAbove_supYw hu) ⟨y, hy⟩

theorem supYw_le {a h : ℝ} {j : ℕ} {yS : ℝ} (hyS : 0 ≤ yS) {u : ℝ → ℂ} {N : ℝ}
    (hN : ∀ y ∈ Icc (-yS) yS, (dlt a y / h) ^ j * ‖u y‖ ≤ N) : supYw a h j yS u ≤ N := by
  have : Nonempty (Icc (-yS) yS) := ⟨⟨0, by linarith, hyS⟩⟩
  exact ciSup_le fun y => hN y y.property

/-- `f` (of one angle) has continuous modes and finite norm `‖f‖_{ρ,j}`. -/
structure FinNormj (ρ a h : ℝ) (j : ℕ) (yS : ℝ) (f : ℤ → ℝ → ℂ) : Prop where
  cont : ∀ k, Continuous (f k)
  summable : Summable fun k : ℤ => Real.exp (ρ * |(k : ℝ)|) * supYw a h j yS (f k)

/-- `𝒢f - (𝒢f)_0` for functions of one angle (`λ_k = k/h`). -/
def gOpNZ (h yS : ℝ) (f : ℤ → ℝ → ℂ) (k : ℤ) : ℝ → ℂ :=
  if k = 0 then fun _ => 0 else gMode (k / h) yS (f k)

/-- `∂_u 𝒢f = f - iλ 𝒢f` for functions of one angle. -/
def dUgOp1 (h yS : ℝ) (f : ℤ → ℝ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  f k y - I * (k / h : ℝ) * gMode (k / h) yS (f k) y

theorem summable_and_tsum_le_int {ρ : ℝ} {a b : ℤ → ℝ} {C : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, a k ≤ C * b k)
    (hb : Summable fun k : ℤ => Real.exp (ρ * |(k : ℝ)|) * b k) :
    Summable (fun k : ℤ => Real.exp (ρ * |(k : ℝ)|) * a k) ∧
      ∑' k : ℤ, Real.exp (ρ * |(k : ℝ)|) * a k
        ≤ C * ∑' k : ℤ, Real.exp (ρ * |(k : ℝ)|) * b k := by
  have hle : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|) * a k
      ≤ C * (Real.exp (ρ * |(k : ℝ)|) * b k) := fun k => by
    have := mul_le_mul_of_nonneg_left (hab k) (Real.exp_pos (ρ * |(k : ℝ)|)).le
    linarith [this]
  have hs : Summable fun k : ℤ => Real.exp (ρ * |(k : ℝ)|) * a k :=
    (hb.mul_left C).of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (ha k)) hle
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hle (hb.mul_left C)

section Weighted

variable {a h κ₀ : ℝ} (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a)

include hh hκ hyS in
/-- **Lemma 7.1(ii)** for functions of one angle (`λ_k = k/h`), `κ₀ ≥ 2`, `j ≤ 2`:
`‖𝒢f - (𝒢f)_0‖_{ρ,j} ≤ 9h ‖f‖_{ρ,j}` and `‖∂_u 𝒢f‖_{ρ,j} ≤ 10 ‖f‖_{ρ,j}`. -/
theorem lemma_7_1_ii {ρ : ℝ} {j : ℕ} (hj : j ≤ 2) {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j (a - κ₀ * h) f) :
    Summable (fun k : ℤ => Real.exp (ρ * |(k : ℝ)|) *
        supYw a h j (a - κ₀ * h) (gOpNZ h (a - κ₀ * h) f k)) ∧
      normRj ρ a h j (a - κ₀ * h) (gOpNZ h (a - κ₀ * h) f)
        ≤ 9 * h * normRj ρ a h j (a - κ₀ * h) f ∧
      Summable (fun k : ℤ => Real.exp (ρ * |(k : ℝ)|) *
        supYw a h j (a - κ₀ * h) (dUgOp1 h (a - κ₀ * h) f k)) ∧
      normRj ρ a h j (a - κ₀ * h) (dUgOp1 h (a - κ₀ * h) f)
        ≤ 10 * normRj ρ a h j (a - κ₀ * h) f := by
  set yS := a - κ₀ * h with hyS'
  have hyS0 : 0 ≤ yS := by rw [hyS']; linarith
  have hδpos : ∀ y ∈ Icc (-yS) yS, 0 < dlt a y := fun y hy =>
    lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hy)
  -- the hypothesis of the per-mode lemma: `|f_k(v)| ≤ N_k (h/δ(v))^j`
  have hfk : ∀ k, ∀ v ∈ Icc (-yS) yS, ‖f k v‖ ≤ supYw a h j yS (f k) * wt a h j v := by
    intro k v hv
    have h1 := le_supYw (a := a) (h := h) (j := j) (hf.cont k) hv
    have hd := hδpos v hv
    have hw : (dlt a v / h) ^ j * wt a h j v = 1 := by
      unfold wt
      rw [← mul_pow, div_mul_div_comm, mul_comm (dlt a v) h, div_self (by positivity), one_pow]
    calc ‖f k v‖ = (dlt a v / h) ^ j * ‖f k v‖ * wt a h j v := by
          rw [mul_comm ((dlt a v / h) ^ j), mul_assoc, hw, mul_one]
      _ ≤ supYw a h j yS (f k) * wt a h j v :=
          mul_le_mul_of_nonneg_right h1 (wt_nonneg hh j (hδpos v hv))
  have hweight : ∀ y ∈ Icc (-yS) yS, (dlt a y / h) ^ j * wt a h j y = 1 := fun y hy => by
    unfold wt
    rw [← mul_pow, div_mul_div_comm, mul_comm (dlt a y) h, div_self (ne_of_gt (by
      have := hδpos y hy
      positivity)), one_pow]
  have hcG : ∀ k, Continuous (gOpNZ h yS f k) := fun k => by
    unfold gOpNZ
    split_ifs
    · exact continuous_const
    · exact continuous_gMode (hf.cont k)
  have hcD : ∀ k, Continuous (dUgOp1 h yS f k) := fun k =>
    (hf.cont k).sub (continuous_const.mul (continuous_gMode (hf.cont k)))
  have hNk : ∀ k, 0 ≤ supYw a h j yS (f k) := fun k =>
    (mul_nonneg (pow_nonneg (div_nonneg (hδpos 0 ⟨by linarith, hyS0⟩).le hh.le) j)
      (norm_nonneg _)).trans (le_supYw (hf.cont k) (y := 0) ⟨by linarith, hyS0⟩)
  have hnn : ∀ (u : ℝ → ℂ), Continuous u → 0 ≤ supYw a h j yS u := fun u hu =>
    (mul_nonneg (pow_nonneg (div_nonneg (hδpos 0 ⟨by linarith, hyS0⟩).le hh.le) j)
      (norm_nonneg _)).trans (le_supYw hu (y := 0) ⟨by linarith, hyS0⟩)
  have hG : ∀ k, supYw a h j yS (gOpNZ h yS f k) ≤ 9 * h * supYw a h j yS (f k) := by
    intro k
    refine supYw_le hyS0 fun y hy => ?_
    unfold gOpNZ
    split_ifs with hk
    · simp only [norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (hNk k)
    · have hm := (lemma_7_1_ii_mode hh hκ hyS hj hk (hfk k) hy).1
      have hd := hδpos y hy
      calc (dlt a y / h) ^ j * ‖gMode (↑k / h) yS (f k) y‖
          ≤ (dlt a y / h) ^ j * (9 * h * supYw a h j yS (f k) * wt a h j y) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 9 * h * supYw a h j yS (f k) * ((dlt a y / h) ^ j * wt a h j y) := by ring
        _ = 9 * h * supYw a h j yS (f k) := by rw [hweight y hy, mul_one]
  have hD : ∀ k, supYw a h j yS (dUgOp1 h yS f k) ≤ 10 * supYw a h j yS (f k) := by
    intro k
    refine supYw_le hyS0 fun y hy => ?_
    have hd := hδpos y hy
    by_cases hk : k = 0
    · subst hk
      have e : dUgOp1 h yS f 0 y = f 0 y := by
        simp [dUgOp1]
      rw [e]
      have h1 := le_supYw (a := a) (h := h) (j := j) (hf.cont 0) hy
      linarith [hNk 0]
    · have hm := (lemma_7_1_ii_mode hh hκ hyS hj hk (hfk k) hy).2
      calc (dlt a y / h) ^ j * ‖dUgOp1 h yS f k y‖
          ≤ (dlt a y / h) ^ j * (10 * supYw a h j yS (f k) * wt a h j y) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 10 * supYw a h j yS (f k) * ((dlt a y / h) ^ j * wt a h j y) := by ring
        _ = 10 * supYw a h j yS (f k) := by rw [hweight y hy, mul_one]
  obtain ⟨hsG, hleG⟩ := summable_and_tsum_le_int
    (fun k => hnn _ (hcG k)) hG hf.summable
  obtain ⟨hsD, hleD⟩ := summable_and_tsum_le_int
    (fun k => hnn _ (hcD k)) hD hf.summable
  exact ⟨hsG, hleG, hsD, hleD⟩

end Weighted

end Separatrix.Dynamics
