module

public import Separatrix.Dynamics.NormsMul
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The obvious properties of the norms (Section 7.1)

The properties listed after formula (7.1):

* `normRj_le_weighted`: `‖f‖_ρ ≤ κ₀^{-j} ‖f‖_{ρ,j}` for functions of one angle on
  `|y| ≤ y_* = a - κ₀ h` (the index `0` is the norm `‖·‖_ρ`), since `δ(y) ≥ κ₀ h`.
* `convF1`, `prod_weighted`: the product of functions of one angle and
  `‖fg‖_{ρ,i+j} ≤ ‖f‖_{ρ,i} ‖g‖_{ρ,j}`.
* `evalF`: the function `f(y, α) = Σ_k f_k(y) e^{ik·α}` with complex angles;
  `norm_evalF_le`: **`sup |f| ≤ ‖f‖_ρ`** on `[-y_*, y_*] × 𝕋²_ρ` (the series converges
  absolutely there); `differentiableOn_evalF_fst`, `differentiableOn_evalF_snd`: `f` is analytic
  in each angle in the open strip `|Im α_i| < ρ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-! ## `‖f‖_ρ ≤ κ₀^{-j} ‖f‖_{ρ,j}` -/

theorem supYw_zero_le {a h κ₀ : ℝ} (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (j : ℕ)
    {u : ℝ → ℂ} (hu : Continuous u) :
    supYw a h 0 (a - κ₀ * h) u ≤ (κ₀ ^ j)⁻¹ * supYw a h j (a - κ₀ * h) u := by
  have hyS0 : 0 ≤ a - κ₀ * h := by linarith
  refine supYw_le hyS0 fun y hy => ?_
  have hd := dlt_pos_of_mem hy
  have hq : κ₀ ≤ dlt a y / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hqj : κ₀ ^ j ≤ (dlt a y / h) ^ j := pow_le_pow_left₀ hκ.le hq j
  have h1 := le_supYw (a := a) (h := h) (j := j) hu hy
  have hk : 0 < κ₀ ^ j := pow_pos hκ j
  rw [pow_zero, one_mul]
  calc ‖u y‖ = (κ₀ ^ j)⁻¹ * (κ₀ ^ j * ‖u y‖) := by field_simp
    _ ≤ (κ₀ ^ j)⁻¹ * ((dlt a y / h) ^ j * ‖u y‖) := by gcongr
    _ ≤ (κ₀ ^ j)⁻¹ * supYw a h j (a - κ₀ * h) u := by gcongr

/-- **`‖f‖_ρ ≤ κ₀^{-j} ‖f‖_{ρ,j}`** for functions of one angle (Section 7.1). -/
theorem normRj_le_weighted {ρ a h κ₀ : ℝ} (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a)
    {j : ℕ} {f : ℤ → ℝ → ℂ} (hf : FinNormj ρ a h j (a - κ₀ * h) f) :
    FinNormj ρ a h 0 (a - κ₀ * h) f ∧
      normRj ρ a h 0 (a - κ₀ * h) f ≤ (κ₀ ^ j)⁻¹ * normRj ρ a h j (a - κ₀ * h) f := by
  have hyS0 : 0 ≤ a - κ₀ * h := by linarith
  have hnn : ∀ k, 0 ≤ supYw a h 0 (a - κ₀ * h) (f k) := fun k =>
    le_trans (by simp) (le_supYw (hf.cont k) (y := 0) ⟨by linarith, hyS0⟩)
  obtain ⟨hs, hle⟩ := summable_and_tsum_le_int hnn
    (fun k => supYw_zero_le hh hκ hyS j (hf.cont k)) hf.summable
  exact ⟨⟨hf.cont, hs⟩, hle⟩

/-! ## The weighted product of functions of one angle -/

/-- The product of two functions of one angle: `(fg)_k = Σ_l f_l g_{k-l}`, evaluated at the
nearest point of `[-y_*, y_*]`. -/
def convF1 (yS : ℝ) (f g : ℤ → ℝ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  ∑' l : ℤ, f l (clampY yS y) * g (k - l) (clampY yS y)

/-- The reindexing `(k, l) ↦ (l, k - l)` of `ℤ × ℤ`. -/
def convEquiv1 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by
    rcases p with ⟨k, l⟩
    simp
  right_inv q := by
    rcases q with ⟨l, m⟩
    simp

/-- **`‖fg‖_{ρ,i+j} ≤ ‖f‖_{ρ,i} ‖g‖_{ρ,j}`** for functions of one angle on `|y| ≤ a - κ₀ h`,
`ρ ≥ 0` (Section 7.1), together with the continuity of the modes of `fg`. -/
theorem prod_weighted {ρ a h κ₀ : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {i j : ℕ} {f g : ℤ → ℝ → ℂ} (hf : FinNormj ρ a h i (a - κ₀ * h) f)
    (hg : FinNormj ρ a h j (a - κ₀ * h) g) :
    FinNormj ρ a h (i + j) (a - κ₀ * h) (convF1 (a - κ₀ * h) f g) ∧
      normRj ρ a h (i + j) (a - κ₀ * h) (convF1 (a - κ₀ * h) f g)
        ≤ normRj ρ a h i (a - κ₀ * h) f * normRj ρ a h j (a - κ₀ * h) g := by
  set yS := a - κ₀ * h with hyS'
  have hyS0 : 0 ≤ yS := by rw [hyS']; linarith
  set w : ℝ → ℝ := fun y => dlt a y / h with hw
  have hwκ : ∀ y ∈ Icc (-yS) yS, κ₀ ≤ w y := fun y hy => by
    have hd := dlt_pos_of_mem hy
    simp only [hw]
    rw [le_div_iff₀ hh]
    linarith
  have hw0 : ∀ y ∈ Icc (-yS) yS, 0 ≤ w y := fun y hy => hκ.le.trans (hwκ y hy)
  set a' : ℤ → ℝ := fun l => supYw a h i yS (f l) with ha'
  set b' : ℤ → ℝ := fun m => supYw a h j yS (g m) with hb'
  set A : ℤ → ℝ := fun l => Real.exp (ρ * |(l : ℝ)|) * a' l with hA
  set B : ℤ → ℝ := fun m => Real.exp (ρ * |(m : ℝ)|) * b' m with hB
  have ha0 : ∀ l, 0 ≤ a' l := fun l =>
    le_trans (mul_nonneg (pow_nonneg (hw0 0 ⟨by linarith, hyS0⟩) i) (norm_nonneg _))
      (le_supYw (hf.cont l) (y := 0) ⟨by linarith, hyS0⟩)
  have hb0 : ∀ m, 0 ≤ b' m := fun m =>
    le_trans (mul_nonneg (pow_nonneg (hw0 0 ⟨by linarith, hyS0⟩) j) (norm_nonneg _))
      (le_supYw (hg.cont m) (y := 0) ⟨by linarith, hyS0⟩)
  have hexp1 : ∀ k : ℤ, 1 ≤ Real.exp (ρ * |(k : ℝ)|) := fun k =>
    Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))
  have hA0 : ∀ l, 0 ≤ A l := fun l => mul_nonneg (Real.exp_pos _).le (ha0 l)
  have hB0 : ∀ m, 0 ≤ B m := fun m => mul_nonneg (Real.exp_pos _).le (hb0 m)
  have hsA : Summable A := hf.summable
  have hsB : Summable B := hg.summable
  have hsa : Summable a' :=
    hsA.of_nonneg_of_le ha0 fun l => le_mul_of_one_le_left (ha0 l) (hexp1 l)
  set SB := ∑' m, B m with hSB
  have hbS : ∀ m, b' m ≤ SB := fun m =>
    (le_mul_of_one_le_left (hb0 m) (hexp1 m)).trans (hsB.le_tsum m fun j _ => hB0 j)
  -- pointwise bounds on the segment
  have hfw : ∀ l, ∀ y ∈ Icc (-yS) yS, w y ^ i * ‖f l y‖ ≤ a' l := fun l y hy =>
    le_supYw (hf.cont l) hy
  have hgw : ∀ m, ∀ y ∈ Icc (-yS) yS, w y ^ j * ‖g m y‖ ≤ b' m := fun m y hy =>
    le_supYw (hg.cont m) hy
  have hκi : 0 < κ₀ ^ i := pow_pos hκ i
  have hκj : 0 < κ₀ ^ j := pow_pos hκ j
  have hfu : ∀ l, ∀ y ∈ Icc (-yS) yS, ‖f l y‖ ≤ (κ₀ ^ i)⁻¹ * a' l := fun l y hy => by
    have h1 : κ₀ ^ i ≤ w y ^ i := pow_le_pow_left₀ hκ.le (hwκ y hy) i
    calc ‖f l y‖ = (κ₀ ^ i)⁻¹ * (κ₀ ^ i * ‖f l y‖) := by field_simp
      _ ≤ (κ₀ ^ i)⁻¹ * (w y ^ i * ‖f l y‖) := by gcongr
      _ ≤ (κ₀ ^ i)⁻¹ * a' l := by gcongr; exact hfw l y hy
  have hgu : ∀ m, ∀ y ∈ Icc (-yS) yS, ‖g m y‖ ≤ (κ₀ ^ j)⁻¹ * b' m := fun m y hy => by
    have h1 : κ₀ ^ j ≤ w y ^ j := pow_le_pow_left₀ hκ.le (hwκ y hy) j
    calc ‖g m y‖ = (κ₀ ^ j)⁻¹ * (κ₀ ^ j * ‖g m y‖) := by field_simp
      _ ≤ (κ₀ ^ j)⁻¹ * (w y ^ j * ‖g m y‖) := by gcongr
      _ ≤ (κ₀ ^ j)⁻¹ * b' m := by gcongr; exact hgw m y hy
  have hsab : ∀ k, Summable fun l => a' l * b' (k - l) := fun k =>
    (hsa.mul_right SB).of_nonneg_of_le (fun l => mul_nonneg (ha0 l) (hb0 _))
      fun l => mul_le_mul_of_nonneg_left (hbS _) (ha0 l)
  -- continuity of the modes of the product
  have hcont : ∀ k, Continuous (convF1 yS f g k) := fun k => by
    refine continuous_tsum (u := fun l => (κ₀ ^ i)⁻¹ * a' l * ((κ₀ ^ j)⁻¹ * SB))
      (fun l => ?_) ((hsa.mul_left _).mul_right _) fun l y => ?_
    · exact ((hf.cont l).comp (continuous_clampY yS)).mul
        ((hg.cont (k - l)).comp (continuous_clampY yS))
    · have hy := clampY_mem hyS0 y
      rw [norm_mul]
      exact mul_le_mul (hfu l _ hy) ((hgu (k - l) _ hy).trans (by gcongr; exact hbS _))
        (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hκi.le) (ha0 l))
  -- the weighted sup of a mode of the product
  have hsup : ∀ k, supYw a h (i + j) yS (convF1 yS f g k) ≤ ∑' l, a' l * b' (k - l) :=
    fun k => by
    refine supYw_le hyS0 fun y hy => ?_
    have hcl : clampY yS y = y := clampY_of_mem hy
    have hterm : ∀ l, w y ^ (i + j) * ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖
        ≤ a' l * b' (k - l) := fun l => by
      rw [hcl, norm_mul, pow_add]
      calc w y ^ i * w y ^ j * (‖f l y‖ * ‖g (k - l) y‖)
          = (w y ^ i * ‖f l y‖) * (w y ^ j * ‖g (k - l) y‖) := by ring
        _ ≤ a' l * b' (k - l) :=
          mul_le_mul (hfw l y hy) (hgw (k - l) y hy) (mul_nonneg (pow_nonneg (hw0 y hy) j)
            (norm_nonneg _)) (ha0 l)
    have hn : Summable fun l => ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖ := by
      refine ((hsab k).mul_left ((κ₀ ^ i)⁻¹ * (κ₀ ^ j)⁻¹)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun l => ?_
      rw [hcl, norm_mul]
      calc ‖f l y‖ * ‖g (k - l) y‖ ≤ ((κ₀ ^ i)⁻¹ * a' l) * ((κ₀ ^ j)⁻¹ * b' (k - l)) :=
            mul_le_mul (hfu l y hy) (hgu (k - l) y hy) (norm_nonneg _)
              (mul_nonneg (inv_nonneg.mpr hκi.le) (ha0 l))
        _ = (κ₀ ^ i)⁻¹ * (κ₀ ^ j)⁻¹ * (a' l * b' (k - l)) := by ring
    have hwij : 0 ≤ w y ^ (i + j) := pow_nonneg (hw0 y hy) _
    calc (dlt a y / h) ^ (i + j) * ‖convF1 yS f g k y‖
        ≤ w y ^ (i + j) * ∑' l, ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) hwij
      _ = ∑' l, w y ^ (i + j) * ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖ :=
          (tsum_mul_left).symm
      _ ≤ ∑' l, a' l * b' (k - l) := (hn.mul_left _).tsum_le_tsum hterm (hsab k)
  -- the double series `D(k, l) = A_l B_{k-l}`
  set D : ℤ × ℤ → ℝ := fun p => A p.2 * B (p.1 - p.2) with hD
  have hsAB : Summable fun z : ℤ × ℤ => A z.1 * B z.2 := by
    refine summable_mul_of_summable_norm (f := A) (g := B) ?_ ?_
    · simpa [Real.norm_of_nonneg (hA0 _)] using hsA
    · simpa [Real.norm_of_nonneg (hB0 _)] using hsB
  have hsD : Summable D :=
    (convEquiv1.summable_iff (f := fun z : ℤ × ℤ => A z.1 * B z.2)).mpr hsAB
  have htD : ∑' p, D p = (∑' l, A l) * ∑' m, B m := by
    rw [tsum_mul_tsum_of_summable_norm (by simpa [Real.norm_of_nonneg (hA0 _)] using hsA)
      (by simpa [Real.norm_of_nonneg (hB0 _)] using hsB)]
    exact convEquiv1.tsum_eq (fun z : ℤ × ℤ => A z.1 * B z.2)
  have hkey : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|) * ∑' l, a' l * b' (k - l)
      ≤ ∑' l, D (k, l) := fun k => by
    rw [← tsum_mul_left]
    refine ((hsab k).mul_left _).tsum_le_tsum (fun l => ?_) (hsD.prod_factor k)
    change Real.exp (ρ * |(k : ℝ)|) * (a' l * b' (k - l))
      ≤ Real.exp (ρ * |(l : ℝ)|) * a' l * (Real.exp (ρ * |((k - l : ℤ) : ℝ)|) * b' (k - l))
    have he : Real.exp (ρ * |(k : ℝ)|)
        ≤ Real.exp (ρ * |(l : ℝ)|) * Real.exp (ρ * |((k - l : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htri : |(k : ℝ)| ≤ |(l : ℝ)| + |((k - l : ℤ) : ℝ)| := by
        have := abs_add_le (l : ℝ) ((k : ℝ) - l)
        push_cast
        simpa using this
      nlinarith
    calc Real.exp (ρ * |(k : ℝ)|) * (a' l * b' (k - l))
        ≤ Real.exp (ρ * |(l : ℝ)|) * Real.exp (ρ * |((k - l : ℤ) : ℝ)|) * (a' l * b' (k - l)) :=
          mul_le_mul_of_nonneg_right he (mul_nonneg (ha0 l) (hb0 _))
      _ = Real.exp (ρ * |(l : ℝ)|) * a' l * (Real.exp (ρ * |((k - l : ℤ) : ℝ)|) * b' (k - l)) := by
          ring
  have hsum1 : Summable fun k => ∑' l, D (k, l) := hsD.prod
  have hle : ∀ k : ℤ, Real.exp (ρ * |(k : ℝ)|) * supYw a h (i + j) yS (convF1 yS f g k)
      ≤ ∑' l, D (k, l) := fun k =>
    (mul_le_mul_of_nonneg_left (hsup k) (Real.exp_pos _).le).trans (hkey k)
  have hnn : ∀ k : ℤ, 0 ≤ Real.exp (ρ * |(k : ℝ)|) * supYw a h (i + j) yS (convF1 yS f g k) :=
    fun k => mul_nonneg (Real.exp_pos _).le
      (le_trans (mul_nonneg (pow_nonneg (hw0 0 ⟨by linarith, hyS0⟩) _) (norm_nonneg _))
        (le_supYw (hcont k) (y := 0) ⟨by linarith, hyS0⟩))
  have hsP : Summable fun k : ℤ =>
      Real.exp (ρ * |(k : ℝ)|) * supYw a h (i + j) yS (convF1 yS f g k) :=
    hsum1.of_nonneg_of_le hnn hle
  refine ⟨⟨hcont, hsP⟩, ?_⟩
  calc normRj ρ a h (i + j) yS (convF1 yS f g)
      ≤ ∑' k, ∑' l, D (k, l) := hsP.tsum_le_tsum hle hsum1
    _ = ∑' p, D p := (hsD.tsum_prod' fun k => hsD.prod_factor k).symm
    _ = normRj ρ a h i yS f * normRj ρ a h j yS g := htD

/-! ## The function defined by the coefficients: `sup |f| ≤ ‖f‖_ρ` -/

/-- The function `f(y, α) = Σ_k f_k(y) e^{i(k₁α₁ + k₂α₂)}` with complex angles. -/
def evalF (f : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) : ℂ :=
  ∑' k : ℤ × ℤ, f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))

theorem re_I_mul (k : ℤ × ℤ) (α : ℂ × ℂ) :
    (I * (k.1 * α.1 + k.2 * α.2)).re = -(k.1 * α.1.im + k.2 * α.2.im) := by
  simp [Complex.mul_re, Complex.mul_im]

/-- `|e^{ik·α}| ≤ e^{ρ|k|}` for `|Im α_i| ≤ ρ`. -/
theorem norm_cexp_le {k : ℤ × ℤ} {α : ℂ × ℂ} {ρ : ℝ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) :
    ‖cexp (I * (k.1 * α.1 + k.2 * α.2))‖ ≤ Real.exp (ρ * kabs k) := by
  rw [Complex.norm_exp, re_I_mul]
  refine Real.exp_le_exp.mpr ?_
  have e1 : -((k.1 : ℝ) * α.1.im) ≤ |(k.1 : ℝ)| * ρ := by
    calc -((k.1 : ℝ) * α.1.im) ≤ |(k.1 : ℝ) * α.1.im| := neg_le_abs _
      _ = |(k.1 : ℝ)| * |α.1.im| := abs_mul _ _
      _ ≤ |(k.1 : ℝ)| * ρ := by gcongr
  have e2 : -((k.2 : ℝ) * α.2.im) ≤ |(k.2 : ℝ)| * ρ := by
    calc -((k.2 : ℝ) * α.2.im) ≤ |(k.2 : ℝ) * α.2.im| := neg_le_abs _
      _ = |(k.2 : ℝ)| * |α.2.im| := abs_mul _ _
      _ ≤ |(k.2 : ℝ)| * ρ := by gcongr
  rw [kabs]
  linarith

/-- **`sup |f| ≤ ‖f‖_ρ`** (Section 7.1): on `[-y_*, y_*] × 𝕋²_ρ` the series `Σ_k f_k(y) e^{ik·α}`
converges absolutely and its sum is bounded by `‖f‖_ρ`. -/
theorem norm_evalF_le {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) :
    Summable (fun k : ℤ × ℤ => ‖f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖) ∧
      ‖evalF f y α‖ ≤ normR ρ yS f := by
  have hb : ∀ k : ℤ × ℤ, ‖f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖
      ≤ Real.exp (ρ * kabs k) * supY yS (f k) := fun k => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_cexp_le h1 h2) (le_supY (hf.cont k) hy) (norm_nonneg _)
      (Real.exp_pos _).le
  have hs : Summable fun k : ℤ × ℤ => ‖f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖ :=
    hf.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs, ?_⟩
  calc ‖evalF f y α‖ ≤ ∑' k, ‖f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, Real.exp (ρ * kabs k) * supY yS (f k) := hs.tsum_le_tsum hb hf.summable

theorem isOpen_strip (ρ : ℝ) : IsOpen {w : ℂ | |w.im| < ρ} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- `f(y, α)` is analytic in `α₁` in the open strip `|Im α₁| < ρ` for `|Im α₂| ≤ ρ`. -/
theorem differentiableOn_evalF_fst {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α₂ : ℂ} (h2 : |α₂.im| ≤ ρ) :
    DifferentiableOn ℂ (fun α₁ => evalF f y (α₁, α₂)) {w : ℂ | |w.im| < ρ} := by
  refine differentiableOn_tsum_of_summable_norm hf.summable (fun k => ?_) (isOpen_strip ρ)
    fun k w hw => ?_
  · exact (Differentiable.differentiableOn (by fun_prop))
  · rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_cexp_le (α := (w, α₂)) (le_of_lt hw) h2) (le_supY (hf.cont k) hy)
      (norm_nonneg _) (Real.exp_pos _).le

/-- `f(y, α)` is analytic in `α₂` in the open strip `|Im α₂| < ρ` for `|Im α₁| ≤ ρ`. -/
theorem differentiableOn_evalF_snd {ρ yS : ℝ} {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α₁ : ℂ} (h1 : |α₁.im| ≤ ρ) :
    DifferentiableOn ℂ (fun α₂ => evalF f y (α₁, α₂)) {w : ℂ | |w.im| < ρ} := by
  refine differentiableOn_tsum_of_summable_norm hf.summable (fun k => ?_) (isOpen_strip ρ)
    fun k w hw => ?_
  · exact (Differentiable.differentiableOn (by fun_prop))
  · rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_cexp_le (α := (α₁, w)) h1 (le_of_lt hw)) (le_supY (hf.cont k) hy)
      (norm_nonneg _) (Real.exp_pos _).le

end Separatrix.Dynamics
