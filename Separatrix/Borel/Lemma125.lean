module

public import Separatrix.Borel.Classes

/-!
# Lemma 12.5: the remainders of `Φ[A]`

Here `λ > 0` is fixed and `|μ| = 2√2 λ`.

* `fF`, `ellP`, `ellM`: the functions `f`, `ℓ₊`, `ℓ₋` of (12.13); `dtil`: `d̃` of (12.17);
  `Tlam`: `𝒯_λ` of (12.16). `eF` is `f` with values in `[0, +∞]`, `ellf λ k` is `ℓ± f` in the
  modes `k = ±2` and `0` in the other modes.
* `xb`, `H0`: `X_b` and the family `H^{(0)}` of Section 12.3.
* `remW`, `remU`, `remN`, `remS`, `remD`: the remainders (12.14). The subtractions are those of
  `[0, +∞]` (cut off at zero); for `A ≥ H^{(0)}` they are the subtractions of the paper. The unit
  `δ` is not a family, so `U = exp_* W - δ` and `N = U - W` are the sums over `r ≥ 1` and `r ≥ 2`
  (`expP`, `expP2`).
* `lemma_12_5_C8`: the identity (12.18). `lemma_12_5_C9_D`, `lemma_12_5_C9_S`: the identities
  (12.19). `lemma_12_5_ge`: `Φ[A] ≥ H^{(0)}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-! ## The functions (12.13), (12.16), (12.17) -/

/-- `f(s) = (1 - e^{-2λs})/2`, formula (12.13). -/
def fF (lam s : ℝ) : ℝ := (1 - Real.exp (-2 * lam * s)) / 2

/-- `ℓ₊(s) = 2√2/(2 - s)²`, formula (12.13). -/
def ellP (s : ℝ) : ℝ := 2 * √2 / (2 - s) ^ 2

/-- `ℓ₋(s) = 2√2/(2 + s)²`, formula (12.13). -/
def ellM (s : ℝ) : ℝ := 2 * √2 / (2 + s) ^ 2

/-- `d̃(s) = (ℓ₊(s) + ℓ₋(s) - √2)/2`, formula (12.17). -/
def dtil (s : ℝ) : ℝ := (ellP s + ellM s - √2) / 2

theorem two_sub_sq_pos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < (2 - s) ^ 2 := by
  have : 0 < 2 - s := by linarith [hs.2]
  positivity

theorem two_add_sq_pos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < (2 + s) ^ 2 := by
  have : 0 < 2 + s := by linarith [hs.1]
  positivity

/-- The second expression (12.17) for `d̃`. -/
theorem dtil_eq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    dtil s = √2 * s ^ 2 * (12 - s ^ 2) / (2 * (4 - s ^ 2) ^ 2) := by
  have h1 : (2 - s) ≠ 0 := by linarith [hs.2]
  have h2 : (2 + s) ≠ 0 := by linarith [hs.1]
  have h3 : (4 - s ^ 2) = (2 - s) * (2 + s) := by ring
  rw [dtil, ellP, ellM, h3]
  field_simp
  ring

theorem dtil_nonneg {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 0 ≤ dtil s := by
  rw [dtil_eq hs]
  have : 0 ≤ 12 - s ^ 2 := by nlinarith [hs.1, hs.2]
  positivity

theorem fF_nonneg {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) : 0 ≤ fF lam s := by
  rw [fF]
  have : Real.exp (-2 * lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

theorem fF_le_half (lam s : ℝ) : fF lam s ≤ 1 / 2 := by
  rw [fF]
  linarith [Real.exp_pos (-2 * lam * s)]

theorem fF_eq {lam : ℝ} (hlam : lam ≠ 0) (s : ℝ) :
    fF lam s = lam * Real.exp (-lam * s) * Zb lam s := by
  rw [fF, Zb, Real.sinh_eq, show -2 * lam * s = -(lam * s) + -(lam * s) by ring, Real.exp_add,
    show -lam * s = -(lam * s) by ring, Real.exp_neg]
  have he : Real.exp (lam * s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem continuous_fF (lam : ℝ) : Continuous (fF lam) := by
  unfold fF
  fun_prop

/-- `f` with values in `[0, +∞]`. -/
def eF (lam s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (fF lam s)

theorem measurable_eF (lam : ℝ) : Measurable (eF lam) :=
  ENNReal.measurable_ofReal.comp (continuous_fF lam).measurable

/-- `f/λ`, with values in `[0, +∞]`. -/
def eFl (lam s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (fF lam s / lam)

/-- `𝒯_λ[X, V] = (f/λ) * X + √2 f * V`, formula (12.16). -/
def Tlam (lam : ℝ) (X V : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  econv (eFl lam) X s + ENNReal.ofReal √2 * econv (eF lam) V s

theorem Tlam_mono_on (lam : ℝ) {X X' V V' : ℝ → ℝ≥0∞}
    (hX : ∀ t ∈ Ioc (0 : ℝ) 1, X t ≤ X' t) (hV : ∀ t ∈ Ioc (0 : ℝ) 1, V t ≤ V' t) (s : ℝ) :
    Tlam lam X V s ≤ Tlam lam X' V' s :=
  add_le_add (econv_mono_on (fun _ _ => le_rfl) hX s)
    (mul_le_mul' le_rfl (econv_mono_on (fun _ _ => le_rfl) hV s))

/-! ## The family `H^{(0)}` and the remainders (12.14) -/

/-- `ℓ± f` in the modes `k = ±2`, zero in the other modes. -/
def ellf (lam : ℝ) (k : ℤ) (s : ℝ) : ℝ≥0∞ :=
  if k = 2 then ENNReal.ofReal (ellP s * fF lam s)
  else if k = -2 then ENNReal.ofReal (ellM s * fF lam s) else 0

theorem ellf_ne_top (lam : ℝ) (k : ℤ) (s : ℝ) : ellf lam k s ≠ ∞ := by
  unfold ellf
  split_ifs <;> simp

/-- `X_b`, with values in `[0, +∞]`, cut off to `(0, 1]`. -/
def xb (lam : ℝ) : ℝ → ℝ≥0∞ := cut fun t => ENNReal.ofReal (Xb lam t)

theorem xb_ne_top (lam s : ℝ) : xb lam s ≠ ∞ := by
  unfold xb cut
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hs]
    exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hs]
    exact ENNReal.zero_ne_top

/-- The family `H^{(0)}` of Section 12.3: `X_b` in the mode `0`, `e^{λs} ℓ± f` in the modes `±2`. -/
def H0 (lam : ℝ) : Fam := fun k s =>
  if k = 0 then xb lam s else cut (fun t => eexp lam t * ellf lam k t) s

/-- The modes `±2` of `H^{(0)}` are `2√2 λ Z_b / (2 ∓ s)²`, as in Section 12.3. -/
theorem H0_two {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    H0 lam 2 s = ENNReal.ofReal (2 * √2 * lam * Zb lam s / (2 - s) ^ 2)
      ∧ H0 lam (-2) s = ENNReal.ofReal (2 * √2 * lam * Zb lam s / (2 + s) ^ 2) := by
  have he : Real.exp (lam * s) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : (2 - s) ≠ 0 := by linarith [hs.2]
  have h2 : (2 + s) ≠ 0 := by linarith [hs.1]
  constructor
  · simp only [H0, show (2 : ℤ) ≠ 0 by norm_num, ↓reduceIte, cut_of_mem _ hs, ellf, eexp]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [ellP, fF_eq hlam.ne', show -lam * s = -(lam * s) by ring, Real.exp_neg]
    field_simp
  · simp only [H0, show (-2 : ℤ) ≠ 0 by norm_num, show (-2 : ℤ) ≠ 2 by norm_num, ↓reduceIte,
      cut_of_mem _ hs, ellf, eexp]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [ellM, fF_eq hlam.ne', show -lam * s = -(lam * s) by ring, Real.exp_neg]
    field_simp

/-- `W_k = e^{-λs} (A_k - X_b 1_{k=0})`, formula (12.14). -/
def remW (lam : ℝ) (A : Fam) : Fam := fun k s =>
  eexp (-lam) s * (A k s - if k = 0 then xb lam s else 0)

/-- `U = exp_* W - δ`, formula (12.14). -/
def remU (lam : ℝ) (A : Fam) : Fam := expP (remW lam A)

/-- `N = U - W`, formula (12.14). -/
def remN (lam : ℝ) (A : Fam) : Fam := expP2 (remW lam A)

/-- `S = W_0`, formula (12.14). -/
def remS (lam : ℝ) (A : Fam) : ℝ → ℝ≥0∞ := remW lam A 0

/-- `D_{±2} = W_{±2} - ℓ± f`, `D_k = W_k` for `k ≠ 0, ±2`, `D_0 = 0`, formula (12.14). -/
def remD (lam : ℝ) (A : Fam) : Fam := fun k s =>
  if k = 0 then 0 else remW lam A k s - ellf lam k s

theorem measurable_xb (lam : ℝ) : Measurable (xb lam) := by
  refine Measurable.indicator ?_ measurableSet_Ioc
  refine ENNReal.measurable_ofReal.comp ?_
  unfold Xb
  fun_prop

theorem FamMeas.remW {lam : ℝ} {A : Fam} (hA : FamMeas A) : FamMeas (remW lam A) := by
  intro k
  refine (measurable_eexp _).mul ((hA k).sub ?_)
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    exact measurable_xb lam
  · simp only [hk, ↓reduceIte]
    exact measurable_const

/-- `U = W + N`. -/
theorem remU_eq (lam : ℝ) (A : Fam) (k : ℤ) (s : ℝ) :
    remU lam A k s = remW lam A k s + remN lam A k s :=
  expP_eq _ k s

/-- `W ≤ D + S 1_{k=0} + ℓ± f`: the first line of (12.22) before the sums over classes. -/
theorem remW_le (lam : ℝ) (A : Fam) (k : ℤ) (s : ℝ) :
    remW lam A k s ≤ remD lam A k s + (if k = 0 then remS lam A s else 0) + ellf lam k s := by
  by_cases hk : k = 0
  · subst hk
    simp [remD, remS, ellf]
  · simp only [remD, hk, ↓reduceIte, add_zero]
    exact le_tsub_add

/-- The decomposition `A = X_b 1_{k=0} + e^{λs} W` on `(0, 1]`, for `A_0 ≥ X_b`. -/
theorem decomp {lam : ℝ} {A : Fam} (hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s) (k : ℤ)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    A k s = (scal fun t => ENNReal.ofReal (Xb lam t)) k s + eexp lam s * remW lam A k s := by
  have he : eexp lam s * eexp (-lam) s = 1 := by
    rw [eexp_mul_eexp, add_neg_cancel, eexp_zero]
  simp only [remW, ← mul_assoc, he, one_mul]
  by_cases hk : k = 0
  · subst hk
    simp only [scal, ↓reduceIte]
    rw [show cut (fun t => ENNReal.ofReal (Xb lam t)) s = xb lam s from rfl,
      add_tsub_cancel_of_le (hA0 s hs)]
  · simp [scal, hk]

/-! ## The identity (12.18) -/

theorem calE_congr_on {A A' : Fam} (h : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, A k t = A' k t) (k : ℤ)
    (s : ℝ) : calE A k s = calE A' k s :=
  le_antisymm
    (tsum_le_tsum fun r => mul_le_mul' le_rfl (sPow_mono_on (fun k t ht => (h k t ht).le) r k s))
    (tsum_le_tsum fun r => mul_le_mul' le_rfl (sPow_mono_on (fun k t ht => (h k t ht).ge) r k s))

theorem econv_cut_left (f g : ℝ → ℝ≥0∞) (s : ℝ) : econv (cut f) g s = econv f g s :=
  le_antisymm (econv_mono_on (fun _ ht => (cut_of_mem f ht).le) (fun _ _ => le_rfl) s)
    (econv_mono_on (fun _ ht => (cut_of_mem f ht).ge) (fun _ _ => le_rfl) s)

theorem famMeas_scal {g : ℝ → ℝ≥0∞} (hg : Measurable g) : FamMeas (scal g) := by
  intro k
  by_cases hk : k = 0
  · have h : scal g k = cut g := by
      funext t
      simp [scal, hk]
    rw [h]
    exact hg.indicator measurableSet_Ioc
  · have h : scal g k = fun _ => 0 := by
      funext t
      simp [scal, hk]
    rw [h]
    exact measurable_const

theorem measurable_ofReal_Xb (lam : ℝ) : Measurable fun t => ENNReal.ofReal (Xb lam t) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold Xb
  fun_prop

theorem measurable_ofReal_Zb (lam : ℝ) : Measurable fun t => ENNReal.ofReal (Zb lam t) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold Zb
  fun_prop

theorem calE_scal_Xb {lam : ℝ} (hlam : 0 < lam) :
    calE (scal fun t => ENNReal.ofReal (Xb lam t)) = scal fun t => ENNReal.ofReal (Zb lam t) := by
  rw [← ev_gr_XbZ_fam hlam.le, ← ev_calEG _ (gMeas_gr _), calEG_gr_XbZ, ev_gr_ZbZ_fam hlam]

/-- **The identity (12.18)**: `λ e^{-λs} ℰ[A]_k = f 1_{k=0} + f * U_k` on `(0, 1]`, for
`A_0 ≥ X_b`. -/
theorem lemma_12_5_C8 {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s) (k : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal lam * eexp (-lam) s * calE A k s
      = (if k = 0 then eF lam s else 0) + econv (eF lam) (remU lam A k) s := by
  have hBm : FamMeas (scal fun t => ENNReal.ofReal (Xb lam t)) :=
    famMeas_scal (measurable_ofReal_Xb lam)
  have hCm : FamMeas (fscale (eexp lam) (remW lam A)) := hA.remW.fscale (measurable_eexp lam)
  have h1 : calE A k s = calE (fun k s => (scal fun t => ENNReal.ofReal (Xb lam t)) k s
      + fscale (eexp lam) (remW lam A) k s) k s :=
    calE_congr_on (fun k t ht => decomp hA0 k ht) k s
  rw [h1, calE_add hBm hCm, calE_scal_Xb hlam, expP_fscale_eexp, mul_add]
  congr 1
  · by_cases hk : k = 0
    · subst hk
      simp only [scal, ↓reduceIte, cut_of_mem _ hs, eF, eexp]
      rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (by positivity), fF_eq hlam.ne']
    · simp [scal, hk]
  · have hZm : FamMeas (scal fun t => ENNReal.ofReal (Zb lam t)) :=
      famMeas_scal (measurable_ofReal_Zb lam)
    have hU : FamMeas (remU lam A) := hA.remW.expP
    have h2 := congrFun (congrFun (fscale_eexp_fmul (-lam) (scal fun t => ENNReal.ofReal (Zb lam t))
      (fscale (eexp lam) (remU lam A))) k) s
    have h3 : fscale (eexp (-lam)) (fscale (eexp lam) (remU lam A)) = remU lam A := by
      funext k t
      simp only [fscale, ← mul_assoc, eexp_mul_eexp, neg_add_cancel, eexp_zero, one_mul]
    simp only [fscale] at h2
    rw [show expP (remW lam A) = remU lam A from rfl, mul_assoc, h2, h3]
    rw [← fmul_const_mul_left _ (hZm.fscale (measurable_eexp _)) hU]
    have h4 : (fun k t => ENNReal.ofReal lam * fscale (eexp (-lam))
        (scal fun t => ENNReal.ofReal (Zb lam t)) k t) = scal (eF lam) := by
      funext k' t
      by_cases hk : k' = 0
      · subst hk
        simp only [fscale, scal, ↓reduceIte]
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · rw [cut_of_mem _ ht, cut_of_mem _ ht, eF, eexp, ← mul_assoc,
            ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (by positivity), fF_eq hlam.ne']
        · rw [cut_of_notMem _ ht, cut_of_notMem _ ht, mul_zero, mul_zero]
      · simp [fscale, scal, hk]
    rw [h4, fmul_mode_zero_left (fun k' hk' t => by simp [scal, hk'])]
    rw [show scal (eF lam) 0 = cut (eF lam) by funext t; simp [scal], econv_cut_left]

/-! ## Consequences of (12.18) -/

theorem measurable_eFl (lam : ℝ) : Measurable (eFl lam) :=
  ENNReal.measurable_ofReal.comp ((continuous_fF lam).div_const lam).measurable

theorem eF_eq_mul {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    eF lam s = ENNReal.ofReal lam * eFl lam s := by
  rw [eF, eFl, ← ENNReal.ofReal_mul hlam.le, mul_div_cancel₀ _ hlam.ne']

theorem eexp_mul_scal_Zb {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    eexp (-lam) t * (scal fun t => ENNReal.ofReal (Zb lam t)) 0 t = cut (eFl lam) t := by
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp only [scal, ↓reduceIte, cut_of_mem _ ht, eexp, eFl]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [fF_eq hlam.ne']
    field_simp
  · simp [scal, cut_of_notMem _ ht]

theorem eexp_fmul_Zb {lam : ℝ} (hlam : 0 < lam) {G : Fam} (j : ℤ) (s : ℝ) :
    eexp (-lam) s * fmul (scal fun t => ENNReal.ofReal (Zb lam t)) (fscale (eexp lam) G) j s
      = econv (eFl lam) (G j) s := by
  have h2 := congrFun (congrFun (fscale_eexp_fmul (-lam)
    (scal fun t => ENNReal.ofReal (Zb lam t)) (fscale (eexp lam) G)) j) s
  have h3 : fscale (eexp (-lam)) (fscale (eexp lam) G) = G := by
    funext k t
    simp only [fscale, ← mul_assoc, eexp_mul_eexp, neg_add_cancel, eexp_zero, one_mul]
  simp only [fscale] at h2
  rw [h2, h3, fmul_mode_zero_left (fun k hk t => by simp [fscale, scal, hk])]
  have h4 : fscale (eexp (-lam)) (scal fun t => ENNReal.ofReal (Zb lam t)) 0 = cut (eFl lam) := by
    funext t
    exact eexp_mul_scal_Zb hlam t
  rw [h4, econv_cut_left]

/-- `ℰ[A] = Z_b * (δ + e^{λs} U)` on `(0, 1]`. -/
theorem calE_decomp {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s) (j : ℤ) (s : ℝ) :
    calE A j s = (scal fun t => ENNReal.ofReal (Zb lam t)) j s
      + fmul (scal fun t => ENNReal.ofReal (Zb lam t)) (fscale (eexp lam) (remU lam A)) j s := by
  have hBm : FamMeas (scal fun t => ENNReal.ofReal (Xb lam t)) :=
    famMeas_scal (measurable_ofReal_Xb lam)
  have hCm : FamMeas (fscale (eexp lam) (remW lam A)) := hA.remW.fscale (measurable_eexp lam)
  rw [calE_congr_on (A' := fun k s => (scal fun t => ENNReal.ofReal (Xb lam t)) k s
      + fscale (eexp lam) (remW lam A) k s) (fun k t ht => decomp hA0 k ht) j s,
    calE_add hBm hCm, calE_scal_Xb hlam, expP_fscale_eexp]
  rfl

/-- `e^{-λs} ℰ[A]_j = (f/λ) 1_{j=0} + (f/λ) * U_j` on `(0, 1]`: (12.18) divided by `λ`. -/
theorem eexp_mul_calE {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s) (j : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    eexp (-lam) s * calE A j s
      = (if j = 0 then eFl lam s else 0) + econv (eFl lam) (remU lam A j) s := by
  rw [calE_decomp hlam hA hA0 j s, mul_add, eexp_fmul_Zb hlam]
  congr 1
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    rw [eexp_mul_scal_Zb hlam s, cut_of_mem _ hs]
  · simp [scal, hj]

theorem ofReal_two_sqrt_two_mul (lam : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal (2 * √2 * lam) * x = ENNReal.ofReal (2 * √2) * (ENNReal.ofReal lam * x) := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

theorem ofReal_lam_mul_econv_eFl {lam : ℝ} (hlam : 0 < lam) (X : ℝ → ℝ≥0∞) (s : ℝ) :
    ENNReal.ofReal lam * econv (eFl lam) X s = econv (eF lam) X s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs, econv_of_mem _ _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext t
    rw [eF_eq_mul hlam, mul_assoc]
  · rw [econv_of_notMem _ _ hs, econv_of_notMem _ _ hs, mul_zero]

/-! ## The identities (12.19) -/

/-- The modes `k ≠ 0` of `Φ[A]` (the first identity (12.19) before the subtraction of `ℓ± f`):
`e^{-λs} Φ[A]_k = ℓ± f 1_{k = ±2} + 2/(k-s)² 𝒯_λ[U_k, U_{k-2} + U_{k+2}]`. -/
theorem lemma_12_5_modes {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s) {k : ℤ} (hk : Even k) (hk0 : k ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    eexp (-lam) s * Phi (ENNReal.ofReal (2 * √2 * lam)) A k s
      = ellf lam k s + ENNReal.ofReal (2 / ((k : ℝ) - s) ^ 2)
          * Tlam lam (remU lam A k) (fun t => remU lam A (k - 2) t + remU lam A (k + 2) t) s := by
  have hpos : 0 < ((k : ℝ) - s) ^ 2 := sub_sq_pos_of_even hk hs
  have hU : FamMeas (remU lam A) := hA.remW.expP
  have hplus : calEplus A k s = calE A k s := by
    rw [calE_eq A k s]
    simp [sFam, hk0]
  have hE := eexp_mul_calE hlam hA hA0 (s := s)
  rw [Phi, indicator_of_mem hs, hplus, ← mul_div_assoc]
  have hN : eexp (-lam) s * (2 * calE A k s
        + ENNReal.ofReal (2 * √2 * lam) * (calE A (k - 2) s + calE A (k + 2) s))
      = 2 * (eexp (-lam) s * calE A k s) + ENNReal.ofReal (2 * √2 * lam)
          * (eexp (-lam) s * calE A (k - 2) s + eexp (-lam) s * calE A (k + 2) s) := by
    ring
  have hε : ∀ j, ENNReal.ofReal (2 * √2 * lam) * (eexp (-lam) s * calE A j s)
      = ENNReal.ofReal (2 * √2) * (ENNReal.ofReal lam * (if j = 0 then eFl lam s else 0)
          + econv (eF lam) (remU lam A j) s) := by
    intro j
    rw [hE j hs, ofReal_two_sqrt_two_mul lam, mul_add (ENNReal.ofReal lam),
      ofReal_lam_mul_econv_eFl hlam]
  rw [hN, mul_add (ENNReal.ofReal (2 * √2 * lam)), hε (k - 2), hε (k + 2), hE k hs]
  simp only [hk0, ↓reduceIte, zero_add]
  -- the explicit part `2√2 f 1_{k = ±2}`
  have hX : ENNReal.ofReal (2 * √2) * (ENNReal.ofReal lam * (if k - 2 = 0 then eFl lam s else 0)
      + ENNReal.ofReal lam * (if k + 2 = 0 then eFl lam s else 0))
      = ellf lam k s * ENNReal.ofReal (((k : ℝ) - s) ^ 2) := by
    by_cases h2 : k = 2
    · subst h2
      simp only [sub_self, ↓reduceIte, show (2 : ℤ) + 2 ≠ 0 by norm_num, mul_zero, add_zero, ellf]
      have hf := fF_nonneg hlam.le hs.1.le
      have hl : 0 ≤ ellP s := by unfold ellP; positivity
      rw [← eF_eq_mul hlam, eF, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √2),
        ← ENNReal.ofReal_mul (mul_nonneg hl hf)]
      congr 1
      rw [ellP]
      push_cast
      have : (2 - s) ≠ 0 := by linarith [hs.2]
      field_simp
    · by_cases h3 : k = -2
      · subst h3
        simp only [show (-2 : ℤ) - 2 ≠ 0 by norm_num, show (-2 : ℤ) + 2 = 0 by norm_num,
          ↓reduceIte, mul_zero, zero_add, ellf, show (-2 : ℤ) ≠ 2 by norm_num]
        have hf := fF_nonneg hlam.le hs.1.le
        have hl : 0 ≤ ellM s := by unfold ellM; positivity
        rw [← eF_eq_mul hlam, eF, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √2),
          ← ENNReal.ofReal_mul (mul_nonneg hl hf)]
        congr 1
        rw [ellM]
        push_cast
        have : (2 + s) ≠ 0 := by linarith [hs.1]
        field_simp
        ring
      · simp only [show k - 2 ≠ 0 from fun h => h2 (by omega),
          show k + 2 ≠ 0 from fun h => h3 (by omega), ↓reduceIte, mul_zero, add_zero, ellf, h2, h3,
          zero_mul]
  have hT : 2 * econv (eFl lam) (remU lam A k) s + ENNReal.ofReal (2 * √2)
        * (econv (eF lam) (remU lam A (k - 2)) s + econv (eF lam) (remU lam A (k + 2)) s)
      = 2 * Tlam lam (remU lam A k) (fun t => remU lam A (k - 2) t + remU lam A (k + 2) t) s := by
    rw [Tlam, econv_add_right (measurable_eF lam) (hU (k - 2)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ring
  have hsplit : 2 * econv (eFl lam) (remU lam A k) s
        + (ENNReal.ofReal (2 * √2) * (ENNReal.ofReal lam * (if k - 2 = 0 then eFl lam s else 0)
          + econv (eF lam) (remU lam A (k - 2)) s)
        + ENNReal.ofReal (2 * √2) * (ENNReal.ofReal lam * (if k + 2 = 0 then eFl lam s else 0)
          + econv (eF lam) (remU lam A (k + 2)) s))
      = ellf lam k s * ENNReal.ofReal (((k : ℝ) - s) ^ 2)
        + 2 * Tlam lam (remU lam A k) (fun t => remU lam A (k - 2) t + remU lam A (k + 2) t) s := by
    rw [← hX, ← hT]
    ring
  rw [hsplit, ENNReal.add_div, ENNReal.mul_div_cancel_right
    (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos) ENNReal.ofReal_ne_top]
  congr 1
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, mul_assoc]

/-- `D'_k = 2/(k-s)² 𝒯_λ[U_k, U_{k-2} + U_{k+2}]` for `k ≠ 0`: the first identity (12.19). -/
theorem lemma_12_5_D {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s) {k : ℤ} (hk : Even k) (hk0 : k ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    remD lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) k s
      = ENNReal.ofReal (2 / ((k : ℝ) - s) ^ 2)
          * Tlam lam (remU lam A k) (fun t => remU lam A (k - 2) t + remU lam A (k + 2) t) s := by
  simp only [remD, remW, hk0, ↓reduceIte, tsub_zero]
  rw [lemma_12_5_modes hlam hA hA0 hk hk0 hs, ENNReal.add_sub_cancel_left (ellf_ne_top lam k s)]

/-! ## The mode `0` -/

theorem measurable_ellf (lam : ℝ) (k : ℤ) : Measurable (ellf lam k) := by
  unfold ellf
  split_ifs
  · exact ENNReal.measurable_ofReal.comp (by unfold ellP fF; fun_prop)
  · exact ENNReal.measurable_ofReal.comp (by unfold ellM fF; fun_prop)
  · exact measurable_const

theorem eF_le (lam s : ℝ) : eF lam s ≤ ENNReal.ofReal (1 / 2) :=
  ENNReal.ofReal_le_ofReal (fF_le_half lam s)

theorem econv_eF_eF_ne_top (lam s : ℝ) : econv (eF lam) (eF lam) s ≠ ∞ := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs]
    refine ne_top_of_le_ne_top
      (b := ∫⁻ _ in Ioo 0 s, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2))
      ?_ (setLIntegral_mono measurable_const fun t _ => mul_le_mul' (eF_le lam t) (eF_le lam _))
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  · rw [econv_of_notMem _ _ hs]
    exact ENNReal.zero_ne_top

theorem econv_congr_on {f g g' : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ioc (0 : ℝ) 1, g t = g' t) (s : ℝ) :
    econv f g s = econv f g' s :=
  le_antisymm (econv_mono_on (fun _ _ => le_rfl) (fun t ht => (h t ht).le) s)
    (econv_mono_on (fun _ _ => le_rfl) (fun t ht => (h t ht).ge) s)

/-- The modes `±2` of `W` are `ℓ± f + D_{±2}`, for `A ≥ H^{(0)}`. -/
theorem remW_two {lam : ℝ} {A : Fam} (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s)
    {k : ℤ} (hk : k ≠ 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    remW lam A k t = ellf lam k t + remD lam A k t := by
  have hle : ellf lam k t ≤ remW lam A k t := by
    have h := hAH k t ht
    simp only [H0, hk, ↓reduceIte, cut_of_mem _ ht] at h
    simp only [remW, hk, ↓reduceIte, tsub_zero]
    calc ellf lam k t = eexp (-lam) t * (eexp lam t * ellf lam k t) := by
          rw [← mul_assoc, eexp_mul_eexp, neg_add_cancel, eexp_zero, one_mul]
      _ ≤ eexp (-lam) t * A k t := mul_le_mul' le_rfl h
  simp only [remD, hk, ↓reduceIte]
  rw [add_tsub_cancel_of_le hle]

/-- **The mode `0` of `Φ[A]`**, the second identity (12.19) before the subtraction of `X_b`:
`s² e^{-λs} Φ[A]_0 = s² e^{-λs} X_b + 2 𝒯_λ[U_0, 2 d̃ f + D_2 + D_{-2} + N_2 + N_{-2}]`. -/
theorem lemma_12_5_zero {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * Phi (ENNReal.ofReal (2 * √2 * lam)) A 0 s)
      = eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * xb lam s)
        + 2 * Tlam lam (remU lam A 0) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
            + remD lam A 2 t + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t) s := by
  set ε := ENNReal.ofReal (2 * √2 * lam) with hε
  set Z : Fam := scal fun t => ENNReal.ofReal (Zb lam t) with hZ
  set X : Fam := scal fun t => ENNReal.ofReal (Xb lam t) with hX
  set G : Fam := fscale (eexp lam) (remU lam A) with hG
  have hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s := fun s hs => by
    simpa [H0] using hAH 0 s hs
  have hW : FamMeas (remW lam A) := hA.remW
  have hU : FamMeas (remU lam A) := hW.expP
  have hN : FamMeas (remN lam A) := hW.expP2
  have hs2 : ENNReal.ofReal (s ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity [hs.1]
  -- (2): the definition of `Φ` in the mode `0`
  have h2 : ENNReal.ofReal (s ^ 2) * Phi ε A 0 s
      = 2 * calEplus A 0 s + ε * (calE A (0 - 2) s + calE A (0 + 2) s) := by
    rw [Phi, indicator_of_mem hs, mul_comm]
    simp only [Int.cast_zero, zero_sub, neg_sq]
    exact ENNReal.div_mul_cancel hs2 ENNReal.ofReal_ne_top
  -- (3), (4): `ℰ[A] = Z + Z * (e^{λs} U)`
  have h3 : calEplus A 0 s = calEplus X 0 s + fmul Z G 0 s := by
    have e1 := calE_decomp hlam hA hA0 0 s
    have e2 := calE_eq A 0 s
    have e3 := calE_eq X 0 s
    rw [calE_scal_Xb hlam] at e3
    rw [e2, e3, add_assoc] at e1
    exact (ENNReal.add_right_inj (sFam_ne_top 0 s)).mp e1
  have h4 : ∀ j : ℤ, j ≠ 0 → calE A j s = fmul Z G j s := by
    intro j hj
    rw [calE_decomp hlam hA hA0 j s]
    simp [hZ, hG, scal, hj]
  -- (5): the second identity (12.9)
  have h5 := identity_12_9_b hlam hs
  -- (6)
  have h6 : ENNReal.ofReal (s ^ 2) * Phi ε A 0 s + ENNReal.ofReal (4 * lam ^ 2) * fmul Z Z 0 s
      = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (Xb lam s) + 2 * fmul Z G 0 s
        + ε * (fmul Z G (-2) s + fmul Z G 2 s) := by
    rw [h2, h3, h4 (0 - 2) (by norm_num), h4 (0 + 2) (by norm_num), h5]
    simp only [zero_sub, zero_add]
    ring
  -- (7): multiplication by `e^{-λs}`
  have hZZ : eexp (-lam) s * (ENNReal.ofReal (4 * lam ^ 2) * fmul Z Z 0 s)
      = 4 * econv (eF lam) (eF lam) s := by
    have hm : FamMeas Z := famMeas_scal (measurable_ofReal_Zb lam)
    have ha := congrFun (congrFun (fscale_eexp_fmul (-lam) Z Z) 0) s
    simp only [fscale] at ha
    have hcut : fscale (eexp (-lam)) Z 0 = cut (eFl lam) := by
      funext t
      exact eexp_mul_scal_Zb hlam t
    have hmode : ∀ k, k ≠ 0 → ∀ t, fscale (eexp (-lam)) Z k t = 0 := fun k hk t => by
      simp [fscale, hZ, scal, hk]
    rw [mul_left_comm, ha, fmul_mode_zero_left hmode, hcut, econv_cut_left]
    rw [econv_congr_on (g' := eFl lam) (fun t ht => cut_of_mem _ ht)]
    rw [show (4 : ℝ) * lam ^ 2 = 4 * (lam * lam) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_ofNat, mul_assoc, mul_assoc,
      ofReal_lam_mul_econv_eFl hlam, econv_comm, ← ofReal_lam_mul_econv_eFl hlam, econv_comm]
  have hεG : ∀ j : ℤ, eexp (-lam) s * (ε * fmul Z G j s)
      = ENNReal.ofReal (2 * √2) * econv (eF lam) (remU lam A j) s := by
    intro j
    rw [mul_left_comm, eexp_fmul_Zb hlam, hε, ofReal_two_sqrt_two_mul lam,
      ofReal_lam_mul_econv_eFl hlam]
  have h7 : eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * Phi ε A 0 s)
        + 4 * econv (eF lam) (eF lam) s
      = eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * xb lam s)
        + 2 * econv (eFl lam) (remU lam A 0) s
        + ENNReal.ofReal (2 * √2) * econv (eF lam) (remU lam A (-2)) s
        + ENNReal.ofReal (2 * √2) * econv (eF lam) (remU lam A 2) s := by
    have e := congrArg (fun x => eexp (-lam) s * x) h6
    simp only [mul_add] at e
    rw [hZZ, mul_left_comm (eexp (-lam) s) 2, eexp_fmul_Zb hlam, hεG (-2), hεG 2] at e
    rw [e, show xb lam s = ENNReal.ofReal (Xb lam s) from cut_of_mem _ hs]
    ring
  -- (8), (9): the explicit parts of the modes `±2`
  have hU2 : ∀ k : ℤ, k ≠ 0 → econv (eF lam) (remU lam A k) s
      = econv (eF lam) (ellf lam k) s
        + econv (eF lam) (fun t => remD lam A k t + remN lam A k t) s := by
    intro k hk
    rw [← econv_add_right (measurable_eF lam) (measurable_ellf lam k)]
    refine econv_congr_on (fun t ht => ?_) s
    rw [remU_eq, remW_two hAH hk ht, add_assoc]
  have h9 : ENNReal.ofReal (2 * √2) * econv (eF lam) (ellf lam (-2)) s
        + ENNReal.ofReal (2 * √2) * econv (eF lam) (ellf lam 2) s
      = 4 * econv (eF lam) (eF lam) s
        + econv (eF lam) (fun t => ENNReal.ofReal (4 * √2 * dtil t * fF lam t)) s := by
    rw [← mul_add, ← econv_add_right (measurable_eF lam) (measurable_ellf lam (-2))]
    have hm2 : Measurable fun t => ellf lam (-2) t + ellf lam 2 t :=
      (measurable_ellf lam (-2)).add (measurable_ellf lam 2)
    rw [← econv_const_mul_right _ (measurable_eF lam) hm2]
    rw [show (4 : ℝ≥0∞) * econv (eF lam) (eF lam) s
        = econv (eF lam) (fun t => 4 * eF lam t) s from
      (econv_const_mul_right _ (measurable_eF lam) (measurable_eF lam) s).symm]
    rw [← econv_add_right (measurable_eF lam) ((measurable_eF lam).const_mul 4)]
    refine econv_congr_on (fun t ht => ?_) s
    have hf := fF_nonneg hlam.le ht.1.le
    have hd := dtil_nonneg ht
    have hlP : 0 ≤ ellP t := by unfold ellP; positivity
    have hlM : 0 ≤ ellM t := by unfold ellM; positivity
    simp only [ellf, show (-2 : ℤ) ≠ 2 by norm_num, ↓reduceIte, eF]
    rw [← ENNReal.ofReal_add (mul_nonneg hlM hf) (mul_nonneg hlP hf),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [dtil]
    linear_combination (2 * fF lam t) * hsq
  -- (10): cancellation of `4 f * f`
  have hfin : 4 * econv (eF lam) (eF lam) s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (econv_eF_eF_ne_top lam s)
  have h10 : eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * Phi ε A 0 s)
        + 4 * econv (eF lam) (eF lam) s
      = eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * xb lam s)
        + 2 * Tlam lam (remU lam A 0) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
            + remD lam A 2 t + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t) s
        + 4 * econv (eF lam) (eF lam) s := by
    rw [h7, hU2 (-2) (by norm_num), hU2 2 (by norm_num), mul_add, mul_add]
    have hT : 2 * Tlam lam (remU lam A 0) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
            + remD lam A 2 t + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t) s
        = 2 * econv (eFl lam) (remU lam A 0) s
          + econv (eF lam) (fun t => ENNReal.ofReal (4 * √2 * dtil t * fF lam t)) s
          + ENNReal.ofReal (2 * √2)
            * econv (eF lam) (fun t => remD lam A (-2) t + remN lam A (-2) t) s
          + ENNReal.ofReal (2 * √2)
            * econv (eF lam) (fun t => remD lam A 2 t + remN lam A 2 t) s := by
      have hD : FamMeas (remD lam A) := by
        intro k
        unfold remD
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]
          exact measurable_const
        · simp only [hk, ↓reduceIte]
          exact (hW k).sub (measurable_ellf lam k)
      have hdf : Measurable fun t => ENNReal.ofReal (2 * dtil t * fF lam t) :=
        ENNReal.measurable_ofReal.comp (by unfold dtil ellP ellM fF; fun_prop)
      rw [Tlam]
      have e1 : econv (eF lam) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
            + remD lam A 2 t + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t) s
          = econv (eF lam) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)) s
            + econv (eF lam) (fun t => remD lam A (-2) t + remN lam A (-2) t) s
            + econv (eF lam) (fun t => remD lam A 2 t + remN lam A 2 t) s := by
        have hfun : (fun t => ENNReal.ofReal (2 * dtil t * fF lam t) + remD lam A 2 t
            + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t)
            = fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
              + ((remD lam A (-2) t + remN lam A (-2) t) + (remD lam A 2 t + remN lam A 2 t)) := by
          funext t
          ring
        have hm1 : Measurable fun t => remD lam A (-2) t + remN lam A (-2) t :=
          (hD (-2)).add (hN (-2))
        rw [hfun, econv_add_right (measurable_eF lam) hdf, econv_add_right (measurable_eF lam) hm1,
          add_assoc]
      rw [e1]
      have e2 : ENNReal.ofReal (2 * √2)
          * econv (eF lam) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)) s
          = econv (eF lam) (fun t => ENNReal.ofReal (4 * √2 * dtil t * fF lam t)) s := by
        rw [← econv_const_mul_right _ (measurable_eF lam) hdf]
        refine econv_congr_on (fun t ht => ?_) s
        have hf := fF_nonneg hlam.le ht.1.le
        have hd := dtil_nonneg ht
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [← e2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ring
    rw [hT]
    calc _ = eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * xb lam s)
            + 2 * econv (eFl lam) (remU lam A 0) s
            + (ENNReal.ofReal (2 * √2) * econv (eF lam) (ellf lam (-2)) s
              + ENNReal.ofReal (2 * √2) * econv (eF lam) (ellf lam 2) s)
            + ENNReal.ofReal (2 * √2)
              * econv (eF lam) (fun t => remD lam A (-2) t + remN lam A (-2) t) s
            + ENNReal.ofReal (2 * √2)
              * econv (eF lam) (fun t => remD lam A 2 t + remN lam A 2 t) s := by ring
      _ = _ := by
        rw [h9]
        ring
  rw [ENNReal.add_left_inj hfin] at h10
  exact h10

/-- `s² S' = 2 𝒯_λ[U_0, 2 d̃ f + D_2 + D_{-2} + N_2 + N_{-2}]`: the second identity (12.19). -/
theorem lemma_12_5_S {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (s ^ 2) * remS lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) s
      = 2 * Tlam lam (remU lam A 0) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
          + remD lam A 2 t + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t) s := by
  have h := lemma_12_5_zero hlam hA hAH hs
  have hfin : eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * xb lam s) ≠ ∞ :=
    ENNReal.mul_ne_top (eexp_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (xb_ne_top _ _))
  simp only [remS, remW, ↓reduceIte]
  rw [mul_left_comm, ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.mul_sub (fun _ _ => eexp_ne_top _ _), h, ENNReal.add_sub_cancel_left hfin]

/-- `Φ[A] ≥ H^{(0)}` on `(0, 1]`. -/
theorem lemma_12_5_ge {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s) (k : ℤ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : H0 lam k s ≤ Phi (ENNReal.ofReal (2 * √2 * lam)) A k s := by
  have hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s := fun s hs => by
    simpa [H0] using hAH 0 s hs
  by_cases hk0 : k = 0
  · subst hk0
    have h := lemma_12_5_zero hlam hA hAH hs
    have h1 : eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * xb lam s)
        ≤ eexp (-lam) s * (ENNReal.ofReal (s ^ 2) * Phi (ENNReal.ofReal (2 * √2 * lam)) A 0 s) := by
      rw [h]
      exact le_self_add
    have hs2 : ENNReal.ofReal (s ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity [hs.1]
    have h2 := (ENNReal.mul_le_mul_iff_right (eexp_ne_zero _ _) (eexp_ne_top _ _)).mp h1
    have h3 := (ENNReal.mul_le_mul_iff_right hs2 ENNReal.ofReal_ne_top).mp h2
    simpa [H0] using h3
  · by_cases hk : Even k
    · have h := lemma_12_5_modes hlam hA hA0 hk hk0 hs
      have h1 : ellf lam k s ≤ eexp (-lam) s * Phi (ENNReal.ofReal (2 * √2 * lam)) A k s := by
        rw [h]
        exact le_self_add
      simp only [H0, hk0, ↓reduceIte, cut_of_mem _ hs]
      calc eexp lam s * ellf lam k s
          ≤ eexp lam s * (eexp (-lam) s * Phi (ENNReal.ofReal (2 * √2 * lam)) A k s) :=
            mul_le_mul' le_rfl h1
        _ = Phi (ENNReal.ofReal (2 * √2 * lam)) A k s := by
            rw [← mul_assoc, eexp_mul_eexp, add_neg_cancel, eexp_zero, one_mul]
    · have h2 : k ≠ 2 := fun h => hk (by rw [h]; exact even_two)
      have h3 : k ≠ -2 := fun h => hk (by rw [h]; exact even_neg.mpr even_two)
      simp [H0, hk0, ellf, h2, h3, cut]

/-- **Lemma 12.5.** Let `A ≥ H^{(0)}` on `(0, 1]` be a measurable family and `A' = Φ[A]`. Then
(12.18) holds, `A' ≥ H^{(0)}`, and the remainders `D'`, `S'` of `A'` are given by (12.19). -/
theorem lemma_12_5 {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s) :
    (∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal lam * eexp (-lam) s * calE A k s
        = (if k = 0 then eF lam s else 0) + econv (eF lam) (remU lam A k) s)
      ∧ (∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ Phi (ENNReal.ofReal (2 * √2 * lam)) A k s)
      ∧ (∀ k : ℤ, Even k → k ≠ 0 → ∀ s ∈ Ioc (0 : ℝ) 1,
          remD lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) k s
            = ENNReal.ofReal (2 / ((k : ℝ) - s) ^ 2)
              * Tlam lam (remU lam A k) (fun t => remU lam A (k - 2) t + remU lam A (k + 2) t) s)
      ∧ (∀ s ∈ Ioc (0 : ℝ) 1,
          ENNReal.ofReal (s ^ 2) * remS lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) s
            = 2 * Tlam lam (remU lam A 0) (fun t => ENNReal.ofReal (2 * dtil t * fF lam t)
              + remD lam A 2 t + remD lam A (-2) t + remN lam A 2 t + remN lam A (-2) t) s) := by
  have hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s := fun s hs => by
    simpa [H0] using hAH 0 s hs
  exact ⟨fun k s hs => lemma_12_5_C8 hlam hA hA0 k hs, fun k s hs => lemma_12_5_ge hlam hA hAH k hs,
    fun k hk hk0 s hs => lemma_12_5_D hlam hA hA0 hk hk0 hs,
    fun s hs => lemma_12_5_S hlam hA hAH hs⟩

end Separatrix.Borel
