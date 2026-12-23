module

public import Separatrix.Borel.Lemma125
public import Separatrix.Certificate.Defs

/-!
# Lemmas 12.7 and 12.8: the uniformity in `λ` and the sums over classes

* `eLam`: `e_λ(s) = e^{-2λs}`. `lemma_12_7_eq`: the identity (12.20) written without the
  subtraction, `𝒯_λ[X, V] + (√2/2) e_λ * V = (√2/2) 1 * V + e_λ * (1 * X)`; `lemma_12_7`: its
  consequence `𝒯_λ[X, V] ≤ (√2/2) 1 * V` when `1 * X ≤ (√2/2) V` on `(0, 1]`.
* `class_bound`: `2/(k - s)² ≤ K_i(s)` for the nonzero frequencies `k` of the class `i`
  (the remark after (12.21)); `K_i` and `k_i` are `Certificate.K`, `Certificate.kfreq`.
* `lemma_12_8`: the three inequalities (12.22).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal
open Fin.CommRing

/-! ## Lemma 12.7 -/

/-- `e_λ(s) = e^{-2λs}` (Lemma 12.7). -/
def eLam (lam s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * lam * s))

theorem measurable_eLam (lam : ℝ) : Measurable (eLam lam) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

/-- `f/λ = 1 * e_λ` on `(0, 1]`. -/
theorem econv_one_eLam {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    econv (fun _ => 1) (eLam lam) s = eFl lam s := by
  rw [econv_of_mem _ _ hs]
  simp only [one_mul, eLam]
  have hint : IntegrableOn (fun t => Real.exp (-2 * lam * (s - t))) (Ioo 0 s) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun t => by
    simp only [Pi.zero_apply]; positivity)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
  have hderiv : ∀ t ∈ uIcc 0 s, HasDerivAt (fun t => Real.exp (-2 * lam * (s - t)) / (2 * lam))
      (Real.exp (-2 * lam * (s - t))) t := by
    intro t _
    have h := ((((hasDerivAt_id t).const_sub s).const_mul (-2 * lam)).exp).div_const (2 * lam)
    simp only [id] at h
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  rw [eFl, fF]
  congr 1
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  field_simp

theorem econv_congr_on_left {f f' g : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ioc (0 : ℝ) 1, f t = f' t) (s : ℝ) :
    econv f g s = econv f' g s :=
  le_antisymm (econv_mono_on (fun t ht => (h t ht).le) (fun _ _ => le_rfl) s)
    (econv_mono_on (fun t ht => (h t ht).ge) (fun _ _ => le_rfl) s)

/-- **Lemma 12.7**, the identity (12.20) in the form without subtraction:
`𝒯_λ[X, V] + (√2/2) e_λ * V = (√2/2) 1 * V + e_λ * (1 * X)`. -/
theorem lemma_12_7_eq {lam : ℝ} (hlam : 0 < lam) {X V : ℝ → ℝ≥0∞} (hX : Measurable X)
    (hV : Measurable V) (s : ℝ) :
    Tlam lam X V s + ENNReal.ofReal (√2 / 2) * econv (eLam lam) V s
      = ENNReal.ofReal (√2 / 2) * econv (fun _ => 1) V s
        + econv (eLam lam) (econv (fun _ => 1) X) s := by
  have h1 : econv (eFl lam) X s = econv (eLam lam) (econv (fun _ => 1) X) s := by
    rw [econv_congr_on_left (f' := econv (fun _ => 1) (eLam lam))
      (fun t ht => (econv_one_eLam hlam ht).symm) s, econv_comm (fun _ => 1) (eLam lam),
      econv_assoc (measurable_eLam lam) measurable_const hX]
  have h2 : ENNReal.ofReal √2 * econv (eF lam) V s
        + ENNReal.ofReal (√2 / 2) * econv (eLam lam) V s
      = ENNReal.ofReal (√2 / 2) * econv (fun _ => 1) V s := by
    rw [← econv_const_mul_left _ (measurable_eF lam) hV,
      ← econv_const_mul_left _ (measurable_eLam lam) hV, econv_comm, econv_comm _ V,
      ← econv_add_right hV ((measurable_eF lam).const_mul _), econv_comm,
      ← econv_const_mul_left _ measurable_const hV]
    refine econv_congr_on_left (fun t ht => ?_) s
    have hf := fF_nonneg hlam.le ht.1.le
    simp only [eF, eLam, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), fF]
    congr 1
    ring
  rw [Tlam, h1, add_assoc, h2]
  ring

/-- **Lemma 12.7**: if `X, V ≥ 0` and `1 * X ≤ (√2/2) V` on `(0, 1]`, then
`𝒯_λ[X, V] ≤ (√2/2) 1 * V`. The finiteness of `e_λ * V` replaces the convention of the paper
that the functions are real-valued. -/
theorem lemma_12_7 {lam : ℝ} (hlam : 0 < lam) {X V : ℝ → ℝ≥0∞} (hX : Measurable X)
    (hV : Measurable V)
    (hXV : ∀ t ∈ Ioc (0 : ℝ) 1, econv (fun _ => 1) X t ≤ ENNReal.ofReal (√2 / 2) * V t) {s : ℝ}
    (hfin : econv (eLam lam) V s ≠ ∞) :
    Tlam lam X V s ≤ ENNReal.ofReal (√2 / 2) * econv (fun _ => 1) V s := by
  have h := lemma_12_7_eq hlam hX hV s
  have h3 : econv (eLam lam) (econv (fun _ => 1) X) s
      ≤ ENNReal.ofReal (√2 / 2) * econv (eLam lam) V s := by
    rw [← econv_const_mul_right _ (measurable_eLam lam) hV]
    exact econv_mono_on (fun _ _ => le_rfl) hXV s
  have hfin' : ENNReal.ofReal (√2 / 2) * econv (eLam lam) V s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine (ENNReal.add_le_add_iff_right hfin').mp ?_
  rw [h]
  exact add_le_add le_rfl h3

/-! ## The constants `K_i` -/

/-- **The remark after (12.21)**: `2/(k - s)² ≤ K_i(s)` for every frequency `k = 2m ≠ 0` of the
class `i` and `s ∈ (0, 1]`. -/
theorem class_bound {m : ℤ} {i : Fin 6} (hm : ((m : ℤ) : Fin 6) = i) (hm0 : m ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((Certificate.kfreq i : ℝ) - s) ^ 2 ≤ (((2 * m : ℤ) : ℝ) - s) ^ 2 := by
  have hval := congrArg Fin.val hm
  simp only [Fin.val_intCast] at hval
  have h6 : (0 : ℤ) ≤ m % 6 := Int.emod_nonneg m (by norm_num)
  have h6' : m % 6 < 6 := Int.emod_lt_of_pos m (by norm_num)
  have hr : m % 6 = ((i : ℕ) : ℤ) := by omega
  have hq : m = 6 * (m / 6) + m % 6 := by omega
  set q := m / 6 with hqdef
  have hs1 := hs.1
  have hs2 := hs.2
  push_cast
  fin_cases i
  all_goals
    simp only [Certificate.kfreq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hr ⊢
    have hm' : (m : ℝ) = 6 * q + ((m % 6 : ℤ) : ℝ) := by exact_mod_cast hq
    rw [hr] at hm'
    push_cast at hm' ⊢
    rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      nlinarith
    · simp only [hq0, Int.cast_zero, mul_zero, zero_add] at hm'
      first
        | (rw [hm']; nlinarith)
        | (exfalso; apply hm0; omega)
    · have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith

/-! ## Lemma 12.8 -/

theorem cind_succ (m : ℤ) (i : Fin 6) : cind (m + 1) i = cind m (i - 1) := by
  simp only [cind, Int.cast_add, Int.cast_one, eq_sub_iff_add_eq]

theorem cind_pred (m : ℤ) (i : Fin 6) : cind (m - 1) i = cind m (i + 1) := by
  simp only [cind, Int.cast_sub, Int.cast_one, sub_eq_iff_eq_add]

theorem cls_shift_neg (A : Fam) (i : Fin 6) (s : ℝ) :
    ∑' m : ℤ, cind m i * A (2 * m - 2) s = cls A (i - 1) s := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  simp only [Equiv.coe_addRight, cind_succ, cls]
  congr 1
  funext m
  congr 2
  ring

theorem cls_shift_pos (A : Fam) (i : Fin 6) (s : ℝ) :
    ∑' m : ℤ, cind m i * A (2 * m + 2) s = cls A (i + 1) s := by
  rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
  simp only [Equiv.subRight_apply, cind_pred, cls]
  congr 1
  funext m
  congr 2
  ring

theorem Tlam_tsum (lam : ℝ) {X V : ℤ → ℝ → ℝ≥0∞} (hX : ∀ m, Measurable (X m))
    (hV : ∀ m, Measurable (V m)) (c : ℤ → ℝ≥0∞) (s : ℝ) :
    ∑' m, c m * Tlam lam (X m) (V m) s
      = Tlam lam (fun t => ∑' m, c m * X m t) (fun t => ∑' m, c m * V m t) s := by
  simp only [Tlam]
  rw [econv_tsum_right (measurable_eFl lam) (fun m => (hX m).const_mul (c m)),
    econv_tsum_right (measurable_eF lam) (fun m => (hV m).const_mul (c m)),
    ← ENNReal.tsum_mul_left, ← tsum_add]
  congr 1
  funext m
  rw [econv_const_mul_right _ (measurable_eFl lam) (hX m),
    econv_const_mul_right _ (measurable_eF lam) (hV m)]
  ring

theorem cind_one (i : Fin 6) : cind 1 i = if i = 1 then 1 else 0 := by
  simp only [cind, Int.cast_one]
  by_cases h : i = 1
  · simp [h]
  · simp [h, Ne.symm h]

theorem cind_neg_one (i : Fin 6) : cind (-1) i = if i = 5 then 1 else 0 := by
  have e : ((-1 : ℤ) : Fin 6) = 5 := by decide
  simp only [cind, e]
  by_cases h : i = 5
  · simp [h]
  · simp [h, Ne.symm h]

theorem cind_zero (i : Fin 6) : cind 0 i = if i = 0 then 1 else 0 := by
  simp only [cind, Int.cast_zero]
  by_cases h : i = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem FamMeas.remD {lam : ℝ} {A : Fam} (hA : FamMeas A) : FamMeas (remD lam A) := by
  intro k
  unfold Separatrix.Borel.remD
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    exact measurable_const
  · simp only [hk, ↓reduceIte]
    exact (hA.remW k).sub (measurable_ellf lam k)

/-- **Lemma 12.8**: the inequalities (12.22) for a measurable family `A ≥ H^{(0)}` and
`A' = Φ[A]`. Here `U_{⟨i⟩}`, `N_{⟨i⟩}` are the sums over classes of `U`, `N`; by `cls_expP` they
are `exp_* W_{⟨·⟩} - δ` and `U_{⟨·⟩} - W_{⟨·⟩}`, as in the paper. -/
theorem lemma_12_8 {lam : ℝ} (hlam : 0 < lam) {A : Fam} (hA : FamMeas A)
    (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (i : Fin 6) :
    cls (remW lam A) i s
        ≤ (if i = 1 then ENNReal.ofReal (√2 / (2 - s) ^ 2) else 0)
          + (if i = 5 then ENNReal.ofReal (√2 / (2 + s) ^ 2) else 0)
          + cls (remD lam A) i s + (if i = 0 then remS lam A s else 0)
      ∧ cls (remD lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A)) i s
        ≤ ENNReal.ofReal (Certificate.K i s) * Tlam lam (cls (remU lam A) i)
            (fun t => cls (remU lam A) (i - 1) t + cls (remU lam A) (i + 1) t) s
      ∧ ENNReal.ofReal (s ^ 2) * remS lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) s
        ≤ 2 * Tlam lam (cls (remU lam A) 0) (fun t => ENNReal.ofReal (dtil t)
            + cls (remD lam A) 1 t + cls (remD lam A) 5 t + cls (remN lam A) 1 t
            + cls (remN lam A) 5 t) s := by
  have hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ A 0 s := fun s hs => by
    simpa [H0] using hAH 0 s hs
  have hU : FamMeas (remU lam A) := hA.remW.expP
  refine ⟨?_, ?_, ?_⟩
  · -- the first line
    have h1 : cls (remW lam A) i s ≤ ∑' m : ℤ, cind m i * (remD lam A (2 * m) s
        + (if 2 * m = 0 then remS lam A s else 0) + ellf lam (2 * m) s) :=
      tsum_le_tsum fun m => mul_le_mul' le_rfl (remW_le lam A (2 * m) s)
    have hsum : ∑' m : ℤ, cind m i * (remD lam A (2 * m) s
        + (if 2 * m = 0 then remS lam A s else 0) + ellf lam (2 * m) s)
        = cls (remD lam A) i s + (if i = 0 then remS lam A s else 0)
          + (cind 1 i * ellf lam 2 s + cind (-1) i * ellf lam (-2) s) := by
      simp only [mul_add]
      rw [tsum_add, tsum_add]
      congr 1
      · congr 1
        rw [tsum_eq_single 0]
        · simp [cind_zero]
        · intro m hm
          have : 2 * m ≠ 0 := by omega
          simp [this]
      · rw [tsum_eq_sum (s := {1, -1})]
        · rw [Finset.sum_pair (by norm_num)]
          norm_num
        · intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have h2 : 2 * m ≠ 2 := by omega
          have h3 : 2 * m ≠ -2 := by omega
          simp [ellf, h2, h3]
    have hf := fF_le_half lam s
    have hf0 := fF_nonneg hlam.le hs.1.le
    have hP : ellf lam 2 s ≤ ENNReal.ofReal (√2 / (2 - s) ^ 2) := by
      simp only [ellf, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ellP]
      have hpos := two_sub_sq_pos hs
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
      nlinarith [Real.sqrt_nonneg 2]
    have hM : ellf lam (-2) s ≤ ENNReal.ofReal (√2 / (2 + s) ^ 2) := by
      simp only [ellf, show (-2 : ℤ) ≠ 2 by norm_num, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ellM]
      have hpos := two_add_sq_pos hs
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
      nlinarith [Real.sqrt_nonneg 2]
    have hle : cind 1 i * ellf lam 2 s + cind (-1) i * ellf lam (-2) s
        ≤ (if i = 1 then ENNReal.ofReal (√2 / (2 - s) ^ 2) else 0)
          + (if i = 5 then ENNReal.ofReal (√2 / (2 + s) ^ 2) else 0) := by
      rw [cind_one, cind_neg_one]
      refine add_le_add ?_ ?_
      · split_ifs <;> simp [hP]
      · split_ifs <;> simp [hM]
    calc cls (remW lam A) i s ≤ _ := h1
      _ = _ := hsum
      _ ≤ cls (remD lam A) i s + (if i = 0 then remS lam A s else 0)
          + ((if i = 1 then ENNReal.ofReal (√2 / (2 - s) ^ 2) else 0)
            + (if i = 5 then ENNReal.ofReal (√2 / (2 + s) ^ 2) else 0)) := add_le_add le_rfl hle
      _ = _ := by ring
  · -- the second line
    have hterm : ∀ m : ℤ, cind m i * remD lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) (2 * m) s
        ≤ ENNReal.ofReal (Certificate.K i s) * (cind m i * Tlam lam (remU lam A (2 * m))
            (fun t => remU lam A (2 * m - 2) t + remU lam A (2 * m + 2) t) s) := by
      intro m
      by_cases hc : ((m : ℤ) : Fin 6) = i
      · by_cases hm0 : m = 0
        · subst hm0
          simp [remD]
        · rw [lemma_12_5_D hlam hA hA0 ⟨m, by ring⟩ (by omega) hs]
          simp only [cind, hc, ↓reduceIte, one_mul]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hb := class_bound hc hm0 hs
          have hk : 0 < ((Certificate.kfreq i : ℝ) - s) ^ 2 := by
            fin_cases i <;> simp [Certificate.kfreq] <;> nlinarith [hs.1, hs.2]
          rw [Certificate.K]
          push_cast at hb ⊢
          exact div_le_div_of_nonneg_left (by norm_num) hk hb
      · simp [cind, hc]
    calc cls (remD lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A)) i s
        ≤ ∑' m : ℤ, ENNReal.ofReal (Certificate.K i s) * (cind m i * Tlam lam (remU lam A (2 * m))
            (fun t => remU lam A (2 * m - 2) t + remU lam A (2 * m + 2) t) s) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (Certificate.K i s) * Tlam lam (cls (remU lam A) i)
            (fun t => cls (remU lam A) (i - 1) t + cls (remU lam A) (i + 1) t) s := by
          have hVm : ∀ m : ℤ,
              Measurable fun t => remU lam A (2 * m - 2) t + remU lam A (2 * m + 2) t :=
            fun m => (hU _).add (hU _)
          rw [ENNReal.tsum_mul_left, Tlam_tsum lam (fun m => hU (2 * m)) hVm (fun m => cind m i)]
          congr 1
          congr 1
          funext t
          simp only [mul_add]
          rw [tsum_add, cls_shift_neg, cls_shift_pos]
  · -- the third line
    rw [lemma_12_5_S hlam hA hAH hs]
    refine mul_le_mul' le_rfl (Tlam_mono_on lam (fun t _ => ?_) (fun t ht => ?_) s)
    · have h := le_cls (remU lam A) 0 t
      simpa using h
    · have hf := fF_le_half lam t
      have hf0 := fF_nonneg hlam.le ht.1.le
      have hd := dtil_nonneg ht
      have h1 : ENNReal.ofReal (2 * dtil t * fF lam t) ≤ ENNReal.ofReal (dtil t) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      have h2 : remD lam A 2 t ≤ cls (remD lam A) 1 t := by
        have h := le_cls (remD lam A) 1 t
        simpa using h
      have h3 : remD lam A (-2) t ≤ cls (remD lam A) 5 t := by
        have h := le_cls (remD lam A) (-1) t
        have e : ((-1 : ℤ) : Fin 6) = 5 := by decide
        rw [e] at h
        simpa using h
      have h4 : remN lam A 2 t ≤ cls (remN lam A) 1 t := by
        have h := le_cls (remN lam A) 1 t
        simpa using h
      have h5 : remN lam A (-2) t ≤ cls (remN lam A) 5 t := by
        have h := le_cls (remN lam A) (-1) t
        have e : ((-1 : ℤ) : Fin 6) = 5 := by decide
        rw [e] at h
        simpa using h
      exact add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5

end Separatrix.Borel
