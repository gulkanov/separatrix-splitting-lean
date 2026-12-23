module

public import Separatrix.Borel.Lemma127

/-!
# Proposition 12.9: the comparison theorem

* Auxiliary facts: the families `H^{(0)}`, `Φ[A]`, `H` have no odd modes; the remainders of
  `H^{(0)}` vanish; the remainders depend monotonically and continuously (from below) on the family.
* `N_le`: the bound `N_{⟨i⟩} ≤ N̄_i` from the second condition (I). The paper writes
  `N = Σ_{m ≥ 1} 𝖪^m W` (a Volterra operator with bounded kernel). Here the partial sums of the
  series `N = Σ_{r ≥ 2} W^{*r}/r!` are bounded by induction on the number of terms, using (12.15).
* `P129Hyp`: the hypotheses of Proposition 12.9 for functions with values in `[0, +∞]`.
* `prop_12_9`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set Filter Topology
open scoped ENNReal
open Fin.CommRing

/-! ## Families without odd modes -/

theorem not_even_ne {k : ℤ} (hk : ¬Even k) : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ -2 :=
  ⟨fun h => hk (h ▸ ⟨0, rfl⟩), fun h => hk (h ▸ even_two),
    fun h => hk (h ▸ even_neg.mpr even_two)⟩

theorem evenFam_H0 (lam : ℝ) : EvenFam (H0 lam) := by
  intro k hk s
  obtain ⟨h0, h2, h3⟩ := not_even_ne hk
  simp [H0, h0, ellf, h2, h3, cut]

theorem famMeas_H0 (lam : ℝ) : FamMeas (H0 lam) := by
  intro k
  by_cases hk : k = 0
  · have h : H0 lam k = xb lam := by
      funext t
      simp [H0, hk]
    rw [h]
    exact measurable_xb lam
  · have h : H0 lam k = cut fun t => eexp lam t * ellf lam k t := by
      funext t
      simp [H0, hk]
    rw [h]
    exact ((measurable_eexp lam).mul (measurable_ellf lam k)).indicator measurableSet_Ioc

theorem EvenFam.sPow {A : Fam} (hA : EvenFam A) (r : ℕ) : EvenFam (Separatrix.Borel.sPow A r) := by
  induction r with
  | zero =>
    intro k hk s
    simp [Separatrix.Borel.sPow, sFam, (not_even_ne hk).1]
  | succ r ih => exact ih.fmul hA

theorem EvenFam.calE {A : Fam} (hA : EvenFam A) : EvenFam (Separatrix.Borel.calE A) := by
  intro k hk s
  simp only [Separatrix.Borel.calE, hA.sPow _ k hk s, mul_zero, tsum_zero]

theorem EvenFam.calEplus {A : Fam} (hA : EvenFam A) : EvenFam (Separatrix.Borel.calEplus A) := by
  intro k hk s
  simp only [Separatrix.Borel.calEplus, hA.sPow _ k hk s, mul_zero, tsum_zero]

theorem EvenFam.Phi (ε : ℝ≥0∞) {A : Fam} (hA : EvenFam A) :
    EvenFam (Separatrix.Borel.Phi ε A) := by
  intro k hk s
  have h1 : ¬Even (k - 2) := fun h => hk (by simpa using h.add even_two)
  have h2 : ¬Even (k + 2) := fun h => hk (by simpa using h.sub even_two)
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [Separatrix.Borel.Phi, indicator_of_mem hs, hA.calEplus k hk s,
      hA.calE _ h1 s, hA.calE _ h2 s, mul_zero, add_zero, ENNReal.zero_div]
  · simp only [Separatrix.Borel.Phi, indicator_of_notMem hs]

theorem evenFam_Hsum (ε : ℝ≥0∞) : EvenFam (Hsum ε) := by
  intro k hk s
  rw [Hsum_eq_ev]
  simp only [ev, gr_eq_zero_of_EvenZ (evenZ_HZ _) _ hk, mul_zero, tsum_zero]

theorem famMeas_Hsum (ε : ℝ≥0∞) : FamMeas (Hsum ε) := by
  rw [Hsum_eq_ev]
  exact famMeas_ev ε (gMeas_gr _)

theorem EvenFam.remW {lam : ℝ} {A : Fam} (hA : EvenFam A) :
    EvenFam (Separatrix.Borel.remW lam A) := by
  intro k hk s
  simp [Separatrix.Borel.remW, hA k hk s, (not_even_ne hk).1]

/-! ## The remainders of `H^{(0)}`; monotonicity and limits -/

theorem remS_H0 (lam : ℝ) (s : ℝ) : remS lam (H0 lam) s = 0 := by
  simp [remS, remW, H0]

theorem remD_H0 (lam : ℝ) (k : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    remD lam (H0 lam) k s = 0 := by
  by_cases hk : k = 0
  · simp [remD, hk]
  · simp only [remD, remW, H0, hk, ↓reduceIte, tsub_zero, cut_of_mem _ hs, ← mul_assoc,
      eexp_mul_eexp, neg_add_cancel, eexp_zero, one_mul, tsub_self]

theorem remW_mono_on {lam : ℝ} {A A' : Fam} (h : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, A k t ≤ A' k t)
    (k : ℤ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : remW lam A k t ≤ remW lam A' k t :=
  mul_le_mul' le_rfl (tsub_le_tsub_right (h k t ht) _)

theorem remD_mono_on {lam : ℝ} {A A' : Fam} (h : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, A k t ≤ A' k t)
    (k : ℤ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : remD lam A k t ≤ remD lam A' k t := by
  unfold remD
  split_ifs
  · exact le_rfl
  · exact tsub_le_tsub_right (remW_mono_on h k ht) _

theorem remW_iSup {lam : ℝ} {A : ℕ → Fam} {B : Fam} (h : ∀ k t, B k t = ⨆ n, A n k t)
    (k : ℤ) (t : ℝ) : remW lam B k t = ⨆ n, remW lam (A n) k t := by
  simp only [remW, h, ENNReal.iSup_sub, ENNReal.mul_iSup]

theorem remD_iSup {lam : ℝ} {A : ℕ → Fam} {B : Fam} (h : ∀ k t, B k t = ⨆ n, A n k t)
    (k : ℤ) (t : ℝ) : remD lam B k t = ⨆ n, remD lam (A n) k t := by
  unfold remD
  split_ifs
  · simp
  · rw [remW_iSup h, ENNReal.iSup_sub]

theorem cls_iSup {X : ℕ → Fam} (hX : ∀ k t, Monotone fun n => X n k t) (i : Fin 6) (s : ℝ) :
    cls (fun k t => ⨆ n, X n k t) i s = ⨆ n, cls (X n) i s := by
  simp only [cls, ENNReal.mul_iSup]
  exact tsum_iSup_of_monotone (f := fun n m => cind m i * X n (2 * m) s)
    fun a b hab m => mul_le_mul' le_rfl (hX _ s hab)

theorem sum_cind_one (m : ℤ) : ∑ i : Fin 6, cind m i = 1 := by
  rw [Finset.sum_eq_single ((m : Fin 6))]
  · simp [cind]
  · intro b _ hb
    simp [cind, Ne.symm hb]
  · simp

/-- For a family without odd modes, the sum over all modes is the sum over the six classes. -/
theorem tsum_eq_sum_cls {A : Fam} (hA : EvenFam A) (s : ℝ) :
    ∑' k, A k s = ∑ i : Fin 6, cls A i s := by
  rw [tsum_even fun k hk => hA k hk s]
  simp only [cls]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  congr 1
  funext m
  rw [← Finset.sum_mul, sum_cind_one, one_mul]

theorem Xb_le {lam : ℝ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Xb lam s ≤ Xb lam 1 := by
  refine hasSum_le (fun m => ?_) (hasSum_Xb lam hs.1.ne') (hasSum_Xb lam one_ne_zero)
  have h1 : s ^ (2 * m + 1) ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have h2 : 0 ≤ lam ^ (2 * (m + 1)) := by
    rw [pow_mul]
    positivity
  have h3 : (0 : ℝ) < ((m : ℝ) + 1) * (2 * m + 1).factorial := by positivity
  rw [one_pow]
  gcongr

/-! ## The bound for `N` -/

theorem fmul_smul_sum_right {ι : Type*} (S : Finset ι) {Y : Fam} (hY : FamMeas Y) {X : ι → Fam}
    (hX : ∀ i, FamMeas (X i)) (c : ι → ℝ≥0∞) (k : ℤ) (s : ℝ) :
    fmul Y (fun k s => ∑ i ∈ S, c i * X i k s) k s = ∑ i ∈ S, c i * fmul Y (X i) k s := by
  rw [fmul_comm, fmul_smul_sum_left S hX c hY]
  simp only [fmul_comm (X _) Y]

/-- The partial sums `Σ_{r = 2}^{R+1} W^{*r}/r!` of `N = exp_* W - δ - W`. -/
def expP2Part (W : Fam) (R : ℕ) : Fam := fun k s =>
  ∑ l ∈ Finset.range R, (((l + 1 + 1).factorial : ℝ≥0∞))⁻¹ * fpow W (l + 1) k s

theorem FamMeas.expP2Part {W : Fam} (hW : FamMeas W) (R : ℕ) : FamMeas (expP2Part W R) :=
  fun k => Finset.measurable_sum _ fun l _ => (hW.fpow (l + 1) k).const_mul _

theorem EvenFam.expP2Part {W : Fam} (hW : EvenFam W) (R : ℕ) : EvenFam (expP2Part W R) := by
  intro k hk s
  simp only [Separatrix.Borel.expP2Part, hW.fpow _ k hk s, mul_zero, Finset.sum_const_zero]

/-- `s Σ_{r=2}^{R+2} W^{*r}/r! = (s W) * (W + Σ_{r=2}^{R+1} W^{*r}/r!)`, from (12.15). -/
theorem sv_expP2Part {W : Fam} (hW : FamMeas W) (R : ℕ) (k : ℤ) (s : ℝ) :
    sv s * expP2Part W (R + 1) k s
      = fmul (fscale sv W) (fun k s => W k s + expP2Part W R k s) k s := by
  have hsum : (fun k s => W k s + expP2Part W R k s) = fun k s =>
      ∑ l ∈ Finset.range (R + 1), (((l + 1).factorial : ℝ≥0∞))⁻¹ * fpow W l k s := by
    funext k s
    rw [Finset.sum_range_succ', expP2Part]
    simp [fpow, add_comm]
  rw [hsum, fmul_smul_sum_right _ (hW.fscale measurable_sv) (fun l => hW.fpow l)]
  simp only [expP2Part, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, sv_fpow hW l k s, ← mul_assoc]
  congr 1
  have h := factorial_succ_inv_mul (l + 1)
  push_cast at h ⊢
  rw [← h]
  ring

theorem cls_add (A B : Fam) (i : Fin 6) (s : ℝ) :
    cls (fun k s => A k s + B k s) i s = cls A i s + cls B i s := by
  simp only [cls, mul_add]
  exact tsum_add

/-- **The bound `N_{⟨i⟩} ≤ N̄_i`**: if `W_{⟨i⟩} ≤ W̄_i` and
`s N̄_i ≥ Σ_h (s W̄_h) * (W̄ + N̄)_{i-h}` on `(0, 1]`, then `N_{⟨i⟩} ≤ N̄_i` there. -/
theorem N_le {W : Fam} (hW : FamMeas W) (hWe : EvenFam W) {Wb Nb : Fin 6 → ℝ → ℝ≥0∞}
    (hWb : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, cls W i t ≤ Wb i t)
    (hI : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∑ h : Fin 6,
      econv (fun t => sv t * Wb h t) (fun t => Wb (i - h) t + Nb (i - h) t) s ≤ sv s * Nb i s)
    (i : Fin 6) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : cls (expP2 W) i s ≤ Nb i s := by
  have hpart : ∀ R, ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (expP2Part W R) i s ≤ Nb i s := by
    intro R
    induction R with
    | zero =>
      intro i s _
      simp [cls, expP2Part]
    | succ R ih =>
      intro i s hs
      have hsv : sv s ≠ 0 := by
        simp only [sv, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hs.1
      have hsv' : sv s ≠ ∞ := ENNReal.ofReal_ne_top
      have hP : FamMeas (expP2Part W R) := hW.expP2Part R
      have key : sv s * cls (expP2Part W (R + 1)) i s
          = cmul (fun h t => sv t * cls W h t)
              (fun h t => cls W h t + cls (expP2Part W R) h t) i s := by
        have h1 : (fun i s => sv s * cls (expP2Part W (R + 1)) i s)
            = cls (fmul (fscale sv W) (fun k s => W k s + expP2Part W R k s)) := by
          rw [← cls_fscale]
          congr 1
          funext k t
          exact sv_expP2Part hW R k t
        have h2 := congrFun (congrFun h1 i) s
        have hWP : FamMeas fun k s => W k s + expP2Part W R k s := fun k => (hW k).add (hP k)
        rw [h2, cls_fmul (hW.fscale measurable_sv) hWP (hWe.fscale sv), cls_fscale]
        congr 1
        funext h t
        exact cls_add W (expP2Part W R) h t
      refine (ENNReal.mul_le_mul_iff_right hsv hsv').mp ?_
      rw [key]
      refine le_trans ?_ (hI i s hs)
      exact Finset.sum_le_sum fun h _ => econv_mono_on
        (fun t ht => mul_le_mul' le_rfl (hWb h t ht))
        (fun t ht => add_le_add (hWb _ t ht) (ih _ t ht)) s
  have hmono : ∀ k t, Monotone fun R => expP2Part W R k t := fun k t a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hab)
  have hsup : cls (expP2 W) i s = ⨆ R, cls (expP2Part W R) i s := by
    rw [← cls_iSup hmono]
    congr 1
    funext k t
    rw [expP2, ENNReal.tsum_eq_iSup_nat]
    rfl
  rw [hsup]
  exact iSup_le fun R => hpart R i s hs

/-! ## The hypotheses of Proposition 12.9 -/

/-- `B̂_i`: `B̂₁`, `B̂₅`, and zero for `i ≠ 1, 5` (Section 12.5). -/
def BhE (B1 B5 : ℝ → ℝ≥0∞) (i : Fin 6) (t : ℝ) : ℝ≥0∞ :=
  if i = 1 then B1 t else if i = 5 then B5 t else 0

/-- `W̄_i = B̂_i + D̄_i + S̄ 1_{i=0}`, formula (12.24). -/
def WbE (B1 B5 : ℝ → ℝ≥0∞) (Db : Fin 6 → ℝ → ℝ≥0∞) (Sb : ℝ → ℝ≥0∞) (i : Fin 6) (t : ℝ) :
    ℝ≥0∞ :=
  BhE B1 B5 i t + Db i t + if i = 0 then Sb t else 0

/-- `Ū_i = W̄_i + N̄_i`, formula (12.24). -/
def UbE (B1 B5 : ℝ → ℝ≥0∞) (Db Nb : Fin 6 → ℝ → ℝ≥0∞) (Sb : ℝ → ℝ≥0∞) (i : Fin 6) (t : ℝ) :
    ℝ≥0∞ :=
  WbE B1 B5 Db Sb i t + Nb i t

/-- `R̄ = D̄₁ + D̄₅ + N̄₁ + N̄₅`, formula (12.24). -/
def RbE (Db Nb : Fin 6 → ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := Db 1 t + Db 5 t + Nb 1 t + Nb 5 t

/-- **The hypotheses of Proposition 12.9**, for functions with values in `[0, +∞]`: measurability,
boundedness on `(0, 1]`, the inequalities (12.23) for the majorants, and the conditions (I), (II).
Here `B1`, `B5`, `dh`, `dhm`, `Db`, `Nb`, `Sb` are `B̂₁`, `B̂₅`, `d̂`, `d̂₋`, `D̄_i`, `N̄_i`,
`S̄`. Measurability is not required of `d̂₋`, which enters no convolution. -/
structure P129Hyp (B1 B5 dh dhm : ℝ → ℝ≥0∞) (Db Nb : Fin 6 → ℝ → ℝ≥0∞) (Sb : ℝ → ℝ≥0∞) :
    Prop where
  meas_B1 : Measurable B1
  meas_B5 : Measurable B5
  meas_dh : Measurable dh
  meas_D : ∀ i, Measurable (Db i)
  meas_N : ∀ i, Measurable (Nb i)
  meas_S : Measurable Sb
  bdd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s ∈ Ioc (0 : ℝ) 1, B1 s ≤ C ∧ B5 s ≤ C ∧ dh s ≤ C ∧
    (∀ i, Db i s ≤ C) ∧ (∀ i, Nb i s ≤ C) ∧ Sb s ≤ C
  maj : ∀ s ∈ Ioc (0 : ℝ) 1,
    ENNReal.ofReal (Certificate.rPlus / (2 - s) ^ 2) ≤ B1 s ∧
    ENNReal.ofReal (Certificate.rPlus / (2 + s) ^ 2) ≤ B5 s ∧
    ENNReal.ofReal (Certificate.rPlus * s ^ 2 * (12 - s ^ 2) / (2 * (4 - s ^ 2) ^ 2)) ≤ dh s ∧
    dhm s ≤ ENNReal.ofReal (Certificate.rMinus * s ^ 2 * (12 - s ^ 2) / (2 * (4 - s ^ 2) ^ 2))
  condI : ∀ s ∈ Ioc (0 : ℝ) 1,
    (∀ i : Fin 6, ENNReal.ofReal (Certificate.K i s * (Certificate.rPlus / 2))
      * econv (fun _ => 1) (fun t => UbE B1 B5 Db Nb Sb (i - 1) t + UbE B1 B5 Db Nb Sb (i + 1) t) s
      ≤ Db i s) ∧
    (∀ i : Fin 6, ∑ h : Fin 6,
      econv (fun t => sv t * WbE B1 B5 Db Sb h t) (UbE B1 B5 Db Nb Sb (i - h)) s
      ≤ sv s * Nb i s) ∧
    ENNReal.ofReal Certificate.rPlus * econv (fun _ => 1) (fun t => dh t + RbE Db Nb t) s
      ≤ ENNReal.ofReal (s ^ 2) * Sb s
  condII : ∀ s ∈ Ioc (0 : ℝ) 1,
    (∀ i : Fin 6, econv (fun _ => 1) (UbE B1 B5 Db Nb Sb i) s
      ≤ ENNReal.ofReal (Certificate.rMinus / 2)
        * (UbE B1 B5 Db Nb Sb (i - 1) s + UbE B1 B5 Db Nb Sb (i + 1) s)) ∧
    econv (fun _ => 1) (UbE B1 B5 Db Nb Sb 0) s
      ≤ ENNReal.ofReal (Certificate.rMinus / 2) * (dhm s + RbE Db Nb s)

/-! ## The induction step -/

theorem sqrt_two_le_rPlus : √2 ≤ Certificate.rPlus := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  unfold Certificate.rPlus
  nlinarith

theorem rMinus_le_sqrt_two : Certificate.rMinus ≤ √2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  unfold Certificate.rMinus
  nlinarith

theorem econv_ne_top_of_bdd {f g : ℝ → ℝ≥0∞} {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≤ a) (hg : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ b) (s : ℝ) :
    econv f g s ≠ ∞ := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo 0 s, a * b) ?_
      (setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul'
        (hf t ⟨ht.1, ht.2.le.trans hs.2⟩)
        (hg _ ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩))
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ha hb) ENNReal.ofReal_ne_top
  · rw [econv_of_notMem _ _ hs]
    exact ENNReal.zero_ne_top

theorem eLam_le_one {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) : eLam lam t ≤ 1 := by
  simp only [eLam]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))

variable {B1 B5 dh dhm : ℝ → ℝ≥0∞} {Db Nb : Fin 6 → ℝ → ℝ≥0∞} {Sb : ℝ → ℝ≥0∞}

theorem P129Hyp.measurable_Wb (hyp : P129Hyp B1 B5 dh dhm Db Nb Sb) (i : Fin 6) :
    Measurable (WbE B1 B5 Db Sb i) := by
  unfold WbE BhE
  refine Measurable.add (Measurable.add ?_ (hyp.meas_D i)) ?_
  · split_ifs
    · exact hyp.meas_B1
    · exact hyp.meas_B5
    · exact measurable_const
  · split_ifs
    · exact hyp.meas_S
    · exact measurable_const

theorem P129Hyp.measurable_Ub (hyp : P129Hyp B1 B5 dh dhm Db Nb Sb) (i : Fin 6) :
    Measurable (UbE B1 B5 Db Nb Sb i) :=
  (hyp.measurable_Wb i).add (hyp.meas_N i)

theorem P129Hyp.Ub_le (hyp : P129Hyp B1 B5 dh dhm Db Nb Sb) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1,
      WbE B1 B5 Db Sb i t ≤ C ∧ UbE B1 B5 Db Nb Sb i t ≤ C := by
  obtain ⟨C, hC, hb⟩ := hyp.bdd
  refine ⟨4 * C, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC, fun i t ht => ?_⟩
  obtain ⟨b1, b5, -, bD, bN, bS⟩ := hb t ht
  have hB : BhE B1 B5 i t ≤ C := by
    unfold BhE
    split_ifs
    · exact b1
    · exact b5
    · exact zero_le
  have hS : (if i = 0 then Sb t else 0) ≤ C := by
    split_ifs
    · exact bS
    · exact zero_le
  have hW : WbE B1 B5 Db Sb i t ≤ 3 * C := by
    unfold WbE
    calc BhE B1 B5 i t + Db i t + (if i = 0 then Sb t else 0) ≤ C + C + C :=
          add_le_add (add_le_add hB (bD i)) hS
      _ = 3 * C := by ring
  constructor
  · exact hW.trans (by gcongr; norm_num)
  · unfold UbE
    calc WbE B1 B5 Db Sb i t + Nb i t ≤ 3 * C + C := add_le_add hW (bN i)
      _ = 4 * C := by ring

/-- **The induction step of the proof of Proposition 12.9**: if the remainders `D`, `S` of a family
`A ≥ H^{(0)}` satisfy `D_{⟨i⟩} ≤ D̄_i`, `S ≤ S̄`, then `W_{⟨i⟩} ≤ W̄_i`, `N_{⟨i⟩} ≤ N̄_i`,
`U_{⟨i⟩} ≤ Ū_i`, and the remainders of `Φ[A]` satisfy the same bounds. -/
theorem P129Hyp.step (hyp : P129Hyp B1 B5 dh dhm Db Nb Sb) {lam : ℝ} (hlam : 0 < lam) {A : Fam}
    (hA : FamMeas A) (hAe : EvenFam A) (hAH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ A k s)
    (hD : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remD lam A) i s ≤ Db i s)
    (hS : ∀ s ∈ Ioc (0 : ℝ) 1, remS lam A s ≤ Sb s) :
    (∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remW lam A) i s ≤ WbE B1 B5 Db Sb i s)
      ∧ (∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remN lam A) i s ≤ Nb i s)
      ∧ (∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remU lam A) i s ≤ UbE B1 B5 Db Nb Sb i s)
      ∧ (∀ i, ∀ s ∈ Ioc (0 : ℝ) 1,
          cls (remD lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A)) i s ≤ Db i s)
      ∧ (∀ s ∈ Ioc (0 : ℝ) 1, remS lam (Phi (ENNReal.ofReal (2 * √2 * lam)) A) s ≤ Sb s) := by
  obtain ⟨CU, hCU, hUb⟩ := hyp.Ub_le
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq0 := Real.sqrt_nonneg 2
  -- `W_{⟨i⟩} ≤ W̄_i`
  have hW : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remW lam A) i s ≤ WbE B1 B5 Db Sb i s := by
    intro i s hs
    obtain ⟨h1, -, -⟩ := lemma_12_8 hlam hA hAH hs i
    refine h1.trans ?_
    obtain ⟨m1, m5, -, -⟩ := hyp.maj s hs
    have hP : ENNReal.ofReal (√2 / (2 - s) ^ 2) ≤ B1 s :=
      le_trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right sqrt_two_le_rPlus (sq_nonneg _))) m1
    have hM : ENNReal.ofReal (√2 / (2 + s) ^ 2) ≤ B5 s :=
      le_trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right sqrt_two_le_rPlus (sq_nonneg _))) m5
    have e1 : (if i = 1 then ENNReal.ofReal (√2 / (2 - s) ^ 2) else 0)
        + (if i = 5 then ENNReal.ofReal (√2 / (2 + s) ^ 2) else 0) ≤ BhE B1 B5 i s := by
      unfold BhE
      by_cases h1 : i = 1
      · subst h1
        simp [hP]
      · by_cases h5 : i = 5
        · subst h5
          simp [hM]
        · simp [h1, h5]
    have e2 : (if i = 0 then remS lam A s else 0) ≤ (if i = 0 then Sb s else 0) := by
      split_ifs
      · exact hS s hs
      · exact le_rfl
    exact add_le_add (add_le_add e1 (hD i s hs)) e2
  -- `N_{⟨i⟩} ≤ N̄_i`
  have hN : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remN lam A) i s ≤ Nb i s := fun i s hs =>
    N_le hA.remW hAe.remW hW (fun i s hs => (hyp.condI s hs).2.1 i) i hs
  -- `U_{⟨i⟩} ≤ Ū_i`
  have hU : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remU lam A) i s ≤ UbE B1 B5 Db Nb Sb i s := by
    intro i s hs
    have e : cls (remU lam A) i s = cls (remW lam A) i s + cls (remN lam A) i s := by
      rw [← cls_add]
      congr 1
      funext k t
      exact remU_eq lam A k t
    rw [e]
    exact add_le_add (hW i s hs) (hN i s hs)
  refine ⟨hW, hN, hU, ?_, ?_⟩
  · -- the remainders `D'`
    intro i s hs
    obtain ⟨-, h2, -⟩ := lemma_12_8 hlam hA hAH hs i
    refine h2.trans ?_
    have hV : Measurable fun t => UbE B1 B5 Db Nb Sb (i - 1) t + UbE B1 B5 Db Nb Sb (i + 1) t :=
      (hyp.measurable_Ub _).add (hyp.measurable_Ub _)
    have hK : 0 ≤ Certificate.K i s := by
      unfold Certificate.K
      positivity
    have h7 := lemma_12_7 hlam (hyp.measurable_Ub i) hV
      (fun t ht => ((hyp.condII t ht).1 i).trans (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (by linarith [rMinus_le_sqrt_two])) le_rfl))
      (s := s) (econv_ne_top_of_bdd ENNReal.one_ne_top
        (ENNReal.add_ne_top.mpr ⟨hCU, hCU⟩)
        (fun t ht => eLam_le_one hlam.le ht.1.le)
        (fun t ht => add_le_add (hUb _ t ht).2 (hUb _ t ht).2) s)
    calc ENNReal.ofReal (Certificate.K i s) * Tlam lam (cls (remU lam A) i)
          (fun t => cls (remU lam A) (i - 1) t + cls (remU lam A) (i + 1) t) s
        ≤ ENNReal.ofReal (Certificate.K i s) * Tlam lam (UbE B1 B5 Db Nb Sb i)
          (fun t => UbE B1 B5 Db Nb Sb (i - 1) t + UbE B1 B5 Db Nb Sb (i + 1) t) s :=
          mul_le_mul' le_rfl (Tlam_mono_on lam (fun t ht => hU i t ht)
            (fun t ht => add_le_add (hU _ t ht) (hU _ t ht)) s)
      _ ≤ ENNReal.ofReal (Certificate.K i s) * (ENNReal.ofReal (√2 / 2) * econv (fun _ => 1)
          (fun t => UbE B1 B5 Db Nb Sb (i - 1) t + UbE B1 B5 Db Nb Sb (i + 1) t) s) :=
          mul_le_mul' le_rfl h7
      _ ≤ ENNReal.ofReal (Certificate.K i s * (Certificate.rPlus / 2)) * econv (fun _ => 1)
          (fun t => UbE B1 B5 Db Nb Sb (i - 1) t + UbE B1 B5 Db Nb Sb (i + 1) t) s := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK]
          gcongr
          linarith [sqrt_two_le_rPlus]
      _ ≤ Db i s := (hyp.condI s hs).1 i
  · -- the remainder `S'`
    intro s hs
    obtain ⟨-, -, h3⟩ := lemma_12_8 hlam hA hAH hs 0
    have hs2 : ENNReal.ofReal (s ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity [hs.1]
    refine (ENNReal.mul_le_mul_iff_right hs2 ENNReal.ofReal_ne_top).mp (h3.trans ?_)
    have hdt : Measurable fun t => ENNReal.ofReal (dtil t) :=
      ENNReal.measurable_ofReal.comp (by unfold dtil ellP ellM; fun_prop)
    have hRb : Measurable (RbE Db Nb) := by
      unfold RbE
      exact (((hyp.meas_D 1).add (hyp.meas_D 5)).add (hyp.meas_N 1)).add (hyp.meas_N 5)
    have hV : Measurable fun t => ENNReal.ofReal (dtil t) + RbE Db Nb t := hdt.add hRb
    obtain ⟨C, hC, hb⟩ := hyp.bdd
    have hdbd : ∀ t ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (dtil t) ≤ ENNReal.ofReal 3 := by
      intro t ht
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dtil, ellP, ellM]
      have h1 : 1 ≤ (2 - t) ^ 2 := by nlinarith [ht.1, ht.2]
      have h2 : 4 ≤ (2 + t) ^ 2 := by nlinarith [ht.1, ht.2]
      have h3 : 2 * √2 / (2 - t) ^ 2 ≤ 2 * √2 := div_le_self (by positivity) h1
      have h4 : 2 * √2 / (2 + t) ^ 2 ≤ 2 * √2 := div_le_self (by positivity) (by linarith)
      have h5 : √2 ≤ 2 := by nlinarith
      linarith
    have hfinV : econv (eLam lam) (fun t => ENNReal.ofReal (dtil t) + RbE Db Nb t) s ≠ ∞ :=
      econv_ne_top_of_bdd ENNReal.one_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, (show 4 * C ≠ ∞ from
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC)⟩)
        (fun t ht => eLam_le_one hlam.le ht.1.le)
        (fun t ht => by
          obtain ⟨-, -, -, bD, bN, -⟩ := hb t ht
          refine add_le_add (hdbd t ht) ?_
          unfold RbE
          calc Db 1 t + Db 5 t + Nb 1 t + Nb 5 t ≤ C + C + C + C :=
                add_le_add (add_le_add (add_le_add (bD 1) (bD 5)) (bN 1)) (bN 5)
            _ = 4 * C := by ring) s
    -- `1 * Ū_0 ≤ (√2/2) (d̃ + R̄)` from (II)
    have hXV : ∀ t ∈ Ioc (0 : ℝ) 1, econv (fun _ => 1) (UbE B1 B5 Db Nb Sb 0) t
        ≤ ENNReal.ofReal (√2 / 2) * (ENNReal.ofReal (dtil t) + RbE Db Nb t) := by
      intro t ht
      refine ((hyp.condII t ht).2).trans ?_
      obtain ⟨-, -, -, mdm⟩ := hyp.maj t ht
      have hX : 0 ≤ t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2) := by
        have : 0 ≤ 12 - t ^ 2 := by nlinarith [ht.1, ht.2]
        positivity
      rw [mul_add, mul_add]
      refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (by linarith [rMinus_le_sqrt_two])) le_rfl)
      calc ENNReal.ofReal (Certificate.rMinus / 2) * dhm t
          ≤ ENNReal.ofReal (Certificate.rMinus / 2) * ENNReal.ofReal
            (Certificate.rMinus * t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)) :=
            mul_le_mul' le_rfl mdm
        _ ≤ ENNReal.ofReal (√2 / 2) * ENNReal.ofReal (dtil t) := by
            rw [← ENNReal.ofReal_mul (by unfold Certificate.rMinus; norm_num),
              ← ENNReal.ofReal_mul (by positivity), dtil_eq ht]
            refine ENNReal.ofReal_le_ofReal ?_
            have hr : Certificate.rMinus ^ 2 ≤ 2 := by unfold Certificate.rMinus; norm_num
            have hr0 : 0 ≤ Certificate.rMinus := by unfold Certificate.rMinus; norm_num
            rw [show Certificate.rMinus * t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)
                = Certificate.rMinus * (t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)) by ring,
              show √2 * t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)
                = √2 * (t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)) by ring]
            nlinarith
    have h7 := lemma_12_7 hlam (hyp.measurable_Ub 0) hV hXV hfinV
    calc 2 * Tlam lam (cls (remU lam A) 0) (fun t => ENNReal.ofReal (dtil t)
            + cls (remD lam A) 1 t + cls (remD lam A) 5 t + cls (remN lam A) 1 t
            + cls (remN lam A) 5 t) s
        ≤ 2 * Tlam lam (UbE B1 B5 Db Nb Sb 0)
            (fun t => ENNReal.ofReal (dtil t) + RbE Db Nb t) s := by
          refine mul_le_mul' le_rfl (Tlam_mono_on lam (fun t ht => hU 0 t ht) (fun t ht => ?_) s)
          unfold RbE
          calc ENNReal.ofReal (dtil t) + cls (remD lam A) 1 t + cls (remD lam A) 5 t
                + cls (remN lam A) 1 t + cls (remN lam A) 5 t
              ≤ ENNReal.ofReal (dtil t) + Db 1 t + Db 5 t + Nb 1 t + Nb 5 t :=
                add_le_add (add_le_add (add_le_add (add_le_add le_rfl (hD 1 t ht)) (hD 5 t ht))
                  (hN 1 t ht)) (hN 5 t ht)
            _ = ENNReal.ofReal (dtil t) + (Db 1 t + Db 5 t + Nb 1 t + Nb 5 t) := by ring
      _ ≤ 2 * (ENNReal.ofReal (√2 / 2)
            * econv (fun _ => 1) (fun t => ENNReal.ofReal (dtil t) + RbE Db Nb t) s) :=
          mul_le_mul' le_rfl h7
      _ ≤ ENNReal.ofReal Certificate.rPlus
            * econv (fun _ => 1) (fun t => dh t + RbE Db Nb t) s := by
          rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal (√2 / 2) = ENNReal.ofReal √2 by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring]
          have hdR : Measurable fun t => dh t + RbE Db Nb t := hyp.meas_dh.add hRb
          rw [← econv_const_mul_right _ measurable_const hV,
            ← econv_const_mul_right _ measurable_const hdR]
          refine econv_mono_on (fun _ _ => le_rfl) (fun t ht => ?_) s
          obtain ⟨-, -, mdh, -⟩ := hyp.maj t ht
          rw [mul_add, mul_add]
          refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal sqrt_two_le_rPlus) le_rfl)
          have hX : 0 ≤ t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2) := by
            have : 0 ≤ 12 - t ^ 2 := by nlinarith [ht.1, ht.2]
            positivity
          calc ENNReal.ofReal √2 * ENNReal.ofReal (dtil t)
              ≤ ENNReal.ofReal Certificate.rPlus * ENNReal.ofReal
                (Certificate.rPlus * t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)) := by
                rw [← ENNReal.ofReal_mul hsq0,
                  ← ENNReal.ofReal_mul (by unfold Certificate.rPlus; norm_num), dtil_eq ht]
                refine ENNReal.ofReal_le_ofReal ?_
                have hr : 2 ≤ Certificate.rPlus ^ 2 := by unfold Certificate.rPlus; norm_num
                rw [show Certificate.rPlus * t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)
                    = Certificate.rPlus * (t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)) by ring,
                  show √2 * t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)
                    = √2 * (t ^ 2 * (12 - t ^ 2) / (2 * (4 - t ^ 2) ^ 2)) by ring]
                nlinarith
            _ ≤ ENNReal.ofReal Certificate.rPlus * dh t := mul_le_mul' le_rfl mdh
      _ ≤ ENNReal.ofReal (s ^ 2) * Sb s := (hyp.condI s hs).2.2

/-! ## Proposition 12.9 -/

theorem Hsum_eq_zero_of_notMem (ε : ℝ≥0∞) {t : ℝ} (ht : t ∉ Ioc (0 : ℝ) 1) (k : ℤ) :
    Hsum ε k t = 0 := by
  simp only [Hsum, ConvFn.eq_zero _ ht, ENNReal.ofReal_zero, mul_zero, tsum_zero]

/-- `H ≥ H^{(0)}` on `(0, 1]`, by Lemma 12.4. -/
theorem H0_le_Hsum {lam : ℝ} (hlam : 0 < lam) (k : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    H0 lam k s ≤ Hsum (ENNReal.ofReal (2 * √2 * lam)) k s := by
  obtain ⟨hX, -, h2, hm2⟩ := lemma_12_4 hlam hs
  obtain ⟨e2, em2⟩ := H0_two hlam hs
  by_cases hk0 : k = 0
  · subst hk0
    simpa [H0, xb, cut_of_mem _ hs] using hX
  · by_cases hk2 : k = 2
    · subst hk2
      rw [e2]
      exact h2
    · by_cases hkm : k = -2
      · subst hkm
        rw [em2]
        exact hm2
      · simp [H0, hk0, ellf, hk2, hkm, cut]

theorem remD_mono_pt {lam : ℝ} {A A' : Fam} {k : ℤ} {t : ℝ} (h : A k t ≤ A' k t) :
    remD lam A k t ≤ remD lam A' k t := by
  unfold remD remW
  split_ifs
  · exact le_rfl
  · exact tsub_le_tsub_right (mul_le_mul' le_rfl (tsub_le_tsub_right h _)) _

theorem remS_mono_pt {lam : ℝ} {A A' : Fam} {t : ℝ} (h : A 0 t ≤ A' 0 t) :
    remS lam A t ≤ remS lam A' t :=
  mul_le_mul' le_rfl (tsub_le_tsub_right h _)

/-- **Proposition 12.9** (comparison), for functions with values in `[0, +∞]`. Under the
conditions (I), (II) (`P129Hyp`), for every `λ > 0` (that is, `μ < 0`, `|μ| = 2√2 λ`) the family
`H` is admissible: `H ≥ H^{(0)}` on `(0, 1]` and the sum of `H` over the modes is bounded on
`(0, 1]`; its remainders satisfy the inequalities (12.25); all the series (12.4) converge; and
`∫₀¹ U₂ ≤ ∫₀¹ Ū₁`. -/
theorem prop_12_9 (hyp : P129Hyp B1 B5 dh dhm Db Nb Sb) {lam : ℝ} (hlam : 0 < lam) :
    (∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ Hsum (ENNReal.ofReal (2 * √2 * lam)) k s)
      ∧ (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
          ∑' k, Hsum (ENNReal.ofReal (2 * √2 * lam)) k s ≤ C)
      ∧ (∀ i, ∀ s ∈ Ioc (0 : ℝ) 1,
          cls (remD lam (Hsum (ENNReal.ofReal (2 * √2 * lam)))) i s ≤ Db i s
          ∧ cls (remN lam (Hsum (ENNReal.ofReal (2 * √2 * lam)))) i s ≤ Nb i s
          ∧ remS lam (Hsum (ENNReal.ofReal (2 * √2 * lam))) s ≤ Sb s
          ∧ cls (remU lam (Hsum (ENNReal.ofReal (2 * √2 * lam)))) i s
            ≤ UbE B1 B5 Db Nb Sb i s)
      ∧ (∀ k, Even k → ∀ s ∈ Ioc (0 : ℝ) 1,
          Hsum (ENNReal.ofReal (2 * √2 * lam)) k s ≠ ∞
          ∧ Esum (ENNReal.ofReal (2 * √2 * lam)) k s ≠ ∞)
      ∧ ∫⁻ s in Ioc (0 : ℝ) 1, remU lam (Hsum (ENNReal.ofReal (2 * √2 * lam))) 2 s
          ≤ ∫⁻ s in Ioc (0 : ℝ) 1, UbE B1 B5 Db Nb Sb 1 s := by
  set ε := ENNReal.ofReal (2 * √2 * lam) with hε
  have hHm : FamMeas (Hsum ε) := famMeas_Hsum ε
  have hHe : EvenFam (Hsum ε) := evenFam_Hsum ε
  have hHH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ Hsum ε k s :=
    fun k s hs => H0_le_Hsum hlam k hs
  -- the iterates `H^{(n)} = Φⁿ[H^{(0)}]`
  set Hn : ℕ → Fam := fun n => (Phi ε)^[n] (H0 lam) with hHn
  have hsucc : ∀ n, Hn (n + 1) = Phi ε (Hn n) := fun n => by
    simp only [hHn]
    rw [Function.iterate_succ_apply']
  have hmeas : ∀ n, FamMeas (Hn n) := by
    intro n
    induction n with
    | zero => exact famMeas_H0 lam
    | succ n ih =>
      rw [hsucc]
      exact ih.Phi ε
  have heven : ∀ n, EvenFam (Hn n) := by
    intro n
    induction n with
    | zero => exact evenFam_H0 lam
    | succ n ih =>
      rw [hsucc]
      exact ih.Phi ε
  have hge : ∀ n, ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ Hn n k s := by
    intro n
    induction n with
    | zero => exact fun k s _ => le_rfl
    | succ n ih =>
      intro k s hs
      rw [hsucc]
      exact lemma_12_5_ge hlam (hmeas n) ih k hs
  have hinv : ∀ n, (∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remD lam (Hn n)) i s ≤ Db i s)
      ∧ (∀ s ∈ Ioc (0 : ℝ) 1, remS lam (Hn n) s ≤ Sb s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i s hs => ?_, fun s _ => ?_⟩
      · have h0 : cls (remD lam (H0 lam)) i s = 0 := by
          simp only [cls, remD_H0 lam _ hs, mul_zero, tsum_zero]
        change cls (remD lam (H0 lam)) i s ≤ Db i s
        rw [h0]
        exact zero_le
      · change remS lam (H0 lam) s ≤ Sb s
        rw [remS_H0]
        exact zero_le
    | succ n ih =>
      obtain ⟨-, -, -, hD', hS'⟩ := hyp.step hlam (hmeas n) (heven n) (hge n) ih.1 ih.2
      rw [hsucc]
      exact ⟨hD', hS'⟩
  -- outside `(0, 1]` everything vanishes
  have hout : ∀ n k t, t ∉ Ioc (0 : ℝ) 1 → Hn n k t = 0 := by
    intro n k t ht
    cases n with
    | zero => simp [hHn, H0, xb, cut_of_notMem _ ht]
    | succ n =>
      rw [hsucc]
      simp [Phi, indicator_of_notMem ht]
  -- the iterates increase
  have hstep : ∀ n k t, Hn n k t ≤ Hn (n + 1) k t := by
    intro n
    induction n with
    | zero =>
      intro k t
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · rw [hsucc]
        exact lemma_12_5_ge hlam (famMeas_H0 lam) (fun _ _ _ => le_rfl) k ht
      · rw [hout 0 k t ht]
        exact zero_le
    | succ n ih =>
      intro k t
      rw [hsucc, hsucc (n + 1)]
      exact Phi_mono_on ε (fun k t _ => ih k t) k t
  have hmono : ∀ k t, Monotone fun n => Hn n k t := fun k t =>
    monotone_nat_of_le_succ fun n => hstep n k t
  -- `H = ⨆ₙ H^{(n)}` (Lemma 12.3)
  have hlim : ∀ k t, Hsum ε k t = ⨆ n, Hn n k t := by
    intro k t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have h3 := (lemma_12_3 ε).2.2 (H0 lam) hHH k t ht
      exact tendsto_nhds_unique h3 (tendsto_atTop_iSup (hmono k t))
    · rw [Hsum_eq_zero_of_notMem ε ht]
      simp [hout _ k t ht]
  -- the remainders of `H`
  have hD : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, cls (remD lam (Hsum ε)) i s ≤ Db i s := by
    intro i s hs
    have e : cls (remD lam (Hsum ε)) i s = cls (fun k t => ⨆ n, remD lam (Hn n) k t) i s := by
      congr 1
      funext k t
      exact remD_iSup hlim k t
    rw [e, cls_iSup (X := fun n => remD lam (Hn n))
      fun k t a b hab => remD_mono_pt (A := Hn a) (A' := Hn b) (hmono k t hab)]
    exact iSup_le fun n => (hinv n).1 i s hs
  have hS : ∀ s ∈ Ioc (0 : ℝ) 1, remS lam (Hsum ε) s ≤ Sb s := by
    intro s hs
    have e : remS lam (Hsum ε) s = ⨆ n, remS lam (Hn n) s := remW_iSup hlim 0 s
    rw [e]
    exact iSup_le fun n => (hinv n).2 s hs
  obtain ⟨hW, hN, hU, -, -⟩ := hyp.step hlam hHm hHe hHH hD hS
  obtain ⟨CU, hCU, hUb⟩ := hyp.Ub_le
  -- the sum over the modes
  have hsum : ∀ s ∈ Ioc (0 : ℝ) 1, ∑' k, Hsum ε k s
      ≤ ENNReal.ofReal (Xb lam 1) + eexp lam 1 * (6 * CU) := by
    intro s hs
    have hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ Hsum ε 0 s := fun s hs => by
      simpa [H0] using hHH 0 s hs
    have e : ∑' k, Hsum ε k s = ∑' k, (scal fun t => ENNReal.ofReal (Xb lam t)) k s
        + eexp lam s * ∑' k, remW lam (Hsum ε) k s := by
      rw [← ENNReal.tsum_mul_left, ← tsum_add]
      exact tsum_congr fun k => decomp hA0 k hs
    rw [e]
    refine add_le_add ?_ ?_
    · rw [tsum_eq_single 0 fun k hk => by simp [scal, hk]]
      simp only [scal, ↓reduceIte, cut_of_mem _ hs]
      exact ENNReal.ofReal_le_ofReal (Xb_le hs)
    · rw [tsum_eq_sum_cls hHe.remW]
      refine mul_le_mul' ?_ ?_
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
      · calc ∑ i : Fin 6, cls (remW lam (Hsum ε)) i s ≤ ∑ _i : Fin 6, CU :=
            Finset.sum_le_sum fun i _ => (hW i s hs).trans (hUb i s hs).1
          _ = 6 * CU := by simp
  have hCfin : ENNReal.ofReal (Xb lam 1) + eexp lam 1 * (6 * CU) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (eexp_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCU)⟩
  refine ⟨hHH, ⟨_, hCfin, hsum⟩, fun i s hs => ⟨hD i s hs, hN i s hs, hS s hs, hU i s hs⟩,
    fun k hk s hs => ⟨?_, ?_⟩, ?_⟩
  · exact ne_top_of_le_ne_top hCfin ((le_tsum (fun k => Hsum ε k s) k).trans (hsum s hs))
  · -- `E_k(s) < ∞` from (12.18)
    rw [(lemma_12_2_a ε).1 k hk s hs]
    have hA0 : ∀ s ∈ Ioc (0 : ℝ) 1, xb lam s ≤ Hsum ε 0 s := fun s hs => by
      simpa [H0] using hHH 0 s hs
    have h18 := lemma_12_5_C8 hlam hHm hA0 k hs
    obtain ⟨m, hm⟩ := hk
    have hUk : ∀ t ∈ Ioc (0 : ℝ) 1, remU lam (Hsum ε) k t ≤ CU := by
      intro t ht
      have h := le_cls (remU lam (Hsum ε)) m t
      rw [show 2 * m = k by omega] at h
      exact h.trans ((hU _ t ht).trans (hUb _ t ht).2)
    have hR : (if k = 0 then eF lam s else 0) + econv (eF lam) (remU lam (Hsum ε) k) s ≠ ∞ := by
      refine ENNReal.add_ne_top.mpr ⟨?_, econv_ne_top_of_bdd ENNReal.ofReal_ne_top hCU
        (fun t _ => eF_le lam t) hUk s⟩
      split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top
    rw [← h18] at hR
    intro htop
    apply hR
    rw [htop, ENNReal.mul_top]
    exact mul_ne_zero (by simpa using hlam) (eexp_ne_zero _ _)
  · refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have h := le_cls (remU lam (Hsum ε)) 1 t
    simp only [mul_one, Int.cast_one] at h
    exact h.trans (hU 1 t ht)

end Separatrix.Borel
