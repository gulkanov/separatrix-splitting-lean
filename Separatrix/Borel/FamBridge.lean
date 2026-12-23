module

public import Separatrix.Borel.Graded
public import Separatrix.Borel.Lemma121Fun

/-!
# From the ring `CZ` to graded families

The series `Ĥ` and `Ê` of Lemma 12.1 are elements of
the ring `CZ` (real functions on `(0, 1]`). Here their coefficients become graded families with
values in `[0, +∞]`.

* `gr F`: the graded family `(j, k, s) ↦ F^{[k]}_{(j)}(s)`.
* `PosZ F`: the coefficients of `F` have no `δ`-part and are nonnegative functions. For such `F`
  and `G` the product of series becomes the product of graded families:
  `gr (F * G) = gmul (gr F) (gr G)` (`gr_mul`).
* `EvenZ F`: the odd modes of `F` vanish.
* For `M` with `M̂_n ≥ 0`: `PosZ` and `EvenZ` for `Ŷ`, `1 * Ŷ`, `Ĥ` and `Ê`, and
  `gr (EZ M) = calEG (gr (HZ M))` (`gr_EZ`), the identity `Ê = s * exp_* Ĥ` of Lemma 12.1 for the
  graded families.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn
open scoped ENNReal

/-! ## Products of nonnegative functions -/

theorem ConvFn.mul_nonneg' {F G : ConvFn} (hF : ∀ s, 0 ≤ F s) (hG : ∀ s, 0 ≤ G s) (s : ℝ) :
    0 ≤ (F * G) s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [ConvFn.mul_apply_eq_setIntegral F G hs]
    exact setIntegral_nonneg measurableSet_Ioo fun t _ => mul_nonneg (hF t) (hG _)
  · rw [ConvFn.mul_apply_of_notMem F G hs]

/-- For nonnegative functions the real convolution is the convolution in `[0, +∞]`. -/
theorem ofReal_mul_apply {F G : ConvFn} (hF : ∀ s, 0 ≤ F s) (hG : ∀ s, 0 ≤ G s) (s : ℝ) :
    ENNReal.ofReal ((F * G) s)
      = econv (fun t => ENNReal.ofReal (F t)) (fun t => ENNReal.ofReal (G t)) s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [ConvFn.mul_apply_eq_setIntegral F G hs, econv_of_mem _ _ hs,
      ofReal_integral_eq_lintegral_ofReal (ConvFn.integrable_mul_sub F G s).integrableOn
        (Filter.Eventually.of_forall fun t => mul_nonneg (hF t) (hG _))]
    congr 1
    funext t
    rw [ENNReal.ofReal_mul (hF t)]
  · rw [ConvFn.mul_apply_of_notMem F G hs, econv_of_notMem _ _ hs, ENNReal.ofReal_zero]

theorem powF_nonneg (k : ℕ) (s : ℝ) : 0 ≤ powF k s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [powF_apply_of_mem k hs]
    exact pow_nonneg hs.1.le k
  · rw [ConvFn.eq_zero _ hs]

/-! ## Coefficients of products without `δ`-part -/

theorem snd_mul_of_fst_eq_zero {x y : CU} (hx : x.fst = 0) (hy : y.fst = 0) :
    (x * y).snd = x.snd * y.snd := by
  rw [Unitization.snd_mul, hx, hy, zero_smul, zero_smul, zero_add, zero_add]

theorem fst_mul_of_fst_eq_zero {x y : CU} (hx : x.fst = 0) : (x * y).fst = 0 := by
  rw [Unitization.fst_mul, hx, zero_mul]

/-- A finite set of modes that contains the modes of the coefficients of `F` up to the order `j`. -/
def modesUpTo (F : CZ) (j : ℕ) : Finset ℤ :=
  (Finset.range (j + 1)).biUnion fun i => (coeff i F).coeff.support

theorem coeff_eq_zero_of_notMem_modesUpTo (F : CZ) {i j : ℕ} (hi : i ≤ j) {m : ℤ}
    (hm : m ∉ modesUpTo F j) : (coeff i F).coeff m = 0 := by
  by_contra h
  exact hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
    Finsupp.mem_support_iff.mpr h⟩)

theorem coeff_coeff_mul' (F G : CZ) (j : ℕ) (k : ℤ) :
    (coeff j (F * G)).coeff k
      = ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ modesUpTo F j,
          (coeff p.1 F).coeff m * (coeff p.2 G).coeff (k - m) :=
  coeff_coeff_mul F G j k (modesUpTo F j)
    fun _ hi _ hm => coeff_eq_zero_of_notMem_modesUpTo F hi hm

theorem snd_coeff_coeff_mul {F G : CZ} (hF : ∀ j k, ((coeff j F).coeff k).fst = 0)
    (hG : ∀ j k, ((coeff j G).coeff k).fst = 0) (j : ℕ) (k : ℤ) :
    ((coeff j (F * G)).coeff k).snd
      = ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ modesUpTo F j,
          ((coeff p.1 F).coeff m).snd * ((coeff p.2 G).coeff (k - m)).snd := by
  rw [coeff_coeff_mul', snd_finset_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [snd_finset_sum]
  exact Finset.sum_congr rfl fun m _ => snd_mul_of_fst_eq_zero (hF _ _) (hG _ _)

theorem fst_coeff_coeff_mul {F : CZ} (hF : ∀ j k, ((coeff j F).coeff k).fst = 0) (G : CZ)
    (j : ℕ) (k : ℤ) : ((coeff j (F * G)).coeff k).fst = 0 := by
  rw [coeff_coeff_mul', fst_finset_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [fst_finset_sum]
  exact Finset.sum_eq_zero fun m _ => fst_mul_of_fst_eq_zero (hF _ _)

/-! ## Series with nonnegative coefficients and their graded families -/

/-- The coefficients of `F` have no `δ`-part and are nonnegative functions. -/
def PosZ (F : CZ) : Prop :=
  (∀ j k, ((coeff j F).coeff k).fst = 0) ∧ ∀ j k s, 0 ≤ ((coeff j F).coeff k).snd s

/-- The graded family of the coefficients of `F`: `(j, k, s) ↦ F^{[k]}_{(j)}(s)`. -/
def gr (F : CZ) : GFam := fun j k s => ENNReal.ofReal (((coeff j F).coeff k).snd s)

theorem gMeas_gr (F : CZ) : GMeas (gr F) := fun j k =>
  ENNReal.measurable_ofReal.comp ((coeff j F).coeff k).snd.measurable

theorem PosZ.mul {F G : CZ} (hF : PosZ F) (hG : PosZ G) : PosZ (F * G) := by
  refine ⟨fst_coeff_coeff_mul hF.1 G, fun j k s => ?_⟩
  rw [snd_coeff_coeff_mul hF.1 hG.1, ConvFn.sum_apply]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [ConvFn.sum_apply]
  exact Finset.sum_nonneg fun m _ => ConvFn.mul_nonneg' (hF.2 _ _) (hG.2 _ _) s

/-- The product of series with nonnegative coefficients becomes the product of graded families. -/
theorem gr_mul {F G : CZ} (hF : PosZ F) (hG : PosZ G) : gr (F * G) = gmul (gr F) (gr G) := by
  funext j k s
  have hS : ∀ p ∈ Finset.antidiagonal j, ∀ k₁ ∉ modesUpTo F j,
      econv (gr F p.1 k₁) (gr G p.2 (k - k₁)) s = 0 := by
    intro p hp k₁ hk₁
    have hp' := Finset.mem_antidiagonal.mp hp
    have h0 : gr F p.1 k₁ = fun _ => 0 := by
      funext t
      simp [gr, coeff_eq_zero_of_notMem_modesUpTo F (show p.1 ≤ j by omega) hk₁]
    rw [h0, econv_zero_left]
  have hnn : ∀ p ∈ Finset.antidiagonal j, ∀ m ∈ modesUpTo F j,
      0 ≤ (((coeff p.1 F).coeff m).snd * ((coeff p.2 G).coeff (k - m)).snd) s :=
    fun p _ m _ => ConvFn.mul_nonneg' (hF.2 _ _) (hG.2 _ _) s
  change ENNReal.ofReal (((coeff j (F * G)).coeff k).snd s)
    = ∑ p ∈ Finset.antidiagonal j, ∑' k₁, econv (gr F p.1 k₁) (gr G p.2 (k - k₁)) s
  rw [snd_coeff_coeff_mul hF.1 hG.1, ConvFn.sum_apply, ENNReal.ofReal_sum_of_nonneg ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [tsum_eq_sum (fun k₁ hk₁ => hS p hp k₁ hk₁), ConvFn.sum_apply,
      ENNReal.ofReal_sum_of_nonneg (hnn p hp)]
    exact Finset.sum_congr rfl fun m _ => ofReal_mul_apply (hF.2 _ _) (hG.2 _ _) s
  · intro p hp
    rw [ConvFn.sum_apply]
    exact Finset.sum_nonneg (hnn p hp)

theorem coeff_sum_smul {ι : Type*} (S : Finset ι) (c : ι → ℝ) (x : ι → CM) (k : ℤ) :
    (∑ i ∈ S, c i • x i).coeff k = ∑ i ∈ S, c i • (x i).coeff k := by
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  rfl

/-- A series whose coefficients are nonnegative combinations of those of series with
nonnegative coefficients. -/
theorem PosZ.of_coeff {F : CZ} {ι : Type*} (S : ℕ → Finset ι) (c : ℕ → ι → ℝ) (G : ι → CZ)
    (hc : ∀ j i, 0 ≤ c j i) (hG : ∀ i, PosZ (G i))
    (hF : ∀ j, coeff j F = ∑ i ∈ S j, c j i • coeff j (G i)) : PosZ F := by
  refine ⟨fun j k => ?_, fun j k s => ?_⟩
  · rw [hF, coeff_sum_smul, fst_finset_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Unitization.fst_smul, (hG i).1, smul_zero]
  · rw [hF, coeff_sum_smul, snd_finset_sum, ConvFn.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Unitization.snd_smul, ConvFn.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc j i) ((hG i).2 _ _ _)

theorem gr_of_coeff {F : CZ} {ι : Type*} (S : ℕ → Finset ι) (c : ℕ → ι → ℝ) (G : ι → CZ)
    (hc : ∀ j i, 0 ≤ c j i) (hG : ∀ i, PosZ (G i))
    (hF : ∀ j, coeff j F = ∑ i ∈ S j, c j i • coeff j (G i)) (j : ℕ) (k : ℤ) (s : ℝ) :
    gr F j k s = ∑ i ∈ S j, ENNReal.ofReal (c j i) * gr (G i) j k s := by
  simp only [gr]
  rw [hF, coeff_sum_smul, snd_finset_sum, ConvFn.sum_apply]
  simp only [Unitization.snd_smul, ConvFn.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc j i) ((hG i).2 _ _ _)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hc j i)

/-! ## Even modes -/

/-- The odd modes of `F` vanish. -/
def EvenZ (F : CZ) : Prop := ∀ j k, ¬Even k → (coeff j F).coeff k = 0

theorem EvenZ.mul {F G : CZ} (hF : EvenZ F) (hG : EvenZ G) : EvenZ (F * G) := by
  intro j k hk
  rw [coeff_coeff_mul']
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : Even m
  · rw [hG _ (k - m) (fun h => hk (by simpa using hm.add h)), mul_zero]
  · rw [hF _ m hm, zero_mul]

theorem EvenZ.of_coeff {F : CZ} {ι : Type*} (S : ℕ → Finset ι) (c : ℕ → ι → ℝ) (G : ι → CZ)
    (hG : ∀ i, EvenZ (G i)) (hF : ∀ j, coeff j F = ∑ i ∈ S j, c j i • coeff j (G i)) :
    EvenZ F := by
  intro j k hk
  rw [hF, coeff_sum_smul]
  exact Finset.sum_eq_zero fun i _ => by rw [hG i j k hk, smul_zero]

theorem gr_eq_zero_of_EvenZ {F : CZ} (hF : EvenZ F) (j : ℕ) {k : ℤ} (hk : ¬Even k) (s : ℝ) :
    gr F j k s = 0 := by
  simp [gr, hF j k hk]

/-! ## Constant series -/

theorem coeff_coeff_ιZ (F : ConvFn) (j : ℕ) (k : ℤ) :
    (coeff j (ιZ F)).coeff k = if j = 0 ∧ k = 0 then (F : CU) else 0 := by
  rw [ιZ, coeff_C]
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, true_and]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · simp [hj]

theorem posZ_ιZ {F : ConvFn} (hF : ∀ s, 0 ≤ F s) : PosZ (ιZ F) := by
  refine ⟨fun j k => ?_, fun j k s => ?_⟩
  · rw [coeff_coeff_ιZ]
    split_ifs <;> simp
  · rw [coeff_coeff_ιZ]
    split_ifs
    · exact hF s
    · simp

theorem evenZ_ιZ (F : ConvFn) : EvenZ (ιZ F) := by
  intro j k hk
  rw [coeff_coeff_ιZ]
  have : k ≠ 0 := by
    rintro rfl
    exact hk ⟨0, rfl⟩
  simp [this]

theorem gr_e1Z : gr e1Z = sG := by
  funext j k s
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk
      simp only [gr, e1Z, coeff_coeff_ιZ, and_self, ↓reduceIte, Unitization.snd_inr, sG, sFam]
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [powF_apply_of_mem 1 hs, pow_one, indicator_of_mem hs]
      · rw [ConvFn.eq_zero _ hs, indicator_of_notMem hs, ENNReal.ofReal_zero]
    · have h1 : gr e1Z 0 k s = 0 := by
        simp only [gr, e1Z, coeff_coeff_ιZ, hk, and_false, ↓reduceIte]
        simp
      rw [h1]
      simp [sG, sFam, hk]
  · have h1 : gr e1Z j k s = 0 := by
      simp only [gr, e1Z, coeff_coeff_ιZ, hj, false_and, ↓reduceIte]
      simp
    rw [h1]
    simp [sG, hj]

/-! ## The series `Ŷ`, `1 * Ŷ`, `Ĥ`, `Ê` -/

theorem posZ_YZ {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) : PosZ (YZ M) := by
  refine ⟨fun j k => ?_, fun j k s => ?_⟩
  · rw [coeff_coeff_YZ, Unitization.fst_inr]
  · rw [coeff_coeff_YZ, Unitization.snd_inr]
    by_cases hk : Even k
    · by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [YF_apply M j hk hs]
        exact (lemma_11_9 M hM j k ⟨hs.1.le, by linarith [hs.2]⟩).1
      · rw [ConvFn.eq_zero _ hs]
    · rw [YF_odd M j hk, ConvFn.coe_zero, Pi.zero_apply]

theorem evenZ_YZ (M : TrigPoly) : EvenZ (YZ M) := by
  intro j k hk
  rw [coeff_coeff_YZ, YF_odd M j hk, Unitization.inr_zero]

theorem posZ_e0Z : PosZ e0Z := posZ_ιZ (powF_nonneg 0)

theorem posZ_e1Z : PosZ e1Z := posZ_ιZ (powF_nonneg 1)

theorem posZ_aZ {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) : PosZ (aZ M) :=
  posZ_e0Z.mul (posZ_YZ hM)

theorem evenZ_aZ (M : TrigPoly) : EvenZ (aZ M) := (evenZ_ιZ _).mul (evenZ_YZ M)

theorem posZ_aZ_pow {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) (ℓ : ℕ) : PosZ (aZ M ^ (ℓ + 1)) := by
  induction ℓ with
  | zero => rw [zero_add, pow_one]; exact posZ_aZ hM
  | succ ℓ ih => rw [pow_succ]; exact ih.mul (posZ_aZ hM)

theorem evenZ_aZ_pow (M : TrigPoly) (ℓ : ℕ) : EvenZ (aZ M ^ (ℓ + 1)) := by
  induction ℓ with
  | zero => rw [zero_add, pow_one]; exact evenZ_aZ M
  | succ ℓ ih => rw [pow_succ]; exact ih.mul (evenZ_aZ M)

/-- The coefficients of a substitution as a finite sum. -/
theorem coeff_subst_range (f : ℝ⟦X⟧) {a : CZ} (ha : constantCoeff a = 0) (j : ℕ) :
    coeff j (f.subst a) = ∑ r ∈ Finset.range (j + 1), coeff r f • coeff j (a ^ r) := by
  rw [coeff_subst' (hasSubst_of ha)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) ?_]
  intro r hr
  rw [Function.mem_support] at hr
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hr (by rw [coeff_pow_eq_zero ha (by omega : j < r), smul_zero])

theorem coeff_HZ (M : TrigPoly) (j : ℕ) :
    coeff j (HZ M) = ∑ ℓ ∈ Finset.range j, (2 / ((ℓ : ℝ) + 1)) • coeff j (aZ M ^ (ℓ + 1)) := by
  rw [HZ, coeff_subst_range hH (constantCoeff_aZ M), Finset.sum_range_succ']
  simp only [coeff_hH, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, zero_smul,
    add_zero]

theorem constantCoeff_HZ (M : TrigPoly) : constantCoeff (HZ M) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_HZ, Finset.range_zero, Finset.sum_empty]

theorem posZ_HZ {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) : PosZ (HZ M) :=
  PosZ.of_coeff (fun j => Finset.range j) (fun _ ℓ => 2 / ((ℓ : ℝ) + 1)) (fun ℓ => aZ M ^ (ℓ + 1))
    (fun _ ℓ => by positivity) (posZ_aZ_pow hM) (coeff_HZ M)

theorem evenZ_HZ (M : TrigPoly) : EvenZ (HZ M) :=
  EvenZ.of_coeff (fun j => Finset.range j) (fun _ ℓ => 2 / ((ℓ : ℝ) + 1))
    (fun ℓ => aZ M ^ (ℓ + 1)) (evenZ_aZ_pow M) (coeff_HZ M)

theorem coeff_EZ_HZ (M : TrigPoly) (j : ℕ) :
    coeff j (EZ M) = ∑ r ∈ Finset.range (j + 1),
      ((1 : ℝ) / r.factorial) • coeff j (e1Z * HZ M ^ r) := by
  have hC : ∀ F : CZ, e1Z * F = C (AddMonoidAlgebra.single 0 ((powF 1 : ConvFn) : CU)) * F :=
    fun F => rfl
  rw [lemma_12_1_a_CZ, hC, coeff_C_mul, coeff_subst_range _ (constantCoeff_HZ M), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, ← coeff_C_mul, ← hC, coeff_exp]
  congr 1
  simp

theorem posZ_e1Z_mul_HZ_pow {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) (r : ℕ) :
    PosZ (e1Z * HZ M ^ r) := by
  induction r with
  | zero => rw [pow_zero, mul_one]; exact posZ_e1Z
  | succ r ih => rw [pow_succ, ← mul_assoc]; exact ih.mul (posZ_HZ hM)

theorem evenZ_e1Z_mul_HZ_pow (M : TrigPoly) (r : ℕ) : EvenZ (e1Z * HZ M ^ r) := by
  induction r with
  | zero => rw [pow_zero, mul_one]; exact evenZ_ιZ _
  | succ r ih => rw [pow_succ, ← mul_assoc]; exact ih.mul (evenZ_HZ M)

theorem posZ_EZ {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) : PosZ (EZ M) :=
  PosZ.of_coeff (fun j => Finset.range (j + 1)) (fun _ r => (1 : ℝ) / r.factorial)
    (fun r => e1Z * HZ M ^ r) (fun _ r => by positivity) (posZ_e1Z_mul_HZ_pow hM)
    (coeff_EZ_HZ M)

theorem evenZ_EZ (M : TrigPoly) : EvenZ (EZ M) :=
  EvenZ.of_coeff (fun j => Finset.range (j + 1)) (fun _ r => (1 : ℝ) / r.factorial)
    (fun r => e1Z * HZ M ^ r) (evenZ_e1Z_mul_HZ_pow M) (coeff_EZ_HZ M)

/-! ## `Ê = s * exp_* Ĥ` for the graded families -/

theorem gr_e1Z_mul_HZ_pow {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) (r : ℕ) :
    gr (e1Z * HZ M ^ r) = sPowG (gr (HZ M)) r := by
  induction r with
  | zero => rw [pow_zero, mul_one, gr_e1Z]; rfl
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, gr_mul (posZ_e1Z_mul_HZ_pow hM r) (posZ_HZ hM), ih]
    rfl

theorem gr_e1Z_mul_HZ_pow_eq_zero (M : TrigPoly) {j r : ℕ} (hjr : j < r) (k : ℤ) (s : ℝ) :
    gr (e1Z * HZ M ^ r) j k s = 0 := by
  have hC : e1Z * HZ M ^ r = C (AddMonoidAlgebra.single 0 ((powF 1 : ConvFn) : CU)) * HZ M ^ r :=
    rfl
  simp [gr, hC, coeff_C_mul, coeff_pow_eq_zero (constantCoeff_HZ M) hjr]

/-- **Lemma 12.1, first identity, for the graded families**: `Ê = s * exp_* Ĥ`. -/
theorem gr_EZ {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) : gr (EZ M) = calEG (gr (HZ M)) := by
  funext j k s
  rw [gr_of_coeff (fun j => Finset.range (j + 1)) (fun _ r => (1 : ℝ) / r.factorial)
    (fun r => e1Z * HZ M ^ r) (fun _ r => by positivity) (posZ_e1Z_mul_HZ_pow hM)
    (coeff_EZ_HZ M), calEG, tsum_eq_sum (s := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [gr_e1Z_mul_HZ_pow hM, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  · intro r hr
    rw [Finset.mem_range, not_lt] at hr
    rw [← gr_e1Z_mul_HZ_pow hM, gr_e1Z_mul_HZ_pow_eq_zero M (by omega), mul_zero]

end Separatrix.Borel
