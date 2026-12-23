module

public import Separatrix.Borel.Graded
public import Mathlib.Analysis.LConvolution

/-!
# The product of families is commutative and associative

The proof of Lemma 12.4 rearranges products of
families, as the paper does without comment ("keeping in the sum `ℰ[H]` only the terms ...").

* `econv_comm`, `econv_assoc`: the convolution on `(0, 1]` of functions with values in
  `[0, +∞]` is commutative, and associative for measurable functions. Both are reduced to the
  convolution `lconvolution` of Mathlib: `econv f g` is the restriction to `(0, 1]` of the
  convolution of the restrictions of `f` and `g` (`econv_eq_lconv`).
* `fmul_comm`, `fmul_assoc`, `gmul_comm`, `gmul_assoc`: the same for families and graded families.
* Finite and countable sums and constant factors can be taken out of the products.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-! ## The convolution through `lconvolution` -/

/-- The restriction of a function to `(0, 1]`. -/
def cut (f : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator f

theorem measurable_cut {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (cut f) :=
  hf.indicator measurableSet_Ioc

theorem cut_cut (f : ℝ → ℝ≥0∞) : cut (cut f) = cut f := by
  simp only [cut, indicator_indicator, inter_self]

theorem cut_of_mem (f : ℝ → ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : cut f s = f s :=
  indicator_of_mem hs _

theorem cut_of_notMem (f : ℝ → ℝ≥0∞) {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) 1) : cut f s = 0 :=
  indicator_of_notMem hs _

/-- `econv f g` is the restriction to `(0, 1]` of the convolution of the restrictions. -/
theorem econv_eq_lconv (f g : ℝ → ℝ≥0∞) :
    econv f g = cut (lconvolution (cut f) (cut g) volume) := by
  funext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs, cut_of_mem _ hs, lconvolution_def,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo 0 s
    · have h1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
      have h2 : -t + s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
      rw [indicator_of_mem ht, cut_of_mem _ h1, cut_of_mem _ h2, neg_add_eq_sub]
    · rw [indicator_of_notMem ht]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with h | h
      · rw [cut_of_notMem f (fun h' => by linarith [h'.1]), zero_mul]
      · rw [cut_of_notMem g (fun h' => by linarith [h'.1]), mul_zero]
  · rw [econv_of_notMem _ _ hs, cut_of_notMem _ hs]

/-- The convolution of functions vanishing on `(-∞, 0]` vanishes there. -/
theorem lconv_cut_of_nonpos (f g : ℝ → ℝ≥0∞) {x : ℝ} (hx : x ≤ 0) :
    lconvolution (cut f) (cut g) volume x = 0 := by
  rw [lconvolution_def]
  have h : ∀ y, cut f y * cut g (-y + x) = 0 := by
    intro y
    by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · rw [cut_of_notMem g (fun h => by linarith [h.1, hy.1]), mul_zero]
    · rw [cut_of_notMem f hy, zero_mul]
  simp only [h, lintegral_const, zero_mul]

theorem cut_lconv_cut_left {A : ℝ → ℝ≥0∞} (hA : ∀ y ≤ 0, A y = 0) (g : ℝ → ℝ≥0∞) :
    cut (lconvolution (cut A) (cut g) volume) = cut (lconvolution A (cut g) volume) := by
  funext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [cut_of_mem _ hs, cut_of_mem _ hs, lconvolution_def, lconvolution_def]
    congr 1
    funext y
    by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · rw [cut_of_mem _ hy]
    · rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h | h
      · rw [cut_of_notMem _ (fun h' => by linarith [h'.1]), hA y h]
      · rw [cut_of_notMem g (fun h' => by linarith [h'.1, hs.2]), mul_zero, mul_zero]
  · rw [cut_of_notMem _ hs, cut_of_notMem _ hs]

theorem cut_lconv_cut_right (f : ℝ → ℝ≥0∞) {B : ℝ → ℝ≥0∞} (hB : ∀ y ≤ 0, B y = 0) :
    cut (lconvolution (cut f) (cut B) volume) = cut (lconvolution (cut f) B volume) := by
  funext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [cut_of_mem _ hs, cut_of_mem _ hs, lconvolution_def, lconvolution_def]
    congr 1
    funext y
    by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · by_cases hz : -y + s ∈ Ioc (0 : ℝ) 1
      · rw [cut_of_mem _ hz]
      · have hz0 : -y + s ≤ 0 := by
          by_contra h
          exact hz ⟨lt_of_not_ge h, by linarith [hy.1, hs.2]⟩
        rw [cut_of_notMem _ hz, hB _ hz0]
    · rw [cut_of_notMem f hy, zero_mul, zero_mul]
  · rw [cut_of_notMem _ hs, cut_of_notMem _ hs]

/-- The convolution on `(0, 1]` is commutative. -/
theorem econv_comm (f g : ℝ → ℝ≥0∞) : econv f g = econv g f := by
  rw [econv_eq_lconv, econv_eq_lconv, lconvolution_comm]

/-- The convolution on `(0, 1]` is associative for measurable functions. -/
theorem econv_assoc {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : econv (econv f g) h = econv f (econv g h) := by
  have hL : econv (econv f g) h
      = cut (lconvolution (lconvolution (cut f) (cut g) volume) (cut h) volume) := by
    rw [econv_eq_lconv (econv f g), econv_eq_lconv f g, cut_cut,
      cut_lconv_cut_left (fun y hy => lconv_cut_of_nonpos f g hy)]
  have hR : econv f (econv g h)
      = cut (lconvolution (cut f) (lconvolution (cut g) (cut h) volume) volume) := by
    rw [econv_eq_lconv f (econv g h), econv_eq_lconv g h, cut_cut,
      cut_lconv_cut_right f (fun y hy => lconv_cut_of_nonpos g h hy)]
  rw [hL, hR, lconvolution_assoc (measurable_cut hf) (measurable_cut hg) (measurable_cut hh)]

/-! ## Sums and constants -/

theorem econv_sum_left {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ) :
    econv (fun t => ∑ i ∈ S, f i t) g s = ∑ i ∈ S, econv (f i) g s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs, Finset.sum_mul]
    exact lintegral_finsetSum S fun i _ => measurable_mul_sub (hf i) hg s
  · simp only [econv_of_notMem _ _ hs, Finset.sum_const_zero]

theorem econv_sum_right {ι : Type*} (S : Finset ι) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {g : ι → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) (s : ℝ) :
    econv f (fun t => ∑ i ∈ S, g i t) s = ∑ i ∈ S, econv f (g i) s := by
  rw [econv_comm, econv_sum_left S hg hf]
  simp only [econv_comm]

theorem fmul_sum_left {ι : Type*} (S : Finset ι) {X : ι → Fam} (hX : ∀ i, FamMeas (X i))
    {Y : Fam} (hY : FamMeas Y) (k : ℤ) (s : ℝ) :
    fmul (fun k s => ∑ i ∈ S, X i k s) Y k s = ∑ i ∈ S, fmul (X i) Y k s := by
  simp only [fmul]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  congr 1
  funext k₁
  exact econv_sum_left S (fun i => hX i k₁) (hY _) s

theorem fmul_sum_right {ι : Type*} (S : Finset ι) {X : Fam} (hX : FamMeas X) {Y : ι → Fam}
    (hY : ∀ i, FamMeas (Y i)) (k : ℤ) (s : ℝ) :
    fmul X (fun k s => ∑ i ∈ S, Y i k s) k s = ∑ i ∈ S, fmul X (Y i) k s := by
  simp only [fmul]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  congr 1
  funext k₁
  exact econv_sum_right S (hX k₁) (fun i => hY i _) s

theorem fmul_tsum_const_left {X : ℕ → Fam} (hX : ∀ r, FamMeas (X r)) (c : ℕ → ℝ≥0∞) {Y : Fam}
    (hY : FamMeas Y) (k : ℤ) (s : ℝ) :
    fmul (fun k s => ∑' r, c r * X r k s) Y k s = ∑' r, c r * fmul (X r) Y k s := by
  simp only [fmul]
  have h : ∀ k₁, econv (fun t => ∑' r, c r * X r k₁ t) (Y (k - k₁)) s
      = ∑' r, c r * econv (X r k₁) (Y (k - k₁)) s := by
    intro k₁
    rw [econv_tsum_left (fun r => (hX r k₁).const_mul (c r)) (hY _)]
    congr 1
    funext r
    exact econv_const_mul_left (c r) (hX r k₁) (hY _) s
  simp only [h]
  rw [tsum_comm]
  congr 1
  funext r
  rw [ENNReal.tsum_mul_left]

/-! ## Commutativity and associativity of the product of families -/

theorem fmul_comm (A B : Fam) : fmul A B = fmul B A := by
  funext k s
  simp only [fmul]
  rw [← (Equiv.subLeft k).tsum_eq fun k₁ => econv (B k₁) (A (k - k₁)) s]
  congr 1
  funext k₁
  rw [Equiv.subLeft_apply, sub_sub_cancel, econv_comm]

theorem fmul_assoc {A B C : Fam} (hA : FamMeas A) (hB : FamMeas B) (hC : FamMeas C) :
    fmul (fmul A B) C = fmul A (fmul B C) := by
  funext k s
  have hL : ∀ k₁, econv (fmul A B k₁) (C (k - k₁)) s
      = ∑' k₂, econv (A k₂) (econv (B (k₁ - k₂)) (C (k - k₁))) s := by
    intro k₁
    change econv (fun t => ∑' k₂, econv (A k₂) (B (k₁ - k₂)) t) (C (k - k₁)) s = _
    rw [econv_tsum_left (fun k₂ => measurable_econv (hA k₂) (hB _)) (hC _)]
    congr 1
    funext k₂
    rw [econv_assoc (hA k₂) (hB _) (hC _)]
  have hR : ∀ k₂, econv (A k₂) (fmul B C (k - k₂)) s
      = ∑' m, econv (A k₂) (econv (B m) (C (k - k₂ - m))) s := by
    intro k₂
    exact econv_tsum_right (hA k₂) (fun m => measurable_econv (hB m) (hC _)) s
  change ∑' k₁, econv (fmul A B k₁) (C (k - k₁)) s = ∑' k₂, econv (A k₂) (fmul B C (k - k₂)) s
  simp only [hL, hR]
  rw [tsum_comm]
  congr 1
  funext k₂
  rw [← (Equiv.addLeft k₂).tsum_eq]
  congr 1
  funext m
  rw [Equiv.coe_addLeft, add_sub_cancel_left, sub_add_eq_sub_sub]

theorem gmul_comm (a b : GFam) : gmul a b = gmul b a := by
  funext j k s
  simp only [gmul]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, fmul_comm]

theorem gmul_sum_left {a b : GFam} (ha : GMeas a) (hb : GMeas b) (c : GFam) (hc : GMeas c)
    (j : ℕ) (k : ℤ) (s : ℝ) :
    gmul (gmul a b) c j k s
      = ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal p.1,
          fmul (fmul (a q.1) (b q.2)) (c p.2) k s := by
  simp only [gmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact fmul_sum_left _ (fun q : ℕ × ℕ => (ha q.1).fmul (hb q.2)) (hc p.2) k s

theorem gmul_assoc {a b c : GFam} (ha : GMeas a) (hb : GMeas b) (hc : GMeas c) :
    gmul (gmul a b) c = gmul a (gmul b c) := by
  funext j k s
  rw [gmul_sum_left ha hb c hc]
  have hR : gmul a (gmul b c) j k s
      = ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal p.2,
          fmul (a p.1) (fmul (b q.1) (c q.2)) k s := by
    simp only [gmul]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact fmul_sum_right _ (ha p.1) (fun q : ℕ × ℕ => (hb q.1).fmul (hc q.2)) k s
  rw [hR]
  have hA : ∀ i l m, fmul (fmul (a i) (b l)) (c m) = fmul (a i) (fmul (b l) (c m)) :=
    fun i l m => fmul_assoc (ha i) (hb l) (hc m)
  simp only [Finset.sum_sigma', hA]
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
    omega
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
    omega
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
    omega
  · intro x _
    rfl

theorem gmul_tsum_const_left {A : ℕ → GFam} (hA : ∀ r, GMeas (A r)) (c : ℕ → ℝ≥0∞) {b : GFam}
    (hb : GMeas b) (j : ℕ) (k : ℤ) (s : ℝ) :
    gmul (fun j k s => ∑' r, c r * A r j k s) b j k s = ∑' r, c r * gmul (A r) b j k s := by
  simp only [gmul]
  have h : ∀ p : ℕ × ℕ, fmul (fun k s => ∑' r, c r * A r p.1 k s) (b p.2) k s
      = ∑' r, c r * fmul (A r p.1) (b p.2) k s :=
    fun p => fmul_tsum_const_left (fun r => hA r p.1) c (hb p.2) k s
  simp only [h]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  congr 1
  funext r
  rw [Finset.mul_sum]

end Separatrix.Borel
