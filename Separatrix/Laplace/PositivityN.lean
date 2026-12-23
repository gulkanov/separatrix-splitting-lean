module

public import Separatrix.Laplace.HatComplex

/-!
# Lemma 11.9 for every step `N` of the frequency lattice

If all the frequencies of `M` are multiples of `N ≥ 1` and `M̂_n ≥ 0` for all `n`, then the
functions `Ŷ^{[n]}_{(j)}`, `Ê^{[n]}_{(j)}` are real and nonnegative on `[0, N)`. The case `N = 2`,
for the real functions of Definition 1.1, is `Separatrix.Borel.lemma_11_9`.

* `NNR z`: the complex number `z` is real and nonnegative; `NNR.integral`: integrals.
* `NNR_QC_YC`, `NNR_YpowC`: the functions `Q̂`, `Ŷ` and the convolution powers.
* `lemma_11_9_N`: **Lemma 11.9**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Metric Set Real Separatrix.Borel Filter Topology
open scoped Interval

/-- `z` is a nonnegative real number. -/
def NNR (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

theorem NNR.ofReal {r : ℝ} (hr : 0 ≤ r) : NNR (r : ℂ) := ⟨by simpa using hr, by simp⟩

theorem NNR.eq {z : ℂ} (h : NNR z) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using h.2

theorem NNR.zero : NNR 0 := ⟨le_rfl, rfl⟩

theorem NNR.add {z w : ℂ} (hz : NNR z) (hw : NNR w) : NNR (z + w) :=
  ⟨by rw [add_re]; exact add_nonneg hz.1 hw.1, by rw [add_im, hz.2, hw.2, add_zero]⟩

theorem NNR.mul {z w : ℂ} (hz : NNR z) (hw : NNR w) : NNR (z * w) := by
  rw [hz.eq, hw.eq, ← Complex.ofReal_mul]
  exact NNR.ofReal (mul_nonneg hz.1 hw.1)

theorem NNR.div {z w : ℂ} (hz : NNR z) (hw : NNR w) : NNR (z / w) := by
  rw [hz.eq, hw.eq, ← Complex.ofReal_div]
  exact NNR.ofReal (div_nonneg hz.1 hw.1)

theorem NNR.sum {ι : Type*} (S : Finset ι) {F : ι → ℂ} (h : ∀ i ∈ S, NNR (F i)) :
    NNR (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using NNR.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- The square of a real number. -/
theorem NNR.sq {z : ℂ} {r : ℝ} (h : z = r) : NNR (z ^ 2) := by
  rw [h, ← Complex.ofReal_pow]
  exact NNR.ofReal (sq_nonneg r)

theorem NNR.fourth {z : ℂ} {r : ℝ} (h : z = r) : NNR (z ^ 4) := by
  rw [h, ← Complex.ofReal_pow]
  exact NNR.ofReal (by positivity)

theorem isClosed_NNR : IsClosed {z : ℂ | NNR z} :=
  (isClosed_le continuous_const continuous_re).inter (isClosed_eq continuous_im continuous_const)

/-- The integral of a function with nonnegative real values. -/
theorem NNR.integral {F : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ t ∈ Ioo 0 x, NNR (F t)) :
    NNR (∫ t in (0 : ℝ)..x, F t) := by
  rw [intervalIntegral.integral_of_le hx, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => (h t ht).eq,
    integral_complex_ofReal]
  exact NNR.ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht => (h t ht).1)

theorem mem_Omega_of_real {N x : ℝ} (h0 : 0 ≤ x) (hN : x < N) : (x : ℂ) ∈ Omega N := by
  intro _
  rw [ofReal_re, abs_of_nonneg h0]
  exact hN

section

variable {M : TrigPoly} {N : ℕ}

/-- `Q̂^{[n]}_{(j)} ≥ 0` and `Ŷ^{[n]}_{(j)} ≥ 0` on `[0, N)`. -/
theorem NNR_QC_YC (hN : 0 < N) (hM : M.PeriodN N) (hpos : ∀ n, 0 ≤ M.coeff n) (j : ℕ) :
    (∀ n : ℤ, ∀ t : ℝ, 0 ≤ t → t < N → NNR (QC M j n t)) ∧
      ∀ n : ℤ, ∀ s : ℝ, 0 ≤ s → s < N → NNR (YC M j n s) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hc : ∀ (i : ℕ) (n : ℤ) {t : ℝ}, t < N →
        ContinuousOn (fun u : ℝ => YC M i n u) (Icc 0 t) := fun i n t ht =>
      (classA_YC hN hM i n).diff.continuousOn.comp continuous_ofReal.continuousOn
        fun _ hu => mem_Omega_of_real hu.1 (lt_of_le_of_lt hu.2 ht)
    have hQ : ∀ n : ℤ, ∀ t : ℝ, 0 ≤ t → t < N → NNR (QC M j n t) := by
      intro n t ht0 htN
      rw [QC_eq']
      have h2 : NNR (1 / 2 : ℂ) := by
        have := NNR.ofReal (r := 1 / 2) (by norm_num)
        push_cast at this
        exact this
      refine h2.mul (NNR.sum _ fun j₁ hj₁ => NNR.sum _ fun n₁ _ => ?_)
      have hj₁' := Finset.mem_Ioo.mp hj₁
      rw [kconv_ofReal _ ht0 (hc j₁ n₁ htN) (hc (j - j₁) (n - n₁) htN)]
      refine NNR.integral ht0 fun u hu => ?_
      refine (NNR.mul (NNR.sq (r := (n₁ : ℝ) - ((n - n₁ : ℤ) : ℝ) + t - 2 * u) ?_)
        ((ih j₁ hj₁'.2).2 n₁ u hu.1.le (hu.2.trans htN))).mul ?_
      · push_cast
        ring
      · rw [show ((t : ℂ) - u) = ((t - u : ℝ) : ℂ) by push_cast; ring]
        exact (ih (j - j₁) (by omega)).2 (n - n₁) (t - u) (by linarith [hu.2]) (by linarith [hu.1])
    refine ⟨hQ, fun n s hs0 hsN => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · rw [YC]
        simpa using NNR.zero
      · rw [YC]
        by_cases hn0 : n = 0
        · simpa [hn0] using NNR.zero
        · simp only [one_ne_zero, ↓reduceIte, hn0]
          refine NNR.div ((NNR.sq (r := (n : ℝ)) (by push_cast; rfl)).mul
            (NNR.ofReal (hpos n))) (NNR.fourth (r := (n : ℝ) - s) (by push_cast; ring))
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      by_cases hn0 : n = 0
      · subst hn0
        -- the case `s > 0`, and then `s = 0` by continuity
        have hsp : ∀ x : ℝ, 0 < x → x < N → NNR (YC M j 0 x) := by
          intro x hx hxN
          have hY : YC M j 0 x = avg 3 (dslope (fun t => QC M j 0 t) 0) x := by
            rw [YC]
            simp [hj0, hj1]
          rw [hY, avg_dslope_eq (QC_zero M j 0) hx, intZero_ofReal]
          refine NNR.div (NNR.integral hx.le fun t ht => ?_)
            (NNR.fourth (r := x) rfl)
          exact (NNR.sq (r := t) rfl).mul (hQ 0 t ht.1.le (ht.2.trans hxN))
        rcases eq_or_lt_of_le hs0 with h0 | h0
        · rw [← h0]
          have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hcont : ContinuousAt (fun x : ℝ => YC M j 0 x) 0 :=
            ContinuousAt.comp (g := YC M j 0) (f := fun x : ℝ => (x : ℂ))
              ((classA_YC hN hM j 0).diff.continuousOn.continuousAt
                ((isOpen_Omega N).mem_nhds (by simpa using mem_Omega_of_real le_rfl hN0)))
              continuous_ofReal.continuousAt
          refine isClosed_NNR.mem_of_tendsto (hcont.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))) ?_
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN0)] with x hx hxN
          exact hsp x hx hxN
        · exact hsp s h0 hsN
      · have hY : YC M j n s
            = intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) s / ((n : ℂ) - s) ^ 4 := by
          rw [YC]
          simp [hj0, hj1, hn0]
        rw [hY, intZero_ofReal]
        refine NNR.div (NNR.integral hs0 fun t ht => ?_)
          (NNR.fourth (r := (n : ℝ) - s) (by push_cast; ring))
        exact (NNR.sq (r := (n : ℝ) - t) (by push_cast; ring)).mul
          (hQ n t ht.1.le (ht.2.trans hsN))

/-- The convolution of two functions that are nonnegative on `[0, N)`. -/
theorem NNR.convA {F G : ℂ → ℂ} {x : ℝ} (hx0 : 0 ≤ x) (hxN : x < N)
    (hF : ∀ t : ℝ, 0 ≤ t → t < N → NNR (F t)) (hG : ∀ t : ℝ, 0 ≤ t → t < N → NNR (G t)) :
    NNR (_root_.Separatrix.Laplace.convA F G x) := by
  rw [convA_ofReal]
  refine NNR.integral hx0 fun t ht => (hF t ht.1.le (ht.2.trans hxN)).mul ?_
  rw [show ((x : ℂ) - t) = ((x - t : ℝ) : ℂ) by push_cast; ring]
  exact hG (x - t) (by linarith [ht.2]) (by linarith [ht.1])

theorem NNR_YpowC (hN : 0 < N) (hM : M.PeriodN N) (hpos : ∀ n, 0 ≤ M.coeff n) (r : ℕ) :
    ∀ (j : ℕ) (n : ℤ) (x : ℝ), 0 ≤ x → x < N → NNR (YpowC M r j n x) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro j n x hx0 hxN
    match r, ih with
    | 0, _ => exact NNR.zero
    | 1, _ => exact (NNR_QC_YC hN hM hpos j).2 n x hx0 hxN
    | r + 2, ih =>
      change NNR (∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
        convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) x)
      exact NNR.sum _ fun j₁ _ => NNR.sum _ fun n₁ _ => NNR.convA hx0 hxN
        (fun t h0 h1 => (NNR_QC_YC hN hM hpos j₁).2 n₁ t h0 h1)
        fun t h0 h1 => ih (r + 1) (by omega) (j - j₁) (n - n₁) t h0 h1

/-- **Lemma 11.9** for every step `N ≥ 1` of the frequency lattice: if `M̂_n ≥ 0` for all `n`, then
`Ŷ^{[n]}_{(j)}(s) ≥ 0` and `Ê^{[n]}_{(j)}(s) ≥ 0` for `0 ≤ s < N` (these numbers are real). -/
theorem lemma_11_9_N (hN : 0 < N) (hM : M.PeriodN N) (hpos : ∀ n, 0 ≤ M.coeff n) (j : ℕ) (n : ℤ)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) N) :
    ((YC M j n s).im = 0 ∧ 0 ≤ (YC M j n s).re) ∧
      (EhatC M j n s).im = 0 ∧ 0 ≤ (EhatC M j n s).re := by
  have h1 := (NNR_QC_YC hN hM hpos j).2 n s hs.1 hs.2
  have h2 : NNR (EhatC M j n s) := by
    by_cases hj : j = 0
    · by_cases hn0 : n = 0
      · simpa [EhatC, hj, hn0] using NNR.ofReal hs.1
      · simpa [EhatC, hj, hn0] using NNR.zero
    · simp only [EhatC, hj, ite_false]
      refine NNR.sum _ fun r _ => NNR.convA hs.1 hs.2 (fun t h0 _ => ?_)
        fun t h0 h1 => NNR_YpowC hN hM hpos r j n t h0 h1
      have h3 := NNR.ofReal (r := t ^ (r + 1) / (r.factorial : ℝ)) (by positivity)
      push_cast at h3
      exact h3
  exact ⟨⟨h1.2, h1.1⟩, h2.2, h2.1⟩

end

end Separatrix.Laplace
