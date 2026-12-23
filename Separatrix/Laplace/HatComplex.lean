module

public import Separatrix.Laplace.ClassA
public import Separatrix.Borel.Positivity

/-!
# The functions of Definition 1.1 in the complex plane (Section 11.3, Step 1)

All the frequencies of the background `M` are multiples of an integer `N ≥ 2`
(`TrigPoly.PeriodN`, `TrigPoly.Gap`); the problem itself needs only `N = 2`.

* More closure properties of `𝔸_N`: constants, finite sums, products by `(a - s)` and by powers of
  `s`, the weighted averages `∫₀¹ τ^k f(τ s) dτ`, and the convolution with the kernel of (1.10).
* `YC`, `QC`, `YpowC`, `EhatC`: `Ŷ^{[n]}_{(j)}`, `Q̂^{[n]}_{(j)}`, `(Ŷ^{*r})^{[n]}_{(j)}`,
  `Ê^{[n]}_{(j)}` for complex `s`, by the recursion of Definition 1.1 written with the operations
  of the class. For `n = 0` the factor `s^{-4}` in (1.9) is built in:
  `s^{-4} ∫₀ˢ t² Q̂(t) dt = ∫₀¹ τ³ q(τ s) dτ` with `q = Q̂(t)/t`. The indices of the sums run over
  all integers; the terms outside `Nℤ` vanish (`YC_QC_eq_zero_of_not_dvd`), so these are the
  functions of Section 11, "in which the indices range over `Nℤ`" (`QC_eq_lattice`).
* `classA_YC`, `classA_EhatC`: these functions belong to `𝔸_N`. This is the first statement of
  Proposition 11.1 (analyticity in `Ω_N`) together with the growth bounds.
* `QC_YC_ofReal`, `EhatC_ofReal`: for `N = 2` they agree with the real functions of Definition 1.1.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Metric Set Real Separatrix.Borel
open scoped Interval

/-! ## More closure properties -/

theorem ClassA.const {N : ℝ} (c : ℂ) : ClassA N (fun _ => c) :=
  ⟨differentiableOn_const c, fun _ _ => ⟨‖c‖, 0, fun s _ => by simp⟩⟩

theorem ClassA.zero {N : ℝ} : ClassA N (fun _ => 0) := by
  simpa using ClassA.const (N := N) 0

theorem ClassA.sub {N : ℝ} {f g : ℂ → ℂ} (hf : ClassA N f) (hg : ClassA N g) :
    ClassA N (fun s => f s - g s) := by
  have h := hf.add (hg.const_mul (-1))
  have he : (fun s => f s + -1 * g s) = fun s => f s - g s := by
    funext s
    ring
  rwa [he] at h

theorem ClassA.sum {N : ℝ} {ι : Type*} (S : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ S, ClassA N (F i)) : ClassA N (fun s => ∑ i ∈ S, F i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ClassA.zero (N := N)
  | insert i S hi ih =>
    have h := (hF i (Finset.mem_insert_self i S)).add
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
    have he : (fun s => F i s + ∑ k ∈ S, F k s) = fun s => ∑ k ∈ insert i S, F k s := by
      funext s
      rw [Finset.sum_insert hi]
    rwa [he] at h

/-- Multiplication by `a - s`. -/
theorem ClassA.sub_mul {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) (a : ℂ) :
    ClassA N (fun s => (a - s) * f s) := by
  have h := (hf.const_mul a).sub hf.mul_id
  have he : (fun s => a * f s - s * f s) = fun s => (a - s) * f s := by
    funext s
    ring
  rwa [he] at h

/-- Multiplication by `s^k`. -/
theorem ClassA.pow_mul {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) (k : ℕ) :
    ClassA N (fun s => s ^ k * f s) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := ih.mul_id
    have he : (fun s => s * (s ^ k * f s)) = fun s => s ^ (k + 1) * f s := by
      funext s
      ring
    rwa [he] at h

theorem ClassA.pow {N : ℝ} (k : ℕ) : ClassA N (fun s => s ^ k) := by
  simpa using (ClassA.const (N := N) 1).pow_mul k

/-! ## Weighted averages `∫₀¹ τ^k f(τ s) dτ` -/

/-- `∫₀¹ τ^k f(τ s) dτ`. For `k = 3` and `f(t) = Q̂(t)/t` this is `s^{-4} ∫₀ˢ t² Q̂(t) dt`. -/
def avg (k : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℂ := ∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ k * f ((τ : ℂ) * s)

theorem ClassA.avg {N : ℝ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) (k : ℕ) :
    ClassA N (avg k f) := by
  have hcf : ContinuousOn f (Omega N) := hf.diff.continuousOn
  have hdf : ContinuousOn (_root_.deriv f) (Omega N) :=
    (hf.diff.deriv (isOpen_Omega N)).continuousOn
  have hmaps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (Omega N ×ˢ Icc 0 1) (Omega N) :=
    fun p hp => ofReal_mul_mem_Omega hN hp.1 hp.2
  have hτc : Continuous fun p : ℂ × ℝ => (p.2 : ℂ) ^ k :=
    (continuous_ofReal.comp continuous_snd).pow k
  refine ⟨differentiableOn_integral_param (isOpen_Omega N)
    (Φ' := fun s τ => (τ : ℂ) ^ k * (_root_.deriv f ((τ : ℂ) * s) * τ)) ?_
    (hτc.continuousOn.mul (hcf.comp continuous_ofReal_mul.continuousOn hmaps))
    (hτc.continuousOn.mul ((hdf.comp continuous_ofReal_mul.continuousOn hmaps).mul
      (continuous_ofReal.comp continuous_snd).continuousOn)), fun δ hδ => ?_⟩
  · intro s hs τ hτ
    exact (hasDerivAt_comp_ofReal_mul hN hf.diff hs hτ).const_mul _
  · obtain ⟨C, K, h⟩ := hf.bound δ hδ
    refine ⟨|C|, K, fun s hs => ?_⟩
    have hint : ‖_root_.Separatrix.Laplace.avg k f s‖ ≤ |C| * (1 + ‖s‖) ^ K * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      have hτk : ‖(τ : ℂ) ^ k‖ ≤ 1 := by
        rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hτ'.1]
        exact pow_le_one₀ hτ'.1 hτ'.2
      calc ‖(τ : ℂ) ^ k * f ((τ : ℂ) * s)‖ ≤ 1 * (|C| * (1 + ‖s‖) ^ K) := by
            rw [norm_mul]
            refine mul_le_mul hτk ?_ (norm_nonneg _) zero_le_one
            calc ‖f ((τ : ℂ) * s)‖ ≤ C * (1 + ‖(τ : ℂ) * s‖) ^ K :=
                  h _ (ofReal_mul_mem_Sigma hN.le hs hτ')
              _ ≤ |C| * (1 + ‖(τ : ℂ) * s‖) ^ K :=
                  mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by positivity) K)
              _ ≤ |C| * (1 + ‖s‖) ^ K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                  (by positivity) (by linarith [norm_ofReal_mul_le hτ' s]) K) (abs_nonneg C)
        _ = |C| * (1 + ‖s‖) ^ K := one_mul _
    rwa [sub_zero, abs_one, mul_one] at hint

/-! ## The convolution with the kernel of (1.10) -/

/-- `∫₀ᵗ (a + t - 2u)² f(u) g(t - u) du`, written as a sum of three convolutions using
`(a + t - 2u)² = (a - u)² + 2 (a - u)(t - u) + (t - u)²`. With `a = n₁ - n₂` this is the
integral in (1.10). -/
def kconv (a : ℂ) (f g : ℂ → ℂ) (t : ℂ) : ℂ :=
  convA (fun u => (a - u) ^ 2 * f u) g t + 2 * convA (fun u => (a - u) * f u) (fun u => u * g u) t
    + convA f (fun u => u ^ 2 * g u) t

theorem ClassA.kconv {N : ℝ} (hN : 0 < N) {f g : ℂ → ℂ} (hf : ClassA N f) (hg : ClassA N g)
    (a : ℂ) : ClassA N (kconv a f g) := by
  have h1 : ClassA N (fun u => (a - u) ^ 2 * f u) := by
    have h := (hf.sub_mul a).sub_mul a
    have he : (fun u => (a - u) * ((a - u) * f u)) = fun u => (a - u) ^ 2 * f u := by
      funext u
      ring
    rwa [he] at h
  have h2 : ClassA N (fun u => u ^ 2 * g u) := hg.pow_mul 2
  exact (((h1.convA hN hg).add ((hf.sub_mul a).convA hN hg.mul_id |>.const_mul 2)).add
    (hf.convA hN h2))

/-! ## Backgrounds with frequencies in `Nℤ` -/

/-- The integers of absolute value at most `B`. -/
def ints (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) B

theorem mem_ints_iff {B : ℕ} {n : ℤ} : n ∈ ints B ↔ |n| ≤ B := by
  simp only [ints, Finset.mem_Icc, abs_le]

theorem ints_mono {A B : ℕ} (h : A ≤ B) : ints A ⊆ ints B := fun n hn => by
  rw [mem_ints_iff] at hn ⊢
  exact hn.trans (by exact_mod_cast h)

/-- The profile `g` has period `2π/N`: `ĝ_k = 0` unless `N ∣ k`. -/
def _root_.Separatrix.Borel.TrigPoly.PeriodN (g : TrigPoly) (N : ℕ) : Prop :=
  ∀ k : ℤ, ¬((N : ℤ) ∣ k) → g.coeff k = 0

/-- **The backgrounds of Section 11**: all the frequencies are multiples of an integer `N ≥ 2`. -/
def _root_.Separatrix.Borel.TrigPoly.Gap (M : TrigPoly) : Prop := ∃ N : ℕ, 2 ≤ N ∧ M.PeriodN N

/-- A background of period `π` is the case `N = 2`. -/
theorem _root_.Separatrix.Borel.TrigPoly.PeriodPi.gap {M : TrigPoly} (hM : M.PeriodPi) : M.Gap :=
  ⟨2, le_rfl, fun k hk => hM k (Int.not_even_iff_odd.mp fun he =>
    hk (by exact_mod_cast he.two_dvd))⟩

/-- `𝔸_N ⊆ 𝔸_{N'}` for `N' ≤ N`. -/
theorem ClassA.mono {N N' : ℝ} (h : N' ≤ N) {f : ℂ → ℂ} (hf : ClassA N f) : ClassA N' f := by
  refine ⟨hf.diff.mono fun s hs h0 => (hs h0).trans_le h, fun δ hδ => ?_⟩
  obtain ⟨C, K, hC⟩ := hf.bound δ hδ
  refine ⟨C, K, fun s hs => hC s ?_⟩
  rcases hs with hs | hs
  · exact Or.inl hs
  · exact Or.inr (closedBall_subset_closedBall (by linarith) hs)

/-! ## The functions of Definition 1.1 for complex `s` -/

mutual

/-- `Ŷ^{[n]}_{(j)}(s)` for complex `s`: formula (1.8) for `j = 1`, formula (1.9) for `j ≥ 2`
(for `n = 0` in the form `∫₀¹ τ³ q(τ s) dτ`, `q(t) = Q̂(t)/t`), and `0` for `j = 0`. -/
def YC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  if j = 0 then 0
  else if j = 1 then (if n = 0 then 0 else (n : ℂ) ^ 2 * (M.coeff n : ℂ) / ((n : ℂ) - s) ^ 4)
  else if n = 0 then avg 3 (dslope (fun t => QC M j 0 t) 0) s
  else intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) s / ((n : ℂ) - s) ^ 4
termination_by (j, 1)
decreasing_by all_goals exact Prod.Lex.right _ Nat.zero_lt_one

/-- `Q̂^{[n]}_{(j)}(t)` for complex `t`, formula (1.10). -/
def QC (M : TrigPoly) (j : ℕ) (n : ℤ) (t : ℂ) : ℂ :=
  1 / 2 * ∑ j₁ ∈ (Finset.Ioo 0 j).attach, ∑ n₁ ∈ ints (j * M.deg),
    kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
      (fun u => YC M (j - j₁) (n - n₁) u) t
termination_by (j, 0)
decreasing_by
  all_goals
    have h := Finset.mem_Ioo.mp j₁.property
    exact Prod.Lex.left _ _ (by omega)

end

/-- `(Ŷ^{*r})^{[n]}_{(j)}` for complex `s`. -/
def YpowC (M : TrigPoly) : ℕ → ℕ → ℤ → ℂ → ℂ
  | 0, _, _, _ => 0
  | 1, j, n, s => YC M j n s
  | r + 2, j, n, s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
      convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) s

/-- `Ê^{[n]}_{(j)}` for complex `s`, formula (1.11). -/
def EhatC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  if j = 0 then (if n = 0 then s else 0)
  else ∑ r ∈ Finset.Icc 1 j, convA (fun t => t ^ (r + 1) / (r.factorial : ℂ)) (YpowC M r j n) s

/-! ## The vanishing modes -/

theorem kconv_zero_left (a : ℂ) (g : ℂ → ℂ) : kconv a (fun _ => 0) g = fun _ => 0 := by
  funext t
  simp [kconv, convA]

theorem kconv_zero_right (a : ℂ) (f : ℂ → ℂ) : kconv a f (fun _ => 0) = fun _ => 0 := by
  funext t
  simp [kconv, convA]

theorem QC_eq (M : TrigPoly) (j : ℕ) (n : ℤ) :
    QC M j n = fun t => 1 / 2 * ∑ j₁ ∈ (Finset.Ioo 0 j).attach, ∑ n₁ ∈ ints (j * M.deg),
      kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
        (fun u => YC M (j - j₁) (n - n₁) u) t := by
  funext t
  rw [QC]

theorem QC_eq' (M : TrigPoly) (j : ℕ) (n : ℤ) (t : ℂ) :
    QC M j n t = 1 / 2 * ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
      kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
        (fun u => YC M (j - j₁) (n - n₁) u) t := by
  rw [QC]
  congr 1
  exact Finset.sum_attach (Finset.Ioo 0 j) fun j₁ => ∑ n₁ ∈ ints (j * M.deg),
    kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
      (fun u => YC M (j - j₁) (n - n₁) u) t

/-- **The support of the modes**: if the sets `P j` of integers contain `0`, `P a + P b ⊆ P (a + b)`
and `P 1` contains the frequencies of `M`, then `Ŷ^{[n]}_{(j)} = Q̂^{[n]}_{(j)} = 0` for
`n ∉ P j`. -/
theorem YC_QC_eq_zero_of (M : TrigPoly) {P : ℕ → ℤ → Prop} (h0 : ∀ j, P j 0)
    (hadd : ∀ a b m n, P a m → P b n → P (a + b) (m + n)) (h1 : ∀ n, ¬ P 1 n → M.coeff n = 0)
    (j : ℕ) : ∀ n : ℤ, ¬ P j n → (∀ s, QC M j n s = 0) ∧ (∀ s, YC M j n s = 0) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn
    have hQ : ∀ s, QC M j n s = 0 := by
      intro s
      rw [QC_eq']
      have hterm : ∀ j₁ ∈ Finset.Ioo 0 j, ∀ n₁ ∈ ints (j * M.deg),
          kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
            (fun u => YC M (j - j₁) (n - n₁) u) s = 0 := by
        intro j₁ hj₁ n₁ _
        rw [Finset.mem_Ioo] at hj₁
        by_cases h2 : P j₁ n₁
        · have h3 : ¬ P (j - j₁) (n - n₁) := by
            intro h3
            apply hn
            have h4 := hadd _ _ _ _ h2 h3
            rwa [Nat.add_sub_cancel' hj₁.2.le, add_sub_cancel] at h4
          have hz : (fun u => YC M (j - j₁) (n - n₁) u) = fun _ => 0 :=
            funext ((ih (j - j₁) (by omega) _ h3).2)
          rw [hz, kconv_zero_right]
        · have hz : (fun u => YC M j₁ n₁ u) = fun _ => 0 := funext ((ih j₁ hj₁.2 _ h2).2)
          rw [hz, kconv_zero_left]
      rw [Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun n₁ hn₁ =>
        hterm j₁ hj₁ n₁ hn₁, mul_zero]
    refine ⟨hQ, fun s => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · rw [YC]
        simp
      · rw [YC]
        simp [h1 n hn]
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hn (h0 j)
      have hG : (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) = fun _ => 0 := by
        funext t
        rw [hQ t, mul_zero]
      rw [YC]
      simp only [hj0, hj1, hn0, ↓reduceIte, hG]
      simp [intZero]

/-- **`Ŷ^{[n]}_{(j)}` and `Q̂^{[n]}_{(j)}` vanish for `|n| > j deg M`.** -/
theorem YC_QC_eq_zero (M : TrigPoly) (j : ℕ) (n : ℤ) (hn : n ∉ ints (j * M.deg)) :
    (∀ s, QC M j n s = 0) ∧ (∀ s, YC M j n s = 0) := by
  refine YC_QC_eq_zero_of M (P := fun j n => |n| ≤ ((j * M.deg : ℕ) : ℤ))
    (fun j => by rw [abs_zero]; positivity)
    (fun a b m n h2 h3 => ?_) (fun n h => ?_) j n fun h => hn (mem_ints_iff.mpr h)
  · have h4 := abs_add_le m n
    rw [add_mul, Nat.cast_add]
    linarith
  · refine M.coeff_eq_zero n ?_
    rw [one_mul] at h
    exact not_le.mp h

/-- **`Ŷ^{[n]}_{(j)}` and `Q̂^{[n]}_{(j)}` vanish for `n ∉ Nℤ`** if the frequencies of `M` are
multiples of `N`. -/
theorem YC_QC_eq_zero_of_not_dvd {M : TrigPoly} {N : ℕ} (hM : M.PeriodN N) (j : ℕ) {n : ℤ}
    (hn : ¬((N : ℤ) ∣ n)) : (∀ s, QC M j n s = 0) ∧ (∀ s, YC M j n s = 0) :=
  YC_QC_eq_zero_of M (P := fun _ n => (N : ℤ) ∣ n) (fun _ => dvd_zero _)
    (fun _ _ _ _ h2 h3 => dvd_add h2 h3) (fun n h => hM n h) j n hn

/-- In formula (1.10) the index `n₁` may be restricted to `Nℤ`. -/
theorem QC_eq_lattice {M : TrigPoly} {N : ℕ} (hM : M.PeriodN N) (j : ℕ) (n : ℤ) (t : ℂ) :
    QC M j n t = 1 / 2 * ∑ j₁ ∈ Finset.Ioo 0 j,
      ∑ n₁ ∈ (ints (j * M.deg)).filter (fun n₁ : ℤ => (N : ℤ) ∣ n₁),
        kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
          (fun u => YC M (j - j₁) (n - n₁) u) t := by
  rw [QC_eq']
  congr 1
  refine Finset.sum_congr rfl fun j₁ _ => (Finset.sum_filter_of_ne fun n₁ _ h => ?_).symm
  by_contra hd
  refine h ?_
  have hz : (fun u => YC M j₁ n₁ u) = fun _ => 0 :=
    funext (YC_QC_eq_zero_of_not_dvd hM j₁ hd).2
  rw [hz, kconv_zero_left]

/-! ## Membership in `𝔸_N` -/

theorem le_abs_of_dvd {N : ℕ} {n : ℤ} (hn : (N : ℤ) ∣ n) (h0 : n ≠ 0) :
    (N : ℝ) ≤ |(n : ℝ)| := by
  have h := Int.le_of_dvd (abs_pos.mpr h0) ((dvd_abs _ _).mpr hn)
  exact_mod_cast h

/-- **First statement of Proposition 11.1** (with the growth bounds of the class): all the functions
`Ŷ^{[n]}_{(j)}` and `Q̂^{[n]}_{(j)}` belong to `𝔸_N`. -/
theorem classA_YC_QC {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N) (j : ℕ) :
    (∀ n : ℤ, ClassA N (QC M j n)) ∧ (∀ n : ℤ, ClassA N (YC M j n)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hQ : ∀ n : ℤ, ClassA N (QC M j n) := by
      intro n
      rw [QC_eq]
      refine (ClassA.sum _ fun j₁ _ => ClassA.sum _ fun n₁ hn₁ => ?_).const_mul (1 / 2)
      have hj₁ := Finset.mem_Ioo.mp j₁.property
      exact ClassA.kconv hN0 ((ih j₁ hj₁.2).2 n₁) ((ih (j - j₁) (by omega)).2 (n - n₁)) _
    refine ⟨hQ, fun n => ?_⟩
    by_cases hn : (N : ℤ) ∣ n
    swap
    · have he : YC M j n = fun _ => 0 := funext (YC_QC_eq_zero_of_not_dvd hM j hn).2
      rw [he]
      exact ClassA.zero
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · have he : YC M 0 n = fun _ => 0 := by
          funext s
          rw [YC]
          simp
        rw [he]
        exact ClassA.zero
      · by_cases hn0 : n = 0
        · have he : YC M 1 n = fun _ => 0 := by
            funext s
            rw [YC]
            simp [hn0]
          rw [he]
          exact ClassA.zero
        · have he : YC M 1 n = fun s => (n : ℂ) ^ 2 * (M.coeff n : ℂ) / ((n : ℂ) - s) ^ 4 := by
            funext s
            rw [YC]
            simp [hn0]
          rw [he]
          exact (ClassA.const _).div_sub_pow hN0 (le_abs_of_dvd hn hn0) 4
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      by_cases hn0 : n = 0
      · have he : YC M j n = avg 3 (dslope (fun t => QC M j 0 t) 0) := by
          funext s
          rw [YC]
          simp [hj0, hj1, hn0]
        rw [he]
        exact ((hQ 0).dslope hN0).avg hN0 3
      · have he : YC M j n = fun s =>
            intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) s / ((n : ℂ) - s) ^ 4 := by
          funext s
          rw [YC]
          simp [hj0, hj1, hn0]
        rw [he]
        have h2 : ClassA N (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) := by
          have h := ((hQ n).sub_mul (n : ℂ)).sub_mul (n : ℂ)
          have he2 : (fun t => ((n : ℂ) - t) * (((n : ℂ) - t) * QC M j n t))
              = fun t => ((n : ℂ) - t) ^ 2 * QC M j n t := by
            funext t
            ring
          rwa [he2] at h
        exact (h2.intZero hN0).div_sub_pow hN0 (le_abs_of_dvd hn hn0) 4

theorem classA_YC {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N) (j : ℕ) (n : ℤ) :
    ClassA N (YC M j n) :=
  (classA_YC_QC hN hM j).2 n

theorem classA_YpowC {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N) (r : ℕ) :
    ∀ (j : ℕ) (n : ℤ), ClassA N (YpowC M r j n) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro j n
    match r, ih with
    | 0, _ =>
      have he : YpowC M 0 j n = fun _ => 0 := by
        funext s
        rfl
      rw [he]
      exact ClassA.zero
    | 1, _ =>
      have he : YpowC M 1 j n = YC M j n := by
        funext s
        rfl
      rw [he]
      exact classA_YC hN hM j n
    | r + 2, ih =>
      have he : YpowC M (r + 2) j n = fun s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
          convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) s := by
        funext s
        rfl
      rw [he]
      exact ClassA.sum _ fun j₁ _ => ClassA.sum _ fun n₁ _ =>
        (classA_YC hN hM j₁ n₁).convA hN0 (ih (r + 1) (by omega) (j - j₁) (n - n₁))

/-- `(Ŷ^{*r})^{[n]}_{(j)} = 0` for `n ∉ Nℤ`. -/
theorem YpowC_eq_zero_of_not_dvd {M : TrigPoly} {N : ℕ} (hM : M.PeriodN N) (r : ℕ) :
    ∀ (j : ℕ) (n : ℤ), ¬((N : ℤ) ∣ n) → YpowC M r j n = fun _ => 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro j n hn
    match r, ih with
    | 0, _ => rfl
    | 1, _ => exact funext (YC_QC_eq_zero_of_not_dvd hM j hn).2
    | r + 2, ih =>
      funext s
      change ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
        convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) s = 0
      refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun n₁ _ => ?_
      by_cases h1 : (N : ℤ) ∣ n₁
      · have h2 : ¬((N : ℤ) ∣ n - n₁) := fun h2 => hn (by simpa using dvd_add h1 h2)
        rw [ih (r + 1) (by omega) (j - j₁) (n - n₁) h2]
        simp [convA]
      · have hz : YC M j₁ n₁ = fun _ => 0 := funext (YC_QC_eq_zero_of_not_dvd hM j₁ h1).2
        rw [hz]
        simp [convA]

/-- **`Ê^{[n]}_{(j)} = 0` for `n ∉ Nℤ`.** -/
theorem EhatC_eq_zero_of_not_dvd {M : TrigPoly} {N : ℕ} (hM : M.PeriodN N) (j : ℕ) {n : ℤ}
    (hn : ¬((N : ℤ) ∣ n)) : EhatC M j n = fun _ => 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero _)
  funext s
  by_cases hj : j = 0
  · simp [EhatC, hj, hn0]
  · simp only [EhatC, hj, ite_false]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [YpowC_eq_zero_of_not_dvd hM r j n hn]
    simp [convA]

/-- **First statement of Proposition 11.1** for `Ê` (with the growth bounds of the class): all the
functions `Ê^{[n]}_{(j)}` belong to `𝔸_N`. -/
theorem classA_EhatC {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N) (j : ℕ) (n : ℤ) :
    ClassA N (EhatC M j n) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hj : j = 0
  · by_cases hn0 : n = 0
    · have he : EhatC M j n = fun s => s := by
        funext s
        simp [EhatC, hj, hn0]
      rw [he]
      simpa using (ClassA.const (N := N) 1).mul_id
    · have he : EhatC M j n = fun _ => 0 := by
        funext s
        simp [EhatC, hj, hn0]
      rw [he]
      exact ClassA.zero
  · have he : EhatC M j n = fun s => ∑ r ∈ Finset.Icc 1 j,
        convA (fun t => t ^ (r + 1) / (r.factorial : ℂ)) (YpowC M r j n) s := by
      funext s
      simp [EhatC, hj]
    rw [he]
    refine ClassA.sum _ fun r _ => ?_
    have hp : ClassA N (fun t : ℂ => t ^ (r + 1) / (r.factorial : ℂ)) := by
      have h := (ClassA.pow (N := N) (r + 1)).const_mul (1 / (r.factorial : ℂ))
      have he' : (fun s : ℂ => 1 / (r.factorial : ℂ) * s ^ (r + 1))
          = fun t => t ^ (r + 1) / (r.factorial : ℂ) := by
        funext t
        ring
      rwa [he'] at h
    exact hp.convA hN0 (classA_YpowC hN hM r j n)

/-! ## Agreement with the real functions of Definition 1.1 -/

/-- For real `x`, `(∫₀ˢ F)(x)` is the integral over `[0, x]`. -/
theorem intZero_ofReal (F : ℂ → ℂ) (x : ℝ) : intZero F x = ∫ t in (0 : ℝ)..x, F t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => F t) x
  simp only [mul_zero, mul_one] at h
  rw [intZero, ← h, Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  congr 1
  push_cast
  ring

/-- For real `x`, the convolution of the class is `∫₀ˣ F(t) G(x - t) dt`. -/
theorem convA_ofReal (F G : ℂ → ℂ) (x : ℝ) :
    convA F G x = ∫ t in (0 : ℝ)..x, F t * G ((x : ℂ) - t) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => F t * G ((x : ℂ) - t)) x
  simp only [mul_zero, mul_one] at h
  rw [convA, ← h, Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  congr 2 <;> push_cast <;> ring

/-- For real `t ≥ 0`, `kconv a f g t = ∫₀ᵗ (a + t - 2u)² f(u) g(t - u) du`. -/
theorem kconv_ofReal (a : ℂ) {f g : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn (fun u : ℝ => f u) (Icc 0 t))
    (hg : ContinuousOn (fun u : ℝ => g u) (Icc 0 t)) :
    kconv a f g t = ∫ u in (0 : ℝ)..t, (a + t - 2 * u) ^ 2 * f u * g ((t : ℂ) - u) := by
  have hg' : ContinuousOn (fun u : ℝ => g ((t : ℂ) - u)) (Icc 0 t) := by
    have h := hg.comp (continuous_const.sub continuous_id).continuousOn
      (fun u (hu : u ∈ Icc (0 : ℝ) t) => (⟨by linarith [hu.2], by linarith [hu.1]⟩ :
        t - u ∈ Icc (0 : ℝ) t))
    refine h.congr fun u _ => ?_
    simp
  have hu : ContinuousOn (fun u : ℝ => (u : ℂ)) (Icc 0 t) := continuous_ofReal.continuousOn
  have hI : ∀ {F : ℝ → ℂ}, ContinuousOn F (Icc 0 t) →
      IntervalIntegrable F MeasureTheory.volume 0 t :=
    fun hF => (uIcc_of_le ht ▸ hF).intervalIntegrable
  have i1 : IntervalIntegrable (fun u : ℝ => (a - u) ^ 2 * f u * g ((t : ℂ) - u))
      MeasureTheory.volume 0 t := hI ((((continuousOn_const.sub hu).pow 2).mul hf).mul hg')
  have i2 : IntervalIntegrable (fun u : ℝ => (a - u) * f u * ((t - u) * g ((t : ℂ) - u)))
      MeasureTheory.volume 0 t :=
    hI (((continuousOn_const.sub hu).mul hf).mul ((continuousOn_const.sub hu).mul hg'))
  have i3 : IntervalIntegrable (fun u : ℝ => f u * ((t - u) ^ 2 * g ((t : ℂ) - u)))
      MeasureTheory.volume 0 t := hI (hf.mul (((continuousOn_const.sub hu).pow 2).mul hg'))
  simp only [kconv, convA_ofReal]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul 2),
    ← intervalIntegral.integral_add (i1.add (i2.const_mul 2)) i3]
  refine intervalIntegral.integral_congr fun u _ => ?_
  ring

theorem QC_zero (M : TrigPoly) (j : ℕ) (n : ℤ) : QC M j n 0 = 0 := by
  rw [QC_eq']
  simp [kconv, convA]

theorem mem_Omega_two_of_real {x : ℝ} (h0 : 0 ≤ x) (h2 : x < 2) : (x : ℂ) ∈ Omega 2 := by
  intro _
  rw [ofReal_re, abs_of_nonneg h0]
  exact h2

/-- A background of period `π`: the sum over `n₁ ∈ ints B` in (1.10) reduces to the even `n₁`. -/
theorem sum_ints_eq_evens {β : Type*} [AddCommMonoid β] (B : ℕ) {F : ℤ → β}
    (hF : ∀ n, ¬ Even n → F n = 0) : ∑ n ∈ ints B, F n = ∑ n ∈ evens B, F n :=
  (Finset.sum_filter_of_ne fun n _ h => by
    by_contra hn
    exact h (hF n hn)).symm

theorem YC_eq_zero_of_not_even {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) {n : ℤ}
    (hn : ¬ Even n) : YC M j n = fun _ => 0 := by
  have h2 : M.PeriodN 2 := fun k hk => hM k (Int.not_even_iff_odd.mp fun he =>
    hk (by exact_mod_cast he.two_dvd))
  exact funext (YC_QC_eq_zero_of_not_dvd h2 j fun h => hn (even_iff_two_dvd.mpr
    (by exact_mod_cast h))).2

theorem classA_YC_two {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ) : ClassA 2 (YC M j n) := by
  have h2 : M.PeriodN 2 := fun k hk => hM k (Int.not_even_iff_odd.mp fun he =>
    hk (by exact_mod_cast he.two_dvd))
  exact_mod_cast classA_YC two_pos h2 j n

theorem even_of_mem_evens {B : ℕ} {n : ℤ} (h : n ∈ evens B) : Even n :=
  (Finset.mem_filter.mp h).2

theorem continuousOn_YC_real {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ) {t : ℝ}
    (ht : t < 2) : ContinuousOn (fun u : ℝ => YC M j n u) (Icc 0 t) :=
  (classA_YC_two hM j n).diff.continuousOn.comp continuous_ofReal.continuousOn
    fun _ hu => mem_Omega_two_of_real hu.1 (lt_of_le_of_lt hu.2 ht)

/-- `∫₀¹ τ³ q(τ x) dτ = x^{-4} ∫₀ˣ t² Q(t) dt` for `q = dslope Q 0`, `Q(0) = 0`, `x > 0`. -/
theorem avg_dslope_eq {Q : ℂ → ℂ} (hQ0 : Q 0 = 0) {x : ℝ} (hx : 0 < x) :
    avg 3 (dslope Q 0) x = intZero (fun t => t ^ 2 * Q t) x / (x : ℂ) ^ 4 := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1 : avg 3 (dslope Q 0) x = ∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ 2 * Q ((τ : ℂ) * x) / x := by
    rw [avg]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ0 : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.1.ne'
    have hne : (τ : ℂ) * x ≠ 0 := mul_ne_zero hτ0 hx'
    rw [dslope_of_ne _ hne, slope_def_field, hQ0, sub_zero, sub_zero]
    field_simp
  have hc : ∫ τ in (0 : ℝ)..1, ((τ : ℂ) * x) ^ 2 * Q ((τ : ℂ) * x)
      = ∫ τ in (0 : ℝ)..1, (x : ℂ) ^ 2 * ((τ : ℂ) ^ 2 * Q ((τ : ℂ) * x)) :=
    intervalIntegral.integral_congr fun τ _ => by ring
  have h2 : intZero (fun t => t ^ 2 * Q t) x
      = (x : ℂ) ^ 3 * ∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ 2 * Q ((τ : ℂ) * x) := by
    simp only [intZero]
    rw [hc, intervalIntegral.integral_const_mul]
    ring
  rw [h1, h2, intervalIntegral.integral_div]
  generalize (∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ 2 * Q ((τ : ℂ) * x)) = I
  field_simp

/-- **The complex functions extend those of Definition 1.1**: for `M` of period `π` and even `n`,
`Q̂^{[n]}_{(j)}` agrees
on `[0, 2)` and `Ŷ^{[n]}_{(j)}` on `(0, 2)` with the real functions of `Defs.lean`. (At `s = 0`
the real `Ŷ^{[0]}_{(j)}` is `0` by the convention `x/0 = 0`, while the analytic one is the
limit.) -/
theorem QC_YC_ofReal {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) :
    (∀ n : ℤ, Even n → ∀ t : ℝ, 0 ≤ t → t < 2 → QC M j n t = (Qhat M j n t : ℂ)) ∧
    (∀ n : ℤ, Even n → ∀ x : ℝ, 0 < x → x < 2 → YC M j n x = (Yhat M j n x : ℂ)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hQ : ∀ n : ℤ, Even n → ∀ t : ℝ, 0 ≤ t → t < 2 → QC M j n t = (Qhat M j n t : ℂ) := by
      intro n hn t ht0 ht2
      rw [QC_eq', Qhat_eq, Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      · norm_num
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      have hodd : ∀ n₁ : ℤ, ¬ Even n₁ → kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ))
          (fun u => YC M j₁ n₁ u) (fun u => YC M (j - j₁) (n - n₁) u) t = 0 := fun n₁ hn₁ => by
        rw [show (fun u => YC M j₁ n₁ u) = fun _ => 0 from YC_eq_zero_of_not_even hM j₁ hn₁,
          kconv_zero_left]
      rw [Complex.ofReal_sum, sum_ints_eq_evens _ hodd]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      have hj₁' := Finset.mem_Ioo.mp hj₁
      have he₁ := even_of_mem_evens hn₁
      have he₂ : Even (n - n₁) := hn.sub he₁
      rw [kconv_ofReal _ ht0 (continuousOn_YC_real hM j₁ n₁ ht2)
        (continuousOn_YC_real hM (j - j₁) (n - n₁) ht2), ← intervalIntegral.integral_ofReal,
        intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hY1 : YC M j₁ n₁ u = (Yhat M j₁ n₁ u : ℂ) :=
        (ih j₁ hj₁'.2).2 n₁ he₁ u hu.1 (by linarith [hu.2])
      have hY2 : YC M (j - j₁) (n - n₁) ((t : ℂ) - u)
          = (Yhat M (j - j₁) (n - n₁) (t - u) : ℂ) := by
        rw [show ((t : ℂ) - u) = ((t - u : ℝ) : ℂ) by push_cast; ring]
        exact (ih (j - j₁) (by omega)).2 (n - n₁) he₂ (t - u) (by linarith [hu.2])
          (by linarith [hu.1])
      rw [hY1, hY2]
      push_cast
      ring
    refine ⟨hQ, fun n hn x hx0 hx2 => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · rw [YC, Yhat_zero]
        simp
      · rw [YC, Yhat_one]
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp [hn0]
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      have hcongr : ∫ t in (0 : ℝ)..x, ((n : ℂ) - t) ^ 2 * QC M j n t
          = ∫ t in (0 : ℝ)..x, ((((n : ℝ) - t) ^ 2 * Qhat M j n t : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hx0.le] at ht
        rw [hQ n hn t ht.1 (lt_of_le_of_lt ht.2 hx2)]
        push_cast
        ring
      rw [Yhat_of_two_le M hj]
      by_cases hn0 : n = 0
      · subst hn0
        have hY : YC M j 0 x = avg 3 (dslope (fun t => QC M j 0 t) 0) x := by
          rw [YC]
          simp [hj0, hj1]
        rw [hY, avg_dslope_eq (QC_zero M j 0) hx0, intZero_ofReal]
        have hc0 : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ 2 * QC M j 0 t
            = ∫ t in (0 : ℝ)..x, (((0 : ℤ) : ℂ) - t) ^ 2 * QC M j 0 t :=
          intervalIntegral.integral_congr fun t _ => by push_cast; ring
        rw [hc0, hcongr, intervalIntegral.integral_ofReal]
        push_cast
        have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
        field_simp
        ring
      · have hY : YC M j n x
            = intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) x / ((n : ℂ) - x) ^ 4 := by
          rw [YC]
          simp [hj0, hj1, hn0]
        rw [hY, intZero_ofReal, hcongr, intervalIntegral.integral_ofReal]
        push_cast
        ring

theorem YpowC_ofReal {M : TrigPoly} (hM : M.PeriodPi) (r : ℕ) : ∀ (j : ℕ) (n : ℤ), Even n →
    ∀ x : ℝ, 0 < x → x < 2 → YpowC M r j n x = (Ypow M r j n x : ℂ) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro j n hn x hx0 hx2
    match r, ih with
    | 0, _ =>
      rw [YpowC, Ypow]
      simp
    | 1, _ =>
      rw [YpowC, Ypow]
      exact (QC_YC_ofReal hM j).2 n hn x hx0 hx2
    | r + 2, ih =>
      rw [YpowC, Ypow, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      have hodd : ∀ n₁ : ℤ, ¬ Even n₁ →
          convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) x = 0 := fun n₁ hn₁ => by
        rw [YC_eq_zero_of_not_even hM j₁ hn₁]
        simp [convA]
      rw [Complex.ofReal_sum, sum_ints_eq_evens _ hodd]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      have he₁ := even_of_mem_evens hn₁
      have he₂ : Even (n - n₁) := hn.sub he₁
      rw [convA_ofReal, conv, ← intervalIntegral.integral_ofReal,
        intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le hx0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have h1 : YC M j₁ n₁ t = (Yhat M j₁ n₁ t : ℂ) :=
        (QC_YC_ofReal hM j₁).2 n₁ he₁ t ht.1 (by linarith [ht.2])
      have h2 : YpowC M (r + 1) (j - j₁) (n - n₁) ((x : ℂ) - t)
          = (Ypow M (r + 1) (j - j₁) (n - n₁) (x - t) : ℂ) := by
        rw [show ((x : ℂ) - t) = ((x - t : ℝ) : ℂ) by push_cast; ring]
        exact ih (r + 1) (by omega) (j - j₁) (n - n₁) he₂ (x - t) (by linarith [ht.2])
          (by linarith [ht.1])
      rw [h1, h2]
      push_cast
      ring

theorem EhatC_ofReal {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) {n : ℤ} (hn : Even n) {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2) : EhatC M j n x = (Ehat M j n x : ℂ) := by
  rw [EhatC, Ehat]
  by_cases hj : j = 0
  · by_cases hn0 : n = 0
    · simp [hj, hn0]
    · simp [hj, hn0]
  · simp only [hj, ite_false]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [convA_ofReal, conv, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le hx0.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h2 : YpowC M r j n ((x : ℂ) - t) = (Ypow M r j n (x - t) : ℂ) := by
      rw [show ((x : ℂ) - t) = ((x - t : ℝ) : ℂ) by push_cast; ring]
      exact YpowC_ofReal hM r j n hn (x - t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [h2]
    push_cast
    ring

/-- **First statement of Proposition 11.1**: if all the frequencies of `M` are multiples of `N ≥ 1`,
the functions `Ŷ^{[n]}_{(j)}` and `Ê^{[n]}_{(j)}` are analytic in `Ω_N` and polynomially bounded on
every `Σ_δ` (the class `𝔸_N`), and they vanish for `n ∉ Nℤ`. -/
theorem prop_11_1_analytic {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N) (j : ℕ) (n : ℤ) :
    ClassA N (YC M j n) ∧ ClassA N (EhatC M j n) ∧
      (¬((N : ℤ) ∣ n) → YC M j n = (fun _ => 0) ∧ EhatC M j n = fun _ => 0) :=
  ⟨classA_YC hN hM j n, classA_EhatC hN hM j n, fun hn =>
    ⟨funext (YC_QC_eq_zero_of_not_dvd hM j hn).2, EhatC_eq_zero_of_not_dvd hM j hn⟩⟩

/-- For `N = 2` and even `n` these functions are the analytic continuations of the functions of
Definition 1.1 from the interval `(0, 2)`. -/
theorem YC_EhatC_ofReal {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) {n : ℤ} (hn : Even n) {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2) :
    YC M j n x = (Yhat M j n x : ℂ) ∧ EhatC M j n x = (Ehat M j n x : ℂ) :=
  ⟨(QC_YC_ofReal hM j).2 n hn x hx0 hx2, EhatC_ofReal hM j hn hx0 hx2⟩

end Separatrix.Laplace
