module

public import Separatrix.Borel.ConvFn

/-!
# Families with values in `[0, +∞]`

The conventions at the start of Section 12.

* `econv f g`: the convolution `(f * g)(s) = ∫₀ˢ f(t) g(s - t) dt` of functions with values in
  `[0, +∞]`, for `s ∈ (0, 1]`; it is zero outside `(0, 1]`.
* `Fam`: families `A = (A_k)_{k ∈ ℤ}`. The families of Section 12 have only even modes `k`.
* `fmul A B`: the product `(A * B)_k = Σ_{k₁ + k₂ = k} A_{k₁} * B_{k₂}`.
* `sFam`: the function `s` on `(0, 1]` as a family with the single mode `0`.
* `sPow A r = s * A^{*r}`, `calE A = Σ_r s * A^{*r} / r!` (this is `ℰ[A] = s * exp_* A`) and
  `calEplus A = Σ_{r ≥ 1} s * A^{*r} / r!` (this is `ℰ[A] - s` in the mode `0`).
* `Phi ε A`: the operator `Φ` of (12.5), with `ε = 2√2 λ`.

All sums are taken in `[0, +∞]`, where they always exist. This matches the words of the paper after
(12.4): until the contrary is proved, the sums may equal `+∞`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-! ## Two facts about `[0, +∞]` -/

theorem measurable_tsum' {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => ∑' i, f i x := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => hf i

theorem iSup_mul_iSup_of_monotone' {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, a n) * (⨆ n, b n) = ⨆ n, a n * b n := by
  refine le_antisymm ?_ (iSup_le fun n => mul_le_mul' (le_iSup a n) (le_iSup b n))
  rw [ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  exact le_iSup_of_le (max i j) (mul_le_mul' (ha (le_max_left i j)) (hb (le_max_right i j)))

/-! ## The convolution -/

/-- The convolution `∫₀ˢ f(t) g(s - t) dt` of functions with values in `[0, +∞]`, for
`s ∈ (0, 1]`; zero outside `(0, 1]`. -/
def econv (f g : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator (fun s => ∫⁻ t in Ioo 0 s, f t * g (s - t)) s

theorem econv_of_mem (f g : ℝ → ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    econv f g s = ∫⁻ t in Ioo 0 s, f t * g (s - t) :=
  indicator_of_mem hs _

theorem econv_of_notMem (f g : ℝ → ℝ≥0∞) {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) 1) :
    econv f g s = 0 :=
  indicator_of_notMem hs _

theorem measurable_econv {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (econv f g) := by
  set K : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => f q.2 * g (q.1 - q.2)) with hKdef
  have hK : Measurable K := by
    refine Measurable.indicator ?_ ?_
    · exact (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
  have heq : (fun s => ∫⁻ t in Ioo 0 s, f t * g (s - t)) = fun s => ∫⁻ t, K (s, t) := by
    funext s
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  have hI : Measurable fun s => ∫⁻ t in Ioo 0 s, f t * g (s - t) := by
    rw [heq]
    exact hK.lintegral_prod_right'
  exact hI.indicator measurableSet_Ioc

theorem econv_mono {f f' g g' : ℝ → ℝ≥0∞} (hf : f ≤ f') (hg : g ≤ g') (s : ℝ) :
    econv f g s ≤ econv f' g' s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs, econv_of_mem _ _ hs]
    exact lintegral_mono fun t => mul_le_mul' (hf t) (hg (s - t))
  · rw [econv_of_notMem _ _ hs, econv_of_notMem _ _ hs]

theorem econv_zero_left (g : ℝ → ℝ≥0∞) (s : ℝ) : econv (fun _ => 0) g s = 0 := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs]
    simp
  · rw [econv_of_notMem _ _ hs]

theorem econv_zero_right (f : ℝ → ℝ≥0∞) (s : ℝ) : econv f (fun _ => 0) s = 0 := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs]
    simp
  · rw [econv_of_notMem _ _ hs]

theorem measurable_mul_sub {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (s : ℝ) :
    Measurable fun t => f t * g (s - t) :=
  hf.mul (hg.comp (measurable_const.sub measurable_id))

theorem econv_tsum_left {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ) :
    econv (fun t => ∑' i, f i t) g s = ∑' i, econv (f i) g s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs]
    rw [← lintegral_tsum fun i => (measurable_mul_sub (hf i) hg s).aemeasurable]
    congr 1
    funext t
    rw [ENNReal.tsum_mul_right]
  · simp only [econv_of_notMem _ _ hs, tsum_zero]

theorem econv_tsum_right {ι : Type*} [Countable ι] {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {g : ι → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) (s : ℝ) :
    econv f (fun t => ∑' i, g i t) s = ∑' i, econv f (g i) s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs]
    rw [← lintegral_tsum fun i => (measurable_mul_sub hf (hg i) s).aemeasurable]
    congr 1
    funext t
    rw [ENNReal.tsum_mul_left]
  · simp only [econv_of_notMem _ _ hs, tsum_zero]

theorem econv_const_mul_left (c : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (s : ℝ) : econv (fun t => c * f t) g s = c * econv f g s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs, mul_assoc]
    exact lintegral_const_mul c (measurable_mul_sub hf hg s)
  · simp only [econv_of_notMem _ _ hs, mul_zero]

theorem econv_const_mul_right (c : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (s : ℝ) : econv f (fun t => c * g t) s = c * econv f g s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs, mul_left_comm _ c]
    exact lintegral_const_mul c (measurable_mul_sub hf hg s)
  · simp only [econv_of_notMem _ _ hs, mul_zero]

theorem econv_iSup {f g : ℕ → ℝ → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hg : ∀ n, Measurable (g n)) (hfm : Monotone f) (hgm : Monotone g) (s : ℝ) :
    econv (⨆ n, f n) (⨆ n, g n) s = ⨆ n, econv (f n) (g n) s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs]
    have hpt : ∀ t, (⨆ n, f n) t * (⨆ n, g n) (s - t) = ⨆ n, f n t * g n (s - t) := by
      intro t
      rw [iSup_apply, iSup_apply]
      exact iSup_mul_iSup_of_monotone' (fun a b h => hfm h t) (fun a b h => hgm h (s - t))
    simp_rw [hpt]
    exact lintegral_iSup (fun n => measurable_mul_sub (hf n) (hg n) s)
      fun a b h t => mul_le_mul' (hfm h t) (hgm h (s - t))
  · simp only [econv_of_notMem _ _ hs, iSup_const]

/-! ## Families -/

/-- A family `A = (A_k)_{k ∈ ℤ}` of functions with values in `[0, +∞]`. -/
abbrev Fam : Type := ℤ → ℝ → ℝ≥0∞

/-- All members of the family are measurable. -/
def FamMeas (A : Fam) : Prop := ∀ k, Measurable (A k)

/-- The product of families, `(A * B)_k = Σ_{k₁ + k₂ = k} A_{k₁} * B_{k₂}`. -/
def fmul (A B : Fam) : Fam := fun k s => ∑' k₁, econv (A k₁) (B (k - k₁)) s

theorem FamMeas.fmul {A B : Fam} (hA : FamMeas A) (hB : FamMeas B) : FamMeas (fmul A B) :=
  fun _ => measurable_tsum' fun k₁ => measurable_econv (hA k₁) (hB _)

theorem fmul_mono {A A' B B' : Fam} (hA : A ≤ A') (hB : B ≤ B') : fmul A B ≤ fmul A' B' :=
  fun _ s => tsum_le_tsum fun k₁ => econv_mono (hA k₁) (hB _) s

/-- The function `s` on `(0, 1]` as a family with the single mode `0`. -/
def sFam : Fam := fun k s =>
  if k = 0 then (Ioc (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal s) s else 0

theorem famMeas_sFam : FamMeas sFam := by
  intro k
  by_cases hk : k = 0
  · have h : sFam k = (Ioc (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal s) := by
      funext s
      simp [sFam, hk]
    rw [h]
    exact ENNReal.measurable_ofReal.indicator measurableSet_Ioc
  · have h : sFam k = fun _ => 0 := by
      funext s
      simp [sFam, hk]
    rw [h]
    exact measurable_const

theorem sFam_ne_top (k : ℤ) (s : ℝ) : sFam k s ≠ ∞ := by
  unfold sFam
  split_ifs
  · by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hs]
      exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

/-- `s * A^{*r}`: `sPow A 0 = s` and `sPow A (r + 1) = (s * A^{*r}) * A`. -/
def sPow (A : Fam) : ℕ → Fam
  | 0 => sFam
  | r + 1 => fmul (sPow A r) A

theorem FamMeas.sPow {A : Fam} (hA : FamMeas A) (r : ℕ) : FamMeas (sPow A r) := by
  induction r with
  | zero => exact famMeas_sFam
  | succ r ih => exact ih.fmul hA

theorem sPow_mono {A A' : Fam} (hA : A ≤ A') (r : ℕ) : sPow A r ≤ sPow A' r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact fmul_mono ih hA

/-- `ℰ[A] = s * exp_* A = Σ_r s * A^{*r} / r!`. -/
def calE (A : Fam) : Fam := fun k s => ∑' r, ((r.factorial : ℝ≥0∞))⁻¹ * sPow A r k s

/-- `Σ_{r ≥ 1} s * A^{*r} / r!`, that is, `ℰ[A] - s` in the mode `0` and `ℰ[A]` in the other
modes. -/
def calEplus (A : Fam) : Fam := fun k s =>
  ∑' r, (((r + 1).factorial : ℝ≥0∞))⁻¹ * sPow A (r + 1) k s

theorem calE_eq (A : Fam) (k : ℤ) (s : ℝ) : calE A k s = sFam k s + calEplus A k s := by
  rw [calE, tsum_eq_zero_add' CompleteLattice.summable]
  simp [calEplus, sPow]

theorem FamMeas.calE {A : Fam} (hA : FamMeas A) : FamMeas (calE A) := fun k =>
  measurable_tsum' fun r => (hA.sPow r k).const_mul _

theorem FamMeas.calEplus {A : Fam} (hA : FamMeas A) : FamMeas (calEplus A) := fun k =>
  measurable_tsum' fun r => (hA.sPow (r + 1) k).const_mul _

theorem calE_mono {A A' : Fam} (hA : A ≤ A') : calE A ≤ calE A' := fun k s =>
  tsum_le_tsum fun r => mul_le_mul' le_rfl (sPow_mono hA r k s)

theorem calEplus_mono {A A' : Fam} (hA : A ≤ A') : calEplus A ≤ calEplus A' := fun k s =>
  tsum_le_tsum fun r => mul_le_mul' le_rfl (sPow_mono hA (r + 1) k s)

/-- The operator `Φ` of (12.5), with `ε = 2√2 λ`:
`Φ[A]_k = (2 (ℰ[A]_k - s δ_{k0}) + ε (ℰ[A]_{k-2} + ℰ[A]_{k+2})) / (k - s)²` on `(0, 1]`, zero
outside `(0, 1]`. -/
def Phi (ε : ℝ≥0∞) (A : Fam) : Fam := fun k s =>
  (Ioc (0 : ℝ) 1).indicator (fun s =>
    (2 * calEplus A k s + ε * (calE A (k - 2) s + calE A (k + 2) s))
      / ENNReal.ofReal (((k : ℝ) - s) ^ 2)) s

/-- `Φ` in the form (12.5), with the difference `ℰ[A]_k - s δ_{k0}`. -/
theorem Phi_apply (ε : ℝ≥0∞) (A : Fam) (k : ℤ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Phi ε A k s = (2 * (calE A k s - (if k = 0 then ENNReal.ofReal s else 0))
      + ε * (calE A (k - 2) s + calE A (k + 2) s)) / ENNReal.ofReal (((k : ℝ) - s) ^ 2) := by
  have hsF : sFam k s = if k = 0 then ENNReal.ofReal s else 0 := by
    unfold sFam
    split_ifs
    · exact indicator_of_mem hs _
    · rfl
  rw [Phi, indicator_of_mem hs, calE_eq A k s, ← hsF,
    ENNReal.add_sub_cancel_left (sFam_ne_top k s)]

theorem Phi_mono (ε : ℝ≥0∞) {A A' : Fam} (hA : A ≤ A') : Phi ε A ≤ Phi ε A' := by
  intro k s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [Phi, indicator_of_mem hs]
    gcongr
    · exact calEplus_mono hA k s
    · exact calE_mono hA _ s
    · exact calE_mono hA _ s
  · simp only [Phi, indicator_of_notMem hs, le_refl]

theorem FamMeas.Phi (ε : ℝ≥0∞) {A : Fam} (hA : FamMeas A) : FamMeas (Phi ε A) := by
  intro k
  refine Measurable.indicator ?_ measurableSet_Ioc
  refine Measurable.div ?_ ?_
  · exact ((hA.calEplus k).const_mul 2).add
      (((hA.calE (k - 2)).add (hA.calE (k + 2))).const_mul ε)
  · exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)

/-! ## Monotonicity in the values on `(0, 1]` -/

/-- The convolution on `(0, 1]` uses only the values on `(0, 1]`. -/
theorem econv_mono_on {f f' g g' : ℝ → ℝ≥0∞} (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≤ f' t)
    (hg : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ g' t) (s : ℝ) : econv f g s ≤ econv f' g' s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs, econv_of_mem _ _ hs]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
    have ht2 : s - t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
    exact mul_le_mul' (hf t ht1) (hg _ ht2)
  · rw [econv_of_notMem _ _ hs, econv_of_notMem _ _ hs]

theorem fmul_mono_on {A A' B B' : Fam} (hA : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, A k t ≤ A' k t)
    (hB : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, B k t ≤ B' k t) : fmul A B ≤ fmul A' B' :=
  fun _ s => tsum_le_tsum fun k₁ => econv_mono_on (hA k₁) (hB _) s

theorem sPow_mono_on {A A' : Fam} (hA : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, A k t ≤ A' k t) (r : ℕ) :
    sPow A r ≤ sPow A' r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact fmul_mono_on (fun k t _ => ih k t) hA

/-- `Φ[A]` depends monotonically on the values of `A` on `(0, 1]` only. -/
theorem Phi_mono_on (ε : ℝ≥0∞) {A A' : Fam} (hA : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, A k t ≤ A' k t) :
    Phi ε A ≤ Phi ε A' := by
  intro k s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [Phi, indicator_of_mem hs]
    have hE : calE A ≤ calE A' := fun k s =>
      tsum_le_tsum fun r => mul_le_mul' le_rfl (sPow_mono_on hA r k s)
    have hP : calEplus A ≤ calEplus A' := fun k s =>
      tsum_le_tsum fun r => mul_le_mul' le_rfl (sPow_mono_on hA (r + 1) k s)
    gcongr
    · exact hP k s
    · exact hE _ s
    · exact hE _ s
  · simp only [Phi, indicator_of_notMem hs, le_refl]

end Separatrix.Borel
