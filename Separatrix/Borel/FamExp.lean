module

public import Separatrix.Borel.FamAlgebra
public import Separatrix.Borel.Lemma124

/-!
# Exponentials of families; multiplication by functions of `s`

The algebra used in Lemma 12.5 and Proposition 12.9.

* `fscale φ A`: the family `φ(s) A_k(s)`. Multiplication by `e^{cs}` is an automorphism of the
  product (`fscale_eexp_fmul`), and multiplication by `s` is a derivation (`sv_mul_fmul`).
* `fpow C l = C^{*(l+1)}`, `expP C = exp_* C - δ = Σ_{l ≥ 1} C^{*l}/l!` and
  `expP2 C = exp_* C - δ - C`. The unit `δ` is not a family, so these are written without it.
* `calE_add`: `ℰ[B + C] = ℰ[B] + ℰ[B] * (exp_* C - δ)`, the exponential of a sum (through the
  binomial formula `sPow_add`).
* `expP_fscale_eexp`: `exp_*(e^{cs} C) - δ = e^{cs} (exp_* C - δ)`.
* `sv_expP2`: `s N = (s W) * U` for `U = exp_* W - δ`, `N = U - W`, formula (12.15).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-! ## Multiplication by a function of `s` -/

/-- The family `φ(s) A_k(s)`. -/
def fscale (φ : ℝ → ℝ≥0∞) (A : Fam) : Fam := fun k s => φ s * A k s

theorem FamMeas.fscale {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {A : Fam} (hA : FamMeas A) :
    FamMeas (fscale φ A) :=
  fun k => hφ.mul (hA k)

/-- `e^{cs}`, with values in `[0, +∞]`. -/
def eexp (c s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * s))

theorem measurable_eexp (c : ℝ) : Measurable (eexp c) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))

theorem eexp_ne_top (c s : ℝ) : eexp c s ≠ ∞ := ENNReal.ofReal_ne_top

theorem eexp_ne_zero (c s : ℝ) : eexp c s ≠ 0 := by
  rw [eexp, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.exp_pos _

theorem eexp_mul_eexp (c d s : ℝ) : eexp c s * eexp d s = eexp (c + d) s := by
  simp only [eexp]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_mul]

theorem eexp_zero (s : ℝ) : eexp 0 s = 1 := by
  simp [eexp]

/-- Multiplication by `e^{cs}` is an automorphism of the convolution. -/
theorem eexp_mul_econv (c : ℝ) (f g : ℝ → ℝ≥0∞) (s : ℝ) :
    eexp c s * econv f g s = econv (fun t => eexp c t * f t) (fun t => eexp c t * g t) s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [econv_of_mem _ _ hs, econv_of_mem _ _ hs, ← lintegral_const_mul' _ _ (eexp_ne_top c s)]
    congr 1
    funext t
    have h : eexp c s = eexp c t * eexp c (s - t) := by
      simp only [eexp]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [h]
    ring
  · rw [econv_of_notMem _ _ hs, econv_of_notMem _ _ hs, mul_zero]

theorem fscale_eexp_fmul (c : ℝ) (A B : Fam) :
    fscale (eexp c) (fmul A B) = fmul (fscale (eexp c) A) (fscale (eexp c) B) := by
  funext k s
  simp only [fscale, fmul]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext k₁
  exact eexp_mul_econv c _ _ s

/-- The function `s`, with values in `[0, +∞]`. -/
def sv (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal s

theorem measurable_sv : Measurable sv := ENNReal.measurable_ofReal

/-- Multiplication by `s` is a derivation of the convolution:
`s (f * g) = (s f) * g + f * (s g)`. -/
theorem sv_mul_econv {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (s : ℝ) :
    sv s * econv f g s
      = econv (fun t => sv t * f t) g s + econv f (fun t => sv t * g t) s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · have hsv : sv s ≠ ∞ := ENNReal.ofReal_ne_top
    rw [econv_of_mem _ _ hs, econv_of_mem _ _ hs, econv_of_mem _ _ hs,
      ← lintegral_const_mul' _ _ hsv]
    have hm : Measurable fun t => sv t * f t * g (s - t) :=
      (measurable_sv.mul hf).mul (hg.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left hm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h : sv s = sv t + sv (s - t) := by
      simp only [sv]
      rw [← ENNReal.ofReal_add ht.1.le (by linarith [ht.2])]
      congr 1
      ring
    rw [h]
    ring
  · simp only [econv_of_notMem _ _ hs, mul_zero, add_zero]

theorem sv_mul_fmul {A B : Fam} (hA : FamMeas A) (hB : FamMeas B) (k : ℤ) (s : ℝ) :
    sv s * fmul A B k s = fmul (fscale sv A) B k s + fmul A (fscale sv B) k s := by
  simp only [fmul]
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  congr 1
  funext k₁
  exact sv_mul_econv (hA k₁) (hB _) s

/-! ## Constants and sums in the product -/

theorem FamMeas.const_mul {A : Fam} (hA : FamMeas A) (c : ℝ≥0∞) :
    FamMeas fun k s => c * A k s :=
  fun k => (hA k).const_mul c

theorem fmul_add_left {A A' B : Fam} (hA : FamMeas A) (hB : FamMeas B) (k : ℤ) (s : ℝ) :
    fmul (fun k s => A k s + A' k s) B k s = fmul A B k s + fmul A' B k s := by
  rw [fmul_comm, fmul_comm A, fmul_comm A']
  simp only [fmul]
  rw [← tsum_add]
  congr 1
  funext k₁
  exact econv_add_right (hB k₁) (hA _) s

theorem fmul_add_right {A B B' : Fam} (hA : FamMeas A) (hB : FamMeas B) (k : ℤ) (s : ℝ) :
    fmul A (fun k s => B k s + B' k s) k s = fmul A B k s + fmul A B' k s := by
  simp only [fmul]
  rw [← tsum_add]
  congr 1
  funext k₁
  exact econv_add_right (hA k₁) (hB _) s

theorem fmul_const_mul_left (c : ℝ≥0∞) {A B : Fam} (hA : FamMeas A) (hB : FamMeas B) (k : ℤ)
    (s : ℝ) : fmul (fun k s => c * A k s) B k s = c * fmul A B k s := by
  simp only [fmul]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext k₁
  exact econv_const_mul_left c (hA k₁) (hB _) s

theorem fmul_const_mul_right (c : ℝ≥0∞) {A B : Fam} (hA : FamMeas A) (hB : FamMeas B) (k : ℤ)
    (s : ℝ) : fmul A (fun k s => c * B k s) k s = c * fmul A B k s := by
  rw [fmul_comm, fmul_const_mul_left c hB hA, fmul_comm]

theorem fmul_tsum_const_right {A : Fam} (hA : FamMeas A) {X : ℕ → Fam}
    (hX : ∀ r, FamMeas (X r)) (c : ℕ → ℝ≥0∞) (k : ℤ) (s : ℝ) :
    fmul A (fun k s => ∑' r, c r * X r k s) k s = ∑' r, c r * fmul A (X r) k s := by
  rw [fmul_comm, fmul_tsum_const_left hX c hA]
  simp only [fmul_comm (X _) A]

theorem fmul_smul_sum_left {ι : Type*} (S : Finset ι) {X : ι → Fam} (hX : ∀ i, FamMeas (X i))
    (c : ι → ℝ≥0∞) {Y : Fam} (hY : FamMeas Y) (k : ℤ) (s : ℝ) :
    fmul (fun k s => ∑ i ∈ S, c i * X i k s) Y k s = ∑ i ∈ S, c i * fmul (X i) Y k s := by
  rw [fmul_sum_left S (X := fun i k s => c i * X i k s) (fun i => (hX i).const_mul (c i)) hY]
  exact Finset.sum_congr rfl fun i _ => fmul_const_mul_left (c i) (hX i) hY k s

/-! ## Powers and exponentials -/

/-- `C^{*(l+1)}`. -/
def fpow (C : Fam) : ℕ → Fam
  | 0 => C
  | l + 1 => fmul (fpow C l) C

theorem FamMeas.fpow {C : Fam} (hC : FamMeas C) (l : ℕ) : FamMeas (fpow C l) := by
  induction l with
  | zero => exact hC
  | succ l ih => exact ih.fmul hC

theorem fpow_mono {C C' : Fam} (hC : C ≤ C') (l : ℕ) : fpow C l ≤ fpow C' l := by
  induction l with
  | zero => exact hC
  | succ l ih => exact fmul_mono ih hC

/-- `exp_* C - δ = Σ_{l ≥ 0} C^{*(l+1)} / (l+1)!`. -/
def expP (C : Fam) : Fam := fun k s => ∑' l, (((l + 1).factorial : ℝ≥0∞))⁻¹ * fpow C l k s

/-- `exp_* C - δ - C = Σ_{l ≥ 0} C^{*(l+2)} / (l+2)!`. -/
def expP2 (C : Fam) : Fam := fun k s =>
  ∑' l, (((l + 1 + 1).factorial : ℝ≥0∞))⁻¹ * fpow C (l + 1) k s

theorem FamMeas.expP {C : Fam} (hC : FamMeas C) : FamMeas (expP C) := fun k =>
  measurable_tsum' fun l => (hC.fpow l k).const_mul _

theorem FamMeas.expP2 {C : Fam} (hC : FamMeas C) : FamMeas (expP2 C) := fun k =>
  measurable_tsum' fun l => (hC.fpow (l + 1) k).const_mul _

theorem expP_mono {C C' : Fam} (hC : C ≤ C') : expP C ≤ expP C' := fun k s =>
  tsum_le_tsum fun l => mul_le_mul' le_rfl (fpow_mono hC l k s)

theorem expP2_mono {C C' : Fam} (hC : C ≤ C') : expP2 C ≤ expP2 C' := fun k s =>
  tsum_le_tsum fun l => mul_le_mul' le_rfl (fpow_mono hC (l + 1) k s)

/-- `U = W + N`. -/
theorem expP_eq (C : Fam) (k : ℤ) (s : ℝ) : expP C k s = C k s + expP2 C k s := by
  rw [expP, tsum_eq_zero_add' CompleteLattice.summable]
  simp [expP2, fpow]

/-! ## The exponential of a sum -/

/-- `(s * B^{*i}) * C^{*l}`; for `l = 0` the factor `C^{*0}` is omitted. -/
def sPowMix (B C : Fam) (i : ℕ) : ℕ → Fam
  | 0 => sPow B i
  | l + 1 => fmul (sPowMix B C i l) C

theorem FamMeas.sPowMix {B C : Fam} (hB : FamMeas B) (hC : FamMeas C) (i l : ℕ) :
    FamMeas (sPowMix B C i l) := by
  induction l with
  | zero => exact hB.sPow i
  | succ l ih => exact ih.fmul hC

theorem sPowMix_fmul_left {B C : Fam} (hB : FamMeas B) (hC : FamMeas C) (i l : ℕ) :
    fmul (sPowMix B C i l) B = sPowMix B C (i + 1) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change fmul (fmul (sPowMix B C i l) C) B = fmul (sPowMix B C (i + 1) l) C
    rw [fmul_assoc (hB.sPowMix hC i l) hC hB, fmul_comm C B,
      ← fmul_assoc (hB.sPowMix hC i l) hB hC, ih]

theorem sPowMix_succ {B C : Fam} (hB : FamMeas B) (hC : FamMeas C) (i l : ℕ) :
    sPowMix B C i (l + 1) = fmul (sPow B i) (fpow C l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change fmul (sPowMix B C i (l + 1)) C = fmul (sPow B i) (fmul (fpow C l) C)
    rw [ih, fmul_assoc (hB.sPow i) (hC.fpow l) hC]

/-- The binomial formula for `s * (B + C)^{*r}`. -/
theorem sPow_add {B C : Fam} (hB : FamMeas B) (hC : FamMeas C) (r : ℕ) (k : ℤ) (s : ℝ) :
    sPow (fun k s => B k s + C k s) r k s
      = ∑ p ∈ Finset.antidiagonal r, (r.choose p.2 : ℝ≥0∞) * sPowMix B C p.1 p.2 k s := by
  induction r generalizing k s with
  | zero => simp [sPow, sPowMix]
  | succ r ih =>
    have hS : FamMeas (sPow (fun k s => B k s + C k s) r) :=
      FamMeas.sPow (fun k => (hB k).add (hC k)) r
    have hfun : sPow (fun k s => B k s + C k s) r = fun k s =>
        ∑ p ∈ Finset.antidiagonal r, (r.choose p.2 : ℝ≥0∞) * sPowMix B C p.1 p.2 k s := by
      funext k s
      exact ih k s
    change fmul (sPow (fun k s => B k s + C k s) r) (fun k s => B k s + C k s) k s = _
    rw [fmul_add_right hS hB, hfun,
      fmul_smul_sum_left _ (fun p : ℕ × ℕ => hB.sPowMix hC p.1 p.2) _ hB,
      fmul_smul_sum_left _ (fun p : ℕ × ℕ => hB.sPowMix hC p.1 p.2) _ hC]
    simp only [sPowMix_fmul_left hB hC]
    set M : ℕ × ℕ → ℝ≥0∞ := fun q => sPowMix B C q.1 q.2 k s with hM
    have hC1 : ∀ p : ℕ × ℕ, fmul (sPowMix B C p.1 p.2) C k s = M (p.1, p.2 + 1) := fun p => rfl
    simp only [hC1]
    change ∑ p ∈ Finset.antidiagonal r, (r.choose p.2 : ℝ≥0∞) * M (p.1 + 1, p.2)
        + ∑ p ∈ Finset.antidiagonal r, (r.choose p.2 : ℝ≥0∞) * M (p.1, p.2 + 1)
      = ∑ p ∈ Finset.antidiagonal (r + 1), ((r + 1).choose p.2 : ℝ≥0∞) * M p
    have hg := Finset.Nat.sum_antidiagonal_succ (n := r)
      (f := fun q : ℕ × ℕ => (r.choose q.2 : ℝ≥0∞) * M q)
    have hg' := Finset.Nat.sum_antidiagonal_succ' (n := r)
      (f := fun q : ℕ × ℕ => (r.choose q.2 : ℝ≥0∞) * M q)
    have hf' := Finset.Nat.sum_antidiagonal_succ' (n := r)
      (f := fun q : ℕ × ℕ => ((r + 1).choose q.2 : ℝ≥0∞) * M q)
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_add, Nat.choose_zero_right,
      Nat.cast_one, one_mul] at hg hg' hf'
    have hsplit : ∑ p ∈ Finset.antidiagonal r,
          (((r + 1).choose (p.2 + 1) : ℕ) : ℝ≥0∞) * M (p.1, p.2 + 1)
        = ∑ p ∈ Finset.antidiagonal r, (r.choose p.2 : ℝ≥0∞) * M (p.1, p.2 + 1)
          + ∑ p ∈ Finset.antidiagonal r, (r.choose (p.2 + 1) : ℝ≥0∞) * M (p.1, p.2 + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
    rw [hf', hsplit, ← hg, hg']
    ring

theorem factorial_inv_mul_choose (i l : ℕ) :
    (((i + l).factorial : ℝ≥0∞))⁻¹ * ((i + l).choose l : ℝ≥0∞)
      = ((i.factorial : ℝ≥0∞))⁻¹ * ((l.factorial : ℝ≥0∞))⁻¹ := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < n.factorial := fun n => by exact_mod_cast Nat.factorial_pos n
  have e : ∀ n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((n.factorial : ℝ))⁻¹ := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (hpos n), ENNReal.ofReal_natCast]
  have h : ((i + l).choose l : ℝ) * l.factorial * i.factorial = (i + l).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l i)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  rw [e, e, e, ← ENNReal.ofReal_natCast ((i + l).choose l),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((i + l).factorial : ℝ)⁻¹),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (i.factorial : ℝ)⁻¹)]
  congr 1
  have h1 := hpos i
  have h2 := hpos l
  have h3 := hpos (i + l)
  have h4 : (0 : ℝ) < ((i + l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left l i)
  rw [← h]
  field_simp

/-- **The exponential of a sum**: `ℰ[B + C] = ℰ[B] + ℰ[B] * (exp_* C - δ)`. -/
theorem calE_add {B C : Fam} (hB : FamMeas B) (hC : FamMeas C) (k : ℤ) (s : ℝ) :
    calE (fun k s => B k s + C k s) k s = calE B k s + fmul (calE B) (expP C) k s := by
  set F : ℕ → ℕ → ℝ≥0∞ := fun i l =>
    ((i.factorial : ℝ≥0∞))⁻¹ * ((l.factorial : ℝ≥0∞))⁻¹ * sPowMix B C i l k s with hF
  have h1 : calE (fun k s => B k s + C k s) k s = ∑' q : ℕ × ℕ, F q.1 q.2 := by
    rw [tsum_prod_eq_tsum_antidiagonal]
    simp only [calE]
    congr 1
    funext r
    rw [sPow_add hB hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [hF, ← mul_assoc, ← hp', factorial_inv_mul_choose]
  have h3 : ∀ i, ∑' l, F i l
      = ((i.factorial : ℝ≥0∞))⁻¹ * sPow B i k s
        + ((i.factorial : ℝ≥0∞))⁻¹ * fmul (sPow B i) (expP C) k s := by
    intro i
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [hF, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
    congr 1
    rw [show expP C = fun k s => ∑' l, (((l + 1).factorial : ℝ≥0∞))⁻¹ * fpow C l k s from rfl,
      fmul_tsum_const_right (hB.sPow i) (fun l => hC.fpow l), ← ENNReal.tsum_mul_left]
    congr 1
    funext l
    rw [sPowMix_succ hB hC, mul_assoc]
  rw [h1, tsum_prod, tsum_congr h3, tsum_add, calE,
    show calE B = fun k s => ∑' r, ((r.factorial : ℝ≥0∞))⁻¹ * sPow B r k s from rfl,
    fmul_tsum_const_left (fun i => hB.sPow i) _ hC.expP]

/-- `exp_*(e^{cs} C) - δ = e^{cs} (exp_* C - δ)`. -/
theorem fpow_fscale_eexp (c : ℝ) (C : Fam) (l : ℕ) :
    fpow (fscale (eexp c) C) l = fscale (eexp c) (fpow C l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change fmul (fpow (fscale (eexp c) C) l) (fscale (eexp c) C) = _
    rw [ih, ← fscale_eexp_fmul]
    rfl

theorem expP_fscale_eexp (c : ℝ) (C : Fam) :
    expP (fscale (eexp c) C) = fscale (eexp c) (expP C) := by
  funext k s
  simp only [expP, fpow_fscale_eexp, fscale]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext l
  ring

/-! ## Formula (12.15) -/

theorem sv_fpow {W : Fam} (hW : FamMeas W) (l : ℕ) (k : ℤ) (s : ℝ) :
    sv s * fpow W (l + 1) k s = ((l : ℝ≥0∞) + 2) * fmul (fscale sv W) (fpow W l) k s := by
  induction l generalizing k s with
  | zero =>
    change sv s * fmul W W k s = _
    rw [sv_mul_fmul hW hW, fmul_comm W (fscale sv W)]
    change _ = ((0 : ℕ) + 2) * fmul (fscale sv W) W k s
    push_cast
    ring
  | succ l ih =>
    change sv s * fmul (fpow W (l + 1)) W k s = _
    rw [sv_mul_fmul (hW.fpow (l + 1)) hW]
    have hfun : fscale sv (fpow W (l + 1))
        = fun k s => ((l : ℝ≥0∞) + 2) * fmul (fscale sv W) (fpow W l) k s := by
      funext k s
      exact ih k s
    rw [hfun, fmul_const_mul_left _ ((hW.fscale measurable_sv).fmul (hW.fpow l)) hW,
      fmul_assoc (hW.fscale measurable_sv) (hW.fpow l) hW,
      fmul_comm (fpow W (l + 1)) (fscale sv W)]
    change ((l : ℝ≥0∞) + 2) * fmul (fscale sv W) (fpow W (l + 1)) k s
        + fmul (fscale sv W) (fpow W (l + 1)) k s = _
    push_cast
    ring

/-- **Formula (12.15)**: `s N = (s W) * U` for `U = exp_* W - δ` and `N = U - W`. -/
theorem sv_expP2 {W : Fam} (hW : FamMeas W) (k : ℤ) (s : ℝ) :
    sv s * expP2 W k s = fmul (fscale sv W) (expP W) k s := by
  simp only [expP2]
  rw [← ENNReal.tsum_mul_left,
    show expP W = fun k s => ∑' l, (((l + 1).factorial : ℝ≥0∞))⁻¹ * fpow W l k s from rfl,
    fmul_tsum_const_right (hW.fscale measurable_sv) (fun l => hW.fpow l)]
  congr 1
  funext l
  rw [mul_left_comm, sv_fpow hW l k s, ← mul_assoc]
  congr 1
  have h := factorial_succ_inv_mul (l + 1)
  push_cast at h ⊢
  rw [← h]
  ring

end Separatrix.Borel
