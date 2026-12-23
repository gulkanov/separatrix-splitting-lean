module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Separatrix.Poly
public import Separatrix.Borel.Defs

/-!
# The convolution algebra on `(0, 1]`

Lemma 12.1 is proved by computations in this algebra.

`ConvFn` is the type of bounded measurable functions `ℝ → ℝ` that vanish outside `(0, 1]`. Two of
them are equal if they agree at every point. The product of `a` and `b` is the convolution
`(a * b)(s) = ∫₀ˢ a(t) b(s - t) dt` for `s ∈ (0, 1]`, and `0` outside `(0, 1]`. With this product
`ConvFn` is a commutative ring without unit and an algebra over `ℝ`. Associativity is Fubini's
theorem, in the form of Mathlib's `convolution_assoc'`.

* `ofFun_mul_ofFun_apply`: on `(0, 1]` the product is the convolution `conv` of Definition 1.1.
* `smulS_mul`: multiplication by `s` is a derivation of the product,
  `s (a * b) = (s a) * b + a * (s b)`.
* `powF_mul_powF`: `s^x * s^y = x! y! / (x + y + 1)! s^{x+y+1}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set

/-- Bounded measurable real functions that vanish outside `(0, 1]`. -/
structure ConvFn where
  toFun : ℝ → ℝ
  measurable' : Measurable toFun
  bounded' : ∃ C, ∀ s, |toFun s| ≤ C
  eq_zero' : ∀ s, s ∉ Ioc (0 : ℝ) 1 → toFun s = 0

namespace ConvFn

instance : FunLike ConvFn ℝ ℝ where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h
    change f = g at h
    subst h
    rfl

@[ext]
theorem ext {f g : ConvFn} (h : ∀ s, f s = g s) : f = g := DFunLike.ext f g h

theorem measurable (f : ConvFn) : Measurable f := f.measurable'

theorem eq_zero (f : ConvFn) {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) 1) : f s = 0 := f.eq_zero' s hs

theorem exists_bound (f : ConvFn) : ∃ C, 0 ≤ C ∧ ∀ s, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := f.bounded'
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

/-- The element that equals `φ` on `(0, 1]`, for `φ` measurable and bounded on `(0, 1]`. -/
def ofFun (φ : ℝ → ℝ) (hφ : Measurable ((Ioc (0 : ℝ) 1).indicator φ)) (C : ℝ)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, |φ s| ≤ C) : ConvFn where
  toFun := (Ioc 0 1).indicator φ
  measurable' := hφ
  bounded' := ⟨max C 0, fun s => by
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      exact (hC s hs).trans (le_max_left _ _)
    · rw [indicator_of_notMem hs, abs_zero]
      exact le_max_right _ _⟩
  eq_zero' _ hs := indicator_of_notMem hs _

theorem ofFun_apply (φ : ℝ → ℝ) (hφ : Measurable ((Ioc (0 : ℝ) 1).indicator φ)) (C : ℝ)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, |φ s| ≤ C) (s : ℝ) :
    ofFun φ hφ C hC s = (Ioc 0 1).indicator φ s := rfl

/-! ## The additive group and the vector space -/

instance : Zero ConvFn := ⟨⟨fun _ => 0, measurable_const, ⟨0, fun _ => by simp⟩, fun _ _ => rfl⟩⟩

instance : Add ConvFn where
  add f g := ⟨fun s => f s + g s, f.measurable.add g.measurable, by
      obtain ⟨C, -, hC⟩ := f.exists_bound
      obtain ⟨D, -, hD⟩ := g.exists_bound
      exact ⟨C + D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩,
    fun s hs => by simp [f.eq_zero hs, g.eq_zero hs]⟩

instance : Neg ConvFn where
  neg f := ⟨fun s => -f s, f.measurable.neg, by
      obtain ⟨C, -, hC⟩ := f.exists_bound
      exact ⟨C, fun s => by rw [abs_neg]; exact hC s⟩,
    fun s hs => by simp [f.eq_zero hs]⟩

instance : Sub ConvFn where
  sub f g := ⟨fun s => f s - g s, f.measurable.sub g.measurable, by
      obtain ⟨C, -, hC⟩ := f.exists_bound
      obtain ⟨D, -, hD⟩ := g.exists_bound
      exact ⟨C + D, fun s => (abs_sub _ _).trans (add_le_add (hC s) (hD s))⟩,
    fun s hs => by simp [f.eq_zero hs, g.eq_zero hs]⟩

instance : SMul ℝ ConvFn where
  smul c f := ⟨fun s => c * f s, f.measurable.const_mul c, by
      obtain ⟨C, -, hC⟩ := f.exists_bound
      exact ⟨|c| * C, fun s => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)⟩,
    fun s hs => by simp [f.eq_zero hs]⟩

instance : SMul ℕ ConvFn := ⟨fun n f => (n : ℝ) • f⟩

instance : SMul ℤ ConvFn := ⟨fun n f => (n : ℝ) • f⟩

@[simp] theorem coe_zero : ⇑(0 : ConvFn) = 0 := rfl

@[simp] theorem coe_add (f g : ConvFn) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : ConvFn) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : ConvFn) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : ConvFn) : ⇑(c • f) = c • ⇑f := rfl

theorem coe_nsmul (n : ℕ) (f : ConvFn) : ⇑(n • f) = n • ⇑f := by
  funext s
  change (n : ℝ) * f s = n • f s
  rw [nsmul_eq_mul]

theorem coe_zsmul (n : ℤ) (f : ConvFn) : ⇑(n • f) = n • ⇑f := by
  funext s
  change (n : ℝ) * f s = n • f s
  rw [zsmul_eq_mul]

instance : AddCommGroup ConvFn :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n => coe_nsmul n f) (fun f n => coe_zsmul n f)

instance : Module ℝ ConvFn :=
  DFunLike.coe_injective.module ℝ (⟨⟨(⇑), coe_zero⟩, coe_add⟩ : ConvFn →+ (ℝ → ℝ)) coe_smul

/-! ## Integrability -/

theorem integrable (f : ConvFn) : Integrable f := by
  obtain ⟨C, -, hC⟩ := f.exists_bound
  have h : IntegrableOn f (Ioc 0 1) :=
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne f.measurable.aestronglyMeasurable
      (M := C) (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hC s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp h
  intro s hs
  by_contra h'
  exact hs (f.eq_zero h')

theorem integrable_mul_sub (f g : ConvFn) (s : ℝ) : Integrable fun t => f t * g (s - t) := by
  obtain ⟨D, -, hD⟩ := g.exists_bound
  exact f.integrable.mul_bdd
    (g.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hD (s - t))

/-! ## The product -/

/-- The convolution over the whole line, `∫ t, a t * b (s - t)`. -/
def convLine (a b : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t, a t * b (s - t)

theorem measurable_convLine (f g : ConvFn) : Measurable (convLine f g) := by
  have h : StronglyMeasurable fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) :=
    ((f.measurable.comp measurable_snd).mul
      (g.measurable.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) h).measurable

theorem abs_convLine_le (f g : ConvFn) {C D : ℝ} (hC : ∀ s, |f s| ≤ C) (hD : ∀ s, |g s| ≤ D)
    (s : ℝ) : |convLine f g s| ≤ C * D := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb : ∀ t, ‖f t * g (s - t)‖ ≤ (Ioc (0 : ℝ) 1).indicator (fun _ => C * D) t := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC t) (hD (s - t)) (abs_nonneg _) hC0
    · rw [indicator_of_notMem ht, f.eq_zero ht, zero_mul, norm_zero]
  have hint : Integrable ((Ioc (0 : ℝ) 1).indicator fun _ => C * D) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc |convLine f g s| = ‖∫ t, f t * g (s - t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, (Ioc (0 : ℝ) 1).indicator (fun _ => C * D) t :=
      norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hb)
    _ = C * D := by
      rw [integral_indicator_const _ measurableSet_Ioc]
      simp [Measure.real, Real.volume_Ioc]

instance : Mul ConvFn where
  mul f g := ⟨(Ioc 0 1).indicator (convLine f g),
    (measurable_convLine f g).indicator measurableSet_Ioc, by
      obtain ⟨C, hC0, hC⟩ := f.exists_bound
      obtain ⟨D, hD0, hD⟩ := g.exists_bound
      refine ⟨C * D, fun s => ?_⟩
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hs]
        exact abs_convLine_le f g hC hD s
      · rw [indicator_of_notMem hs, abs_zero]
        exact mul_nonneg hC0 hD0,
    fun _ hs => indicator_of_notMem hs _⟩

theorem mul_apply (f g : ConvFn) (s : ℝ) : (f * g) s = (Ioc 0 1).indicator (convLine f g) s :=
  rfl

theorem mul_apply_of_mem (f g : ConvFn) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (f * g) s = ∫ t, f t * g (s - t) := by
  rw [mul_apply, indicator_of_mem hs]
  rfl

theorem mul_apply_of_notMem (f g : ConvFn) {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) 1) : (f * g) s = 0 :=
  (f * g).eq_zero hs

theorem convLine_comm (a b : ℝ → ℝ) : convLine a b = convLine b a := by
  funext s
  unfold convLine
  rw [← integral_sub_left_eq_self (fun t => b t * a (s - t)) volume s]
  congr 1
  funext t
  simp only [sub_sub_cancel]
  ring

theorem convLine_add_right (f g h : ConvFn) (s : ℝ) :
    convLine f (g + h) s = convLine f g s + convLine f h s := by
  unfold convLine
  rw [← integral_add (integrable_mul_sub f g s) (integrable_mul_sub f h s)]
  congr 1
  funext t
  simp [mul_add]

theorem convLine_eq_zero_of_nonpos (f g : ConvFn) {s : ℝ} (hs : s ≤ 0) : convLine f g s = 0 := by
  have h : (fun t => f t * g (s - t)) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [g.eq_zero (fun h' : s - t ∈ Ioc (0 : ℝ) 1 => by linarith [h'.1, ht.1]), mul_zero]
    · rw [f.eq_zero ht, zero_mul]
  simp only [convLine, h, integral_zero]

/-- Inside `(0, 1]`, `(f * g) * h` is the iterated convolution over the whole line. -/
theorem mul_mul_apply (f g h : ConvFn) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (f * g * h) s = convLine (convLine f g) h s := by
  rw [mul_apply_of_mem _ _ hs]
  unfold convLine
  congr 1
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · rw [mul_apply_of_mem _ _ ht]
  · rw [mul_apply_of_notMem _ _ ht, zero_mul]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [show (∫ u, f u * g (t - u)) = convLine f g t from rfl,
        convLine_eq_zero_of_nonpos f g ht0, zero_mul]
    · have ht1 : 1 < t := by
        by_contra h'
        exact ht ⟨ht0, not_lt.mp h'⟩
      rw [h.eq_zero (fun h' : s - t ∈ Ioc (0 : ℝ) 1 => by linarith [h'.1, hs.2]), mul_zero]

/-- Inside `(0, 1]`, `f * (g * h)` is the iterated convolution over the whole line. -/
theorem mul_mul_apply' (f g h : ConvFn) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (f * (g * h)) s = convLine f (convLine g h) s := by
  rw [mul_apply_of_mem _ _ hs]
  unfold convLine
  congr 1
  funext u
  by_cases hu : u ∈ Ioc (0 : ℝ) 1
  · by_cases hsu : s - u ∈ Ioc (0 : ℝ) 1
    · rw [mul_apply_of_mem _ _ hsu]
    · rw [mul_apply_of_notMem _ _ hsu]
      have hle : s - u ≤ 0 := by
        by_contra h'
        exact hsu ⟨not_le.mp h', by linarith [hu.1, hs.2]⟩
      rw [show (∫ v, g v * h (s - u - v)) = convLine g h (s - u) from rfl,
        convLine_eq_zero_of_nonpos g h hle]
  · rw [f.eq_zero hu, zero_mul, zero_mul]

theorem integrable_triple (f g h : ConvFn) (s : ℝ) :
    Integrable (Function.uncurry fun x y : ℝ => f y * (g (x - y) * h (s - x)))
      (volume.prod volume) := by
  obtain ⟨C, hC0, hC⟩ := f.exists_bound
  obtain ⟨D, hD0, hD⟩ := g.exists_bound
  obtain ⟨E, -, hE⟩ := h.exists_bound
  have hmeas : Measurable (Function.uncurry fun x y : ℝ => f y * (g (x - y) * h (s - x))) :=
    (f.measurable.comp measurable_snd).mul
      ((g.measurable.comp (measurable_fst.sub measurable_snd)).mul
        (h.measurable.comp (measurable_const.sub measurable_fst)))
  have hK : (volume.prod volume) (Icc (s - 1) s ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hon : IntegrableOn (Function.uncurry fun x y : ℝ => f y * (g (x - y) * h (s - x)))
      (Icc (s - 1) s ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
    refine Measure.integrableOn_of_bounded hK hmeas.aestronglyMeasurable (M := C * (D * E))
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖f p.2 * (g (p.1 - p.2) * h (s - p.1))‖ ≤ C * (D * E)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hC _) (mul_le_mul (hD _) (hE _) (abs_nonneg _) hD0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  rintro ⟨x, y⟩ hp
  change f y * (g (x - y) * h (s - x)) ≠ 0 at hp
  have hy : y ∈ Ioc (0 : ℝ) 1 := by
    by_contra h'
    exact hp (by rw [f.eq_zero h', zero_mul])
  have hx : s - x ∈ Ioc (0 : ℝ) 1 := by
    by_contra h'
    exact hp (by rw [h.eq_zero h', mul_zero, mul_zero])
  exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨hy.1.le, hy.2⟩⟩

theorem convLine_eq_convolution (a b : ℝ → ℝ) :
    convLine a b = convolution a b (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  simp [convLine, convolution_def]

theorem mul_assoc' (f g h : ConvFn) : f * g * h = f * (g * h) := by
  ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [mul_mul_apply f g h hs, mul_mul_apply' f g h hs]
    simp only [convLine_eq_convolution]
    refine convolution_assoc' (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (fun x y z => by simp [mul_assoc]) ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun y => by
        simpa [ConvolutionExistsAt] using integrable_mul_sub f g y
    · exact Filter.Eventually.of_forall fun x => by
        simpa [ConvolutionExistsAt] using integrable_mul_sub g h x
    · simpa using integrable_triple f g h s
  · rw [mul_apply_of_notMem _ _ hs, mul_apply_of_notMem _ _ hs]

theorem smul_mul' (c : ℝ) (f g : ConvFn) : (c • f) * g = c • (f * g) := by
  ext s
  rw [coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [mul_apply_of_mem _ _ hs, mul_apply_of_mem _ _ hs, ← integral_const_mul]
    congr 1
    funext t
    simp only [coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [mul_apply_of_notMem _ _ hs, mul_apply_of_notMem _ _ hs, mul_zero]

instance : NonUnitalCommRing ConvFn where
  __ := (inferInstance : AddCommGroup ConvFn)
  mul f g := f * g
  left_distrib f g h := by
    ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · simp only [mul_apply, indicator_of_mem hs, coe_add, Pi.add_apply]
      exact convLine_add_right f g h s
    · simp only [mul_apply, indicator_of_notMem hs, coe_add, Pi.add_apply, add_zero]
  right_distrib f g h := by
    ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · simp only [mul_apply, indicator_of_mem hs, coe_add, Pi.add_apply]
      rw [convLine_comm, convLine_comm f, convLine_comm g]
      exact convLine_add_right h f g s
    · simp only [mul_apply, indicator_of_notMem hs, coe_add, Pi.add_apply, add_zero]
  zero_mul f := by
    ext s
    simp [mul_apply, convLine]
  mul_zero f := by
    ext s
    simp [mul_apply, convLine]
  mul_assoc := mul_assoc'
  mul_comm f g := by
    ext s
    rw [mul_apply, mul_apply, convLine_comm]

instance : IsScalarTower ℝ ConvFn ConvFn := ⟨fun c f g => smul_mul' c f g⟩

instance : SMulCommClass ℝ ConvFn ConvFn :=
  ⟨fun c f g => by
    change c • (f * g) = f * (c • g)
    rw [mul_comm f (c • g), smul_mul', mul_comm g f]⟩

/-! ## The link with `conv` of Definition 1.1 -/

theorem mul_apply_eq_setIntegral (f g : ConvFn) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (f * g) s = ∫ t in Ioo 0 s, f t * g (s - t) := by
  rw [mul_apply_of_mem _ _ hs, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases ht : t ∈ Ioo 0 s
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]
    rcases le_or_gt t 0 with h0 | h0
    · rw [f.eq_zero (fun h' : t ∈ Ioc (0 : ℝ) 1 => by linarith [h'.1]), zero_mul]
    · have hst : s ≤ t := by
        by_contra h'
        exact ht ⟨h0, not_le.mp h'⟩
      rw [g.eq_zero (fun h' : s - t ∈ Ioc (0 : ℝ) 1 => by linarith [h'.1]), mul_zero]

/-- On `(0, 1]` the product of `ofFun φ` and `ofFun ψ` is the convolution `conv φ ψ` of
Definition 1.1. -/
theorem ofFun_mul_ofFun_apply (φ ψ : ℝ → ℝ) (hφ : Measurable ((Ioc (0 : ℝ) 1).indicator φ))
    (hψ : Measurable ((Ioc (0 : ℝ) 1).indicator ψ)) (C D : ℝ)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, |φ s| ≤ C) (hD : ∀ s ∈ Ioc (0 : ℝ) 1, |ψ s| ≤ D) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : (ofFun φ hφ C hC * ofFun ψ hψ D hD) s = conv φ ψ s := by
  rw [mul_apply_eq_setIntegral _ _ hs, conv, intervalIntegral.integral_of_le hs.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
  have h2 : s - t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
  rw [ofFun_apply, ofFun_apply, indicator_of_mem h1, indicator_of_mem h2]

/-! ## Multiplication by `s` and the powers of `s` -/

/-- Multiplication by `s`. -/
def smulS (f : ConvFn) : ConvFn where
  toFun s := s * f s
  measurable' := measurable_id.mul f.measurable
  bounded' := by
    obtain ⟨C, hC0, hC⟩ := f.exists_bound
    refine ⟨C, fun s => ?_⟩
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [abs_mul, abs_of_pos hs.1]
      calc s * |f s| ≤ 1 * |f s| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC s
    · rw [f.eq_zero hs, mul_zero, abs_zero]
      exact hC0
  eq_zero' s hs := by simp [f.eq_zero hs]

theorem smulS_apply (f : ConvFn) (s : ℝ) : smulS f s = s * f s := rfl

/-- Multiplication by `s` is a derivation of the convolution product:
`s (a * b) = (s a) * b + a * (s b)`. -/
theorem smulS_mul (f g : ConvFn) : smulS (f * g) = smulS f * g + f * smulS g := by
  ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [smulS_apply, coe_add, Pi.add_apply, mul_apply_of_mem f g hs,
      mul_apply_of_mem (smulS f) g hs, mul_apply_of_mem f (smulS g) hs, ← integral_const_mul,
      ← integral_add (integrable_mul_sub _ _ s) (integrable_mul_sub _ _ s)]
    congr 1
    funext t
    simp only [smulS_apply]
    ring
  · rw [smulS_apply, mul_apply_of_notMem _ _ hs, mul_zero, coe_add, Pi.add_apply,
      mul_apply_of_notMem _ _ hs, mul_apply_of_notMem _ _ hs, add_zero]

theorem smulS_add (f g : ConvFn) : smulS (f + g) = smulS f + smulS g := by
  ext s
  simp [smulS_apply, mul_add]

theorem smulS_smul (c : ℝ) (f : ConvFn) : smulS (c • f) = c • smulS f := by
  ext s
  simp only [smulS_apply, coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The function `s ↦ s ^ k` on `(0, 1]`. -/
def powF (k : ℕ) : ConvFn :=
  ofFun (fun s => s ^ k) ((measurable_id.pow_const k).indicator measurableSet_Ioc) 1
    fun s hs => by
      rw [abs_pow, abs_of_pos hs.1]
      exact pow_le_one₀ hs.1.le hs.2

theorem powF_apply_of_mem (k : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : powF k s = s ^ k := by
  rw [powF, ofFun_apply, indicator_of_mem hs]

theorem smulS_powF (k : ℕ) : smulS (powF k) = powF (k + 1) := by
  ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [smulS_apply, powF_apply_of_mem k hs, powF_apply_of_mem (k + 1) hs, pow_succ]
    ring
  · rw [smulS_apply, (powF k).eq_zero hs, (powF (k + 1)).eq_zero hs, mul_zero]

/-- `s^x * s^y = x! y! / (x + y + 1)! s^{x+y+1}` (the Beta integral). -/
theorem powF_mul_powF (x y : ℕ) : powF x * powF y = (Poly.beta x y : ℝ) • powF (x + y + 1) := by
  ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · have h1 : (powF x * powF y) s = conv (fun t => t ^ x) (fun t => t ^ y) s :=
      ofFun_mul_ofFun_apply _ _ _ _ _ _ _ _ hs
    rw [h1, coe_smul, Pi.smul_apply, smul_eq_mul, powF_apply_of_mem _ hs]
    simp only [conv]
    exact Poly.integral_pow_mul_pow_sub x y s
  · rw [mul_apply_of_notMem _ _ hs, coe_smul, Pi.smul_apply, (powF _).eq_zero hs, smul_zero]

end ConvFn

end Separatrix.Borel
