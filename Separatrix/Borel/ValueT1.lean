module

public import Separatrix.Laplace.Theorem2
public import Separatrix.Poly

/-!
# The value of `T₁` in Theorem 2

Formula (1.15) of the paper contains the value `T₁ = Ê^{[0]}_{(2)}(1) = 0.0053202218704…` for
`M = cos 4θ`. The bounds `0.0053202218704 ≤ T₁ < 0.0053202218705` are proved in
`Borel/ValueT1Bounds.lean`; this file contains the functional and the arithmetic.

* `T1fun`: `T₁` is the value of this iterated integral on `Ŷ^{[4]}_{(1)}(u) = 8/(4 - u)⁴` and
  `Ŷ^{[-4]}_{(1)}(v) = 8/(4 + v)⁴` (the formula for `T₁` in Section 11 after a change of variables).
* `T1fun_mono`, `T1fun_poly`: the functional is monotone in both functions and is an explicit
  rational bilinear form on polynomials.
* `taylor4`, `taylor_bounds`: the Taylor polynomials of `(1 - x)⁻⁴` with the exact remainder.
* `SQ_bounds`: the value on the Taylor polynomials of degree 25, by exact rational arithmetic in
  the kernel (`decide +kernel`; no `native_decide`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open Set MeasureTheory Separatrix.Laplace
open scoped Real

/-! ## The functional -/

/-- `∫₀¹ (8 + t(1 - 2x))² a(tx) b(t(1 - x)) dx`. -/
def q1 (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (8 + t * (1 - 2 * x)) ^ 2 * (a (t * x) * b (t * (1 - x)))

/-- `∫₀¹ a(tx) b(t(1 - x)) dx`. -/
def c1 (a b : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, a (t * x) * b (t * (1 - x))

/-- `∫₀¹ y³ q1(sy) dy`. -/
def y1 (a b : ℝ → ℝ) (s : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, y ^ 3 * q1 a b (s * y)

/-- `∫₀¹ (1 - s)² y1(s) ds + ∫₀¹ (1 - s)³ s c1(s) ds`. -/
def T1fun (a b : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * y1 a b s) + ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * (s * c1 a b s)

theorem continuous_q1 {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (q1 a b) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  change Continuous fun p : ℝ × ℝ => (8 + p.1 * (1 - 2 * p.2)) ^ 2
    * (a (p.1 * p.2) * b (p.1 * (1 - p.2)))
  fun_prop

theorem continuous_c1 {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (c1 a b) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  change Continuous fun p : ℝ × ℝ => a (p.1 * p.2) * b (p.1 * (1 - p.2))
  fun_prop

theorem continuous_y1 {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (y1 a b) := by
  have hq := continuous_q1 ha hb
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  change Continuous fun p : ℝ × ℝ => p.2 ^ 3 * q1 a b (p.1 * p.2)
  fun_prop

/-! ## Monotonicity -/

theorem T1fun_mono {a b a' b' : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha' : Continuous a') (hb' : Continuous b') (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a x)
    (hb0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ b x) (haa : ∀ x ∈ Icc (0 : ℝ) 1, a x ≤ a' x)
    (hbb : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ b' x) : T1fun a b ≤ T1fun a' b' := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      t * x ∈ Icc (0 : ℝ) 1 ∧ t * (1 - x) ∈ Icc (0 : ℝ) 1 := by
    rintro t ⟨t0, t1⟩ x ⟨x0, x1⟩
    have h1 : 0 ≤ 1 - x := by linarith
    exact ⟨⟨by positivity, by nlinarith⟩, ⟨by positivity, by nlinarith⟩⟩
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      a (t * x) * b (t * (1 - x)) ≤ a' (t * x) * b' (t * (1 - x)) := by
    intro t ht x hx
    obtain ⟨h1, h2⟩ := hmem t ht x hx
    exact mul_le_mul (haa _ h1) (hbb _ h2) (hb0 _ h2) ((ha0 _ h1).trans (haa _ h1))
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, q1 a b t ≤ q1 a' b' t := fun t ht =>
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun x hx => mul_le_mul_of_nonneg_left (hprod t ht x hx) (sq_nonneg _)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c1 a b t ≤ c1 a' b' t := fun t ht =>
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => hprod t ht x hx
  have cq := continuous_q1 ha hb
  have cq' := continuous_q1 ha' hb'
  have cc := continuous_c1 ha hb
  have cc' := continuous_c1 ha' hb'
  have cy := continuous_y1 ha hb
  have cy' := continuous_y1 ha' hb'
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, y1 a b s ≤ y1 a' b' s := fun s hs =>
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun y hy => mul_le_mul_of_nonneg_left (hq _ (hmem s hs y hy).1) (pow_nonneg hy.1 3)
  refine add_le_add ?_ ?_
  · exact intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun s hs => mul_le_mul_of_nonneg_left (hy s hs) (sq_nonneg _)
  · refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc s hs) hs.1) (pow_nonneg h1 3)

theorem T1fun_smul (k l : ℝ) (a b : ℝ → ℝ) :
    T1fun (fun x => k * a x) (fun x => l * b x) = k * l * T1fun a b := by
  have hq : ∀ t, q1 (fun x => k * a x) (fun x => l * b x) t = k * l * q1 a b t := fun t => by
    unfold q1
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  have hc : ∀ t, c1 (fun x => k * a x) (fun x => l * b x) t = k * l * c1 a b t := fun t => by
    unfold c1
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  have hy : ∀ s, y1 (fun x => k * a x) (fun x => l * b x) s = k * l * y1 a b s := fun s => by
    unfold y1
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [hq]
    ring
  unfold T1fun
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 2
  · funext s
    rw [hy]
    ring
  · funext s
    rw [hc]
    ring

/-! ## The functional on polynomials -/

/-- `∫₀¹ xⁱ (1 - x)ʲ dx = i! j!/(i + j + 1)!`. -/
theorem integral_beta (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ j = (Poly.beta i j : ℝ) := by
  rw [Poly.integral_pow_mul_pow_sub, one_pow, mul_one]

/-- The value of `T1fun` on `uⁱ`, `vʲ`. -/
def tauQ (i j : ℕ) : ℚ :=
  64 * Poly.beta i j * Poly.beta (i + j) 2 / (i + j + 4)
    + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * Poly.beta (i + j + 1) 2 / (i + j + 5)
    + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
      * Poly.beta (i + j + 2) 2 / (i + j + 6)
    + Poly.beta i j * Poly.beta (i + j + 1) 3

theorem q1_mono_eq (i j : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (8 + t * (1 - 2 * x)) ^ 2 * ((t * x) ^ i * (t * (1 - x)) ^ j)
      = 64 * Poly.beta i j * t ^ (i + j)
        + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * t ^ (i + j + 1)
        + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
          * t ^ (i + j + 2) := by
  have hI : ∀ p q : ℕ, IntervalIntegrable (fun x : ℝ => x ^ p * (1 - x) ^ q) volume 0 1 :=
    fun p q => Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : (fun x : ℝ => (8 + t * (1 - 2 * x)) ^ 2 * ((t * x) ^ i * (t * (1 - x)) ^ j))
      = fun x => 64 * t ^ (i + j) * (x ^ i * (1 - x) ^ j)
        + (16 * t ^ (i + j + 1) * (x ^ i * (1 - x) ^ (j + 1))
        + (-(16 * t ^ (i + j + 1)) * (x ^ (i + 1) * (1 - x) ^ j)
        + (t ^ (i + j + 2) * (x ^ i * (1 - x) ^ (j + 2))
        + (-(2 * t ^ (i + j + 2)) * (x ^ (i + 1) * (1 - x) ^ (j + 1))
        + t ^ (i + j + 2) * (x ^ (i + 2) * (1 - x) ^ j))))) := by
    funext x
    rw [mul_pow, mul_pow]
    ring
  rw [h1]
  have hK : ∀ (c : ℝ) (p q : ℕ),
      IntervalIntegrable (fun x : ℝ => c * (x ^ p * (1 - x) ^ q)) volume 0 1 :=
    fun c p q => (hI p q).const_mul c
  rw [intervalIntegral.integral_add (hK _ _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (hK _ _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (hK _ _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (hK _ _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (hK _ _ _) (hK _ _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_beta]
  ring

theorem int_sum2 (N : ℕ) (k : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℝ → ℝ) (hF : ∀ i j, Continuous (F i j)) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, k i j * F i j x
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, k i j * ∫ x in (0 : ℝ)..1, F i j x := by
  have h1 : ∀ i j, IntervalIntegrable (fun x => k i j * F i j x) volume 0 1 := fun i j =>
    ((hF i j).intervalIntegrable _ _).const_mul _
  have h2 : ∀ i ∈ Finset.range N, IntervalIntegrable
      (fun x => ∑ j ∈ Finset.range N, k i j * F i j x) volume 0 1 := fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]

/-- The polynomial `Σ_{i < N} α_i xⁱ`. -/
def polyN (N : ℕ) (α : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range N, α i * x ^ i

theorem continuous_polyN (N : ℕ) (α : ℕ → ℝ) : Continuous (polyN N α) := by
  unfold polyN
  fun_prop

theorem polyN_mul_polyN (N : ℕ) (α β : ℕ → ℝ) (x y : ℝ) :
    polyN N α x * polyN N β y
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j * (x ^ i * y ^ j) := by
  unfold polyN
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem T1fun_poly (N : ℕ) (α β : ℕ → ℝ) :
    T1fun (polyN N α) (polyN N β)
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j * (tauQ i j : ℝ) := by
  have hq : ∀ t, q1 (polyN N α) (polyN N β) t = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      α i * β j * (64 * Poly.beta i j * t ^ (i + j)
        + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * t ^ (i + j + 1)
        + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
          * t ^ (i + j + 2)) := by
    intro t
    unfold q1
    have h1 : (fun x : ℝ => (8 + t * (1 - 2 * x)) ^ 2
        * (polyN N α (t * x) * polyN N β (t * (1 - x))))
        = fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j
          * ((8 + t * (1 - 2 * x)) ^ 2 * ((t * x) ^ i * (t * (1 - x)) ^ j)) := by
      funext x
      rw [polyN_mul_polyN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, int_sum2 N _ (fun i j x => (8 + t * (1 - 2 * x)) ^ 2
      * ((t * x) ^ i * (t * (1 - x)) ^ j)) fun i j => by fun_prop]
    simp only [q1_mono_eq]
  have hc : ∀ t, c1 (polyN N α) (polyN N β) t = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      α i * β j * (Poly.beta i j * t ^ (i + j)) := by
    intro t
    unfold c1
    have h1 : (fun x : ℝ => polyN N α (t * x) * polyN N β (t * (1 - x)))
        = fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j * t ^ (i + j)
          * (x ^ i * (1 - x) ^ j) := by
      funext x
      rw [polyN_mul_polyN]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow]
      ring
    rw [h1, int_sum2 N (fun i j => α i * β j * t ^ (i + j)) (fun i j x => x ^ i * (1 - x) ^ j)
      fun i j => by fun_prop]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [integral_beta]
    ring
  have hpow : ∀ (s : ℝ) (m : ℕ), ∫ y in (0 : ℝ)..1, y ^ 3 * (s * y) ^ m = s ^ m / (m + 4) := by
    intro s m
    have h1 : (fun y : ℝ => y ^ 3 * (s * y) ^ m) = fun y => s ^ m * y ^ (m + 3) := by
      funext y
      rw [mul_pow]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    rw [one_pow, zero_pow (by omega)]
    ring
  have hy : ∀ s, y1 (polyN N α) (polyN N β) s = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      α i * β j * (64 * Poly.beta i j * (s ^ (i + j) / (i + j + 4))
        + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * (s ^ (i + j + 1) / (i + j + 5))
        + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
          * (s ^ (i + j + 2) / (i + j + 6))) := by
    intro s
    unfold y1
    simp only [hq]
    have h1 : (fun y : ℝ => y ^ 3 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        α i * β j * (64 * Poly.beta i j * (s * y) ^ (i + j)
          + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * (s * y) ^ (i + j + 1)
          + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
            * (s * y) ^ (i + j + 2)))
        = fun y => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j
          * (64 * Poly.beta i j * (y ^ 3 * (s * y) ^ (i + j))
          + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * (y ^ 3 * (s * y) ^ (i + j + 1))
          + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
            * (y ^ 3 * (s * y) ^ (i + j + 2))) := by
      funext y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, int_sum2 N (fun i j => α i * β j) _ fun i j => by fun_prop]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, hpow]
    push_cast
    ring
  have hw : ∀ m : ℕ, ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * s ^ m = (Poly.beta m 2 : ℝ) := fun m => by
    rw [← integral_beta]
    congr 1
    funext s
    ring
  have hw3 : ∀ m : ℕ, ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * (s * s ^ m) = (Poly.beta (m + 1) 3 : ℝ) :=
    fun m => by
      rw [← integral_beta]
      congr 1
      funext s
      ring
  unfold T1fun
  simp only [hy, hc]
  have h1 : (fun s : ℝ => (1 - s) ^ 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      α i * β j * (64 * Poly.beta i j * (s ^ (i + j) / (i + j + 4))
        + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) * (s ^ (i + j + 1) / (i + j + 5))
        + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
          * (s ^ (i + j + 2) / (i + j + 6))))
      = fun s => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j
        * (64 * Poly.beta i j / (i + j + 4) * ((1 - s) ^ 2 * s ^ (i + j))
        + 16 * (Poly.beta i (j + 1) - Poly.beta (i + 1) j) / (i + j + 5)
          * ((1 - s) ^ 2 * s ^ (i + j + 1))
        + (Poly.beta i (j + 2) - 2 * Poly.beta (i + 1) (j + 1) + Poly.beta (i + 2) j)
          / (i + j + 6) * ((1 - s) ^ 2 * s ^ (i + j + 2))) := by
    funext s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : (fun s : ℝ => (1 - s) ^ 3 * (s * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      α i * β j * (Poly.beta i j * s ^ (i + j))))
      = fun s => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, α i * β j * Poly.beta i j
        * ((1 - s) ^ 3 * (s * s ^ (i + j))) := by
    funext s
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, int_sum2 N (fun i j => α i * β j) _ fun i j => by fun_prop,
    int_sum2 N (fun i j => α i * β j * Poly.beta i j)
      (fun i j s => (1 - s) ^ 3 * (s * s ^ (i + j))) fun i j => by fun_prop,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw3, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, hw]
  unfold tauQ
  push_cast
  ring

/-! ## The Taylor polynomials of `8/(4 - w)⁴` -/

/-- `(1 - x)⁴ Σ_{i < N} C(i + 3, 3) xⁱ = 1 - x^N R_N(x)` with a cubic polynomial `R_N`. -/
theorem taylor4 (N : ℕ) (x : ℝ) :
    (1 - x) ^ 4 * ∑ i ∈ Finset.range N, (i + 1 : ℝ) * (i + 2) * (i + 3) / 6 * x ^ i
      = 1 - x ^ N * ((N + 1) * (N + 2) * (N + 3) / 6 * (1 - x) ^ 3
        + (N + 2) * (N + 3) / 2 * (1 - x) ^ 2 * x + (N + 3) * (1 - x) * x ^ 2 + x ^ 3) := by
  induction N with
  | zero =>
    simp
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The Taylor coefficients of `8/(4 - w)⁴`. -/
def alphaQ (i : ℕ) : ℚ := 8 * ((i + 1) * (i + 2) * (i + 3) / 6) / 4 ^ (i + 4)

/-- `8/(4 - w)⁴`. -/
def gT (w : ℝ) : ℝ := 8 / (4 - w) ^ 4

/-- For `|w| ≤ 1` the Taylor polynomial `P` of degree 25 of `8/(4 - w)⁴` satisfies
`0 ≤ P ≤ 8/(4 - w)⁴ ≤ (1 + 3·10⁻¹²) P`. -/
theorem taylor_bounds {w : ℝ} (hw : |w| ≤ 1) :
    0 ≤ polyN 26 (fun i => (alphaQ i : ℝ)) w ∧ polyN 26 (fun i => (alphaQ i : ℝ)) w ≤ gT w ∧
      gT w ≤ (1 + 3 / 10 ^ 12) * polyN 26 (fun i => (alphaQ i : ℝ)) w := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = w / 4 := ⟨_, rfl⟩
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  have x1 : -(1 / 4) ≤ x := by rw [hx]; linarith
  have x2 : x ≤ 1 / 4 := by rw [hx]; linarith
  have hP : polyN 26 (fun i => (alphaQ i : ℝ)) w = 1 / 32
      * ∑ i ∈ Finset.range 26, (i + 1 : ℝ) * (i + 2) * (i + 3) / 6 * x ^ i := by
    unfold polyN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold alphaQ
    rw [hx, div_pow]
    push_cast
    rw [pow_add]
    field_simp
    ring
  have hg : gT w * (1 - x) ^ 4 = 1 / 32 := by
    unfold gT
    have h1 : 4 - w ≠ 0 := by linarith
    rw [hx]
    field_simp
    ring
  have h4 : 0 < (1 - x) ^ 4 := by
    have : 0 < 1 - x := by linarith
    positivity
  have hg0 : 0 < gT w := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = x ^ 26 * (((26 : ℕ) + 1) * ((26 : ℕ) + 2) * ((26 : ℕ) + 3) / 6
      * (1 - x) ^ 3 + ((26 : ℕ) + 2) * ((26 : ℕ) + 3) / 2 * (1 - x) ^ 2 * x
      + ((26 : ℕ) + 3) * (1 - x) * x ^ 2 + x ^ 3) := ⟨_, rfl⟩
  have hPg : polyN 26 (fun i => (alphaQ i : ℝ)) w = gT w * (1 - r) := by
    have h1 := taylor4 26 x
    rw [← hr] at h1
    have h2 : polyN 26 (fun i => (alphaQ i : ℝ)) w * (1 - x) ^ 4
        = gT w * (1 - r) * (1 - x) ^ 4 := by
      rw [hP, ← h1]
      linear_combination -(((1 - x) ^ 4 * ∑ i ∈ Finset.range 26,
        (i + 1 : ℝ) * (i + 2) * (i + 3) / 6 * x ^ i) * hg)
    exact mul_right_cancel₀ h4.ne' h2
  have hx26 : 0 ≤ x ^ 26 ∧ x ^ 26 ≤ (1 / 4) ^ 26 := by
    have h1 : |x| ≤ 1 / 4 := abs_le.mpr ⟨x1, x2⟩
    have h2 : x ^ 26 = |x| ^ 26 := (Even.pow_abs (by decide) x).symm
    rw [h2]
    exact ⟨by positivity, pow_le_pow_left₀ (abs_nonneg x) h1 26⟩
  have hR : 0 ≤ (((26 : ℕ) : ℝ) + 1) * ((26 : ℕ) + 2) * ((26 : ℕ) + 3) / 6
      * (1 - x) ^ 3 + ((26 : ℕ) + 2) * ((26 : ℕ) + 3) / 2 * (1 - x) ^ 2 * x
      + ((26 : ℕ) + 3) * (1 - x) * x ^ 2 + x ^ 3 ∧
      (((26 : ℕ) : ℝ) + 1) * ((26 : ℕ) + 2) * ((26 : ℕ) + 3) / 6
      * (1 - x) ^ 3 + ((26 : ℕ) + 2) * ((26 : ℕ) + 3) / 2 * (1 - x) ^ 2 * x
      + ((26 : ℕ) + 3) * (1 - x) * x ^ 2 + x ^ 3 ≤ 8000 := by
    have a1 : (3 / 4 : ℝ) ≤ 1 - x := by linarith
    have a2 : 1 - x ≤ (5 / 4 : ℝ) := by linarith
    have b1 : (3 / 4 : ℝ) ^ 3 ≤ (1 - x) ^ 3 := by gcongr
    have b2 : (1 - x) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := by gcongr
    have c2 : (1 - x) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by gcongr
    have c0 : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
    have d1 : -(1 / 4 * (5 / 4 : ℝ) ^ 2) ≤ (1 - x) ^ 2 * x := by nlinarith
    have d2 : (1 - x) ^ 2 * x ≤ 1 / 4 * (5 / 4 : ℝ) ^ 2 := by nlinarith
    have e0 : 0 ≤ (1 - x) * x ^ 2 := by positivity
    have e1 : x ^ 2 ≤ 1 / 16 := by nlinarith
    have e2 : (1 - x) * x ^ 2 ≤ 5 / 4 * (1 / 16) := by gcongr
    have f1 : -(1 / 64 : ℝ) ≤ x ^ 3 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg x]
    have f2 : x ^ 3 ≤ 1 / 64 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg x]
    push_cast
    constructor <;> nlinarith
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact mul_nonneg hx26.1 hR.1
  have hr1 : r ≤ 2 / 10 ^ 12 := by
    rw [hr]
    calc _ ≤ (1 / 4 : ℝ) ^ 26 * 8000 := mul_le_mul hx26.2 hR.2 hR.1 (by positivity)
      _ ≤ 2 / 10 ^ 12 := by norm_num
  rw [hPg]
  refine ⟨mul_nonneg hg0.le (by linarith), by nlinarith, ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + 3 / 10 ^ 12) * (1 - r) := by nlinarith
  nlinarith

/-! ## The exact rational sum -/

/-- `tauQ i j` divided by `i! j!/(i + j + 1)!`. -/
def tauR (i j : ℕ) : ℚ :=
  64 * 2 / ((i + j + 1) * (i + j + 2) * (i + j + 3) * (i + j + 4))
    + 16 * (j - i) / (i + j + 2) * 2 / ((i + j + 2) * (i + j + 3) * (i + j + 4) * (i + j + 5))
    + ((j + 1) * (j + 2) - 2 * (i + 1) * (j + 1) + (i + 1) * (i + 2)) / ((i + j + 2) * (i + j + 3))
      * 2 / ((i + j + 3) * (i + j + 4) * (i + j + 5) * (i + j + 6))
    + 6 / ((i + j + 2) * (i + j + 3) * (i + j + 4) * (i + j + 5))

theorem beta_eq_div (m k : ℕ) (hk : k = 2 ∨ k = 3) : Poly.beta m k
    = if k = 2 then 2 / ((m + 1) * (m + 2) * (m + 3) : ℚ)
      else 6 / ((m + 1) * (m + 2) * (m + 3) * (m + 4) : ℚ) := by
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl]
    unfold Poly.beta
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    simp only [Nat.factorial]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right (by norm_num)]
    unfold Poly.beta
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    simp only [Nat.factorial]
    push_cast
    field_simp
    ring

theorem tauQ_eq (i j : ℕ) : tauQ i j = Poly.beta i j * tauR i j := by
  have hij : ((i + j + 1).factorial : ℚ) ≠ 0 := by positivity
  have h1 : Poly.beta i (j + 1) = Poly.beta i j * (j + 1) / (i + j + 2) := by
    unfold Poly.beta
    rw [show i + (j + 1) + 1 = (i + j + 1) + 1 by ring, Nat.factorial_succ (i + j + 1),
      Nat.factorial_succ j]
    push_cast
    field_simp
    ring
  have h2 : Poly.beta (i + 1) j = Poly.beta i j * (i + 1) / (i + j + 2) := by
    unfold Poly.beta
    rw [show i + 1 + j + 1 = (i + j + 1) + 1 by ring, Nat.factorial_succ (i + j + 1),
      Nat.factorial_succ i]
    push_cast
    field_simp
    ring
  have h3 : Poly.beta i (j + 2)
      = Poly.beta i j * ((j + 1) * (j + 2)) / ((i + j + 2) * (i + j + 3)) := by
    unfold Poly.beta
    rw [show i + (j + 2) + 1 = (i + j + 1) + 1 + 1 by ring, Nat.factorial_succ (i + j + 1 + 1),
      Nat.factorial_succ (i + j + 1), show j + 2 = j + 1 + 1 by ring, Nat.factorial_succ (j + 1),
      Nat.factorial_succ j]
    push_cast
    field_simp
    ring
  have h4 : Poly.beta (i + 1) (j + 1)
      = Poly.beta i j * ((i + 1) * (j + 1)) / ((i + j + 2) * (i + j + 3)) := by
    unfold Poly.beta
    rw [show i + 1 + (j + 1) + 1 = (i + j + 1) + 1 + 1 by ring,
      Nat.factorial_succ (i + j + 1 + 1), Nat.factorial_succ (i + j + 1), Nat.factorial_succ i,
      Nat.factorial_succ j]
    push_cast
    field_simp
    ring
  have h5 : Poly.beta (i + 2) j
      = Poly.beta i j * ((i + 1) * (i + 2)) / ((i + j + 2) * (i + j + 3)) := by
    unfold Poly.beta
    rw [show i + 2 + j + 1 = (i + j + 1) + 1 + 1 by ring, Nat.factorial_succ (i + j + 1 + 1),
      Nat.factorial_succ (i + j + 1), show i + 2 = i + 1 + 1 by ring, Nat.factorial_succ (i + 1),
      Nat.factorial_succ i]
    push_cast
    field_simp
    ring
  unfold tauQ
  rw [h1, h2, h3, h4, h5, beta_eq_div _ 2 (Or.inl rfl), beta_eq_div _ 2 (Or.inl rfl),
    beta_eq_div _ 2 (Or.inl rfl), beta_eq_div _ 3 (Or.inr rfl)]
  simp only [ite_true, show ¬((3 : ℕ) = 2) by norm_num, ite_false]
  unfold tauR
  push_cast
  field_simp
  ring

/-- One row of the double sum. -/
def rowQ (i : ℕ) : ℚ := ∑ j ∈ Finset.range 26, (-1) ^ j * alphaQ j * (Poly.beta i j * tauR i j)

/-- The value of the functional on the Taylor polynomials. -/
def SQ : ℚ := ∑ i ∈ Finset.range 26, alphaQ i * rowQ i

theorem SQ_bounds : (53202218704 : ℚ) / 10 ^ 13 ≤ SQ ∧ SQ ≤ 5320221870441 / 10 ^ 15 := by
  decide +kernel

end Separatrix.Borel
