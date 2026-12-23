module

public import Separatrix.Dynamics.Norms
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Products and the norm `‖·‖_ρ` (Section 7.1)

The product of two functions `f(y, α) = Σ_k f_k(y) e^{ik·α}`, `g(y, α)` has the Fourier
coefficients `(fg)_k = Σ_l f_l g_{k-l}` (`convF`). On `[-y_*, y_*]` this is the product of the
functions; outside the segment `convF` takes the values at the nearest end, so that all modes stay
continuous on `ℝ`.

* `lemma_7_1_prod`: **`‖fg‖_ρ ≤ ‖f‖_ρ ‖g‖_ρ`** for `ρ ≥ 0` (the second of the "obvious"
  properties listed in Section 7.1), together with the continuity of the modes of `fg`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- The clamp `y ↦ max (-y_*) (min y y_*)` onto `[-y_*, y_*]`. -/
def clampY (yS y : ℝ) : ℝ := max (-yS) (min y yS)

theorem clampY_mem {yS : ℝ} (hyS : 0 ≤ yS) (y : ℝ) : clampY yS y ∈ Icc (-yS) yS :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampY_of_mem {yS y : ℝ} (hy : y ∈ Icc (-yS) yS) : clampY yS y = y := by
  rw [clampY, min_eq_left hy.2, max_eq_right hy.1]

theorem continuous_clampY (yS : ℝ) : Continuous (clampY yS) := by
  unfold clampY
  fun_prop

/-- **The product** of two functions given by their Fourier coefficients:
`(fg)_k = Σ_l f_l g_{k-l}`, evaluated at the nearest point of `[-y_*, y_*]`. -/
def convF (yS : ℝ) (f g : ℤ × ℤ → ℝ → ℂ) (k : ℤ × ℤ) (y : ℝ) : ℂ :=
  ∑' l : ℤ × ℤ, f l (clampY yS y) * g (k - l) (clampY yS y)

theorem kabs_nonneg (k : ℤ × ℤ) : 0 ≤ kabs k := by
  unfold kabs
  positivity

theorem kabs_le_add (k l : ℤ × ℤ) : kabs k ≤ kabs l + kabs (k - l) := by
  unfold kabs
  have h1 : |(k.1 : ℝ)| ≤ |(l.1 : ℝ)| + |((k - l).1 : ℝ)| := by
    have := abs_add_le (l.1 : ℝ) ((k.1 : ℝ) - l.1)
    simpa using this
  have h2 : |(k.2 : ℝ)| ≤ |(l.2 : ℝ)| + |((k - l).2 : ℝ)| := by
    have := abs_add_le (l.2 : ℝ) ((k.2 : ℝ) - l.2)
    simpa using this
  linarith

/-- The reindexing `(k, l) ↦ (l, k - l)` of `ℤ² × ℤ²`. -/
def convEquiv : (ℤ × ℤ) × (ℤ × ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by
    rcases p with ⟨k, l⟩
    simp
  right_inv q := by
    rcases q with ⟨l, m⟩
    simp

/-- **`‖fg‖_ρ ≤ ‖f‖_ρ ‖g‖_ρ`** (Section 7.1) for `ρ ≥ 0`. -/
theorem lemma_7_1_prod {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) {f g : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) (hg : FinNorm ρ yS g) :
    FinNorm ρ yS (convF yS f g) ∧ normR ρ yS (convF yS f g) ≤ normR ρ yS f * normR ρ yS g := by
  set a : ℤ × ℤ → ℝ := fun l => supY yS (f l) with ha
  set b : ℤ × ℤ → ℝ := fun m => supY yS (g m) with hb
  set A : ℤ × ℤ → ℝ := fun l => Real.exp (ρ * kabs l) * a l with hA
  set B : ℤ × ℤ → ℝ := fun m => Real.exp (ρ * kabs m) * b m with hB
  have ha0 : ∀ l, 0 ≤ a l := fun l => supY_nonneg hyS (hf.cont l)
  have hb0 : ∀ m, 0 ≤ b m := fun m => supY_nonneg hyS (hg.cont m)
  have hexp1 : ∀ k, 1 ≤ Real.exp (ρ * kabs k) := fun k =>
    Real.one_le_exp (mul_nonneg hρ (kabs_nonneg k))
  have hA0 : ∀ l, 0 ≤ A l := fun l => mul_nonneg (Real.exp_pos _).le (ha0 l)
  have hB0 : ∀ m, 0 ≤ B m := fun m => mul_nonneg (Real.exp_pos _).le (hb0 m)
  have hsA : Summable A := hf.summable
  have hsB : Summable B := hg.summable
  have haA : ∀ l, a l ≤ A l := fun l => le_mul_of_one_le_left (ha0 l) (hexp1 l)
  have hsa : Summable a := hsA.of_nonneg_of_le ha0 haA
  set SB := ∑' m, B m with hSB
  have hbS : ∀ m, b m ≤ SB := fun m =>
    (le_mul_of_one_le_left (hb0 m) (hexp1 m)).trans (hsB.le_tsum m fun j _ => hB0 j)
  -- pointwise bounds of the terms
  have hterm : ∀ k l y, ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖ ≤ a l * b (k - l) := by
    intro k l y
    rw [norm_mul]
    exact mul_le_mul (le_supY (hf.cont l) (clampY_mem hyS y))
      (le_supY (hg.cont (k - l)) (clampY_mem hyS y)) (norm_nonneg _) (ha0 l)
  have hsab : ∀ k, Summable fun l => a l * b (k - l) := fun k =>
    (hsa.mul_right SB).of_nonneg_of_le (fun l => mul_nonneg (ha0 l) (hb0 _))
      fun l => mul_le_mul_of_nonneg_left (hbS _) (ha0 l)
  -- continuity of the modes of the product
  have hcont : ∀ k, Continuous (convF yS f g k) := fun k => by
    refine continuous_tsum (u := fun l => a l * SB) (fun l => ?_) (hsa.mul_right SB)
      fun l y => (hterm k l y).trans (mul_le_mul_of_nonneg_left (hbS _) (ha0 l))
    exact ((hf.cont l).comp (continuous_clampY yS)).mul
      ((hg.cont (k - l)).comp (continuous_clampY yS))
  -- the sup of a mode of the product
  have hsup : ∀ k, supY yS (convF yS f g k) ≤ ∑' l, a l * b (k - l) := fun k => by
    refine supY_le hyS fun y _ => ?_
    have hn : Summable fun l => ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖ :=
      (hsab k).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => hterm k l y
    calc ‖convF yS f g k y‖ ≤ ∑' l, ‖f l (clampY yS y) * g (k - l) (clampY yS y)‖ :=
          norm_tsum_le_tsum_norm hn
      _ ≤ ∑' l, a l * b (k - l) := hn.tsum_le_tsum (fun l => hterm k l y) (hsab k)
  -- the double series `D(k, l) = A_l B_{k-l}`
  set D : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p => A p.2 * B (p.1 - p.2) with hD
  have hsAB : Summable fun z : (ℤ × ℤ) × (ℤ × ℤ) => A z.1 * B z.2 := by
    refine summable_mul_of_summable_norm (f := A) (g := B) ?_ ?_
    · simpa [Real.norm_of_nonneg (hA0 _)] using hsA
    · simpa [Real.norm_of_nonneg (hB0 _)] using hsB
  have hsD : Summable D := by
    have h := (convEquiv.summable_iff (f := fun z : (ℤ × ℤ) × (ℤ × ℤ) => A z.1 * B z.2)).mpr hsAB
    exact h
  have htD : ∑' p, D p = (∑' l, A l) * ∑' m, B m := by
    rw [tsum_mul_tsum_of_summable_norm (by simpa [Real.norm_of_nonneg (hA0 _)] using hsA)
      (by simpa [Real.norm_of_nonneg (hB0 _)] using hsB)]
    exact convEquiv.tsum_eq (fun z : (ℤ × ℤ) × (ℤ × ℤ) => A z.1 * B z.2)
  -- `e^{ρ|k|} Σ_l a_l b_{k-l} ≤ Σ_l D(k, l)`
  have hkey : ∀ k, Real.exp (ρ * kabs k) * ∑' l, a l * b (k - l) ≤ ∑' l, D (k, l) := fun k => by
    rw [← tsum_mul_left]
    refine ((hsab k).mul_left _).tsum_le_tsum (fun l => ?_) (hsD.prod_factor k)
    change Real.exp (ρ * kabs k) * (a l * b (k - l))
      ≤ Real.exp (ρ * kabs l) * a l * (Real.exp (ρ * kabs (k - l)) * b (k - l))
    have he : Real.exp (ρ * kabs k) ≤ Real.exp (ρ * kabs l) * Real.exp (ρ * kabs (k - l)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [kabs_le_add k l])
    calc Real.exp (ρ * kabs k) * (a l * b (k - l))
        ≤ Real.exp (ρ * kabs l) * Real.exp (ρ * kabs (k - l)) * (a l * b (k - l)) :=
          mul_le_mul_of_nonneg_right he (mul_nonneg (ha0 l) (hb0 _))
      _ = Real.exp (ρ * kabs l) * a l * (Real.exp (ρ * kabs (k - l)) * b (k - l)) := by ring
  have hsum1 : Summable fun k => ∑' l, D (k, l) := hsD.prod
  have hle : ∀ k, Real.exp (ρ * kabs k) * supY yS (convF yS f g k) ≤ ∑' l, D (k, l) := fun k =>
    (mul_le_mul_of_nonneg_left (hsup k) (Real.exp_pos _).le).trans (hkey k)
  have hnn : ∀ k, 0 ≤ Real.exp (ρ * kabs k) * supY yS (convF yS f g k) := fun k =>
    mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hcont k))
  have hsP : Summable fun k => Real.exp (ρ * kabs k) * supY yS (convF yS f g k) :=
    hsum1.of_nonneg_of_le hnn hle
  refine ⟨⟨hcont, hsP⟩, ?_⟩
  calc normR ρ yS (convF yS f g)
      ≤ ∑' k, ∑' l, D (k, l) := hsP.tsum_le_tsum hle hsum1
    _ = ∑' p, D p := (hsD.tsum_prod' fun k => hsD.prod_factor k).symm
    _ = normR ρ yS f * normR ρ yS g := htD

end Separatrix.Dynamics
