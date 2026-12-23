module

public import Separatrix.Dynamics.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The geometry of the background trajectories (Lemma 5.1, Steps 1–2)

For a label `u₀ ∈ 𝒰^{1/8}_κ` with `Im u₀ ≥ 0`, `t ≤ 0` and
`d(t) = δ(u₀) + |t|` (formula (5.1)), the points `u = u₀ + t + ξ` with `|ξ| ≤ d(t)/8`:

* `lemma_5_1_step1`: **lie in `D^out`** (Step 1) if `κ₁ h ≤ δ(u₀)/2` (from `κ ≥ 2κ₁`),
  `t ≥ -t_*` and `ϱ₂ = 2t_* + 1`;
* `lemma_5_1_step2`: **are far from the singularities** (Step 2, formula (5.3)):
  `|u - ia| ≥ 0.49 d(t)` and `|u + ia| ≥ (5/24) d(t)`;
* `lemma_5_1_step4`: **the a priori bound of Step 4**: a solution of `U' = 1 + e(t)`,
  `U(0) = u₀`, with `|e(t)| ≤ K/(δ + |t|)` satisfies `|U(t) - u₀ - t| ≤ K log(1 + |t|/δ)`
  (`≤ K|t|/δ`, `log_bound_le`);
* `lemma_5_1_item1_continuation`: **the continuation argument of Step 4**: if the bound of `e`
  holds while the solution stays in the tube `|U - u₀ - t| ≤ min(d(t)/8, 1/10)` and the a priori
  bound is strictly inside the tube, the solution never leaves the tube on `[-t_*, 0]`. The
  existence of the solution of the ODE is proved in `LabelODE.lean` (`lemma_5_1_existence`), and
  for the field of (E1) in `LabelTraj.lean` (`lemma_5_1_label`);
* `lemma_5_1_step3`, `lemma_5_1_item3_point`: **Step 3 and item 3**: from the second estimate
  (3.9) of (E1), `|E^u(u, θ)| ≤ C₁ |z| h/d(t)` with `C₁ = 24 C_E C_Π²/(5a)`; the bound
  `|cosh u| ≤ C_Π |u - ia| |u + ia|` with `C_Π = cosh ϱ₂/a` (`norm_cosh_le_prod`) replaces the
  compactness argument for `Π(u) = cosh u/(u² + a²)`;
* `lemma_5_1_item4_far`: **item 4 for `d(t) > 1`** with constants depending on `t_*`:
  `|ψ₀(u)| ≤ 8(a + t_*)/d` and `|sin q⁰(u)| + |cos q⁰(u)| ≤ (33 + 32 cosh(2t_* + 1))(a + t_*)²/d²`,
  from `|cosh u| ≥ 1/4` (`lemma_5_1_cosh_far`);
* `lemma_10_1_branch`: **Lemma 10.1 for one branch**: if `|U(t) - t| ≤ ε (1 + |t|)` for `t ≤ 0`
  and `ε ≤ 1/10`, then `|∫_{-∞}^0 Ψ (2 cosh^{-2} U - 2 cosh^{-2} t) dt| ≤ 500 C_Ψ ε`;
* `lemma_10_1_label_bound`, `lemma_10_1_of_field`: **the label bound in the proof of Lemma 10.1**:
  `|U(t) - t| ≤ ε (1 + |t|)` for all `t ≤ 0` from the bound `K/(a + |t|)` of Lemma 5.1 on
  `[-t_*, 0]` and the bound `K'` of (E1) in `D^loc`, and hence Lemma 10.1 for one branch.
* `lemma_10_1_stable`, `lemma_10_1_both`: **the stable branch and formula (10.1)**: the stable
  branch reduces to the unstable one by the change `t ↦ -t` (reversibility gives the label
  bound for `t ≥ 0`); the two branches together give (10.1) with the constant `1000`.
* `stable_label_of_reversibility`: **the stable label trajectory from the unstable one**: if
  `E^s(u, φ) = E^u(-u, -φ)` (reversibility (5.10)) and `U^u` solves `U' = 1 + E^u(U, θ + t/h)`
  for `t ≤ 0`, then `V(t) = -U^u(-t)` solves `V' = 1 + E^s(V, -θ + t/h)` for `t ≥ 0` and
  inherits the bound `|V(t) - t| ≤ ε (1 + |t|)`.
* `lemma_10_1_pointwise`: **the pointwise bound in the proof of Lemma 10.1**: for real `t` and
  `|w| ≤ (1 + |t|)/10`, `|cosh^{-2}(t + w) - cosh^{-2} t| ≤ 200 |w| e^{-1.8|t|}` (the mean value
  inequality with `|2 sinh z/cosh³ z| ≤ 200 e^{-1.8|t|}`, `deriv_bound_label`);
* `lemma_5_1_item4`, `lemma_5_1_item4_point`: **item 4 for `d(t) ≤ 1`** (Step 5) with the
  constants of the paper, `|ψ₀(u)| ≤ 6/d` and `|sin q⁰(u)| + |cos q⁰(u)| ≤ 46/d²`
  (`C_ψ = 6`, `C_S = 46`), from `|sinh ς| ≥ (71/96)|ς|` for `|ς| ≤ 5/4` (`norm_sinh_ge`, via
  `sin y ≥ y - y³/6`), `|cosh ς| ≤ cosh(1.14) ≤ 7/4` and `|u - ia| ≤ 1.14 d` (`lemma_5_1_upper`).
  The paper uses `|sinh ς| ≥ 0.75|ς|` from the product for `sinh`; `71/96 > 0.7396` suffices.

The case `Im u₀ < 0` is the reflection in the real axis.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

theorem aSing_pos : 0 < aSing := by
  unfold aSing
  positivity

theorem aSing_lt_two : aSing < 2 := by
  unfold aSing
  linarith [Real.pi_lt_four]

/-- **Lemma 5.1, Step 1**: `u = u₀ + t + ξ` lies in `D^out`. -/
theorem lemma_5_1_step1 {u₀ ξ : ℂ} {t tS κ h κ₁ : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 < κ * h) (hκ₁ : κ₁ * h ≤ dltU u₀ / 2) (ht0 : t ≤ 0) (htS : -tS ≤ t)
    (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) :
    u₀ + t + ξ ∈ Dout (2 * tS + 1) κ₁ h := by
  obtain ⟨hδ, hre⟩ := hu₀
  set δ := dltU u₀ with hδdef
  have hδpos : 0 < δ := lt_of_lt_of_le hκh hδ
  have hδa : δ ≤ aSing := by
    have : δ = aSing - |u₀.im| := rfl
    linarith [abs_nonneg u₀.im]
  have hat : |t| = -t := abs_of_nonpos ht0
  have hξre : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have hξim : |ξ.im| ≤ ‖ξ‖ := Complex.abs_im_le_norm ξ
  have hre' : (u₀ + t + ξ).re = u₀.re + t + ξ.re := by simp
  have him' : (u₀ + t + ξ).im = u₀.im + ξ.im := by simp
  have him0 : |u₀.im| = aSing - δ := by rw [hδdef, dltU]; ring
  have hU : |(u₀ + t + ξ).im| ≤ aSing - δ + ‖ξ‖ := by
    rw [him']
    calc |u₀.im + ξ.im| ≤ |u₀.im| + |ξ.im| := abs_add_le _ _
      _ ≤ aSing - δ + ‖ξ‖ := by rw [him0]; linarith
  have hreu := abs_le.mp hre
  have hξre' := abs_le.mp hξre
  refine ⟨?_, ?_⟩
  · rw [hre']
    nlinarith
  · rw [hre']
    have := aSing_lt_two
    nlinarith

/-- **Lemma 5.1, Step 2** (formula (5.3)): `|u - ia| ≥ 0.49 d(t)` and `|u + ia| ≥ (5/24) d(t)`
for `u = u₀ + t + ξ`, `Im u₀ ≥ 0`. -/
theorem lemma_5_1_step2 {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 ≤ κ * h) (him : 0 ≤ u₀.im) (ht0 : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) :
    49 / 100 * (dltU u₀ + |t|) ≤ ‖u₀ + t + ξ - aSing * I‖ ∧
      5 / 24 * (dltU u₀ + |t|) ≤ ‖u₀ + t + ξ + aSing * I‖ := by
  obtain ⟨hδ, hre⟩ := hu₀
  set δ := dltU u₀ with hδdef
  have hδ0 : 0 ≤ δ := le_trans hκh hδ
  have hδa : δ = aSing - u₀.im := by rw [hδdef, dltU, abs_of_nonneg him]
  have ha := aSing_pos
  have hat : |t| = -t := abs_of_nonpos ht0
  set d := δ + |t| with hd
  have hd0 : 0 ≤ d := by positivity
  have hreu := abs_le.mp hre
  -- the nearer singularity
  have hw1 : 615 / 1000 * d ≤ ‖u₀ + t - aSing * I‖ := by
    set w := u₀ + t - aSing * I with hw
    have hwre : w.re = u₀.re + t := by simp [hw]
    have hwim : w.im = -δ := by simp [hw, hδa]
    have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hx : 7 / 8 * d ≤ |w.re| + δ := by
      rw [hwre]
      have : -(u₀.re + t) ≤ |u₀.re + t| := neg_le_abs _
      linarith
    have hsq : (615 / 1000 * d) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hn, hwim]
      have h1 : (|w.re| + δ) ^ 2 ≤ 2 * (w.re ^ 2 + δ ^ 2) := by
        nlinarith [sq_nonneg (|w.re| - δ), sq_abs w.re]
      have h2 : (7 / 8 * d) ^ 2 ≤ (|w.re| + δ) ^ 2 := by
        have : 0 ≤ 7 / 8 * d := by positivity
        nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq
  -- the farther singularity
  have hw2 : 5 / 8 * aSing ≤ ‖u₀ + t + aSing * I‖ ∨ 3 / 4 * |t| ≤ ‖u₀ + t + aSing * I‖ := by
    left
    have : (u₀ + t + aSing * I).im = u₀.im + aSing := by simp
    calc 5 / 8 * aSing ≤ |(u₀ + t + aSing * I).im| := by
          rw [this, abs_of_nonneg (by linarith)]
          linarith
      _ ≤ ‖u₀ + t + aSing * I‖ := Complex.abs_im_le_norm _
  refine ⟨?_, ?_⟩
  · calc 49 / 100 * d ≤ 615 / 1000 * d - d / 8 := by nlinarith
      _ ≤ ‖u₀ + t - aSing * I‖ - ‖ξ‖ := by linarith
      _ ≤ ‖u₀ + t + ξ - aSing * I‖ := by
          have := norm_sub_norm_le (u₀ + t - aSing * I) (-ξ)
          have e : u₀ + t - aSing * I - -ξ = u₀ + t + ξ - aSing * I := by ring
          rw [e, norm_neg] at this
          linarith
  · -- `|u₀ + t + ia| ≥ max(a, (15/16)|t|)`-type bounds and `|ξ| ≤ d/8`
    have hξ' : ‖ξ‖ ≤ d / 8 := hξ
    have him1 : aSing ≤ ‖u₀ + t + aSing * I‖ := by
      have : (u₀ + t + aSing * I).im = u₀.im + aSing := by simp
      calc aSing ≤ |(u₀ + t + aSing * I).im| := by
            rw [this, abs_of_nonneg (by linarith)]
            linarith
        _ ≤ ‖u₀ + t + aSing * I‖ := Complex.abs_im_le_norm _
    have hre1 : |t| - δ / 8 ≤ ‖u₀ + t + aSing * I‖ := by
      have : (u₀ + t + aSing * I).re = u₀.re + t := by simp
      calc |t| - δ / 8 ≤ |(u₀ + t + aSing * I).re| := by
            rw [this, hat]
            have := neg_le_abs (u₀.re + t)
            linarith
        _ ≤ ‖u₀ + t + aSing * I‖ := Complex.abs_re_le_norm _
    have hfin : 5 / 24 * d ≤ ‖u₀ + t + aSing * I‖ - ‖ξ‖ := by
      rcases le_or_gt |t| (2 * aSing) with htt | htt
      · have hda : d ≤ 3 * aSing := by
          have : δ ≤ aSing := by rw [hδa]; linarith
          linarith
        nlinarith
      · have hda : δ ≤ aSing := by rw [hδa]; linarith
        nlinarith
    calc 5 / 24 * d ≤ ‖u₀ + t + aSing * I‖ - ‖ξ‖ := hfin
      _ ≤ ‖u₀ + t + ξ + aSing * I‖ := by
          have := norm_sub_norm_le (u₀ + t + aSing * I) (-ξ)
          have e : u₀ + t + aSing * I - -ξ = u₀ + t + ξ + aSing * I := by ring
          rw [e, norm_neg] at this
          linarith

/-- **Lemma 5.1, Step 4, the a priori bound**: if `U' = 1 + e(t)` on `[-t₁, 0]`, `U(0) = u₀` and
`|e(t)| ≤ K/(δ + |t|)`, then `|U(t) - u₀ - t| ≤ K log(1 + |t|/δ)` (the integral
`K ∫_0^{|t|} ds/(δ + s)`). -/
theorem lemma_5_1_step4 {U e : ℝ → ℂ} {u₀ : ℂ} {δ K t₁ : ℝ} (hδ : 0 < δ)
    (hU0 : U 0 = u₀) (hd : ∀ t ∈ Icc (-t₁) 0, HasDerivAt U (1 + e t) t)
    (he : ∀ t ∈ Icc (-t₁) 0, ‖e t‖ ≤ K / (δ + |t|)) {t : ℝ} (ht : t ∈ Icc (-t₁) 0) :
    ‖U t - u₀ - t‖ ≤ K * Real.log (1 + |t| / δ) := by
  set S := -t with hS
  have hS0 : 0 ≤ S := by rw [hS]; linarith [ht.2]
  have hat : |t| = S := by rw [hS, abs_of_nonpos ht.2]
  set W : ℝ → ℂ := fun s => U (-s) - u₀ + s with hW
  have hmem : ∀ s ∈ Icc 0 S, -s ∈ Icc (-t₁) 0 := fun s hs =>
    ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
  have hWd : ∀ s ∈ Icc 0 S, HasDerivAt W (-e (-s)) s := fun s hs => by
    have h1 := (hd (-s) (hmem s hs)).scomp s (hasDerivAt_neg s)
    have h2 := (h1.sub_const u₀).add ((hasDerivAt_id s).ofReal_comp)
    refine h2.congr_deriv ?_
    simp
  have hBd : ∀ s ∈ Icc 0 S, HasDerivAt (fun s => K * Real.log (1 + s / δ)) (K / (δ + s)) s :=
    fun s hs => by
    have hpos : 0 < 1 + s / δ := by have := hs.1; positivity
    have h1 : HasDerivAt (fun s : ℝ => 1 + s / δ) (1 / δ) s := by
      simpa using ((hasDerivAt_id s).div_const δ).const_add 1
    have h2 := (h1.log hpos.ne').const_mul K
    refine h2.congr_deriv ?_
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := S)
    (f := W) (f' := fun s => -e (-s)) (B := fun s => K * Real.log (1 + s / δ))
    (B' := fun s => K / (δ + s))
    (fun s hs => (hWd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hWd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [hW, hU0])
    (fun s hs => (hBd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hBd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have := he (-s) (hmem s hs')
      rw [norm_neg]
      rwa [abs_neg, abs_of_nonneg hs'.1] at this)
    ⟨hS0, le_refl S⟩
  have hWS : W S = U t - u₀ - t := by
    simp only [hW, hS, neg_neg]
    push_cast
    ring
  rw [hWS] at key
  rwa [hat]

/-- `K log(1 + |t|/δ) ≤ K |t|/δ`. -/
theorem log_bound_le {δ K s : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hs : 0 ≤ s) :
    K * Real.log (1 + s / δ) ≤ K * (s / δ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + s / δ by positivity)
  have : Real.log (1 + s / δ) ≤ s / δ := by linarith
  exact mul_le_mul_of_nonneg_left this hK

/-! ## Item 4 of Lemma 5.1: the constants `C_ψ = 6`, `C_S = 46` -/

theorem sinh_eq_re_im (z : ℂ) : Complex.sinh z
    = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ)
      + ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem cosh_eq_re_im (z : ℂ) : Complex.cosh z
    = ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ)
      + ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem norm_sq_of_re_im (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- `|sinh z|² = sinh² x + sin² y`. -/
theorem norm_sq_sinh (z : ℂ) : ‖Complex.sinh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  rw [sinh_eq_re_im, norm_sq_of_re_im, mul_pow, mul_pow, Real.cosh_sq]
  linear_combination (Real.sinh z.re ^ 2) * Real.sin_sq_add_cos_sq z.im

/-- `|cosh z|² = cosh² x - sin² y`. -/
theorem norm_sq_cosh (z : ℂ) : ‖Complex.cosh z‖ ^ 2 = Real.cosh z.re ^ 2 - Real.sin z.im ^ 2 := by
  rw [cosh_eq_re_im, norm_sq_of_re_im, mul_pow, mul_pow, Real.cosh_sq]
  linear_combination (Real.sinh z.re ^ 2 + 1) * Real.sin_sq_add_cos_sq z.im

/-- `|sinh z| ≥ (71/96)|z|` for `|z| ≤ 5/4`. -/
theorem norm_sinh_ge {z : ℂ} (hz : ‖z‖ ≤ 5 / 4) : 71 / 96 * ‖z‖ ≤ ‖Complex.sinh z‖ := by
  have hx : z.re ^ 2 ≤ Real.sinh z.re ^ 2 := by
    have h1 : |z.re| ≤ |Real.sinh z.re| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    nlinarith [abs_nonneg z.re, sq_abs z.re, sq_abs (Real.sinh z.re)]
  have hy : (71 / 96) ^ 2 * z.im ^ 2 ≤ Real.sin z.im ^ 2 := by
    have hya : |z.im| ≤ 5 / 4 := (Complex.abs_im_le_norm z).trans hz
    have hs := Real.sin_ge_sub_cube (abs_nonneg z.im)
    have hsq : Real.sin |z.im| ^ 2 = Real.sin z.im ^ 2 := by
      rcases le_or_gt 0 z.im with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, neg_sq]
    have h1 : 71 / 96 * |z.im| ≤ |z.im| - |z.im| ^ 3 / 6 := by
      have : |z.im| ^ 2 ≤ 25 / 16 := by nlinarith [abs_nonneg z.im]
      nlinarith [abs_nonneg z.im]
    have h2 : 0 ≤ 71 / 96 * |z.im| := by positivity
    rw [← hsq, ← sq_abs z.im]
    nlinarith
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : (71 / 96 * ‖z‖) ^ 2 ≤ ‖Complex.sinh z‖ ^ 2 := by
    rw [norm_sq_sinh, mul_pow, hn]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- `|cosh z| ≤ cosh(Re z)`. -/
theorem norm_cosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  have h := norm_sq_cosh z
  have hsq : ‖Complex.cosh z‖ ^ 2 ≤ Real.cosh z.re ^ 2 := by
    rw [h]
    nlinarith [sq_nonneg (Real.sin z.im)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.cosh_pos _).le two_ne_zero).mp hsq

/-- `cosh(1.14) ≤ 7/4`. -/
theorem cosh_114_le : Real.cosh (114 / 100) ≤ 7 / 4 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_bound' (x := 14 / 100) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e2
  have e3 := Real.quadratic_le_exp_of_nonneg (x := 114 / 100) (by norm_num)
  have hsplit : Real.exp (114 / 100) = Real.exp 1 * Real.exp (14 / 100) := by
    rw [← Real.exp_add]
    norm_num
  set E := Real.exp (114 / 100) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hEu : E ≤ 318 / 100 := by
    rw [hsplit]
    have h0 : 0 < Real.exp (14 / 100) := Real.exp_pos _
    nlinarith [Real.exp_pos 1]
  have hEl : 1 ≤ E := by nlinarith
  rw [Real.cosh_eq, Real.exp_neg, ← hE]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hinv : E⁻¹ ≤ 7 / 2 - E := by
    rw [inv_le_iff_one_le_mul₀ hEpos]
    nlinarith
  linarith

/-- The upper bound `|u - ia| ≤ 1.14 d(t)` (proof of item 4). -/
theorem lemma_5_1_upper {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 ≤ κ * h) (him : 0 ≤ u₀.im) (ht0 : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) :
    ‖u₀ + t + ξ - aSing * I‖ ≤ 114 / 100 * (dltU u₀ + |t|) := by
  obtain ⟨hδ, hre⟩ := hu₀
  set δ := dltU u₀ with hδdef
  have hδ0 : 0 ≤ δ := le_trans hκh hδ
  have hδa : δ = aSing - u₀.im := by rw [hδdef, dltU, abs_of_nonneg him]
  have hat : |t| = -t := abs_of_nonpos ht0
  set d := δ + |t| with hd
  have hreu := abs_le.mp hre
  set w := u₀ + t - aSing * I with hw
  have hwre : w.re = u₀.re + t := by simp [hw]
  have hwim : w.im = -δ := by simp [hw, hδa]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hw1 : ‖w‖ ≤ 101 / 100 * d := by
    have hsq : ‖w‖ ^ 2 ≤ (101 / 100 * d) ^ 2 := by
      rw [hn, hwim, hwre]
      have h1 : |u₀.re + t| ≤ |t| + δ / 8 := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : (u₀.re + t) ^ 2 ≤ (|t| + δ / 8) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [abs_nonneg t]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  calc ‖u₀ + t + ξ - aSing * I‖ = ‖w + ξ‖ := by rw [hw]; ring_nf
    _ ≤ ‖w‖ + ‖ξ‖ := norm_add_le _ _
    _ ≤ 101 / 100 * d + d / 8 := add_le_add hw1 hξ
    _ ≤ 114 / 100 * d := by nlinarith

/-- **Lemma 5.1, item 4** for `d(t) ≤ 1` (Step 5): if `0.49 d ≤ |U - ia| ≤ 1.14 d` and
`0 < d ≤ 1`, then `|ψ₀(U)| ≤ 6/d` and `|sin q⁰(U)| + |cos q⁰(U)| ≤ 46/d²`
(`C_ψ = 6`, `C_S = 46`). -/
theorem lemma_5_1_item4 {U : ℂ} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hlo : 49 / 100 * d ≤ ‖U - aSing * I‖) (hup : ‖U - aSing * I‖ ≤ 114 / 100 * d) :
    ‖psi0 U‖ ≤ 6 / d ∧ ‖sinq0 U‖ + ‖cosq0 U‖ ≤ 46 / d ^ 2 := by
  set ς := U - aSing * I with hς
  have hU : U = aSing * I + ς := by rw [hς]; ring
  have hcI : Complex.cosh (aSing * I) = 0 := by
    rw [Complex.cosh_mul_I, aSing]
    push_cast
    exact Complex.cos_pi_div_two
  have hsI : Complex.sinh (aSing * I) = I := by
    rw [Complex.sinh_mul_I, aSing]
    push_cast
    rw [Complex.sin_pi_div_two, one_mul]
  have hcoshU : Complex.cosh U = I * Complex.sinh ς := by
    rw [hU, Complex.cosh_add, hcI, hsI]
    ring
  have hsinhU : Complex.sinh U = I * Complex.cosh ς := by
    rw [hU, Complex.sinh_add, hcI, hsI]
    ring
  have hςle : ‖ς‖ ≤ 5 / 4 := hup.trans (by nlinarith)
  -- `|cosh U| ≥ 0.36 d`
  have hc : 36 / 100 * d ≤ ‖Complex.cosh U‖ := by
    rw [hcoshU, norm_mul, Complex.norm_I, one_mul]
    calc 36 / 100 * d ≤ 71 / 96 * (49 / 100 * d) := by nlinarith
      _ ≤ 71 / 96 * ‖ς‖ := by gcongr
      _ ≤ ‖Complex.sinh ς‖ := norm_sinh_ge hςle
  have hcpos : 0 < ‖Complex.cosh U‖ := lt_of_lt_of_le (by positivity) hc
  -- `|cosh ς| ≤ 7/4`
  have hcς : ‖Complex.cosh ς‖ ≤ 7 / 4 := by
    refine (norm_cosh_le ς).trans ((Real.cosh_le_cosh.mpr ?_).trans cosh_114_le)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 114 / 100)]
    calc |ς.re| ≤ ‖ς‖ := Complex.abs_re_le_norm ς
      _ ≤ 114 / 100 * d := hup
      _ ≤ 114 / 100 := by nlinarith
  have hψ : ‖psi0 U‖ = 2 / ‖Complex.cosh U‖ := by
    rw [psi0, norm_div, Complex.norm_ofNat]
  have hψb : ‖psi0 U‖ ≤ 6 / d := by
    rw [hψ, div_le_div_iff₀ hcpos hd]
    nlinarith
  refine ⟨hψb, ?_⟩
  have hsin : ‖sinq0 U‖ = 2 * ‖Complex.cosh ς‖ / ‖Complex.cosh U‖ ^ 2 := by
    rw [sinq0, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, hsinhU, norm_mul,
      Complex.norm_I, one_mul]
  have hcos : ‖cosq0 U‖ ≤ 1 + 2 / ‖Complex.cosh U‖ ^ 2 := by
    rw [cosq0]
    calc ‖1 - psi0 U ^ 2 / 2‖ ≤ ‖(1 : ℂ)‖ + ‖psi0 U ^ 2 / 2‖ := norm_sub_le _ _
      _ = 1 + 2 / ‖Complex.cosh U‖ ^ 2 := by
          rw [norm_one, norm_div, norm_pow, hψ, Complex.norm_ofNat]
          field_simp
  have hc2 : (36 / 100 * d) ^ 2 ≤ ‖Complex.cosh U‖ ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
  have hd2 : 0 < d ^ 2 := by positivity
  have hsum : 2 * ‖Complex.cosh ς‖ / ‖Complex.cosh U‖ ^ 2 + (1 + 2 / ‖Complex.cosh U‖ ^ 2)
      ≤ 46 / d ^ 2 := by
    have hC : 0 < ‖Complex.cosh U‖ ^ 2 := by positivity
    have h1 : 2 * ‖Complex.cosh ς‖ / ‖Complex.cosh U‖ ^ 2 ≤ (7 / 2) / ((36 / 100) ^ 2 * d ^ 2) := by
      rw [div_le_div_iff₀ hC (by positivity)]
      nlinarith [norm_nonneg (Complex.cosh ς)]
    have h2 : 2 / ‖Complex.cosh U‖ ^ 2 ≤ 2 / ((36 / 100) ^ 2 * d ^ 2) := by
      rw [div_le_div_iff₀ hC (by positivity)]
      nlinarith
    have h3 : (1 : ℝ) ≤ 1 / d ^ 2 := by
      rw [le_div_iff₀ hd2]
      nlinarith
    have h4 : (7 / 2) / ((36 / 100) ^ 2 * d ^ 2) + 1 + 2 / ((36 / 100) ^ 2 * d ^ 2)
        ≤ 46 / d ^ 2 := by
      have e : (7 / 2) / ((36 / 100) ^ 2 * d ^ 2) + 2 / ((36 / 100) ^ 2 * d ^ 2)
          = (11 / 2) / ((36 / 100) ^ 2) * (1 / d ^ 2) := by
        field_simp
        ring
      have e2 : 46 / d ^ 2 = 46 * (1 / d ^ 2) := by ring
      have e3 : (11 / 2) / ((36 / 100) ^ 2 : ℝ) ≤ 43 := by norm_num
      have hD : 0 ≤ 1 / d ^ 2 := by positivity
      nlinarith
    linarith
  calc ‖sinq0 U‖ + ‖cosq0 U‖ ≤ 2 * ‖Complex.cosh ς‖ / ‖Complex.cosh U‖ ^ 2
        + (1 + 2 / ‖Complex.cosh U‖ ^ 2) := by rw [hsin]; linarith
    _ ≤ 46 / d ^ 2 := hsum

/-- **Lemma 5.1, item 4** for the points `u = u₀ + t + ξ` of Steps 1–2 with
`0 < d(t) ≤ 1`: `|ψ₀(u)| ≤ 6/d(t)` and `|sin q⁰(u)| + |cos q⁰(u)| ≤ 46/d(t)²`. -/
theorem lemma_5_1_item4_point {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 ≤ κ * h) (him : 0 ≤ u₀.im) (ht0 : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8)
    (hd : 0 < dltU u₀ + |t|) (hd1 : dltU u₀ + |t| ≤ 1) :
    ‖psi0 (u₀ + t + ξ)‖ ≤ 6 / (dltU u₀ + |t|) ∧
      ‖sinq0 (u₀ + t + ξ)‖ + ‖cosq0 (u₀ + t + ξ)‖ ≤ 46 / (dltU u₀ + |t|) ^ 2 :=
  lemma_5_1_item4 hd hd1 (lemma_5_1_step2 hu₀ hκh him ht0 hξ).1
    (lemma_5_1_upper hu₀ hκh him ht0 hξ)

/-! ## Step 3 of Lemma 5.1: the bound of `E^u` along the trajectory -/

theorem norm_sinh_le_cosh_re (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  have h := norm_sq_sinh w
  have hsq : ‖Complex.sinh w‖ ^ 2 ≤ Real.cosh w.re ^ 2 := by
    rw [h, Real.cosh_sq]
    nlinarith [Real.sin_sq_le_one w.im]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.cosh_pos _).le two_ne_zero).mp hsq

theorem convex_reStrip (R : ℝ) : Convex ℝ {w : ℂ | |w.re| ≤ R} := by
  have : {w : ℂ | |w.re| ≤ R} = Complex.reLm ⁻¹' Icc (-R) R := by
    ext w
    simp [abs_le]
  rw [this]
  exact (convex_Icc (-R) R).linear_preimage Complex.reLm

/-- `|cosh u - cosh c| ≤ cosh R |u - c|` for `|Re u|, |Re c| ≤ R`. -/
theorem norm_cosh_sub_le {u c : ℂ} {R : ℝ} (hu : |u.re| ≤ R) (hc : |c.re| ≤ R) :
    ‖Complex.cosh u - Complex.cosh c‖ ≤ Real.cosh R * ‖u - c‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := {w : ℂ | |w.re| ≤ R})
    (fun w _ => Complex.differentiable_cosh w) (fun w hw => ?_) (convex_reStrip R) hc hu
  rw [Complex.deriv_cosh]
  exact (norm_sinh_le_cosh_re w).trans (Real.cosh_le_cosh.mpr (by
    have : |w.re| ≤ R := hw
    rw [abs_of_nonneg ((abs_nonneg _).trans this)]
    exact this))

theorem one_le_aSing : 1 ≤ aSing := by
  unfold aSing
  linarith [Real.pi_gt_three]

theorem cosh_aSing_I : Complex.cosh (aSing * I) = 0 := by
  rw [Complex.cosh_mul_I, aSing]
  push_cast
  exact Complex.cos_pi_div_two

/-- `|cosh u| ≤ C_Π |u - ia| |u + ia|` for `|Re u| ≤ R`, `C_Π = cosh R/a`: the function
`Π(u) = cosh u/(u² + a²)` of Step 3 is bounded. -/
theorem norm_cosh_le_prod {u : ℂ} {R : ℝ} (hu : |u.re| ≤ R) :
    ‖Complex.cosh u‖ ≤ Real.cosh R / aSing * (‖u - aSing * I‖ * ‖u + aSing * I‖) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hu
  have ha := aSing_pos
  have ha1 := one_le_aSing
  have hcR : 0 < Real.cosh R := Real.cosh_pos R
  have h0 : |((aSing : ℂ) * I).re| ≤ R := by simpa using hR
  have h0' : |(-((aSing : ℂ) * I)).re| ≤ R := by simpa using hR
  have hm : Complex.cosh (-(aSing * I)) = 0 := by rw [Complex.cosh_neg, cosh_aSing_I]
  have l1 : ‖Complex.cosh u‖ ≤ Real.cosh R * ‖u - aSing * I‖ := by
    have := norm_cosh_sub_le hu h0
    rwa [cosh_aSing_I, sub_zero] at this
  have l2 : ‖Complex.cosh u‖ ≤ Real.cosh R * ‖u + aSing * I‖ := by
    have := norm_cosh_sub_le hu h0'
    rwa [hm, sub_zero, sub_neg_eq_add] at this
  have hsum : 2 * aSing ≤ ‖u - aSing * I‖ + ‖u + aSing * I‖ := by
    have := norm_sub_le (u + aSing * I) (u - aSing * I)
    have e : u + aSing * I - (u - aSing * I) = 2 * aSing * I := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg ha.le] at this
    linarith [norm_sub_rev (u - aSing * I) 0]
  have hp1 := norm_nonneg (u - aSing * I)
  have hp2 := norm_nonneg (u + aSing * I)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  rcases le_or_gt ‖u - aSing * I‖ aSing with h1 | h1
  · have h2 : aSing ≤ ‖u + aSing * I‖ := by linarith
    calc ‖Complex.cosh u‖ * aSing ≤ Real.cosh R * ‖u - aSing * I‖ * aSing := by gcongr
      _ ≤ Real.cosh R * (‖u - aSing * I‖ * ‖u + aSing * I‖) := by
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hcR.le hp1)
          linarith
  · rcases le_or_gt ‖u + aSing * I‖ aSing with h2 | h2
    · calc ‖Complex.cosh u‖ * aSing ≤ Real.cosh R * ‖u + aSing * I‖ * aSing := by gcongr
        _ ≤ Real.cosh R * (‖u - aSing * I‖ * ‖u + aSing * I‖) := by
            have := mul_le_mul_of_nonneg_left h1.le (mul_nonneg hcR.le hp2)
            nlinarith
    · have hc0 : ‖Complex.cosh u‖ ≤ Real.cosh R := by
        refine (norm_cosh_le u).trans (Real.cosh_le_cosh.mpr ?_)
        rwa [abs_of_nonneg hR]
      have hprod : aSing * aSing ≤ ‖u - aSing * I‖ * ‖u + aSing * I‖ :=
        mul_le_mul h1.le h2.le ha.le hp1
      calc ‖Complex.cosh u‖ * aSing ≤ Real.cosh R * aSing := by gcongr
        _ ≤ Real.cosh R * (aSing * aSing) := by
            gcongr
            nlinarith
        _ ≤ Real.cosh R * (‖u - aSing * I‖ * ‖u + aSing * I‖) := by gcongr

/-- **Lemma 5.1, Step 3** (formula (5.4)): if `|E| ≤ C_E |z| h |cosh u|²/|u² + a²|³` (the second
estimate (3.9)), `|Re u| ≤ R`, `|u - ia| ≥ 0.49 d` and `|u + ia| ≥ (5/24) d` (Step 2), then
`|E| ≤ C₁ |z| h/d` with `C₁ = 24 C_E C_Π²/(5a)`, `C_Π = cosh R/a`. -/
theorem lemma_5_1_step3 {E u : ℂ} {CE zabs h d R : ℝ} (hCE : 0 ≤ CE) (hz : 0 ≤ zabs)
    (hh : 0 ≤ h) (hd : 0 < d)
    (hE : ‖E‖ ≤ CE * zabs * h * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3)
    (hR : |u.re| ≤ R) (h1 : 49 / 100 * d ≤ ‖u - aSing * I‖)
    (h2 : 5 / 24 * d ≤ ‖u + aSing * I‖) :
    ‖E‖ ≤ 24 * CE * (Real.cosh R / aSing) ^ 2 / (5 * aSing) * zabs * h / d := by
  have ha := aSing_pos
  set A := ‖u - aSing * I‖ with hA
  set B := ‖u + aSing * I‖ with hB
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) h1
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) h2
  have hfac : ‖u ^ 2 + (aSing : ℂ) ^ 2‖ = A * B := by
    rw [hA, hB, ← norm_mul]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsum : 2 * aSing ≤ A + B := by
    have := norm_sub_le (u + aSing * I) (u - aSing * I)
    have e : u + aSing * I - (u - aSing * I) = 2 * aSing * I := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg ha.le] at this
    linarith [norm_sub_rev (u - aSing * I) 0]
  -- `A B ≥ (5/24) d a`
  have hAB : 5 / 24 * d * aSing ≤ A * B := by
    rcases le_or_gt aSing A with hA' | hA'
    · calc 5 / 24 * d * aSing ≤ B * A := by
            exact mul_le_mul h2 hA' ha.le hBpos.le
        _ = A * B := by ring
    · have hB' : aSing ≤ B := by linarith
      have h5 : 5 / 24 * d ≤ A := by nlinarith
      exact mul_le_mul h5 hB' ha.le hApos.le
  have hc := norm_cosh_le_prod hR
  set CP := Real.cosh R / aSing with hCP
  have hCP0 : 0 ≤ CP := by positivity
  rw [hfac] at hE
  have hc2 : ‖Complex.cosh u‖ ^ 2 ≤ CP ^ 2 * (A * B) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hc 2
    calc ‖Complex.cosh u‖ ^ 2 ≤ (CP * (A * B)) ^ 2 := this
      _ = CP ^ 2 * (A * B) ^ 2 := by ring
  have hABpos : 0 < A * B := mul_pos hApos hBpos
  calc ‖E‖ ≤ CE * zabs * h * ‖Complex.cosh u‖ ^ 2 / (A * B) ^ 3 := hE
    _ ≤ CE * zabs * h * (CP ^ 2 * (A * B) ^ 2) / (A * B) ^ 3 := by gcongr
    _ = CE * zabs * h * CP ^ 2 / (A * B) := by field_simp
    _ ≤ CE * zabs * h * CP ^ 2 / (5 / 24 * d * aSing) := by
        gcongr
    _ = 24 * CE * CP ^ 2 / (5 * aSing) * zabs * h / d := by field_simp

/-- **Lemma 5.1, item 3** for the points `u = u₀ + t + ξ` of Steps 1–2 (`ϱ₂ = 2t_* + 1`): for a
solution with the properties of (E1),
`|E^u(u, θ)| ≤ C₁ |z| h/d(t)` with `C₁ = 24 C_E C_Π²/(5a)`, `C_Π = cosh ϱ₂/a`. -/
theorem lemma_5_1_item3_point {g : Separatrix.Borel.TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS t : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ} (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) {u₀ ξ θ z : ℂ}
    (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh : 0 < κ * h) (hκ₁ : κ₁ * h ≤ dltU u₀ / 2)
    (him : 0 ≤ u₀.im) (ht0 : t ≤ 0) (htS : -tS ≤ t) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8)
    (hθ : θ ∈ Separatrix.Laplace.strip σ) (hz : ‖z‖ ≤ R₀) (hCE : 0 ≤ C_E) (hh : 0 ≤ h) :
    ‖Eu T (u₀ + t + ξ) θ z‖
      ≤ 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) * ‖z‖ * h
        / (dltU u₀ + |t|) := by
  have hout := lemma_5_1_step1 hu₀ hκh hκ₁ ht0 htS hξ
  obtain ⟨d1, d2⟩ := lemma_5_1_step2 hu₀ hκh.le him ht0 hξ
  have hδ : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  have hd : 0 < dltU u₀ + |t| := by positivity
  have hR : |(u₀ + t + ξ).re| ≤ 2 * tS + 1 := by
    rw [abs_le]
    refine ⟨hout.2.le, ?_⟩
    have hre : (u₀ + t + ξ).re = u₀.re + t + ξ.re := by simp
    have h1 := (abs_le.mp hu₀.2).2
    have h2 := (abs_le.mp (Complex.abs_re_le_norm ξ)).2
    have hδa : dltU u₀ ≤ aSing := by
      unfold dltU
      linarith [abs_nonneg u₀.im]
    have hat : |t| ≤ tS := by rw [abs_of_nonpos ht0]; linarith
    have := aSing_lt_two
    rw [hre]
    nlinarith
  exact lemma_5_1_step3 hCE (norm_nonneg z) hh hd (hT.bound_out _ hout θ hθ z hz) hR d1 d2

/-! ## Item 4 of Lemma 5.1 for `d(t) > 1` -/

theorem cos_ge_two_fifths {y : ℝ} (h1 : -(29 / 100) ≤ y) (h2 : y ≤ aSing - 42 / 100) :
    2 / 5 ≤ Real.cos y := by
  rcases le_or_gt y 0 with hy | hy
  · have := Real.one_sub_sq_div_two_le_cos (x := y)
    nlinarith
  · have e : Real.cos y = Real.sin (aSing - y) := by
      rw [← Real.cos_pi_div_two_sub, aSing]
      congr 1
      ring
    rw [e]
    have hpi := Real.pi_gt_three
    have hle : Real.sin (42 / 100) ≤ Real.sin (aSing - y) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ?_ (by linarith)
      rw [aSing] at h2 ⊢
      linarith
    have hs := Real.sin_ge_sub_cube (x := 42 / 100) (by norm_num)
    linarith [show (2 : ℝ) / 5 ≤ 42 / 100 - (42 / 100) ^ 3 / 6 by norm_num]

theorem norm_sq_cosh' (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  rw [norm_sq_cosh, Real.cosh_sq]
  linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq z.im

/-- `|cosh u| ≥ 1/4` for the points `u = u₀ + t + ξ` of Steps 1–2 with `d(t) > 1`. -/
theorem lemma_5_1_cosh_far {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 ≤ κ * h) (him : 0 ≤ u₀.im) (ht0 : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8)
    (hd1 : 1 < dltU u₀ + |t|) : 1 / 4 ≤ ‖Complex.cosh (u₀ + t + ξ)‖ := by
  have hstep2 := (lemma_5_1_step2 hu₀ hκh him ht0 hξ).1
  obtain ⟨hδ, hre⟩ := hu₀
  have hδ0 : 0 ≤ dltU u₀ := le_trans hκh hδ
  have hδa : dltU u₀ = aSing - u₀.im := by rw [dltU, abs_of_nonneg him]
  have hat : |t| = -t := abs_of_nonpos ht0
  have hx : (u₀ + t + ξ).re = u₀.re + t + ξ.re := by simp
  have hy : (u₀ + t + ξ).im = u₀.im + ξ.im := by simp
  obtain ⟨hre1, hre2⟩ := abs_le.mp hre
  obtain ⟨hξre1, hξre2⟩ := abs_le.mp ((Complex.abs_re_le_norm ξ).trans hξ)
  obtain ⟨hξim1, hξim2⟩ := abs_le.mp ((Complex.abs_im_le_norm ξ).trans hξ)
  have hpi := Real.pi_lt_d2
  have ha15 : aSing < 1575 / 1000 := by unfold aSing; linarith
  have hsq := norm_sq_cosh' (u₀ + t + ξ)
  have hgoal : (1 / 4 : ℝ) ^ 2 ≤ ‖Complex.cosh (u₀ + t + ξ)‖ ^ 2 := by
    rw [hsq]
    rcases le_or_gt (1 / 4) |(u₀ + t + ξ).re| with hx4 | hx4
    · have h1 : |(u₀ + t + ξ).re| ≤ |Real.sinh (u₀ + t + ξ).re| := by
        rw [Real.abs_sinh]
        exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
      have h2 : (1 / 4 : ℝ) ^ 2 ≤ Real.sinh (u₀ + t + ξ).re ^ 2 := by
        rw [← sq_abs (Real.sinh (u₀ + t + ξ).re)]
        exact pow_le_pow_left₀ (by norm_num) (hx4.trans h1) 2
      nlinarith [sq_nonneg (Real.cos (u₀ + t + ξ).im)]
    · obtain ⟨hxa1, hxa2⟩ := abs_lt.mp hx4
      have ht : |t| < 2 / 7 * (1 + dltU u₀) := by
        rw [hx] at hxa1
        linarith
      have hya : dltU u₀ ≤ aSing := by rw [hδa]; linarith
      have hylo : -(29 / 100) ≤ (u₀ + t + ξ).im := by
        rw [hy]
        linarith
      have hyup0 : (u₀ + t + ξ).im ≤ aSing + 1 / 28 := by
        rw [hy]
        linarith
      have hn : ‖u₀ + t + ξ - aSing * I‖ ^ 2
          = (u₀ + t + ξ).re ^ 2 + ((u₀ + t + ξ).im - aSing) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have hd49 : (49 / 100) ^ 2 ≤ ‖u₀ + t + ξ - aSing * I‖ ^ 2 := by
        have : (49 / 100 : ℝ) ≤ ‖u₀ + t + ξ - aSing * I‖ := le_trans (by linarith) hstep2
        exact pow_le_pow_left₀ (by norm_num) this 2
      have hx2 : (u₀ + t + ξ).re ^ 2 < 1 / 16 := by
        have := sq_lt_sq' (by linarith : -(1 / 4 : ℝ) < (u₀ + t + ξ).re) hxa2
        linarith
      have hyup : (u₀ + t + ξ).im ≤ aSing - 42 / 100 := by
        by_contra hc
        rw [not_le] at hc
        have h3 : ((u₀ + t + ξ).im - aSing) ^ 2 < (42 / 100) ^ 2 :=
          sq_lt_sq' (by linarith) (by linarith)
        linarith
      have hc := cos_ge_two_fifths hylo hyup
      have hc2 : (2 / 5 : ℝ) ^ 2 ≤ Real.cos (u₀ + t + ξ).im ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hc 2
      nlinarith [sq_nonneg (Real.sinh (u₀ + t + ξ).re)]
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp hgoal

/-- **Lemma 5.1, item 4 for `d(t) > 1`** (with constants depending on `t_*`): for the points
`u = u₀ + t + ξ` of Steps 1–2 with `1 < d(t)` and `t ≥ -t_*`,
`|ψ₀(u)| ≤ 8(a + t_*)/d(t)` and `|sin q⁰(u)| + |cos q⁰(u)| ≤ C (a + t_*)²/d(t)²` with
`C = 33 + 32 cosh(2t_* + 1)`. -/
theorem lemma_5_1_item4_far {u₀ ξ : ℂ} {t κ h tS : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 < κ * h) (him : 0 ≤ u₀.im) (ht0 : t ≤ 0)
    (htS : -tS ≤ t) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) (hd1 : 1 < dltU u₀ + |t|) :
    ‖psi0 (u₀ + t + ξ)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|) ∧
      ‖sinq0 (u₀ + t + ξ)‖ + ‖cosq0 (u₀ + t + ξ)‖
        ≤ (33 + 32 * Real.cosh (2 * tS + 1)) * (aSing + tS) ^ 2 / (dltU u₀ + |t|) ^ 2 := by
  have hc := lemma_5_1_cosh_far hu₀ hκh.le him ht0 hξ hd1
  set u := u₀ + t + ξ with hu
  set d := dltU u₀ + |t| with hd
  have hdpos : 0 < d := by linarith
  have hδa : dltU u₀ ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u₀.im]
  have hdle : d ≤ aSing + tS := by
    rw [hd, abs_of_nonpos ht0]
    linarith
  have hcpos : 0 < ‖Complex.cosh u‖ := lt_of_lt_of_le (by norm_num) hc
  -- `|Re u| ≤ 2t_* + 1`
  have hκ₁ : (0 : ℝ) * h ≤ dltU u₀ / 2 := by
    have := le_trans hκh.le hu₀.1
    rw [zero_mul]
    linarith
  have hout := lemma_5_1_step1 (κ₁ := 0) hu₀ hκh hκ₁ ht0 htS hξ
  have hR : |u.re| ≤ 2 * tS + 1 := by
    rw [abs_le]
    refine ⟨hout.2.le, ?_⟩
    have hre : u.re = u₀.re + t + ξ.re := by simp [hu]
    have h1 := (abs_le.mp hu₀.2).2
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm ξ).trans hξ)).2
    have hat : |t| ≤ tS := by rw [abs_of_nonpos ht0]; linarith
    have := aSing_lt_two
    rw [hre]
    nlinarith
  have hsinh : ‖Complex.sinh u‖ ≤ Real.cosh (2 * tS + 1) :=
    (norm_sinh_le_cosh_re u).trans (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by linarith [abs_nonneg u.re] : (0 : ℝ) ≤ 2 * tS + 1)]
      exact hR))
  have hψ : ‖psi0 u‖ = 2 / ‖Complex.cosh u‖ := by
    rw [psi0, norm_div, Complex.norm_ofNat]
  have hratio : 1 ≤ (aSing + tS) / d := by rw [le_div_iff₀ hdpos]; linarith
  have hratio2 : 1 ≤ (aSing + tS) ^ 2 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  constructor
  · rw [hψ]
    calc 2 / ‖Complex.cosh u‖ ≤ 2 / (1 / 4) := by gcongr
      _ = 8 * 1 := by norm_num
      _ ≤ 8 * ((aSing + tS) / d) := by gcongr
      _ = 8 * (aSing + tS) / d := by ring
  · have hsin : ‖sinq0 u‖ ≤ 32 * Real.cosh (2 * tS + 1) := by
      rw [sinq0, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 4 : ℝ) ^ 2 ≤ ‖Complex.cosh u‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
      nlinarith [Real.cosh_pos (2 * tS + 1)]
    have hcos : ‖cosq0 u‖ ≤ 33 := by
      rw [cosq0]
      calc ‖1 - psi0 u ^ 2 / 2‖ ≤ ‖(1 : ℂ)‖ + ‖psi0 u ^ 2 / 2‖ := norm_sub_le _ _
        _ = 1 + 2 / ‖Complex.cosh u‖ ^ 2 := by
            rw [norm_one, norm_div, norm_pow, hψ, Complex.norm_ofNat]
            field_simp
        _ ≤ 1 + 2 / (1 / 4) ^ 2 := by
            gcongr
        _ = 33 := by norm_num
    calc ‖sinq0 u‖ + ‖cosq0 u‖ ≤ 32 * Real.cosh (2 * tS + 1) + 33 := by linarith
      _ = (33 + 32 * Real.cosh (2 * tS + 1)) * 1 := by ring
      _ ≤ (33 + 32 * Real.cosh (2 * tS + 1)) * ((aSing + tS) ^ 2 / d ^ 2) := by
          gcongr
      _ = (33 + 32 * Real.cosh (2 * tS + 1)) * (aSing + tS) ^ 2 / d ^ 2 := by ring

/-! ## The real label (Lemma 10.1, the pointwise bound) -/

theorem exp_le_six : Real.exp (7 / 4) ≤ 6 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_bound' (x := 3 / 4) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e2
  have h : Real.exp (7 / 4) = Real.exp 1 * Real.exp (3 / 4) := by
    rw [← Real.exp_add]
    norm_num
  rw [h]
  nlinarith [Real.exp_pos 1, Real.exp_pos (3 / 4)]

theorem exp_le_fifteen : Real.exp (27 / 10) ≤ 15 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_bound' (x := 7 / 10) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e2
  have h : Real.exp (27 / 10) = Real.exp 1 * Real.exp 1 * Real.exp (7 / 10) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [h]
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : 0 < Real.exp (7 / 10) := Real.exp_pos _
  have h3 : Real.exp 1 * Real.exp 1 ≤ 7392 / 1000 := by nlinarith
  nlinarith

theorem exp_fifth_le : Real.exp (1 / 5) ≤ 5 / 4 := by
  have e2 := Real.exp_bound' (x := 1 / 5) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e2
  linarith

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [abs_of_neg hx]
    have : Real.exp x ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- The derivative bound: `|2 sinh z / cosh³ z| ≤ 200 e^{-1.8|t|}` for `|Re z - t|, |Im z| ≤ r`,
`r ≤ (1 + |t|)/10`. -/
theorem deriv_bound_label {t r : ℝ} {z : ℂ} (hr : r ≤ (1 + |t|) / 10) (hre : |z.re - t| ≤ r)
    (him : |z.im| ≤ r) :
    0 < ‖Complex.cosh z‖ ∧
      2 * ‖Complex.sinh z‖ / ‖Complex.cosh z‖ ^ 3 ≤ 200 * Real.exp (-(9 / 5 * |t|)) := by
  have hsq := norm_sq_cosh' z
  have hs := norm_sinh_le_cosh_re z
  have hch := cosh_le_exp_abs z.re
  have hr0 : 0 ≤ r := (abs_nonneg _).trans him
  rcases le_or_gt |t| (3 / 2) with ht | ht
  · -- `|t| ≤ 3/2`: `|Im z| ≤ 1/4`, `|Re z| ≤ 7/4`
    have hy : |z.im| ≤ 1 / 4 := him.trans (by linarith)
    have hx : |z.re| ≤ 7 / 4 := by
      have := abs_sub_abs_le_abs_sub z.re t
      linarith
    have hcos : 31 / 32 ≤ Real.cos z.im := by
      have := Real.one_sub_sq_div_two_le_cos (x := z.im)
      have : z.im ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg z.im]
      nlinarith
    have hc2 : (31 / 32) ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (Real.sinh z.re)]
    have hc : 31 / 32 ≤ ‖Complex.cosh z‖ :=
      (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp hc2
    have hcpos : 0 < ‖Complex.cosh z‖ := lt_of_lt_of_le (by norm_num) hc
    refine ⟨hcpos, ?_⟩
    have hexp : Real.exp |z.re| ≤ 6 :=
      (Real.exp_le_exp.mpr hx).trans exp_le_six
    have hlow : 1 / 15 ≤ Real.exp (-(9 / 5 * |t|)) := by
      have h1 : Real.exp (-(27 / 10)) ≤ Real.exp (-(9 / 5 * |t|)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : 1 / 15 ≤ Real.exp (-(27 / 10)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        simpa using exp_le_fifteen
      linarith
    have hc3 : (31 / 32) ^ 3 ≤ ‖Complex.cosh z‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (Complex.sinh z)]
  · -- `|t| > 3/2`: `|Re z| ≥ 5/4`
    have hx : 9 / 10 * |t| - 1 / 10 ≤ |z.re| := by
      have := abs_sub_abs_le_abs_sub t z.re
      rw [abs_sub_comm] at this
      linarith
    have hx5 : 5 / 4 ≤ |z.re| := by linarith
    -- `|sinh x| ≥ (2/5) e^{|x|}`
    have hsh : 2 / 5 * Real.exp |z.re| ≤ |Real.sinh z.re| := by
      rw [Real.abs_sinh, Real.sinh_eq]
      have h1 : Real.exp (-|z.re|) ≤ 1 / 5 * Real.exp |z.re| := by
        have h2 : Real.exp (-|z.re|) * Real.exp |z.re| = 1 := by
          rw [← Real.exp_add]; simp
        have h3 : 5 ≤ Real.exp |z.re| ^ 2 := by
          have := Real.quadratic_le_exp_of_nonneg (x := 2 * |z.re|) (by positivity)
          rw [show Real.exp |z.re| ^ 2 = Real.exp (2 * |z.re|) by
            rw [sq, ← Real.exp_add]; ring_nf]
          nlinarith
        nlinarith [Real.exp_pos |z.re|, Real.exp_pos (-|z.re|)]
      linarith
    have hc2 : (2 / 5 * Real.exp |z.re|) ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
      rw [hsq, ← sq_abs (Real.sinh z.re)]
      have := pow_le_pow_left₀ (by positivity) hsh 2
      nlinarith [sq_nonneg (Real.cos z.im)]
    have hc : 2 / 5 * Real.exp |z.re| ≤ ‖Complex.cosh z‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hc2
    have hcpos : 0 < ‖Complex.cosh z‖ := lt_of_lt_of_le (by positivity) hc
    refine ⟨hcpos, ?_⟩
    set E := Real.exp |z.re| with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hc3 : (2 / 5 * E) ^ 3 ≤ ‖Complex.cosh z‖ ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
    -- `2 E / ((2/5) E)³ = (125/4) e^{-2|x|} ≤ (125/4) e^{1/5} e^{-1.8|t|}`
    have hdec : Real.exp (-(2 * |z.re|)) ≤ 5 / 4 * Real.exp (-(9 / 5 * |t|)) := by
      have h1 : Real.exp (-(2 * |z.re|)) ≤ Real.exp (1 / 5 + -(9 / 5 * |t|)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add] at h1
      calc Real.exp (-(2 * |z.re|)) ≤ Real.exp (1 / 5) * Real.exp (-(9 / 5 * |t|)) := h1
        _ ≤ 5 / 4 * Real.exp (-(9 / 5 * |t|)) := by
            gcongr
            exact exp_fifth_le
    have hE2 : Real.exp (-(2 * |z.re|)) * E ^ 2 = 1 := by
      rw [hE, sq, ← Real.exp_add, ← Real.exp_add]
      rw [show -(2 * |z.re|) + (|z.re| + |z.re|) = 0 by ring, Real.exp_zero]
    rw [div_le_iff₀ (by positivity)]
    have hs' : ‖Complex.sinh z‖ ≤ E := hs.trans hch
    -- `2 ‖sinh z‖ ≤ 2E = 200 e^{-1.8|t|} (2/5)³ E³ · ...`
    have key : 2 * E ≤ 200 * Real.exp (-(9 / 5 * |t|)) * (2 / 5 * E) ^ 3 := by
      have : 2 * E = 2 * E * (Real.exp (-(2 * |z.re|)) * E ^ 2) := by rw [hE2, mul_one]
      rw [this]
      have h5 : 0 ≤ E ^ 3 := by positivity
      nlinarith [Real.exp_pos (-(9 / 5 * |t|)), Real.exp_pos (-(2 * |z.re|))]
    calc 2 * ‖Complex.sinh z‖ ≤ 2 * E := by linarith
      _ ≤ 200 * Real.exp (-(9 / 5 * |t|)) * (2 / 5 * E) ^ 3 := key
      _ ≤ 200 * Real.exp (-(9 / 5 * |t|)) * ‖Complex.cosh z‖ ^ 3 := by gcongr

/-- **Lemma 10.1, the pointwise bound**: for real `t` and `|w| ≤ (1 + |t|)/10`,
`|cosh^{-2}(t + w) - cosh^{-2} t| ≤ 200 |w| e^{-1.8|t|}`. -/
theorem lemma_10_1_pointwise {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ (1 + |t|) / 10) :
    ‖(Complex.cosh ((t : ℂ) + w))⁻¹ ^ 2 - (Complex.cosh (t : ℂ))⁻¹ ^ 2‖
      ≤ 200 * Real.exp (-(9 / 5 * |t|)) * ‖w‖ := by
  set s := segment ℝ (t : ℂ) ((t : ℂ) + w) with hs
  have hmem : ∀ z ∈ s, |z.re - t| ≤ ‖w‖ ∧ |z.im| ≤ ‖w‖ := by
    intro z hz
    rw [hs, segment_eq_image] at hz
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
    have hre : ((1 - θ) • (t : ℂ) + θ • ((t : ℂ) + w)).re - t = θ * w.re := by
      simp [Complex.real_smul]
      ring
    have him : ((1 - θ) • (t : ℂ) + θ • ((t : ℂ) + w)).im = θ * w.im := by
      simp [Complex.real_smul]
    rw [hre, him]
    constructor
    · calc |θ * w.re| = θ * |w.re| := by rw [abs_mul, abs_of_nonneg hθ0]
        _ ≤ 1 * ‖w‖ := mul_le_mul hθ1 (Complex.abs_re_le_norm w) (abs_nonneg _) zero_le_one
        _ = ‖w‖ := one_mul _
    · calc |θ * w.im| = θ * |w.im| := by rw [abs_mul, abs_of_nonneg hθ0]
        _ ≤ 1 * ‖w‖ := mul_le_mul hθ1 (Complex.abs_im_le_norm w) (abs_nonneg _) zero_le_one
        _ = ‖w‖ := one_mul _
  have hbd : ∀ z ∈ s, 0 < ‖Complex.cosh z‖ ∧
      2 * ‖Complex.sinh z‖ / ‖Complex.cosh z‖ ^ 3 ≤ 200 * Real.exp (-(9 / 5 * |t|)) :=
    fun z hz => deriv_bound_label hw (hmem z hz).1 (hmem z hz).2
  set f : ℂ → ℂ := fun z => (Complex.cosh z)⁻¹ ^ 2 with hf
  have hderiv : ∀ z ∈ s, HasDerivAt f (-2 * Complex.sinh z / Complex.cosh z ^ 3) z := by
    intro z hz
    have hne : Complex.cosh z ≠ 0 := norm_pos_iff.mp (hbd z hz).1
    have h1 := ((Complex.hasDerivAt_cosh z).inv hne).pow 2
    refine h1.congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    linear_combination (-2 * Complex.sinh z) * (mul_inv_cancel₀ hne)
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := s)
    (fun z hz => (hderiv z hz).differentiableAt) (fun z hz => by
      rw [(hderiv z hz).deriv, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
      exact (hbd z hz).2) (convex_segment _ _) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  simpa [hf] using hle

/-- `(1 + s) e^{-9s/5} ≤ e^{-4s/5}`. -/
theorem one_add_mul_exp_le (s : ℝ) :
    (1 + s) * Real.exp (-(9 / 5 * s)) ≤ Real.exp (-(4 / 5 * s)) := by
  have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  calc (1 + s) * Real.exp (-(9 / 5 * s)) ≤ Real.exp s * Real.exp (-(9 / 5 * s)) := by
        gcongr
    _ = Real.exp (-(4 / 5 * s)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Lemma 10.1 for one branch**: if `|U(t) - t| ≤ ε (1 + |t|)` for `t ≤ 0`, `ε ≤ 1/10`, and
`|Ψ| ≤ C_Ψ`, then
`|∫_{-∞}^0 Ψ(t) (2 cosh^{-2} U(t) - 2 cosh^{-2} t) dt| ≤ 500 C_Ψ ε`. With
`1 - cos q^u_B(t) = 2 cosh^{-2} U(t)` and `ε = C h` (Lemma 5.1(1) and (E1) in `D^loc`) this is the
unstable half of formula (10.1); the stable half follows by reversibility. -/
theorem lemma_10_1_branch {U Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ) (hU : ∀ t ≤ 0, ‖U t - t‖ ≤ ε * (1 + |t|)) :
    ‖∫ t in Set.Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (U t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 500 * CΨ * ε := by
  have hε0 : 0 ≤ ε := by
    have := (norm_nonneg _).trans (hU 0 le_rfl)
    simpa using this
  have hC0 : 0 ≤ CΨ := (norm_nonneg _).trans (hΨ 0)
  set G : ℝ → ℝ := fun t => 400 * CΨ * ε * Real.exp (4 / 5 * t) with hG
  have hGi : MeasureTheory.IntegrableOn G (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (a := 4 / 5) (by norm_num) 0).const_mul (400 * CΨ * ε)
  have hbound : ∀ t ∈ Set.Iic (0 : ℝ), ‖Ψ t * (2 * (Complex.cosh (U t))⁻¹ ^ 2
      - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ G t := by
    intro t ht
    have ht0 : t ≤ 0 := ht
    have hw := hU t ht0
    have hw' : ‖U t - t‖ ≤ (1 + |t|) / 10 := by
      have : ε * (1 + |t|) ≤ 1 / 10 * (1 + |t|) := by gcongr
      linarith
    have hpt := lemma_10_1_pointwise (t := t) (w := U t - t) hw'
    rw [show (t : ℂ) + (U t - t) = U t by ring] at hpt
    have hat : |t| = -t := abs_of_nonpos ht0
    have hexp := one_add_mul_exp_le |t|
    rw [hat] at hexp
    calc ‖Ψ t * (2 * (Complex.cosh (U t))⁻¹ ^ 2 - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
        = ‖Ψ t‖ * (2 * ‖(Complex.cosh (U t))⁻¹ ^ 2 - (Complex.cosh (t : ℂ))⁻¹ ^ 2‖) := by
          rw [norm_mul, ← mul_sub, norm_mul, Complex.norm_ofNat]
      _ ≤ CΨ * (2 * (200 * Real.exp (-(9 / 5 * |t|)) * (ε * (1 + |t|)))) := by
          gcongr
          · exact hΨ t
          · exact hpt.trans (by gcongr)
      _ = 400 * CΨ * ε * ((1 + -t) * Real.exp (-(9 / 5 * -t))) := by rw [hat]; ring
      _ ≤ 400 * CΨ * ε * Real.exp (-(4 / 5 * -t)) := by gcongr
      _ = G t := by rw [hG]; ring_nf
  have hle := MeasureTheory.norm_integral_le_of_norm_le hGi
    ((MeasureTheory.ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall hbound))
  refine hle.trans (le_of_eq ?_)
  rw [hG, MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by norm_num)]
  norm_num
  ring

/-- **Lemma 5.1, item 1: the continuity argument of Step 4.** Let `U' = 1 + e(t)` on `[-t_*, 0]`,
`U(0) = u₀`, and let `|e(t)| ≤ K/(δ + |t|)` whenever `U(t)` lies in the tube
`|U(t) - u₀ - t| ≤ min(d(t)/8, 1/10)`, `d(t) = δ + |t|` (Steps 2–3). If
`K log(1 + |t|/δ) < min(d(t)/8, 1/10)` on `[-t_*, 0]`, then the solution never leaves the tube
and `|U(t) - u₀ - t| ≤ K log(1 + |t|/δ)` on `[-t_*, 0]`. -/
theorem lemma_5_1_item1_continuation {U e : ℝ → ℂ} {u₀ : ℂ} {δ K tS : ℝ} (hδ : 0 < δ)
    (hU0 : U 0 = u₀) (hd : ∀ t ∈ Icc (-tS) 0, HasDerivAt U (1 + e t) t)
    (hE : ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ min ((δ + |t|) / 8) (1 / 10) →
      ‖e t‖ ≤ K / (δ + |t|))
    (hstrict : ∀ t ∈ Icc (-tS) 0,
      K * Real.log (1 + |t| / δ) < min ((δ + |t|) / 8) (1 / 10)) :
    ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ K * Real.log (1 + |t| / δ) := by
  set φ : ℝ → ℝ := fun t => ‖U t - u₀ - t‖ - min ((δ + |t|) / 8) (1 / 10) with hφ
  have hUc : ContinuousOn U (Icc (-tS) 0) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc (-tS) 0) := by
    have h1 : ContinuousOn (fun t : ℝ => U t - u₀ - (t : ℂ)) (Icc (-tS) 0) :=
      (hUc.sub continuousOn_const).sub (Complex.continuous_ofReal.continuousOn)
    exact h1.norm.sub (by fun_prop)
  set Bset := {t ∈ Icc (-tS) 0 | 0 ≤ φ t} with hBset
  have hBclosed : IsClosed Bset :=
    hφc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  -- the bad set is empty
  have hempty : Bset = ∅ := by
    by_contra hne
    have hne' : Bset.Nonempty := Set.ne_empty_iff_nonempty.mp hne
    have hbdd : BddAbove Bset := ⟨0, fun t ht => ht.1.2⟩
    set T := sSup Bset with hT
    have hTmem : T ∈ Bset := hBclosed.csSup_mem hne' hbdd
    have hT0 : T ≤ 0 := hTmem.1.2
    -- `0 ∉ Bset`, so `T < 0`
    have h0 : φ 0 < 0 := by
      simp only [hφ, hU0, Complex.ofReal_zero, sub_self, norm_zero, abs_zero, add_zero]
      have : 0 < min (δ / 8) (1 / 10 : ℝ) := lt_min (by positivity) (by norm_num)
      linarith
    have hTlt : T < 0 := by
      rcases lt_or_eq_of_le hT0 with h | h
      · exact h
      · exfalso
        have := hTmem.2
        rw [h] at this
        linarith
    -- on `(T, 0]` the solution is strictly inside the tube
    have hright : ∀ t ∈ Icc (-tS) 0, T < t → φ t < 0 := fun t ht hTt => by
      by_contra hc
      have : t ∈ Bset := ⟨ht, not_lt.mp hc⟩
      have := le_csSup hbdd this
      linarith
    -- at `T` the solution is on the boundary: `φ T ≤ 0` by continuity from the right
    have hTle : φ T ≤ 0 := by
      have hcT : ContinuousWithinAt φ (Ioc T 0) T := by
        have := hφc T hTmem.1
        exact this.mono fun t ht => ⟨by linarith [ht.1, hTmem.1.1], ht.2⟩
      have hlim : Tendsto φ (𝓝[>] T) (𝓝 (φ T)) := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT hTlt]
        exact hcT.tendsto
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hTlt] with t ht
      exact (hright t ⟨by linarith [ht.1, hTmem.1.1], ht.2.le⟩ ht.1).le
    -- the a priori bound on `[T, 0]`
    have hsub : ∀ t ∈ Icc T 0, t ∈ Icc (-tS) 0 := fun t ht => ⟨by linarith [ht.1, hTmem.1.1], ht.2⟩
    have he : ∀ t ∈ Icc (-(-T)) 0, ‖e t‖ ≤ K / (δ + |t|) := by
      intro t ht
      rw [neg_neg] at ht
      refine hE t (hsub t ht) ?_
      rcases lt_or_eq_of_le ht.1 with h | h
      · have := hright t (hsub t ht) h
        simp only [hφ] at this
        linarith
      · rw [← h]
        simp only [hφ] at hTle
        linarith
    have hd' : ∀ t ∈ Icc (-(-T)) 0, HasDerivAt U (1 + e t) t := fun t ht => by
      rw [neg_neg] at ht
      exact hd t (hsub t ht)
    have hT' : T ∈ Icc (-(-T)) 0 := ⟨by rw [neg_neg], hT0⟩
    have hap := lemma_5_1_step4 hδ hU0 hd' he hT'
    have hlt := hstrict T hTmem.1
    have := hTmem.2
    simp only [hφ] at this
    linarith
  -- the conclusion: the tube condition holds everywhere, then the a priori bound
  have htube : ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ min ((δ + |t|) / 8) (1 / 10) := by
    intro t ht
    by_contra hc
    have : t ∈ Bset := ⟨ht, by simp only [hφ]; linarith [not_le.mp hc]⟩
    rw [hempty] at this
    exact this
  intro t ht
  have hd' : ∀ v ∈ Icc (-(-t)) 0, HasDerivAt U (1 + e v) v := fun v hv => by
    rw [neg_neg] at hv
    exact hd v ⟨by linarith [hv.1, ht.1], hv.2⟩
  have he' : ∀ v ∈ Icc (-(-t)) 0, ‖e v‖ ≤ K / (δ + |v|) := fun v hv => by
    rw [neg_neg] at hv
    have hv' : v ∈ Icc (-tS) 0 := ⟨by linarith [hv.1, ht.1], hv.2⟩
    exact hE v hv' (htube v hv')
  exact lemma_5_1_step4 hδ hU0 hd' he' ⟨by rw [neg_neg], ht.2⟩

/-- **The label bound in the proof of Lemma 10.1**: let `U(0) = 0`, `U' = 1 + e(t)` for `t ≤ 0`,
`|e(t)| ≤ K/(a + |t|)` on `[-t_*, 0]` (Lemma 5.1 with `u₀ = 0`) and `|e(t)| ≤ K'` for `t ≤ -t_*`
(the estimate (3.9) of (E1) in `D^loc`). Then `|U(t) - t| ≤ ε (1 + |t|)` for all `t ≤ 0` with
`ε = max(K log(1 + t_*/a), K')`. -/
theorem lemma_10_1_label_bound {U e : ℝ → ℂ} {a K K' tS : ℝ} (ha : 0 < a) (htS : 0 ≤ tS)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hU0 : U 0 = 0)
    (hd : ∀ t ≤ 0, HasDerivAt U (1 + e t) t)
    (he1 : ∀ t ∈ Icc (-tS) 0, ‖e t‖ ≤ K / (a + |t|))
    (he2 : ∀ t ≤ -tS, ‖e t‖ ≤ K') :
    ∀ t ≤ 0, ‖U t - t‖ ≤ max (K * Real.log (1 + tS / a)) K' * (1 + |t|) := by
  set ε := max (K * Real.log (1 + tS / a)) K' with hε
  have hε0 : 0 ≤ ε := le_max_of_le_right hK'
  have hin : ∀ t ∈ Icc (-tS) 0, ‖U t - t‖ ≤ K * Real.log (1 + tS / a) := by
    intro t ht
    have h1 := lemma_5_1_step4 (U := U) (e := e) (u₀ := 0) (δ := a) (K := K) (t₁ := tS) ha hU0
      (fun s hs => hd s hs.2) he1 ht
    rw [sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    apply Real.log_le_log (by positivity)
    have h2 : |t| ≤ tS := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
    have h3 : |t| / a ≤ tS / a := div_le_div_of_nonneg_right h2 ha.le
    linarith
  intro t ht
  by_cases htt : -tS ≤ t
  · have h1 := hin t ⟨htt, ht⟩
    calc ‖U t - t‖ ≤ K * Real.log (1 + tS / a) := h1
      _ ≤ ε := le_max_left _ _
      _ ≤ ε * (1 + |t|) := by nlinarith [abs_nonneg t]
  · rw [not_le] at htt
    have hV : ∀ x ∈ Icc t (-tS),
        HasDerivWithinAt (fun s : ℝ => U s - (s : ℂ)) (e x) (Icc t (-tS)) x := by
      intro x hx
      have h1 := (hd x (by linarith [hx.2])).sub ((hasDerivAt_id x).ofReal_comp)
      have h2 : HasDerivAt (fun s : ℝ => U s - (s : ℂ)) (e x) x := by
        have h3 : (1 + e x - ((1 : ℝ) : ℂ)) = e x := by push_cast; ring
        rw [← h3]
        exact h1
      exact h2.hasDerivWithinAt
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hV
      (fun x hx => he2 x hx.2.le) (-tS) ⟨htt.le, le_rfl⟩
    have hS := hin (-tS) ⟨le_rfl, by linarith⟩
    have habs : |t| = -t := abs_of_nonpos ht
    calc ‖U t - t‖
        = ‖(U (-tS) - ((-tS : ℝ) : ℂ)) - ((U (-tS) - ((-tS : ℝ) : ℂ)) - (U t - t))‖ := by
          congr 1
          ring
      _ ≤ ‖U (-tS) - ((-tS : ℝ) : ℂ)‖ + ‖(U (-tS) - ((-tS : ℝ) : ℂ)) - (U t - t)‖ :=
          norm_sub_le _ _
      _ ≤ K * Real.log (1 + tS / a) + K' * (-tS - t) := add_le_add hS hmv
      _ ≤ ε + ε * |t| := by
          have h3 : K' * (-tS - t) ≤ K' * |t| := by
            apply mul_le_mul_of_nonneg_left _ hK'
            rw [habs]
            linarith
          have h4 : K' * |t| ≤ ε * |t| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t)
          linarith [le_max_left (K * Real.log (1 + tS / a)) K']
      _ = ε * (1 + |t|) := by ring

/-- **Lemma 10.1 for one branch from the bounds of the field**: under the assumptions of
`lemma_10_1_label_bound` with `ε = max(K log(1 + t_*/a), K') ≤ 1/10`,
`|∫_{-∞}^0 Ψ (2 cosh^{-2} U - 2 cosh^{-2} t) dt| ≤ 500 C_Ψ ε`. -/
theorem lemma_10_1_of_field {U e Ψ : ℝ → ℂ} {a K K' tS CΨ : ℝ} (ha : 0 < a) (htS : 0 ≤ tS)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hU0 : U 0 = 0)
    (hd : ∀ t ≤ 0, HasDerivAt U (1 + e t) t)
    (he1 : ∀ t ∈ Icc (-tS) 0, ‖e t‖ ≤ K / (a + |t|))
    (he2 : ∀ t ≤ -tS, ‖e t‖ ≤ K')
    (hε : max (K * Real.log (1 + tS / a)) K' ≤ 1 / 10) (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ) :
    ‖∫ t in Set.Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (U t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖
      ≤ 500 * CΨ * max (K * Real.log (1 + tS / a)) K' :=
  lemma_10_1_branch hε hΨ (lemma_10_1_label_bound ha htS hK hK' hU0 hd he1 he2)

/-- **Lemma 10.1, the stable branch**: if `|U^s(t) - t| ≤ ε (1 + |t|)` for `t ≥ 0` (by
reversibility (5.10) from the unstable branch) and `ε ≤ 1/10`, then
`|∫_0^∞ Ψ (2 cosh^{-2} U^s - 2 cosh^{-2} t) dt| ≤ 500 C_Ψ ε` (the change `t ↦ -t`). -/
theorem lemma_10_1_stable {Us Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ) (hUs : ∀ t, 0 ≤ t → ‖Us t - t‖ ≤ ε * (1 + |t|)) :
    ‖∫ t in Set.Ioi (0 : ℝ), Ψ t * (2 * (Complex.cosh (Us t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 500 * CΨ * ε := by
  have hU' : ∀ s ≤ 0, ‖-Us (-s) - s‖ ≤ ε * (1 + |s|) := by
    intro s hs
    have h := hUs (-s) (by linarith)
    rw [abs_neg] at h
    calc ‖-Us (-s) - s‖ = ‖Us (-s) - ((-s : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          push_cast
          ring
      _ ≤ ε * (1 + |s|) := h
  have h1 := lemma_10_1_branch (U := fun s => -Us (-s)) (Ψ := fun s => Ψ (-s)) hε
    (fun t => hΨ (-t)) hU'
  have h2 := integral_comp_neg_Iic 0 (fun t : ℝ => Ψ t * (2 * (Complex.cosh (Us t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
  rw [neg_zero] at h2
  rw [← h2]
  have h3 : (∫ x in Set.Iic (0 : ℝ), Ψ (-x) * (2 * (Complex.cosh (Us (-x)))⁻¹ ^ 2
        - 2 * (Complex.cosh ((-x : ℝ) : ℂ))⁻¹ ^ 2))
      = ∫ s in Set.Iic (0 : ℝ), Ψ (-s) * (2 * (Complex.cosh (-Us (-s)))⁻¹ ^ 2
        - 2 * (Complex.cosh (s : ℂ))⁻¹ ^ 2) := by
    congr 1
    funext s
    simp [Complex.cosh_neg]
  rw [h3]
  exact h1

/-- **Formula (10.1)** in the difference form: if the unstable and stable label trajectories
satisfy `|U^u(t) - t| ≤ ε (1 + |t|)` for `t ≤ 0`, `|U^s(t) - t| ≤ ε (1 + |t|)` for `t ≥ 0`,
`ε ≤ 1/10` and `|Ψ| ≤ C_Ψ`, then the sum of the differences of the integrals over `t ≤ 0` and
`t ≥ 0` is at most `1000 C_Ψ ε`. -/
theorem lemma_10_1_both {Uu Us Ψ : ℝ → ℂ} {ε CΨ : ℝ} (hε : ε ≤ 1 / 10)
    (hΨ : ∀ t, ‖Ψ t‖ ≤ CΨ) (hUu : ∀ t ≤ 0, ‖Uu t - t‖ ≤ ε * (1 + |t|))
    (hUs : ∀ t, 0 ≤ t → ‖Us t - t‖ ≤ ε * (1 + |t|)) :
    ‖(∫ t in Set.Iic (0 : ℝ), Ψ t * (2 * (Complex.cosh (Uu t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2))
      + ∫ t in Set.Ioi (0 : ℝ), Ψ t * (2 * (Complex.cosh (Us t))⁻¹ ^ 2
        - 2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2)‖ ≤ 1000 * CΨ * ε := by
  have h1 := lemma_10_1_branch hε hΨ hUu
  have h2 := lemma_10_1_stable hε hΨ hUs
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **The stable label trajectory from the unstable one** (reversibility (5.10)): if
`E^s(u, φ) = E^u(-u, -φ)` and `U^u' = 1 + E^u(U^u, θ + t/h)` for `t ≤ 0`, then
`V(t) = -U^u(-t)` satisfies `V' = 1 + E^s(V, -θ + t/h)` for `t ≥ 0`, and the bound
`|U^u(t) - t| ≤ ε (1 + |t|)` for `t ≤ 0` gives `|V(t) - t| ≤ ε (1 + |t|)` for `t ≥ 0`. -/
theorem stable_label_of_reversibility {Uu : ℝ → ℂ} {Eu Es : ℂ → ℂ → ℂ} {θ : ℂ} {h ε : ℝ}
    (hrev : ∀ u φ, Es u φ = Eu (-u) (-φ))
    (hd : ∀ s ≤ 0, HasDerivAt Uu (1 + Eu (Uu s) (θ + ((s / h : ℝ) : ℂ))) s)
    (hU : ∀ s ≤ 0, ‖Uu s - s‖ ≤ ε * (1 + |s|)) :
    (∀ t, 0 ≤ t → HasDerivAt (fun t : ℝ => -Uu (-t))
      (1 + Es (-Uu (-t)) (-θ + ((t / h : ℝ) : ℂ))) t) ∧
      ∀ t, 0 ≤ t → ‖-Uu (-t) - t‖ ≤ ε * (1 + |t|) := by
  constructor
  · intro t ht
    have h1 := (hd (-t) (by linarith)).scomp t (hasDerivAt_neg' (x := t))
    have h2 := h1.neg
    have heq : -((-1 : ℝ) • (1 + Eu (Uu (-t)) (θ + ((-t / h : ℝ) : ℂ))))
        = 1 + Es (-Uu (-t)) (-θ + ((t / h : ℝ) : ℂ)) := by
      rw [hrev, neg_neg, neg_add, neg_neg]
      have e : θ + ((-t / h : ℝ) : ℂ) = θ + -((t / h : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e]
      simp
      ring
    rw [← heq]
    exact h2
  · intro t ht
    have h := hU (-t) (by linarith)
    rw [abs_neg] at h
    calc ‖-Uu (-t) - t‖ = ‖Uu (-t) - ((-t : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          push_cast
          ring
      _ ≤ ε * (1 + |t|) := h

end Separatrix.Dynamics
