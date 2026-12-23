module

public import Separatrix.Dynamics.Lemma72Item4
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Lemma 7.2, item 1, at the level of functions

Item 1 of the straightening lemma states that `W(y, α)` is of class `C¹` in
`y` and analytic in `α`, that `H = ∂_u W`, and that `(1 + E)(1 + H) + ω · ∂_α W = 1` (7.4). The
formalization of items 1–3 works with the Fourier coefficients (`lemma_7_2_item_1`). Here the
statements about the functions `f(y, α) = Σ_k f_k(y) e^{ik·α}` (`evalF`) are derived. On the
segment `u = iy` the derivative `∂_u` is `-i ∂_y`.

* `hasDerivAt_evalF_gOp`: `∂_y Σ_k (𝒢f)_k e^{ik·α} = i Σ_k (∂_u 𝒢f)_k e^{ik·α}` on
  `(-y_*, y_*)` (term-by-term differentiation).
* `hasDerivAt_evalF_fst`, `hasDerivAt_evalF_snd`: the derivatives in the angles, term by term, on
  `𝕋²_{ρ'}`, `ρ' < ρ`.
* `evalF_convF`: the function with the Fourier coefficients `Σ_l f_l g_{k-l}` is the product
  `f(y, α) g(y, α)` on the segment.
* `lemma_7_2_item_1_fun`: **item 1 for the functions**: if `H = ∂_u 𝒢[-E (1 + H)]` on the
  segment (the fixed point of `lemma_7_2_item_1`), then `W = 𝒢[-E (1 + H)]` satisfies
  `∂_u W = H` and equation (7.4) `(1 + E)(1 + H) + ω · ∂_α W = 1` on
  `(-y_*, y_*) × 𝕋²_{ρ'}`, `ρ' < ρ`.
* `evalF_lam_gOp`: equation (7.4) as a series, `Σ_k i λ_k W_k e^{ik·α} = 1 - (1 + E)(1 + H)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- **`∂_u 𝒢f = -i ∂_y 𝒢f` for the functions**: on `(-y_*, y_*)` the function
`Σ_k (𝒢f)_k(y) e^{ik·α}` has the derivative `i Σ_k (∂_u 𝒢f)_k(y) e^{ik·α}` in `y`. -/
theorem hasDerivAt_evalF_gOp {ρ yS : ℝ} (hyS : 0 ≤ yS) (ω : ℝ × ℝ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) {y : ℝ}
    (hy : y ∈ Ioo (-yS) yS) :
    HasDerivAt (fun y' => evalF (gOp ω yS f) y' α) (I * evalF (dUgOp ω yS f) y α) y := by
  obtain ⟨hG, -, hD, -⟩ := lemma_7_1_i hyS ω hf
  set c : ℤ × ℤ → ℂ := fun k => cexp (I * (k.1 * α.1 + k.2 * α.2)) with hc
  have hterm : ∀ (k : ℤ × ℤ) (y' : ℝ), y' ∈ Ioo (-yS) yS →
      HasDerivAt (fun z => gOp ω yS f k z * c k) (I * (dUgOp ω yS f k y' * c k)) y' := by
    intro k y' _
    have hd := (hasDerivAt_gMode (lam := lamK ω k) (yS := yS) (hf.cont k) y').mul_const (c k)
    have he : I * (dUgOp ω yS f k y' * c k)
        = (I * f k y' + (lamK ω k : ℂ) * gMode (lamK ω k) yS (f k) y') * c k := by
      simp only [dUgOp, gOp]
      linear_combination (-((lamK ω k : ℂ) * gMode (lamK ω k) yS (f k) y' * c k)) * Complex.I_sq
    rw [he]
    exact hd
  have hbound : ∀ (k : ℤ × ℤ) (y' : ℝ), y' ∈ Ioo (-yS) yS →
      ‖I * (dUgOp ω yS f k y' * c k)‖ ≤ Real.exp (ρ * kabs k) * supY yS (dUgOp ω yS f k) := by
    intro k y' hy'
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, mul_comm]
    exact mul_le_mul (norm_cexp_le h1 h2) (le_supY (hD.cont k) (Ioo_subset_Icc_self hy'))
      (norm_nonneg _) (Real.exp_pos _).le
  have hsum0 : Summable fun k : ℤ × ℤ => gOp ω yS f k y * c k :=
    (norm_evalF_le hG (Ioo_subset_Icc_self hy) h1 h2).1.of_norm
  have h' := hasDerivAt_tsum_of_isPreconnected hD.summable isOpen_Ioo isPreconnected_Ioo hterm
    hbound hy hsum0 hy
  rw [tsum_mul_left] at h'
  exact h'

/-- `x ≤ e^{cx}/c` for `c > 0`. -/
theorem le_exp_mul_div {c x : ℝ} (hc : 0 < c) : x ≤ Real.exp (c * x) / c := by
  rw [le_div_iff₀ hc]
  have := Real.add_one_le_exp (c * x)
  linarith

/-- `|k| e^{ρ'|k|} ≤ (ρ - ρ')⁻¹ e^{ρ|k|}` for `ρ' < ρ`. -/
theorem kabs_mul_exp_le {ρ ρ' : ℝ} (hc : ρ' < ρ) (k : ℤ × ℤ) :
    kabs k * Real.exp (ρ' * kabs k) ≤ (ρ - ρ')⁻¹ * Real.exp (ρ * kabs k) := by
  have hc' : 0 < ρ - ρ' := sub_pos.mpr hc
  have h3 := le_exp_mul_div (x := kabs k) hc'
  have h4 : Real.exp (ρ * kabs k) = Real.exp ((ρ - ρ') * kabs k) * Real.exp (ρ' * kabs k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (ρ' * kabs k)).le
  calc kabs k * Real.exp (ρ' * kabs k)
      ≤ Real.exp ((ρ - ρ') * kabs k) / (ρ - ρ') * Real.exp (ρ' * kabs k) := h5
    _ = (ρ - ρ')⁻¹ * (Real.exp ((ρ - ρ') * kabs k) * Real.exp (ρ' * kabs k)) := by ring

/-- **The derivative in the first angle, term by term**: on `|Im α₁| < ρ'`, `|Im α₂| ≤ ρ'`,
`ρ' < ρ`, `∂_{α₁} Σ_k f_k(y) e^{ik·α} = Σ_k i k₁ f_k(y) e^{ik·α}`. -/
theorem hasDerivAt_evalF_fst {ρ ρ' yS : ℝ} (hρ' : ρ' < ρ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| < ρ')
    (h2 : |α.2.im| ≤ ρ') :
    HasDerivAt (fun w => evalF f y (w, α.2)) (evalF (fun k y => I * k.1 * f k y) y α) α.1 := by
  have hyS : 0 ≤ yS := by linarith [hy.1, hy.2]
  have hterm : ∀ (k : ℤ × ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < ρ'} →
      HasDerivAt (fun w => f k y * cexp (I * (k.1 * w + k.2 * α.2)))
        (I * k.1 * f k y * cexp (I * (k.1 * w + k.2 * α.2))) w := by
    intro k w _
    have h0 : HasDerivAt (fun w : ℂ => I * (k.1 * w + k.2 * α.2)) (I * k.1) w := by
      have := (((hasDerivAt_id w).const_mul (k.1 : ℂ)).add_const ((k.2 : ℂ) * α.2)).const_mul I
      simpa using this
    have := (h0.cexp).const_mul (f k y)
    convert this using 1
    ring
  have hbound : ∀ (k : ℤ × ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < ρ'} →
      ‖I * k.1 * f k y * cexp (I * (k.1 * w + k.2 * α.2))‖
        ≤ (ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k)) := by
    intro k w hw
    have hk : |(k.1 : ℝ)| ≤ kabs k := by
      unfold kabs
      linarith [abs_nonneg ((k.2 : ℤ) : ℝ)]
    have he : ‖cexp (I * (k.1 * w + k.2 * α.2))‖ ≤ Real.exp (ρ' * kabs k) :=
      norm_cexp_le (α := (w, α.2)) (le_of_lt (show |w.im| < ρ' from hw)) h2
    have hfk := le_supY (hf.cont k) hy
    have hS0 := supY_nonneg hyS (hf.cont k)
    calc ‖I * k.1 * f k y * cexp (I * (k.1 * w + k.2 * α.2))‖
        = |(k.1 : ℝ)| * ‖f k y‖ * ‖cexp (I * (k.1 * w + k.2 * α.2))‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      _ ≤ kabs k * supY yS (f k) * Real.exp (ρ' * kabs k) :=
          mul_le_mul (mul_le_mul hk hfk (norm_nonneg _) (kabs_nonneg k)) he (norm_nonneg _)
            (mul_nonneg (kabs_nonneg k) hS0)
      _ = (kabs k * Real.exp (ρ' * kabs k)) * supY yS (f k) := by ring
      _ ≤ ((ρ - ρ')⁻¹ * Real.exp (ρ * kabs k)) * supY yS (f k) :=
          mul_le_mul_of_nonneg_right (kabs_mul_exp_le hρ' k) hS0
      _ = (ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k)) := by ring
  have hsum0 : Summable fun k : ℤ × ℤ => f k y * cexp (I * (k.1 * α.1 + k.2 * α.2)) :=
    (norm_evalF_le hf hy (h1.le.trans hρ'.le) (h2.trans hρ'.le)).1.of_norm
  have h' := hasDerivAt_tsum_of_isPreconnected (hf.summable.mul_left (ρ - ρ')⁻¹)
    (isOpen_strip ρ') (convex_strip ρ').isPreconnected hterm hbound h1 hsum0 h1
  exact h'

/-- **The derivative in the second angle, term by term**: on `|Im α₁| ≤ ρ'`, `|Im α₂| < ρ'`,
`ρ' < ρ`, `∂_{α₂} Σ_k f_k(y) e^{ik·α} = Σ_k i k₂ f_k(y) e^{ik·α}`. -/
theorem hasDerivAt_evalF_snd {ρ ρ' yS : ℝ} (hρ' : ρ' < ρ) {f : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ')
    (h2 : |α.2.im| < ρ') :
    HasDerivAt (fun w => evalF f y (α.1, w)) (evalF (fun k y => I * k.2 * f k y) y α) α.2 := by
  have hyS : 0 ≤ yS := by linarith [hy.1, hy.2]
  have hterm : ∀ (k : ℤ × ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < ρ'} →
      HasDerivAt (fun w => f k y * cexp (I * (k.1 * α.1 + k.2 * w)))
        (I * k.2 * f k y * cexp (I * (k.1 * α.1 + k.2 * w))) w := by
    intro k w _
    have h0 : HasDerivAt (fun w : ℂ => I * (k.1 * α.1 + k.2 * w)) (I * k.2) w := by
      have := (((hasDerivAt_id w).const_mul (k.2 : ℂ)).const_add ((k.1 : ℂ) * α.1)).const_mul I
      simpa using this
    have := (h0.cexp).const_mul (f k y)
    convert this using 1
    ring
  have hbound : ∀ (k : ℤ × ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < ρ'} →
      ‖I * k.2 * f k y * cexp (I * (k.1 * α.1 + k.2 * w))‖
        ≤ (ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k)) := by
    intro k w hw
    have hk : |(k.2 : ℝ)| ≤ kabs k := by
      unfold kabs
      linarith [abs_nonneg ((k.1 : ℤ) : ℝ)]
    have he : ‖cexp (I * (k.1 * α.1 + k.2 * w))‖ ≤ Real.exp (ρ' * kabs k) :=
      norm_cexp_le (α := (α.1, w)) h1 (le_of_lt (show |w.im| < ρ' from hw))
    have hfk := le_supY (hf.cont k) hy
    have hS0 := supY_nonneg hyS (hf.cont k)
    calc ‖I * k.2 * f k y * cexp (I * (k.1 * α.1 + k.2 * w))‖
        = |(k.2 : ℝ)| * ‖f k y‖ * ‖cexp (I * (k.1 * α.1 + k.2 * w))‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      _ ≤ kabs k * supY yS (f k) * Real.exp (ρ' * kabs k) :=
          mul_le_mul (mul_le_mul hk hfk (norm_nonneg _) (kabs_nonneg k)) he (norm_nonneg _)
            (mul_nonneg (kabs_nonneg k) hS0)
      _ = (kabs k * Real.exp (ρ' * kabs k)) * supY yS (f k) := by ring
      _ ≤ ((ρ - ρ')⁻¹ * Real.exp (ρ * kabs k)) * supY yS (f k) :=
          mul_le_mul_of_nonneg_right (kabs_mul_exp_le hρ' k) hS0
      _ = (ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k)) := by ring
  have hsum0 : Summable fun k : ℤ × ℤ => f k y * cexp (I * (k.1 * α.1 + k.2 * α.2)) :=
    (norm_evalF_le hf hy (h1.trans hρ'.le) (h2.le.trans hρ'.le)).1.of_norm
  have h' := hasDerivAt_tsum_of_isPreconnected (hf.summable.mul_left (ρ - ρ')⁻¹)
    (isOpen_strip ρ') (convex_strip ρ').isPreconnected hterm hbound h2 hsum0 h2
  exact h'

/-- **The product of two functions**: on the segment the function with the Fourier coefficients
`(fg)_k = Σ_l f_l g_{k-l}` (`convF`) is `f(y, α) g(y, α)` on `𝕋²_ρ`. -/
theorem evalF_convF {ρ yS : ℝ} {f g : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    (hg : FinNorm ρ yS g) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ)
    (h2 : |α.2.im| ≤ ρ) :
    evalF (convF yS f g) y α = evalF f y α * evalF g y α := by
  set c : ℤ × ℤ → ℂ := fun k => cexp (I * (k.1 * α.1 + k.2 * α.2)) with hc
  have hcadd : ∀ l m : ℤ × ℤ, c (l + m) = c l * c m := by
    intro l m
    simp only [hc, Prod.fst_add, Prod.snd_add, Int.cast_add, ← Complex.exp_add]
    congr 1
    ring
  have hF := (norm_evalF_le hf hy h1 h2).1
  have hG := (norm_evalF_le hg hy h1 h2).1
  set P : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun z => (f z.1 y * c z.1) * (g z.2 y * c z.2) with hP
  have hPs : Summable P := summable_mul_of_summable_norm hF hG
  have hprod : evalF f y α * evalF g y α = ∑' z, P z := tsum_mul_tsum_of_summable_norm hF hG
  have hre : ∑' z, P z = ∑' p, P (convEquiv p) := (convEquiv.tsum_eq P).symm
  have hPc : Summable fun p => P (convEquiv p) := convEquiv.summable_iff.mpr hPs
  have hfib : ∀ k, (∑' l, P (convEquiv (k, l))) = convF yS f g k y * c k := by
    intro k
    rw [convF, clampY_of_mem hy, ← tsum_mul_right]
    congr 1
    funext l
    change (f l y * c l) * (g (k - l) y * c (k - l)) = f l y * g (k - l) y * c k
    have hk : l + (k - l) = k := by abel
    have := hcadd l (k - l)
    rw [hk] at this
    rw [this]
    ring
  rw [hprod, hre, hPc.tsum_prod' fun k => hPc.prod_factor k]
  unfold evalF
  exact tsum_congr fun k => (hfib k).symm

theorem evalF_add {ρ yS : ℝ} {f g : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) (hg : FinNorm ρ yS g)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) :
    evalF (f + g) y α = evalF f y α + evalF g y α := by
  unfold evalF
  rw [← (norm_evalF_le hf hy h1 h2).1.of_norm.tsum_add (norm_evalF_le hg hy h1 h2).1.of_norm]
  exact tsum_congr fun k => by simp [add_mul]

theorem evalF_neg (f : ℤ × ℤ → ℝ → ℂ) (y : ℝ) (α : ℂ × ℂ) :
    evalF (-f) y α = -evalF f y α := by
  unfold evalF
  rw [← tsum_neg]
  exact tsum_congr fun k => by simp [neg_mul]

theorem evalF_oneF (y : ℝ) (α : ℂ × ℂ) : evalF oneF y α = 1 := by
  unfold evalF oneF
  rw [tsum_eq_single 0 fun k hk => by simp [hk]]
  simp

/-- The series `Σ_k m_k f_k(y) e^{ik·α}` with `|m_k| ≤ M |k|` converges on `𝕋²_{ρ'}`, `ρ' < ρ`. -/
theorem summable_kmul {ρ ρ' yS : ℝ} (hρ' : ρ' < ρ) {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ') (h2 : |α.2.im| ≤ ρ')
    {m : ℤ × ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hm : ∀ k, ‖m k‖ ≤ M * kabs k) :
    Summable fun k : ℤ × ℤ => m k * f k y * cexp (I * (k.1 * α.1 + k.2 * α.2)) := by
  have hyS : 0 ≤ yS := by linarith [hy.1, hy.2]
  refine Summable.of_norm_bounded ((hf.summable.mul_left (ρ - ρ')⁻¹).mul_left M) fun k => ?_
  have he := norm_cexp_le (k := k) h1 h2
  have hfk := le_supY (hf.cont k) hy
  have hS0 := supY_nonneg hyS (hf.cont k)
  calc ‖m k * f k y * cexp (I * (k.1 * α.1 + k.2 * α.2))‖
      = ‖m k‖ * ‖f k y‖ * ‖cexp (I * (k.1 * α.1 + k.2 * α.2))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ M * kabs k * supY yS (f k) * Real.exp (ρ' * kabs k) :=
        mul_le_mul (mul_le_mul (hm k) hfk (norm_nonneg _)
          (mul_nonneg hM (kabs_nonneg k))) he (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM (kabs_nonneg k)) hS0)
    _ = M * ((kabs k * Real.exp (ρ' * kabs k)) * supY yS (f k)) := by ring
    _ ≤ M * (((ρ - ρ')⁻¹ * Real.exp (ρ * kabs k)) * supY yS (f k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (kabs_mul_exp_le hρ' k) hS0) hM
    _ = M * ((ρ - ρ')⁻¹ * (Real.exp (ρ * kabs k) * supY yS (f k))) := by ring

/-- **Lemma 7.2, item 1, at the level of functions**: let `H` solve
`H = ∂_u 𝒢[-E (1 + H)]` on the segment, and `W = 𝒢[-E (1 + H)]`. Then on
`(-y_*, y_*) × 𝕋²_{ρ'}`, `ρ' < ρ`, the function `W(y, α)` is differentiable in `y` with
`∂_u W = -i ∂_y W = H` and in the angles, and equation (7.4)
`(1 + E)(1 + H) + ω · ∂_α W = 1` holds for the functions. -/
theorem lemma_7_2_item_1_fun {ρ ρ' yS : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ' < ρ) (hyS : 0 ≤ yS)
    (ω : ℝ × ℝ) {E H : ℤ × ℤ → ℝ → ℂ} (hE : FinNorm ρ yS E) (hH : FinNorm ρ yS H)
    (hfix : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (-convF yS E (oneF + H)) k y = H k y)
    {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| < ρ') (h2 : |α.2.im| < ρ') :
    HasDerivAt (fun y' => evalF (gOp ω yS (-convF yS E (oneF + H))) y' α)
      (I * evalF H y α) y ∧
    HasDerivAt (fun w => evalF (gOp ω yS (-convF yS E (oneF + H))) y (w, α.2))
      (evalF (fun k y => I * k.1 * gOp ω yS (-convF yS E (oneF + H)) k y) y α) α.1 ∧
    HasDerivAt (fun w => evalF (gOp ω yS (-convF yS E (oneF + H))) y (α.1, w))
      (evalF (fun k y => I * k.2 * gOp ω yS (-convF yS E (oneF + H)) k y) y α) α.2 ∧
    (1 + evalF E y α) * (1 + evalF H y α)
      + (ω.1 * evalF (fun k y => I * k.1 * gOp ω yS (-convF yS E (oneF + H)) k y) y α
        + ω.2 * evalF (fun k y => I * k.2 * gOp ω yS (-convF yS E (oneF + H)) k y) y α) = 1 := by
  have hyI : y ∈ Icc (-yS) yS := Ioo_subset_Icc_self hy
  have h1' : |α.1.im| ≤ ρ := h1.le.trans hρ'.le
  have h2' : |α.2.im| ≤ ρ := h2.le.trans hρ'.le
  set r := -convF yS E (oneF + H) with hr
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS
  have h1H := (FinNorm.add hyS hone hH).1
  have hc := (lemma_7_1_prod hρ hyS hE h1H).1
  have hrF : FinNorm ρ yS r := (FinNorm.neg hc).1
  obtain ⟨hW, -, hD, -⟩ := lemma_7_1_i hyS ω hrF
  set W := gOp ω yS r with hWdef
  -- `∂_u W = H`
  have hdy : HasDerivAt (fun y' => evalF W y' α) (I * evalF H y α) y := by
    have h := hasDerivAt_evalF_gOp hyS ω hrF h1' h2' hy
    have he : evalF (dUgOp ω yS r) y α = evalF H y α := by
      unfold evalF
      exact tsum_congr fun k => by rw [hfix k y hyI]
    rw [he] at h
    exact h
  have hd1 := hasDerivAt_evalF_fst hρ' hW hyI h1 h2.le
  have hd2 := hasDerivAt_evalF_snd hρ' hW hyI h1.le h2
  refine ⟨hdy, hd1, hd2, ?_⟩
  -- the modes: `H_k + i λ_k W_k = r_k`
  set c : ℤ × ℤ → ℂ := fun k => cexp (I * (k.1 * α.1 + k.2 * α.2)) with hcdef
  have hS1 : Summable fun k => I * k.1 * W k y * c k :=
    summable_kmul hρ' hW hyI h1.le h2.le zero_le_one fun k => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
      unfold kabs
      linarith [abs_nonneg ((k.2 : ℤ) : ℝ)]
  have hS2 : Summable fun k => I * k.2 * W k y * c k :=
    summable_kmul hρ' hW hyI h1.le h2.le zero_le_one fun k => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
      unfold kabs
      linarith [abs_nonneg ((k.1 : ℤ) : ℝ)]
  have hSH : Summable fun k => H k y * c k := (norm_evalF_le hH hyI h1' h2').1.of_norm
  have hV : ω.1 * evalF (fun k y => I * k.1 * W k y) y α
      + ω.2 * evalF (fun k y => I * k.2 * W k y) y α
      = ∑' k, I * (lamK ω k : ℂ) * W k y * c k := by
    unfold evalF
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hS1.mul_left _).tsum_add (hS2.mul_left _)]
    refine tsum_congr fun k => ?_
    simp only [lamK]
    push_cast
    ring
  have hrH : evalF r y α = evalF H y α + ∑' k, I * (lamK ω k : ℂ) * W k y * c k := by
    have hSV : Summable fun k => I * (lamK ω k : ℂ) * W k y * c k := by
      have := (hS1.mul_left (ω.1 : ℂ)).add (hS2.mul_left (ω.2 : ℂ))
      refine this.congr fun k => ?_
      simp only [lamK]
      push_cast
      ring
    unfold evalF
    rw [← hSH.tsum_add hSV]
    refine tsum_congr fun k => ?_
    have hm : r k y = H k y + I * (lamK ω k : ℂ) * W k y := by
      rw [← hfix k y hyI, dUgOp]
      ring
    rw [hm]
    ring
  -- `r = -E (1 + H)` for the functions
  have hrE : evalF r y α = -(evalF E y α * (1 + evalF H y α)) := by
    rw [hr, evalF_neg, evalF_convF hE h1H hyI h1' h2', evalF_add hone hH hyI h1' h2',
      evalF_oneF]
  rw [hV]
  linear_combination hrE - hrH

/-- **Equation (7.4) as a series**: if `H = ∂_u 𝒢[-E (1 + H)]` on the segment and
`W = 𝒢[-E (1 + H)]`, then `ω · ∂_α W = Σ_k i λ_k W_k(y) e^{ik·α} = 1 - (1 + E)(1 + H)` on the
segment and `𝕋²_{ρ'}`, `ρ' < ρ`. -/
theorem evalF_lam_gOp {ρ ρ' yS : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ' < ρ) (hyS : 0 ≤ yS)
    (ω : ℝ × ℝ) {E H : ℤ × ℤ → ℝ → ℂ} (hE : FinNorm ρ yS E) (hH : FinNorm ρ yS H)
    (hfix : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (-convF yS E (oneF + H)) k y = H k y)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ') (h2 : |α.2.im| ≤ ρ') :
    Summable (fun k : ℤ × ℤ => I * (lamK ω k : ℂ) * gOp ω yS (-convF yS E (oneF + H)) k y
      * cexp (I * (k.1 * α.1 + k.2 * α.2))) ∧
    ∑' k : ℤ × ℤ, I * (lamK ω k : ℂ) * gOp ω yS (-convF yS E (oneF + H)) k y
      * cexp (I * (k.1 * α.1 + k.2 * α.2))
      = 1 - (1 + evalF E y α) * (1 + evalF H y α) := by
  have h1' : |α.1.im| ≤ ρ := h1.trans hρ'.le
  have h2' : |α.2.im| ≤ ρ := h2.trans hρ'.le
  set r := -convF yS E (oneF + H) with hr
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS
  have h1H := (FinNorm.add hyS hone hH).1
  have hrF : FinNorm ρ yS r := (FinNorm.neg (lemma_7_1_prod hρ hyS hE h1H).1).1
  obtain ⟨hW, -, -, -⟩ := lemma_7_1_i hyS ω hrF
  set W := gOp ω yS r with hWdef
  set c : ℤ × ℤ → ℂ := fun k => cexp (I * (k.1 * α.1 + k.2 * α.2)) with hcdef
  have hS1 : Summable fun k => I * k.1 * W k y * c k :=
    summable_kmul hρ' hW hy h1 h2 zero_le_one fun k => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
      unfold kabs
      linarith [abs_nonneg ((k.2 : ℤ) : ℝ)]
  have hS2 : Summable fun k => I * k.2 * W k y * c k :=
    summable_kmul hρ' hW hy h1 h2 zero_le_one fun k => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
      unfold kabs
      linarith [abs_nonneg ((k.1 : ℤ) : ℝ)]
  have hSV : Summable fun k => I * (lamK ω k : ℂ) * W k y * c k := by
    have := (hS1.mul_left (ω.1 : ℂ)).add (hS2.mul_left (ω.2 : ℂ))
    refine this.congr fun k => ?_
    simp only [lamK]
    push_cast
    ring
  have hSH : Summable fun k => H k y * c k := (norm_evalF_le hH hy h1' h2').1.of_norm
  have hrH : evalF r y α = evalF H y α + ∑' k, I * (lamK ω k : ℂ) * W k y * c k := by
    unfold evalF
    rw [← hSH.tsum_add hSV]
    refine tsum_congr fun k => ?_
    have hm : r k y = H k y + I * (lamK ω k : ℂ) * W k y := by
      rw [← hfix k y hy, dUgOp]
      ring
    rw [hm]
    ring
  have hrE : evalF r y α = -(evalF E y α * (1 + evalF H y α)) := by
    rw [hr, evalF_neg, evalF_convF hE h1H hy h1' h2', evalF_add hone hH hy h1' h2', evalF_oneF]
  refine ⟨hSV, ?_⟩
  linear_combination hrE - hrH

end Separatrix.Dynamics
