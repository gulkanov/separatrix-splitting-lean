module

public import Separatrix.Dynamics.Section9
public import Separatrix.Dynamics.LocalAnalytic

/-!
# Lemma 6.1, item 1: the bound of the generating function

The paper, proof of Lemma 6.1, item 1: "On `(-∞, -t_*]`, by
Lemma 5.2, `|q| + |p| ≤ C e^{(t+t_*)/2}`, and the integrand in (6.1) does not exceed
`C e^{t+t_*}`. On `[-t_*, 0]`, by Lemmas 5.1 and 5.3, `|p| ≤ C/d(t)` and
`|1 - cos q| ≤ 1 + 3S_B ≤ C/d(t)²`, so the integral over this interval does not exceed
`C/δ(u₀)`."

* `norm_one_sub_cos_le_sq`: `|1 - cos z| ≤ |z|²` for `|z| ≤ 1`.
* `lemma_6_1_item1`: **the bound `|T^u| ≤ C₅/δ`** in abstract form: from the pointwise bounds of
  the proof, `|∫_{-∞}^0 (p²/2 + K(1 - cos q)) dt| ≤ (1 + (4/3)a) C/δ` for `δ ≤ a`, with
  `C = max(P²/2 + κQ, (1/2 + κ)c²)`. The integral estimate itself is `lemma_9_1_step1`.
* `lemma_6_1_item1_holomorphic`: **the analyticity of `T^u`** in abstract form: if `(q, p)(ζ, t)`
  depend holomorphically on a parameter `ζ` and the integrand is bounded by an integrable
  function uniformly in `ζ` (the paper: "Analyticity follows from the uniform convergence of the
  integral"), then `T^u(ζ)` is holomorphic.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set MeasureTheory

/-- `|1 - cos z| ≤ |z|²` for `|z| ≤ 1`. -/
theorem norm_one_sub_cos_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖1 - Complex.cos z‖ ≤ ‖z‖ ^ 2 := by
  have hzI : ‖z * Complex.I‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have hzI' : ‖-z * Complex.I‖ = ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := z * Complex.I) (by rw [hzI]; exact hz)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -z * Complex.I) (by rw [hzI']; exact hz)
  rw [hzI] at h1
  rw [hzI'] at h2
  have e : 1 - Complex.cos z = -((Complex.exp (z * Complex.I) - 1 - z * Complex.I)
      + (Complex.exp (-z * Complex.I) - 1 - -z * Complex.I)) / 2 := by
    rw [Complex.cos]
    ring
  rw [e, norm_div, norm_neg, Complex.norm_ofNat]
  have h3 := norm_add_le (Complex.exp (z * Complex.I) - 1 - z * Complex.I)
    (Complex.exp (-z * Complex.I) - 1 - -z * Complex.I)
  linarith

/-- **Lemma 6.1, item 1 (the bound)**, in abstract form: let `|K| ≤ κ` on `(-∞, 0]`, and along
the solution `|p| ≤ P/d(t)`, `|1 - cos q| ≤ Q/d(t)²` on `[-t_*, 0]`, `d(t) = δ + |t|`, and
`|q| + |p| ≤ c e^{(t+t_*)/2}` with `c ≤ 1` for `t ≤ -t_*`. Then for `δ ≤ a`
`|T^u| = |∫_{-∞}^0 (p²/2 + K(1 - cos q)) dt| ≤ (1 + (4/3)a) C/δ`,
`C = max(P²/2 + κQ, (1/2 + κ)c²)`. -/
theorem lemma_6_1_item1 {q p K : ℝ → ℂ} {δ tS a P Q κ c : ℝ} (hδ : 0 < δ) (hδa : δ ≤ a)
    (htS : 0 ≤ tS) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hc : c ≤ 1)
    (hint : IntegrableOn (fun t => p t ^ 2 / 2 + K t * (1 - Complex.cos (q t))) (Iic 0))
    (hK : ∀ t ≤ 0, ‖K t‖ ≤ κ)
    (hp1 : ∀ t ∈ Icc (-tS) 0, ‖p t‖ ≤ P / (δ + |t|))
    (hq1 : ∀ t ∈ Icc (-tS) 0, ‖1 - Complex.cos (q t)‖ ≤ Q / (δ + |t|) ^ 2)
    (htail : ∀ t ≤ -tS, ‖q t‖ + ‖p t‖ ≤ c * Real.exp ((t + tS) / 2)) :
    ‖∫ t in Iic (0 : ℝ), (p t ^ 2 / 2 + K t * (1 - Complex.cos (q t)))‖
      ≤ (1 + 4 / 3 * a) * max (P ^ 2 / 2 + κ * Q) ((1 / 2 + κ) * c ^ 2) / δ := by
  set C := max (P ^ 2 / 2 + κ * Q) ((1 / 2 + κ) * c ^ 2) with hC
  have hC0 : 0 ≤ C := le_max_of_le_left (by positivity)
  have hmain := lemma_9_1_step1 hδ htS hC0 hint (fun t ht => ?_) (fun t ht => ?_)
  · -- `C/δ + (4/3)C ≤ (1 + (4/3)a) C/δ`
    refine hmain.trans ?_
    have h1 : 4 / 3 * C ≤ 4 / 3 * a * C / δ := by
      rw [le_div_iff₀ hδ]
      have := mul_le_mul_of_nonneg_left hδa hC0
      nlinarith
    have e : (1 + 4 / 3 * a) * C / δ = C / δ + 4 / 3 * a * C / δ := by ring
    rw [e]
    linarith
  · -- the bound on `[-t_*, 0]`
    have hd : 0 < δ + |t| := by positivity
    have hp := hp1 t ht
    have hq := hq1 t ht
    have hKt := hK t ht.2
    have hp2 : ‖p t‖ ^ 2 ≤ (P / (δ + |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hKq : ‖K t * (1 - Complex.cos (q t))‖ ≤ κ * (Q / (δ + |t|) ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul hKt hq (norm_nonneg _) hκ
    have hpn : ‖p t ^ 2 / 2‖ = ‖p t‖ ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
    have e : (P / (δ + |t|)) ^ 2 / 2 + κ * (Q / (δ + |t|) ^ 2)
        = (P ^ 2 / 2 + κ * Q) / (δ + |t|) ^ 2 := by
      generalize δ + |t| = d
      ring
    calc ‖p t ^ 2 / 2 + K t * (1 - Complex.cos (q t))‖
        ≤ ‖p t ^ 2 / 2‖ + ‖K t * (1 - Complex.cos (q t))‖ := norm_add_le _ _
      _ ≤ (P / (δ + |t|)) ^ 2 / 2 + κ * (Q / (δ + |t|) ^ 2) := by rw [hpn]; linarith
      _ = (P ^ 2 / 2 + κ * Q) / (δ + |t|) ^ 2 := e
      _ ≤ C / (δ + |t|) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- the tail `t ≤ -t_*`
    have hsum := htail t ht
    have he1 : Real.exp ((t + tS) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hepos := Real.exp_pos ((t + tS) / 2)
    have hS : 0 ≤ ‖q t‖ + ‖p t‖ := by positivity
    have hq1' : ‖q t‖ ≤ 1 := by nlinarith [norm_nonneg (p t)]
    have hcos := norm_one_sub_cos_le_sq hq1'
    have hKt := hK t (by linarith)
    have hsq : (‖q t‖ + ‖p t‖) ^ 2 ≤ c ^ 2 * Real.exp (t + tS) := by
      have h := pow_le_pow_left₀ hS hsum 2
      have e : (c * Real.exp ((t + tS) / 2)) ^ 2 = c ^ 2 * Real.exp (t + tS) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      rw [e] at h
      exact h
    have hexp : Real.exp (t + tS) ≤ Real.exp (3 / 4 * (t + tS)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpn : ‖p t ^ 2 / 2‖ = ‖p t‖ ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hKq : ‖K t * (1 - Complex.cos (q t))‖ ≤ κ * ‖q t‖ ^ 2 := by
      rw [norm_mul]
      exact mul_le_mul hKt hcos (norm_nonneg _) hκ
    have hc2 : (1 / 2 + κ) * c ^ 2 ≤ C := le_max_right _ _
    have hqp : ‖p t‖ ^ 2 / 2 + κ * ‖q t‖ ^ 2 ≤ (1 / 2 + κ) * (‖q t‖ + ‖p t‖) ^ 2 := by
      nlinarith [norm_nonneg (q t), norm_nonneg (p t), mul_nonneg hκ (norm_nonneg (q t)),
        mul_nonneg hκ (norm_nonneg (p t)), mul_nonneg (norm_nonneg (q t)) (norm_nonneg (p t))]
    calc ‖p t ^ 2 / 2 + K t * (1 - Complex.cos (q t))‖
        ≤ ‖p t ^ 2 / 2‖ + ‖K t * (1 - Complex.cos (q t))‖ := norm_add_le _ _
      _ ≤ ‖p t‖ ^ 2 / 2 + κ * ‖q t‖ ^ 2 := by rw [hpn]; linarith
      _ ≤ (1 / 2 + κ) * (‖q t‖ + ‖p t‖) ^ 2 := hqp
      _ ≤ (1 / 2 + κ) * (c ^ 2 * Real.exp (t + tS)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((1 / 2 + κ) * c ^ 2) * Real.exp (t + tS) := by ring
      _ ≤ C * Real.exp (3 / 4 * (t + tS)) := mul_le_mul hc2 hexp (Real.exp_pos _).le hC0


/-- **Lemma 6.1, item 1: the analyticity of `T^u`**, in abstract form: let `q(ζ, t)`, `p(ζ, t)`
be continuous in `t ≤ 0` and holomorphic in `ζ` on an open set `U`, `K` continuous, and let the
integrand `p²/2 + K(1 - cos q)` be bounded by an integrable function of `t` uniformly in `ζ`.
Then `T^u(ζ) = ∫_{-∞}^0 (p²/2 + K(1 - cos q)) dt` is holomorphic on `U`. -/
theorem lemma_6_1_item1_holomorphic {U : Set ℂ} (hU : IsOpen U) {q p : ℂ → ℝ → ℂ} {K : ℝ → ℂ}
    {g : ℝ → ℝ} (hqc : ∀ ζ ∈ U, ContinuousOn (q ζ) (Iic 0))
    (hpc : ∀ ζ ∈ U, ContinuousOn (p ζ) (Iic 0)) (hKc : Continuous K)
    (hg : IntegrableOn g (Iic 0))
    (hb : ∀ t ≤ 0, ∀ ζ ∈ U, ‖p ζ t ^ 2 / 2 + K t * (1 - Complex.cos (q ζ t))‖ ≤ g t)
    (hqd : ∀ t ≤ 0, DifferentiableOn ℂ (fun ζ => q ζ t) U)
    (hpd : ∀ t ≤ 0, DifferentiableOn ℂ (fun ζ => p ζ t) U) :
    DifferentiableOn ℂ
      (fun ζ => ∫ t in Iic (0 : ℝ), (p ζ t ^ 2 / 2 + K t * (1 - Complex.cos (q ζ t)))) U := by
  refine differentiableOn_integral_of_bound hU (g := g) (fun ζ hζ => ?_) hg ?_ ?_
  · have hc : ContinuousOn (fun t => p ζ t ^ 2 / 2 + K t * (1 - Complex.cos (q ζ t))) (Iic 0) :=
      (((hpc ζ hζ).pow 2).div_const 2).add (hKc.continuousOn.mul (continuousOn_const.sub
        (Complex.continuous_cos.comp_continuousOn (hqc ζ hζ))))
    exact hc.aestronglyMeasurable measurableSet_Iic
  · exact (ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall hb)
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    exact (((hpd t ht).pow 2).div_const 2).add ((differentiableOn_const _).mul
      ((differentiableOn_const 1).sub
        (Complex.differentiable_cos.comp_differentiableOn (hqd t ht))))

end Separatrix.Dynamics
