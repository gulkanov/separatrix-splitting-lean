module

public import Separatrix.Laplace.Laplace
public import Mathlib.Analysis.Convolution

/-!
# Lemma 11.6: convolution, functions with a pole, decay of `𝓛⁻` (Section 11.2)

* `rayL_convA`, `Lplus_convA`, `Lminus_convA`: `𝓛^±(f * g) = 𝓛^± f · 𝓛^± g`
  (Lemma 11.6(1), first rule). The proof uses `integral_convolution` of Mathlib for the functions
  `r ↦ e^{-r e^{iϑ} x} f(r e^{iϑ}) e^{iϑ}` extended by zero to `r ≤ 0`.
* `ClassA.lapAdm_div_sub`: for `ĝ ∈ 𝔸_N` and real `n ≠ 0` the function `ĝ(s)/(n - s)` is admissible
  on closed sectors inside `0 < |arg s| < π`. So the rules of Lemma 11.6(1) and the estimate of
  Lemma 11.6(2) hold for it, as the last paragraph of Lemma 11.6 says (the paper states this
  without the convolution rule).
* `Lminus_decay`: Lemma 11.6(2) for `𝓛⁻`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## The transform of a convolution -/

/-- Along a ray, the convolution of the class is the convolution of the restrictions to the ray:
`(f * g)(r e^{iϑ}) = e^{iϑ} ∫₀ʳ f(t e^{iϑ}) g((r - t) e^{iϑ}) dt`. -/
theorem convA_ray (F G : ℂ → ℂ) (ϑ r : ℝ) :
    convA F G (ray ϑ r) = cexp (ϑ * I) * ∫ t in (0 : ℝ)..r, F (ray ϑ t) * G (ray ϑ (r - t)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => F (ray ϑ t) * G (ray ϑ (r - t))) r
  simp only [mul_zero, mul_one] at h
  have h2 : ∫ τ in (0 : ℝ)..1, F ((τ : ℂ) * ray ϑ r) * G (((1 - τ : ℝ) : ℂ) * ray ϑ r)
      = ∫ τ in (0 : ℝ)..1, F (ray ϑ (r * τ)) * G (ray ϑ (r - r * τ)) := by
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [ray]
    congr 2 <;> push_cast <;> ring
  rw [convA, h2, ← h, Complex.real_smul, ray]
  ring

/-- **Lemma 11.6(1), first rule, along one ray**: `𝓛(f * g) = 𝓛 f · 𝓛 g`. -/
theorem rayL_convA {f g : ℂ → ℂ} {a b : ℝ} (hf : LapAdm f a b) (hg : LapAdm g a b) {ϑ : ℝ}
    (hϑ : ϑ ∈ Icc a b) {x : ℂ} (hx : 0 < (cexp (ϑ * I) * x).re) :
    rayL ϑ (convA f g) x = rayL ϑ f x * rayL ϑ g x := by
  obtain ⟨hcf, Cf, Kf, hbf⟩ := hf.ray_cont_bound hϑ
  obtain ⟨hcg, Cg, Kg, hbg⟩ := hg.ray_cont_bound hϑ
  set e := cexp (ϑ * I) with he
  set E : ℝ → ℂ := fun r => cexp (-(ray ϑ r * x)) with hE
  set φ : ℝ → ℂ := fun r => E r * f (ray ϑ r) * e with hφ
  set ψ : ℝ → ℂ := fun r => E r * g (ray ϑ r) * e with hψ
  have iφ : IntegrableOn φ (Ioi 0) := integrableOn_rayL_integrand hx le_rfl hcf hbf
  have iψ : IntegrableOn ψ (Ioi 0) := integrableOn_rayL_integrand hx le_rfl hcg hbg
  set φ' := (Ioi (0 : ℝ)).indicator φ with hφ'
  set ψ' := (Ioi (0 : ℝ)).indicator ψ with hψ'
  have key := integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (μ := volume)
    (ν := volume) (iφ.integrable_indicator measurableSet_Ioi)
    (iψ.integrable_indicator measurableSet_Ioi)
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    ContinuousLinearMap.mul_apply'] at key
  have hE2 : ∀ r t : ℝ, E t * E (r - t) = E r := fun r t => by
    simp only [hE, ← Complex.exp_add, ray]
    congr 1
    push_cast
    ring
  have hconv : ∀ r : ℝ, convolution φ' ψ' (ContinuousLinearMap.mul ℂ ℂ) volume r
      = (Ioi (0 : ℝ)).indicator (fun r => E r * convA f g (ray ϑ r) * e) r := by
    intro r
    rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      have hind : (fun t => φ' t * ψ' (r - t))
          = (Ioo 0 r).indicator (fun t => φ t * ψ (r - t)) := by
        funext t
        by_cases ht0 : 0 < t
        · by_cases htr : t < r
          · rw [indicator_of_mem (show t ∈ Ioo 0 r from ⟨ht0, htr⟩),
              hφ', indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), hψ',
              indicator_of_mem (show r - t ∈ Ioi (0 : ℝ) from sub_pos.mpr htr)]
          · rw [indicator_of_notMem (show t ∉ Ioo 0 r from fun h => htr h.2), hψ',
              indicator_of_notMem (show r - t ∉ Ioi (0 : ℝ) by
                simp only [mem_Ioi, sub_pos]
                exact htr), mul_zero]
        · rw [indicator_of_notMem (show t ∉ Ioo 0 r from fun h => ht0 h.1), hφ',
            indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0), zero_mul]
      have hpt : ∀ t : ℝ, φ t * ψ (r - t)
          = E r * e * e * (f (ray ϑ t) * g (ray ϑ (r - t))) := fun t => by
        simp only [hφ, hψ]
        rw [← hE2 r t]
        ring
      rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_congr fun t _ => hpt t,
        intervalIntegral.integral_const_mul, convA_ray]
      ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      have h0 : (fun t => φ' t * ψ' (r - t)) = fun _ => 0 := by
        funext t
        by_cases ht0 : 0 < t
        · rw [hψ', indicator_of_notMem (show r - t ∉ Ioi (0 : ℝ) by
            simp only [mem_Ioi, sub_pos]
            linarith [not_lt.mp hr]), mul_zero]
        · rw [hφ', indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0), zero_mul]
      rw [h0, integral_zero]
  have hL : ∫ r, convolution φ' ψ' (ContinuousLinearMap.mul ℂ ℂ) volume r
      = ∫ r, (Ioi (0 : ℝ)).indicator (fun r => E r * convA f g (ray ϑ r) * e) r :=
    integral_congr_ae (Eventually.of_forall hconv)
  rw [hL, integral_indicator measurableSet_Ioi] at key
  exact key

theorem Lplus_convA {f g : ℂ → ℂ} (hf : UpperAdm f) (hg : UpperAdm g) {x : ℂ} (hx : x ∈ Dplus) :
    Lplus (convA f g) x = Lplus f x * Lplus g x := by
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hx
  exact rayL_convA (hf (thetaPlus x / 2) ((thetaPlus x + π) / 2) (by positivity) (by linarith))
    (hg (thetaPlus x / 2) ((thetaPlus x + π) / 2) (by positivity) (by linarith))
    ⟨by linarith, by linarith⟩ (re_cexp_thetaPlus_pos hx)

theorem Lminus_convA {f g : ℂ → ℂ} (hf : LowerAdm f) (hg : LowerAdm g) {x : ℂ}
    (hx : x ∈ Dminus) : Lminus (convA f g) x = Lminus f x * Lminus g x := by
  obtain ⟨h0, hπ⟩ := thetaMinus_mem hx
  exact rayL_convA (hf ((thetaMinus x - π) / 2) (thetaMinus x / 2) (by linarith) (by linarith))
    (hg ((thetaMinus x - π) / 2) (thetaMinus x / 2) (by linarith) (by linarith))
    ⟨by linarith, by linarith⟩ (re_cexp_thetaMinus_pos hx)

/-! ## Functions with a pole on the real axis -/

/-- For `ĝ ∈ 𝔸_N` and real `n ≠ 0`, the function `ĝ(s)/(n - s)` is admissible on every closed sector
`a ≤ arg s ≤ b` with `δ ≤ |arg s| ≤ π - δ`: the rays of such a sector do not pass through `n`. -/
theorem ClassA.lapAdm_div_sub {N n : ℝ} (hN : 0 < N) (hn0 : n ≠ 0) {g : ℂ → ℂ} (hg : ClassA N g)
    {a b δ : ℝ} (hδ : 0 < δ) (hab : ∀ ϑ ∈ Icc a b, ϑ ∈ Ioc (-π) π ∧ δ ≤ |ϑ| ∧ |ϑ| ≤ π - δ) :
    LapAdm (fun s => g s / ((n : ℂ) - s)) a b := by
  have hsubN := sector_subset_Sigma hN.le hab
  have hsubn := sector_subset_Sigma (abs_nonneg n) hab
  set c := min (|n| * Real.sin (min δ (π / 2))) (|n| / 2) with hc
  have hn : 0 < |n| := abs_pos.mpr hn0
  have hc0 : 0 < c := lt_min (mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (lt_min hδ (by positivity))
    (by linarith [min_le_right δ (π / 2), Real.pi_pos]))) (by positivity)
  have hdist : ∀ s ∈ sector a b, c ≤ ‖(n : ℂ) - s‖ := fun s hs =>
    norm_sub_ge hδ (le_refl |n|) (hsubn hs)
  have hne : ∀ s ∈ sector a b, (n : ℂ) - s ≠ 0 := fun s hs h => by
    have := hdist s hs
    rw [h, norm_zero] at this
    linarith
  set U := Omega N ∩ {s : ℂ | (n : ℂ) - s ≠ 0} with hU
  have hUo : IsOpen U :=
    (isOpen_Omega N).inter (isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const)
  have hdiffU : DifferentiableOn ℂ (fun s => g s / ((n : ℂ) - s)) U :=
    (hg.diff.mono inter_subset_left).div ((differentiableOn_const _).sub differentiableOn_id)
      fun s hs => hs.2
  refine ⟨⟨U, hUo, fun s hs => ⟨Sigma_subset_Omega hN hδ (hsubN hs), hne s hs⟩, hdiffU⟩, ?_⟩
  obtain ⟨C₁, K₁, h₁⟩ := hg.bound δ hδ
  obtain ⟨C₂, K₂, h₂⟩ := (hg.deriv hN).bound δ hδ
  set K := max K₁ K₂
  refine ⟨|C₁| / c + (|C₂| / c + |C₁| / c ^ 2), K, fun s hs => ?_⟩
  have hd := hdist s hs
  have hd0 : 0 < ‖(n : ℂ) - s‖ := lt_of_lt_of_le hc0 hd
  have hpow : 0 ≤ (1 + ‖s‖) ^ K := pow_nonneg (by positivity) K
  have hg1 : ‖g s‖ ≤ |C₁| * (1 + ‖s‖) ^ K :=
    (h₁ s (hsubN hs)).trans (le_abs_mul_pow (one_le_one_add_norm s) (le_max_left _ _))
  have hg2 : ‖_root_.deriv g s‖ ≤ |C₂| * (1 + ‖s‖) ^ K :=
    (h₂ s (hsubN hs)).trans (le_abs_mul_pow (one_le_one_add_norm s) (le_max_right _ _))
  have hq1 : ‖g s / ((n : ℂ) - s)‖ ≤ |C₁| / c * (1 + ‖s‖) ^ K := by
    rw [norm_div, div_le_iff₀ hd0]
    calc ‖g s‖ ≤ |C₁| * (1 + ‖s‖) ^ K := hg1
      _ = |C₁| / c * (1 + ‖s‖) ^ K * c := by field_simp
      _ ≤ |C₁| / c * (1 + ‖s‖) ^ K * ‖(n : ℂ) - s‖ :=
          mul_le_mul_of_nonneg_left hd (by positivity)
  -- the derivative `(g'(s)(n - s) + g(s)) / (n - s)²`
  have hderiv : _root_.deriv (fun s => g s / ((n : ℂ) - s)) s
      = _root_.deriv g s / ((n : ℂ) - s) + g s / ((n : ℂ) - s) ^ 2 := by
    have hgs : HasDerivAt g (_root_.deriv g s) s :=
      (hg.diff.differentiableAt ((isOpen_Omega N).mem_nhds
        (Sigma_subset_Omega hN hδ (hsubN hs)))).hasDerivAt
    have h : HasDerivAt (fun z => g z / ((n : ℂ) - z))
        ((_root_.deriv g s * ((n : ℂ) - s) - g s * (0 - 1)) / ((n : ℂ) - s) ^ 2) s :=
      hgs.div ((hasDerivAt_const s (n : ℂ)).sub (hasDerivAt_id s)) (hne s hs)
    rw [h.deriv]
    have h0 := hne s hs
    field_simp
    ring
  have hB : |C₁| / c * (1 + ‖s‖) ^ K ≤ (|C₁| / c + (|C₂| / c + |C₁| / c ^ 2)) * (1 + ‖s‖) ^ K :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpow
  refine ⟨hq1.trans hB, ?_⟩
  rw [hderiv]
  have hb2 : ‖_root_.deriv g s / ((n : ℂ) - s)‖ ≤ |C₂| / c * (1 + ‖s‖) ^ K := by
    rw [norm_div, div_le_iff₀ hd0]
    calc ‖_root_.deriv g s‖ ≤ |C₂| * (1 + ‖s‖) ^ K := hg2
      _ = |C₂| / c * (1 + ‖s‖) ^ K * c := by field_simp
      _ ≤ |C₂| / c * (1 + ‖s‖) ^ K * ‖(n : ℂ) - s‖ :=
          mul_le_mul_of_nonneg_left hd (by positivity)
  have hb3 : ‖g s / ((n : ℂ) - s) ^ 2‖ ≤ |C₁| / c ^ 2 * (1 + ‖s‖) ^ K := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    calc ‖g s‖ ≤ |C₁| * (1 + ‖s‖) ^ K := hg1
      _ = |C₁| / c ^ 2 * (1 + ‖s‖) ^ K * c ^ 2 := by field_simp
      _ ≤ |C₁| / c ^ 2 * (1 + ‖s‖) ^ K * ‖(n : ℂ) - s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0.le hd 2) (by positivity)
  calc ‖_root_.deriv g s / ((n : ℂ) - s) + g s / ((n : ℂ) - s) ^ 2‖
      ≤ |C₂| / c * (1 + ‖s‖) ^ K + |C₁| / c ^ 2 * (1 + ‖s‖) ^ K :=
        (norm_add_le _ _).trans (add_le_add hb2 hb3)
    _ ≤ (|C₁| / c + (|C₂| / c + |C₁| / c ^ 2)) * (1 + ‖s‖) ^ K := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ |C₁| / c) hpow]

theorem ClassA.upperAdm_div_sub {N n : ℝ} (hN : 0 < N) (hn0 : n ≠ 0) {g : ℂ → ℂ}
    (hg : ClassA N g) : UpperAdm (fun s => g s / ((n : ℂ) - s)) := by
  intro a b ha hb
  refine hg.lapAdm_div_sub hN hn0 (δ := min a (π - b)) (lt_min ha (by linarith)) fun ϑ hϑ => ?_
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le ha hϑ.1
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [hϑ.2]⟩, ?_, ?_⟩
  · rw [abs_of_pos hϑ0]
    exact (min_le_left _ _).trans hϑ.1
  · rw [abs_of_pos hϑ0]
    linarith [min_le_right a (π - b), hϑ.2]

theorem ClassA.lowerAdm_div_sub {N n : ℝ} (hN : 0 < N) (hn0 : n ≠ 0) {g : ℂ → ℂ}
    (hg : ClassA N g) : LowerAdm (fun s => g s / ((n : ℂ) - s)) := by
  intro a b ha hb
  refine hg.lapAdm_div_sub hN hn0 (δ := min (-b) (π + a)) (lt_min (by linarith) (by linarith))
    fun ϑ hϑ => ?_
  have hϑ0 : ϑ < 0 := lt_of_le_of_lt hϑ.2 hb
  refine ⟨⟨by linarith [hϑ.1], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · rw [abs_of_neg hϑ0]
    linarith [min_le_left (-b) (π + a), hϑ.2]
  · rw [abs_of_neg hϑ0]
    linarith [min_le_right (-b) (π + a), hϑ.1]

/-! ## Lemma 11.6(2) for `𝓛⁻` -/

/-- **Lemma 11.6(2) for `𝓛⁻`**: on the closed subsector `|arg(-i x)| ≤ π - ε` of `ℂ ∖ (-i)[0, ∞)`,
if `|f(s)| ≤ C |s|^m (1 + |s|)^K` on the sector `ε/2 - π ≤ arg s ≤ -ε/2`, then
`|𝓛⁻ f(x)| ≤ D |x|^{-m-1}` for `|x| ≥ 1`. -/
theorem Lminus_decay {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < π) {C : ℝ} {m K : ℕ}
    (hb : ∀ s ∈ sector (ε / 2 - π) (-(ε / 2)), ‖f s‖ ≤ C * (‖s‖ ^ m * (1 + ‖s‖) ^ K)) :
    ∃ D : ℝ, ∀ x : ℂ, x ≠ 0 → |arg (-I * x)| ≤ π - ε → 1 ≤ ‖x‖ →
      ‖Lminus f x‖ ≤ D * ‖x‖⁻¹ ^ (m + 1) := by
  set c := Real.sin (ε / 2) with hc
  have hc0 : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  refine ⟨|C| * (∫ u in Ioi (0 : ℝ), (1 + u) ^ (m + K) * Real.exp (-(c * u))),
    fun x hx0 harg hx1 => ?_⟩
  have harg' : |arg (I * -x)| ≤ π - ε := by rwa [mul_neg, ← neg_mul]
  have hθ : thetaMinus x ∈ Icc (ε / 2 - π) (-(ε / 2)) := by
    have := abs_le.mp harg'
    constructor <;> simp only [thetaMinus, thetaPlus] <;> linarith
  refine norm_rayL_le hc0 (fun r hr => ?_) hx1 ?_
  · have h := hb _ (ray_mem_sector hr hθ)
    rwa [norm_ray hr] at h
  · have he : cexp (thetaMinus x * I) = -cexp (thetaPlus (-x) * I) := by
      rw [thetaMinus, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
    rw [he, neg_mul, ← mul_neg, re_cexp_thetaPlus_mul, norm_neg, mul_comm c]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
    have h1 : |arg (I * -x) / 2| ≤ π / 2 - ε / 2 := by
      rw [abs_div, abs_two]
      linarith
    have h2 : Real.cos (π / 2 - ε / 2) ≤ Real.cos (|arg (I * -x) / 2|) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
    rw [Real.cos_abs, Real.cos_pi_div_two_sub] at h2
    exact h2

end Separatrix.Laplace
