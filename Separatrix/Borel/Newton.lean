module

public import Separatrix.Borel.Series

/-!
# The integrated equation for `Ŷ`

For even `n`, `j ≥ 1` and `s ∈ (0, 1]`

  `(n - s)² Ŷ(s) = M̂_n [j = 1] + ∫₀ˢ (2 (n - t) Ŷ(t) + Q̂(t)) dt`,

where `Ŷ = Ŷ^{[n]}_{(j)}` and `Q̂ = Q̂^{[n]}_{(j)}` (`Yhat_integrated`). This is the integrated
form of the equation `∂_s[(n - s)⁴ Ŷ] = (n - s)² Q̂` that the paper derives from (1.8), (1.9) in
Section 11 (Step 2 there). Since `Q̂` is only known to be bounded and measurable, the proof
uses Fubini's theorem on the triangle `0 < v < u < s` (`integral_mul_integral_swap`) instead of
differentiation.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

/-! ## Two lemmas of calculus -/

/-- `∫ᵤᵗ 2 / (n - x)³ dx = 1/(n - t)² - 1/(n - u)²` if `n - x ≠ 0` on `[u, t]`. -/
theorem integral_two_div_pow_three {n u t : ℝ} (hut : u ≤ t) (hn : ∀ x ∈ Icc u t, n - x ≠ 0) :
    ∫ x in u..t, 2 / (n - x) ^ 3 = 1 / (n - t) ^ 2 - 1 / (n - u) ^ 2 := by
  have hderiv : ∀ x ∈ uIcc u t, HasDerivAt (fun x => 1 / (n - x) ^ 2) (2 / (n - x) ^ 3) x := by
    intro x hx
    rw [uIcc_of_le hut] at hx
    have hx0 := hn x hx
    have h1 : HasDerivAt (fun x => (n - x) ^ 2) (2 * (n - x) * (-1)) x := by
      have := ((hasDerivAt_id x).const_sub n).pow 2
      convert this using 1
      · funext y
        simp
      · simp
    have h2 := h1.inv (pow_ne_zero 2 hx0)
    convert h2 using 1
    · funext y
      simp [one_div]
    · field_simp
  have hcont : ContinuousOn (fun x => 2 / (n - x) ^ 3) (uIcc u t) := by
    refine ContinuousOn.div continuousOn_const ((continuousOn_const.sub continuousOn_id).pow 3) ?_
    intro x hx
    rw [uIcc_of_le hut] at hx
    exact pow_ne_zero 3 (hn x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

/-- Fubini's theorem on the triangle `0 < v < u < t`:
`∫₀ᵗ g(u) ∫₀ᵘ h(v) dv du = ∫₀ᵗ h(v) ∫ᵥᵗ g(u) du dv`, if `g(u) h(v)` is bounded there. -/
theorem integral_mul_integral_swap {g h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hg : Measurable g)
    (hh : Measurable h) {K : ℝ} (hK : ∀ u v, 0 < v → v < u → u < t → |g u * h v| ≤ K) :
    ∫ u in (0 : ℝ)..t, g u * ∫ v in (0 : ℝ)..u, h v
      = ∫ v in (0 : ℝ)..t, h v * ∫ u in v..t, g u := by
  classical
  let F : ℝ → ℝ → ℝ := fun u v => if 0 < v ∧ v < u ∧ u < t then g u * h v else 0
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable fun p : ℝ × ℝ =>
      if 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t then g p.1 * h p.2 else 0
    exact Measurable.ite hset ((hg.comp measurable_fst).mul (hh.comp measurable_snd))
      measurable_const
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hbox : (volume.prod volume) (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    have hon : IntegrableOn (Function.uncurry F) (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t)
        (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hbox hFm.aestronglyMeasurable (M := max K 0)
        (Filter.Eventually.of_forall fun p => ?_)
      change ‖(if 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t then g p.1 * h p.2 else 0)‖ ≤ max K 0
      split_ifs with hp
      · rw [Real.norm_eq_abs]
        exact (hK p.1 p.2 hp.1 hp.2.1 hp.2.2).trans (le_max_left _ _)
      · simp
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp hon
    rintro ⟨u, v⟩ hp
    change (if 0 < v ∧ v < u ∧ u < t then g u * h v else 0) ≠ 0 at hp
    split_ifs at hp with hc
    · exact ⟨⟨by linarith [hc.1, hc.2.1], hc.2.2.le⟩, ⟨hc.1.le, by linarith [hc.2.1, hc.2.2]⟩⟩
    · exact absurd rfl hp
  have hswap := integral_integral_swap hFi
  have hL : ∀ u, ∫ v, F u v = (Ioo 0 t).indicator (fun u => g u * ∫ v in Ioo 0 u, h v) u := by
    intro u
    by_cases hu : u ∈ Ioo 0 t
    · rw [indicator_of_mem hu, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext v
      simp only [F]
      by_cases hv : v ∈ Ioo 0 u
      · rw [indicator_of_mem hv]
        simp [hv.1, hv.2, hu.2]
      · rw [indicator_of_notMem hv]
        simp only [show ¬(0 < v ∧ v < u ∧ u < t) from fun hc => hv ⟨hc.1, hc.2.1⟩,
          ↓reduceIte]
    · rw [indicator_of_notMem hu]
      have h0 : (fun v => F u v) = fun _ => 0 := by
        funext v
        simp only [F]
        simp only [show ¬(0 < v ∧ v < u ∧ u < t) from fun ⟨h1, h2, h3⟩ =>
          hu ⟨by linarith, h3⟩, ↓reduceIte]
      simp only [h0, integral_zero]
  have hR : ∀ v, ∫ u, F u v = (Ioo 0 t).indicator (fun v => h v * ∫ u in Ioo v t, g u) v := by
    intro v
    by_cases hv : v ∈ Ioo 0 t
    · rw [indicator_of_mem hv, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext u
      simp only [F]
      by_cases hu : u ∈ Ioo v t
      · rw [indicator_of_mem hu]
        simp [hv.1, hu.1, hu.2, mul_comm]
      · rw [indicator_of_notMem hu]
        simp only [show ¬(0 < v ∧ v < u ∧ u < t) from fun hc => hu ⟨hc.2.1, hc.2.2⟩,
          ↓reduceIte]
    · rw [indicator_of_notMem hv]
      have h0 : (fun u => F u v) = fun _ => 0 := by
        funext u
        simp only [F]
        simp only [show ¬(0 < v ∧ v < u ∧ u < t) from fun ⟨h1, h2, h3⟩ =>
          hv ⟨h1, by linarith⟩, ↓reduceIte]
      simp only [h0, integral_zero]
  simp only [hL, hR] at hswap
  rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo] at hswap
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  have hL' : ∫ u in Ioo 0 t, g u * ∫ v in (0 : ℝ)..u, h v
      = ∫ u in Ioo 0 t, g u * ∫ v in Ioo 0 u, h v := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
  have hR' : ∫ v in Ioo 0 t, h v * ∫ u in v..t, g u
      = ∫ v in Ioo 0 t, h v * ∫ u in Ioo v t, g u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [intervalIntegral.integral_of_le hv.2.le, integral_Ioc_eq_integral_Ioo]
  rw [hL', hR']
  exact hswap

/-! ## Bounds -/

theorem sub_ne_zero_of_even {n : ℤ} (hn : Even n) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (n : ℝ) - x ≠ 0 := by
  by_cases hn0 : n = 0
  · rw [hn0, Int.cast_zero, zero_sub, neg_ne_zero]
    exact hx.1.ne'
  · intro h
    have := one_le_abs_sub_of_even hn hn0 hx
    rw [h, abs_zero] at this
    norm_num at this

/-- The kernel of the double integral: `|2/(n-u)³ (n-v)² q| ≤ 2 (|n| + 1)² C` for
`0 < v ≤ u ≤ 1` and `|q| ≤ C v`. -/
theorem abs_kernel_le {n : ℤ} (hn : Even n) {C : ℝ} (hC : 0 ≤ C) {u v q : ℝ} (hv : 0 < v)
    (hvu : v ≤ u) (hu : u ≤ 1) (hq : |q| ≤ C * v) :
    |2 / ((n : ℝ) - u) ^ 3 * (((n : ℝ) - v) ^ 2 * q)| ≤ 2 * (|(n : ℝ)| + 1) ^ 2 * C := by
  have hu0 : 0 < u := hv.trans_le hvu
  by_cases hn0 : n = 0
  · rw [hn0, Int.cast_zero, zero_sub, zero_sub, abs_zero, zero_add, one_pow, mul_one,
      abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_neg, abs_neg, abs_of_pos hu0,
      abs_of_pos hv, abs_two]
    have h1 : v ^ 2 * |q| ≤ C * v ^ 3 := by
      calc v ^ 2 * |q| ≤ v ^ 2 * (C * v) := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = C * v ^ 3 := by ring
    have h2 : C * v ^ 3 ≤ C * u ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvu 3) hC
    calc 2 / u ^ 3 * (v ^ 2 * |q|) ≤ 2 / u ^ 3 * (C * u ^ 3) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 2 * C := by field_simp
  · have hden : 1 ≤ |((n : ℝ) - u) ^ 3| := by
      rw [abs_pow]
      exact one_le_pow₀ (one_le_abs_sub_of_even hn hn0 ⟨hu0, hu⟩)
    have hnum : |((n : ℝ) - v) ^ 2| ≤ (|(n : ℝ)| + 1) ^ 2 := by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |(n : ℝ) - v| ≤ |(n : ℝ)| + |v| := abs_sub _ _
        _ ≤ |(n : ℝ)| + 1 := by rw [abs_of_pos hv]; linarith
    have hq' : |q| ≤ C := by
      calc |q| ≤ C * v := hq
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (hvu.trans hu) hC
        _ = C := mul_one C
    rw [abs_mul, abs_mul, abs_div, abs_two]
    calc 2 / |((n : ℝ) - u) ^ 3| * (|((n : ℝ) - v) ^ 2| * |q|)
        ≤ 2 / 1 * ((|(n : ℝ)| + 1) ^ 2 * C) := by
          refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
            (mul_le_mul hnum hq' (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = 2 * (|(n : ℝ)| + 1) ^ 2 * C := by ring

/-! ## The integrated equation -/

theorem Qhat_one (M : TrigPoly) (n : ℤ) (t : ℝ) : Qhat M 1 n t = 0 := by
  rw [Qhat_eq, show Finset.Ioo 0 1 = (∅ : Finset ℕ) by decide]
  simp

/-- The integrated equation for `j = 1`. -/
theorem Yhat_integrated_one (M : TrigPoly) (hM0 : M.MeanZero) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((n : ℝ) - s) ^ 2 * Yhat M 1 n s
      = M.coeff n + ∫ t in (0 : ℝ)..s, (2 * ((n : ℝ) - t) * Yhat M 1 n t + Qhat M 1 n t) := by
  simp only [Qhat_one, add_zero]
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : M.coeff 0 = 0 := hM0
    simp [Yhat_one, h0]
  · have hne : ∀ x ∈ Icc (0 : ℝ) s, (n : ℝ) - x ≠ 0 := by
      intro x hx h
      have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast two_le_abs_of_even hn hn0
      have : (n : ℝ) = x := sub_eq_zero.mp h
      rw [this, abs_of_nonneg hx.1] at h2
      linarith [hx.2, hs.2]
    have hcongr : EqOn (fun t => 2 * ((n : ℝ) - t) * Yhat M 1 n t)
        (fun t => (n : ℝ) ^ 2 * M.coeff n * (2 / ((n : ℝ) - t) ^ 3)) (uIcc 0 s) := by
      intro t ht
      rw [uIcc_of_le hs.1.le] at ht
      have h1 := hne t ht
      simp only [Yhat_one, hn0, ↓reduceIte]
      field_simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_two_div_pow_three hs.1.le hne]
    simp only [Yhat_one, hn0, ↓reduceIte, sub_zero]
    have h1 := hne s ⟨hs.1.le, le_rfl⟩
    have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp
    ring

/-- The integrated equation for `j ≥ 2`. -/
theorem Yhat_integrated_of_two_le (M : TrigPoly) {j : ℕ} (hj : 2 ≤ j) {n : ℤ} (hn : Even n)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((n : ℝ) - s) ^ 2 * Yhat M j n s
      = ∫ t in (0 : ℝ)..s, (2 * ((n : ℝ) - t) * Yhat M j n t + Qhat M j n t) := by
  -- `Q̂` as an element of `ConvFn`, with `|Q̂(t)| ≤ C t`
  set QF : ConvFn := ((coeff j (QZ M)).coeff n).snd with hQFdef
  have hQF : ∀ t ∈ Ioc (0 : ℝ) 1, QF t = Qhat M j n t := fun t ht => QZ_apply M j hn ht
  obtain ⟨C, hC⟩ : LinBound QF := by
    rw [hQFdef, snd_coeff_coeff_QZ]
    exact LinBound.smul _ (LinBound.sum _ fun p _ => LinBound.sum _ fun m _ =>
      LinBound.kernelCombo _ _ _ _)
  set C' := max C 0 with hC'def
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ t ∈ Ioc (0 : ℝ) 1, |QF t| ≤ C' * t := fun t ht =>
    (hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le)
  set K := 2 * (|(n : ℝ)| + 1) ^ 2 * C' with hKdef
  -- the functions of the double integral
  set h : ℝ → ℝ := fun u => ((n : ℝ) - u) ^ 2 * QF u with hhdef
  set g : ℝ → ℝ := fun u => 2 / ((n : ℝ) - u) ^ 3 with hgdef
  have hhF : h = ⇑(mulLin (n : ℝ) (mulLin (n : ℝ) QF)) := by
    funext u
    simp only [h, mulLin_apply]
    ring
  have hhi : ∀ a b : ℝ, IntervalIntegrable h volume a b := by
    rw [hhF]
    exact fun a b => (integrable _).intervalIntegrable
  have hhm : Measurable h := by
    rw [hhF]
    exact (mulLin (n : ℝ) (mulLin (n : ℝ) QF)).measurable
  have hgm : Measurable g :=
    measurable_const.div ((measurable_const.sub measurable_id).pow_const 3)
  have hQi : IntervalIntegrable QF volume 0 s := (integrable _).intervalIntegrable
  -- the kernel bound
  have hK : ∀ u v, 0 < v → v ≤ u → u ≤ 1 → |g u * h v| ≤ K := fun u v hv hvu hu =>
    abs_kernel_le hn hC'0 hv hvu hu (hC' v ⟨hv, hvu.trans hu⟩)
  -- `P(t) = ∫₀ᵗ h`
  have hPcont : Continuous fun t => ∫ u in (0 : ℝ)..t, h u :=
    intervalIntegral.continuous_primitive hhi 0
  have hgP : ∀ t ∈ Ioc (0 : ℝ) 1, |g t * ∫ u in (0 : ℝ)..t, h u| ≤ K * t := by
    intro t ht
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun u => g t * h u) (C := K) fun u hu => by
        rw [uIoc_of_le ht.1.le] at hu
        rw [Real.norm_eq_abs]
        exact hK t u hu.1 hu.2 ht.2
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht.1] at this
    exact this
  have hgPi : IntervalIntegrable (fun t => g t * ∫ u in (0 : ℝ)..t, h u) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le]
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (hgm.mul hPcont.measurable).aestronglyMeasurable (M := K)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs.2⟩
    rw [Real.norm_eq_abs]
    calc |g t * ∫ u in (0 : ℝ)..t, h u| ≤ K * t := hgP t ht1
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left ht1.2 (by positivity)
      _ = K := mul_one K
  -- the left-hand side
  have hY : ∀ t ∈ Ioc (0 : ℝ) 1, Yhat M j n t = 1 / ((n : ℝ) - t) ^ 4 * ∫ u in (0 : ℝ)..t, h u := by
    intro t ht
    rw [Yhat_of_two_le M hj]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le ht.1.le] at hu
    simp only [h, hQF u ⟨hu.1, hu.2.trans ht.2⟩]
  -- the right-hand side as `∫ (g P + Q)`
  have hRHS : ∫ t in (0 : ℝ)..s, (2 * ((n : ℝ) - t) * Yhat M j n t + Qhat M j n t)
      = ∫ t in (0 : ℝ)..s, (g t * (∫ u in (0 : ℝ)..t, h u) + QF t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hs.1.le] at ht
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs.2⟩
    have hne := sub_ne_zero_of_even hn ht1
    rw [hY t ht1, hQF t ht1]
    simp only [g]
    field_simp
  -- Fubini
  have hFub : ∫ t in (0 : ℝ)..s, g t * ∫ u in (0 : ℝ)..t, h u
      = ∫ v in (0 : ℝ)..s, h v * ∫ u in v..s, g u :=
    integral_mul_integral_swap hs.1.le hgm hhm (K := K) fun u v hv hvu hus =>
      hK u v hv hvu.le (hus.le.trans hs.2)
  have hinner : ∫ v in (0 : ℝ)..s, h v * ∫ u in v..s, g u
      = ∫ v in (0 : ℝ)..s, (h v * (1 / ((n : ℝ) - s) ^ 2) - QF v) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le hs.1.le] at hv
    have hv1 : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hs.2⟩
    have hne : ∀ x ∈ Icc v s, (n : ℝ) - x ≠ 0 := fun x hx =>
      sub_ne_zero_of_even hn ⟨hv.1.trans_le hx.1, hx.2.trans hs.2⟩
    simp only [g]
    rw [integral_two_div_pow_three hv.2 hne]
    have := hne v ⟨le_rfl, hv.2⟩
    simp only [h]
    field_simp
  rw [hRHS, intervalIntegral.integral_add hgPi hQi, hFub, hinner,
    intervalIntegral.integral_sub ((hhi 0 s).mul_const _) hQi, intervalIntegral.integral_mul_const,
    hY s hs]
  have hne := sub_ne_zero_of_even hn hs
  field_simp
  ring

/-- **The integrated equation** for `Ŷ = Ŷ^{[n]}_{(j)}`, `Q̂ = Q̂^{[n]}_{(j)}`: for even `n`,
`j ≥ 1` and `s ∈ (0, 1]`, `(n - s)² Ŷ(s) = M̂_n [j = 1] + ∫₀ˢ (2 (n - t) Ŷ(t) + Q̂(t)) dt`. -/
theorem Yhat_integrated (M : TrigPoly) (hM0 : M.MeanZero) {j : ℕ} (hj : 1 ≤ j) {n : ℤ}
    (hn : Even n) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((n : ℝ) - s) ^ 2 * Yhat M j n s
      = (if j = 1 then M.coeff n else 0)
        + ∫ t in (0 : ℝ)..s, (2 * ((n : ℝ) - t) * Yhat M j n t + Qhat M j n t) := by
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl : j = 1 := by omega
    simp only [↓reduceIte]
    exact Yhat_integrated_one M hM0 hn hs
  · simp only [show ¬(j = 1) by omega, ↓reduceIte, zero_add]
    exact Yhat_integrated_of_two_le M hj2 hn hs

end Separatrix.Borel
