module

public import Separatrix.Borel.ValueT1

/-!
# The value of `T₁` in Theorem 2: the bounds

Formula (1.15): `T₁ = Ê^{[0]}_{(2)}(1) = 0.0053202218704…` for `M = cos 4θ`.

* `Qhat_cos4_two`, `Yhat_cos4_two`, `Ypow_cos4_two`: the functions of Definition 1.1 with `j = 2`,
  `n = 0`.
* `Tex_one_eq`: `T₁` is the value of `T1fun` on `8/(4 - u)⁴`, `8/(4 + v)⁴`.
* `Tex_one_bounds`: **`0.0053202218704 ≤ T₁ < 0.0053202218705`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open Set MeasureTheory Separatrix.Laplace
open scoped Real

/-! ## `T₁` as the value of the functional -/

/-- The projection of `ℝ` onto `[0, 1]`. -/
def clip (x : ℝ) : ℝ := max 0 (min x 1)

theorem clip_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
  unfold clip
  rw [min_eq_left hx.2, max_eq_right hx.1]

theorem clip_mem (x : ℝ) : clip x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem continuous_gT_clip (c : ℝ) (hc : |c| ≤ 1) : Continuous fun x => gT (c * clip x) := by
  unfold gT clip
  refine Continuous.div continuous_const (by fun_prop) fun x => ?_
  obtain ⟨h0, h1⟩ := clip_mem x
  unfold clip at h0 h1
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  have h2 : c * max 0 (min x 1) ≤ 1 := by nlinarith
  have h3 : 0 < 4 - c * max 0 (min x 1) := by linarith
  positivity

theorem Yhat_cos4_one (n : ℤ) (s : ℝ) : Yhat (TrigPoly.cos 4) 1 n s
    = if n = 4 then 8 / (4 - s) ^ 4 else if n = -4 then 8 / (4 + s) ^ 4 else 0 := by
  rw [Yhat_one]
  by_cases h4 : n = 4
  · subst h4
    simp only [TrigPoly.cos]
    norm_num
  by_cases h4' : n = -4
  · subst h4'
    simp only [TrigPoly.cos]
    norm_num
    congr 1
    ring
  have h : (TrigPoly.cos 4).coeff n = 0 := by
    simp [TrigPoly.cos, h4, h4']
  simp [h, h4, h4']

/-- A sum over the even frequencies with the only nonzero terms `±4`. -/
theorem sum_evens_pm4 (G : ℤ → ℝ) (hG : ∀ n, n ≠ 4 → n ≠ -4 → G n = 0) :
    ∑ n ∈ evens (2 * (TrigPoly.cos 4).deg), G n = G 4 + G (-4) :=
  Finset.sum_eq_add 4 (-4) (by norm_num) (fun c _ h => hG c h.1 h.2)
    (fun h => absurd (by decide) h) (fun h => absurd (by decide) h)

/-- `Q̂^{[0]}_{(2)}(t) = t q1(t)` on `[0, 1]`. -/
theorem Qhat_cos4_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Qhat (TrigPoly.cos 4) 2 0 t
      = t * q1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) t := by
  have hF : ∀ (n₁ : ℤ) (u : ℝ), (((n₁ : ℝ) - u) - (((0 - n₁ : ℤ) : ℝ) - t + u)) ^ 2
      * Yhat (TrigPoly.cos 4) 1 n₁ u * Yhat (TrigPoly.cos 4) (2 - 1) (0 - n₁) (t - u)
      = if n₁ = 4 then (8 + t - 2 * u) ^ 2 * (8 / (4 - u) ^ 4 * (8 / (4 + (t - u)) ^ 4))
        else if n₁ = -4 then (8 - t + 2 * u) ^ 2 * (8 / (4 + u) ^ 4 * (8 / (4 - (t - u)) ^ 4))
        else 0 := by
    intro n₁ u
    rw [show 2 - 1 = 1 from rfl, Yhat_cos4_one, Yhat_cos4_one]
    by_cases h4 : n₁ = 4
    · subst h4
      norm_num
      ring
    by_cases h4' : n₁ = -4
    · subst h4'
      norm_num
      ring
    simp [h4, h4']
  have h4 : q1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) t
      = ∫ x in (0 : ℝ)..1, (8 + t - 2 * (t * x)) ^ 2
        * (8 / (4 - t * x) ^ 4 * (8 / (4 + (t - t * x)) ^ 4)) := by
    unfold q1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    obtain ⟨x0, x1⟩ := hx
    have h5 : 0 ≤ 1 - x := by linarith
    have h6 : t * x ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 x0, by nlinarith [ht.1, ht.2]⟩
    have h7 : t * (1 - x) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 h5, by nlinarith [ht.1, ht.2]⟩
    simp only [clip_of_mem h6, clip_of_mem h7, gT]
    ring
  rw [h4]
  rw [Qhat_eq, show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton, sum_evens_pm4 _ ?_]
  · simp only [hF]
    norm_num
    have h1 : ∫ u in (0 : ℝ)..t, (8 - t + 2 * u) ^ 2 * (8 / (4 + u) ^ 4 * (8 / (4 - (t - u)) ^ 4))
        = ∫ u in (0 : ℝ)..t, (8 + t - 2 * u) ^ 2 * (8 / (4 - u) ^ 4 * (8 / (4 + (t - u)) ^ 4)) := by
      have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun u => (8 - t + 2 * u) ^ 2 * (8 / (4 + u) ^ 4 * (8 / (4 - (t - u)) ^ 4))) t
      rw [sub_zero, sub_self] at h2
      rw [← h2]
      congr 1
      funext u
      rw [show t - (t - u) = u by ring]
      ring
    rw [h1]
    have h3 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun u => (8 + t - 2 * u) ^ 2 * (8 / (4 - u) ^ 4 * (8 / (4 + (t - u)) ^ 4))) t
    rw [mul_zero, mul_one] at h3
    rw [← h3]
    ring
  · intro n h4 h4'
    simp only [hF, h4, h4', ite_false, intervalIntegral.integral_zero]

/-- `Ŷ^{[0]}_{(2)}(s) = y1(s)` on `(0, 1]`. -/
theorem Yhat_cos4_two {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Yhat (TrigPoly.cos 4) 2 0 s
      = y1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) s := by
  rw [Yhat_of_two_le _ le_rfl]
  have h1 : ∫ t in (0 : ℝ)..s, (((0 : ℤ) : ℝ) - t) ^ 2 * Qhat (TrigPoly.cos 4) 2 0 t
      = ∫ t in (0 : ℝ)..s, t ^ 3 * q1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs.1.le] at ht
    simp only [Qhat_cos4_two ⟨ht.1, ht.2.trans hs.2⟩]
    push_cast
    ring
  have h3 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => t ^ 3 * q1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) t) s
  rw [mul_zero, mul_one] at h3
  rw [h1, ← h3]
  have h4 : ∫ x in (0 : ℝ)..1, (s * x) ^ 3
      * q1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) (s * x)
      = s ^ 3 * y1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) s := by
    unfold y1
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [h4]
  have hs0 : s ≠ 0 := hs.1.ne'
  push_cast
  field_simp
  ring

/-- `(Ŷ^{*2})^{[0]}_{(2)}(s) = 2 s c1(s)` on `[0, 1]`. -/
theorem Ypow_cos4_two {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Ypow (TrigPoly.cos 4) 2 (2 * 1) 0 s
      = 2 * (s * c1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) s) := by
  have hF : ∀ (n₁ : ℤ) (t : ℝ), Yhat (TrigPoly.cos 4) 1 n₁ t
      * Yhat (TrigPoly.cos 4) (2 - 1) (0 - n₁) (s - t)
      = if n₁ = 4 then 8 / (4 - t) ^ 4 * (8 / (4 + (s - t)) ^ 4)
        else if n₁ = -4 then 8 / (4 + t) ^ 4 * (8 / (4 - (s - t)) ^ 4) else 0 := by
    intro n₁ t
    rw [show 2 - 1 = 1 from rfl, Yhat_cos4_one, Yhat_cos4_one]
    by_cases h4 : n₁ = 4
    · subst h4
      norm_num
    by_cases h4' : n₁ = -4
    · subst h4'
      norm_num
    simp [h4, h4']
  have h4 : c1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) s
      = ∫ x in (0 : ℝ)..1, 8 / (4 - s * x) ^ 4 * (8 / (4 + (s - s * x)) ^ 4) := by
    unfold c1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    obtain ⟨x0, x1⟩ := hx
    have h5 : 0 ≤ 1 - x := by linarith
    have h6 : s * x ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 x0, by nlinarith [hs.1, hs.2]⟩
    have h7 : s * (1 - x) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 h5, by nlinarith [hs.1, hs.2]⟩
    simp only [clip_of_mem h6, clip_of_mem h7, gT]
    ring
  have h3 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => 8 / (4 - t) ^ 4 * (8 / (4 + (s - t)) ^ 4)) s
  rw [mul_zero, mul_one] at h3
  rw [h4, h3]
  have h1 : ∫ t in (0 : ℝ)..s, 8 / (4 + t) ^ 4 * (8 / (4 - (s - t)) ^ 4)
      = ∫ t in (0 : ℝ)..s, 8 / (4 - t) ^ 4 * (8 / (4 + (s - t)) ^ 4) := by
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
      (fun t => 8 / (4 + t) ^ 4 * (8 / (4 - (s - t)) ^ 4)) s
    rw [sub_zero, sub_self] at h2
    rw [← h2]
    congr 1
    funext t
    rw [show s - (s - t) = t by ring]
    ring
  have hY : Ypow (TrigPoly.cos 4) 2 (2 * 1) 0 s = ∑ j₁ ∈ Finset.Ioo 0 2,
      ∑ n₁ ∈ evens (2 * (TrigPoly.cos 4).deg), conv (Yhat (TrigPoly.cos 4) j₁ n₁)
        (Yhat (TrigPoly.cos 4) (2 - j₁) (0 - n₁)) s := rfl
  rw [hY, show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton, sum_evens_pm4 _ ?_]
  · unfold conv
    simp only [hF]
    norm_num
    rw [h1]
    ring
  · intro n h4 h4'
    unfold conv
    simp only [hF, h4, h4', ite_false, intervalIntegral.integral_zero]

/-- `T₁` is the value of the functional on `8/(4 - u)⁴`, `8/(4 + v)⁴`. -/
theorem Tex_one_eq :
    Tex 1 = T1fun (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) := by
  unfold Tex Ehat
  rw [ite_eq_right (by norm_num), show Finset.Icc 1 (2 * 1) = {1, 2} by decide,
    Finset.sum_pair (by norm_num)]
  unfold T1fun
  congr 1
  · unfold conv
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => t ^ (1 + 1) / ((1 : ℕ).factorial : ℝ)
        * Ypow (TrigPoly.cos 4) 1 (2 * 1) 0 (1 - t)) (1 : ℝ)
    rw [sub_zero, sub_self] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    rw [← Yhat_cos4_two hs]
    simp [Ypow]
  · unfold conv
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => t ^ (2 + 1) / ((2 : ℕ).factorial : ℝ)
        * Ypow (TrigPoly.cos 4) 2 (2 * 1) 0 (1 - t)) (1 : ℝ)
    rw [sub_zero, sub_self] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hY : Ypow (TrigPoly.cos 4) 2 (2 * 1) 0 s
        = 2 * (s * c1 (fun x => gT (1 * clip x)) (fun x => gT (-1 * clip x)) s) :=
      Ypow_cos4_two hs
    simp only [sub_sub_cancel, hY]
    norm_num
    ring

/-- **The value of `T₁` in formula (1.15)**: `T₁ = 0.0053202218704…`. -/
theorem Tex_one_bounds : 0.0053202218704 ≤ Tex 1 ∧ Tex 1 < 0.0053202218705 := by
  obtain ⟨hlo, hhi⟩ := SQ_bounds
  have hpoly : T1fun (polyN 26 fun i => (alphaQ i : ℝ))
      (polyN 26 fun j => ((-1) ^ j * alphaQ j : ℝ)) = (SQ : ℝ) := by
    rw [T1fun_poly]
    unfold SQ rowQ
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tauQ_eq]
    push_cast
    ring
  have hneg : ∀ v, polyN 26 (fun j => ((-1) ^ j * alphaQ j : ℝ)) v
      = polyN 26 (fun i => (alphaQ i : ℝ)) (-v) := fun v => by
    unfold polyN
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow v]
    ring
  have hA : ∀ x ∈ Icc (0 : ℝ) 1, |x| ≤ 1 := fun x hx => abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have ha : ∀ x ∈ Icc (0 : ℝ) 1, gT (1 * clip x) = gT x := fun x hx => by
    rw [clip_of_mem hx, one_mul]
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, gT (-1 * clip x) = gT (-x) := fun x hx => by
    rw [clip_of_mem hx, neg_one_mul]
  have ca := continuous_gT_clip 1 (by norm_num)
  have cb := continuous_gT_clip (-1) (by norm_num)
  have p1 := continuous_polyN 26 fun i => (alphaQ i : ℝ)
  have p2 := continuous_polyN 26 fun j => ((-1) ^ j * alphaQ j : ℝ)
  have low := T1fun_mono p1 p2 ca cb (fun x hx => (taylor_bounds (hA x hx)).1)
    (fun x hx => by rw [hneg]; exact (taylor_bounds (by rw [abs_neg]; exact hA x hx)).1)
    (fun x hx => by rw [ha x hx]; exact (taylor_bounds (hA x hx)).2.1)
    (fun x hx => by
      rw [hneg, hb x hx]
      exact (taylor_bounds (by rw [abs_neg]; exact hA x hx)).2.1)
  have hg0 : ∀ w : ℝ, 0 ≤ gT w := fun w => by unfold gT; positivity
  have up := T1fun_mono ca cb (p1.const_mul (1 + 3 / 10 ^ 12)) (p2.const_mul (1 + 3 / 10 ^ 12))
    (fun x _ => hg0 _) (fun x _ => hg0 _)
    (fun x hx => by rw [ha x hx]; exact (taylor_bounds (hA x hx)).2.2)
    (fun x hx => by
      rw [hneg, hb x hx]
      exact (taylor_bounds (by rw [abs_neg]; exact hA x hx)).2.2)
  rw [T1fun_smul, hpoly, ← Tex_one_eq] at up
  rw [hpoly, ← Tex_one_eq] at low
  have h1 : ((53202218704 / 10 ^ 13 : ℚ) : ℝ) ≤ (SQ : ℝ) := Rat.cast_le.mpr hlo
  have h2 : (SQ : ℝ) ≤ ((5320221870441 / 10 ^ 15 : ℚ) : ℝ) := Rat.cast_le.mpr hhi
  push_cast at h1 h2
  constructor
  · refine le_trans ?_ (h1.trans low)
    norm_num
  · refine up.trans_lt ?_
    calc _ ≤ (1 + 3 / 10 ^ 12) * (1 + 3 / 10 ^ 12) * (5320221870441 / 10 ^ 15 : ℝ) := by gcongr
      _ < 0.0053202218705 := by norm_num

end Separatrix.Borel
