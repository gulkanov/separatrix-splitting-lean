module

public import Separatrix.Laplace.LapT
public import Separatrix.Laplace.GammaJ

/-!
# The bound `O(1/|x|)` on the sectors of (E2) (Section 11.3, Step 3)

* `ClassA.Lplus_le_div`, `ClassA.Lminus_le_div`: for `f ∈ 𝔸₂` and a closed subsector
  `|arg(±ix)| ≤ π - ε`, `|𝓛^± f(x)| ≤ C/|x|` for `|x| ≥ δ`. For `|x| ≥ 1` this is Lemma 11.6(2)
  with `m = 0`; for `δ ≤ |x| ≤ 1` the integral is bounded (`norm_rayL_le_const`).
* The geometry of the sectors of (E2) in the `x`-plane: `S^u` lies in `ℂ ∖ i[0, ∞)`, in the closed
  subsector `|arg(ix)| ≤ π - β₂` and outside the disc of radius `κ/2` (`H1.domU_subset_Dplus`,
  `H1.abs_arg_I_mul_le`, `H1.half_κ_lt_norm`), and similarly for `S^s`.
* `H1.decayU`, `H1.decayS`: the transforms of `𝔸₂` are `O(1/|x|)` on all of `S^u`, `S^s`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology MeasureTheory Metric Separatrix.Borel
open scoped Real

/-! ## A bound of the Laplace integral without decay -/

theorem norm_rayL_le_const {f : ℂ → ℂ} {ϑ c C : ℝ} {K : ℕ} (hc : 0 < c)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C * (1 + r) ^ K) {x : ℂ}
    (hx : c ≤ (cexp (ϑ * I) * x).re) :
    ‖rayL ϑ f x‖ ≤ |C| * ∫ u in Ioi (0 : ℝ), (1 + u) ^ K * Real.exp (-(c * u)) := by
  rw [rayL, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_one_add_pow_mul_exp hc K).const_mul |C|) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [norm_mul, norm_mul, norm_cexp_neg_ray_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : Real.exp (-(r * (cexp (ϑ * I) * x).re)) ≤ Real.exp (-(c * r)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h2 : ‖f (ray ϑ r)‖ ≤ |C| * (1 + r) ^ K :=
    (hb r hr0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc Real.exp (-(r * (cexp (ϑ * I) * x).re)) * ‖f (ray ϑ r)‖
      ≤ Real.exp (-(c * r)) * (|C| * (1 + r) ^ K) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = |C| * ((1 + r) ^ K * Real.exp (-(c * r))) := by ring

theorem thetaPlus_mem_Icc {x : ℂ} {ε : ℝ} (harg : |arg (I * x)| ≤ π - ε) :
    thetaPlus x ∈ Icc (ε / 2) (π - ε / 2) := by
  have := abs_le.mp harg
  constructor <;> simp only [thetaPlus] <;> linarith

theorem sin_mul_norm_le_re_thetaPlus {x : ℂ} {ε : ℝ} (hε : 0 < ε) (harg : |arg (I * x)| ≤ π - ε) :
    Real.sin (ε / 2) * ‖x‖ ≤ (cexp (thetaPlus x * I) * x).re := by
  rw [re_cexp_thetaPlus_mul, mul_comm (Real.sin _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
  have h1 : |arg (I * x) / 2| ≤ π / 2 - ε / 2 := by
    rw [abs_div, abs_two]
    linarith
  have h2 : Real.cos (π / 2 - ε / 2) ≤ Real.cos (|arg (I * x) / 2|) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
  rw [Real.cos_abs, Real.cos_pi_div_two_sub] at h2
  exact h2

theorem thetaMinus_mem_Icc {x : ℂ} {ε : ℝ} (harg : |arg (-I * x)| ≤ π - ε) :
    thetaMinus x ∈ Icc (ε / 2 - π) (-(ε / 2)) := by
  have harg' : |arg (I * -x)| ≤ π - ε := by rwa [mul_neg, ← neg_mul]
  have := abs_le.mp harg'
  constructor <;> simp only [thetaMinus, thetaPlus] <;> linarith

theorem sin_mul_norm_le_re_thetaMinus {x : ℂ} {ε : ℝ} (hε : 0 < ε)
    (harg : |arg (-I * x)| ≤ π - ε) :
    Real.sin (ε / 2) * ‖x‖ ≤ (cexp (thetaMinus x * I) * x).re := by
  have harg' : |arg (I * -x)| ≤ π - ε := by rwa [mul_neg, ← neg_mul]
  have he : cexp (thetaMinus x * I) = -cexp (thetaPlus (-x) * I) := by
    rw [thetaMinus, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  have h := sin_mul_norm_le_re_thetaPlus hε harg'
  rw [norm_neg] at h
  rw [he, neg_mul, ← mul_neg]
  exact h

/-- Boundedness near the origin of `𝔸_N` for `N ≥ 2`: `|f(s)| ≤ |C| 2^K` for `|s| ≤ 1`. -/
theorem ClassA.bound_ball {f : ℂ → ℂ} {δ : ℝ} {C : ℝ} {K : ℕ}
    (hC : ∀ s ∈ Sigma 2 δ, ‖f s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∀ s : ℂ, ‖s‖ ≤ 1 → ‖f s‖ ≤ |C| * 2 ^ K * ‖s‖ ^ 0 := by
  intro s hs
  have hmem : s ∈ Sigma 2 δ := Or.inr (by rw [mem_closedBall, dist_zero_right]; linarith)
  refine (hC s hmem).trans ?_
  rw [pow_zero, mul_one]
  refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith) K)
    (by positivity) (abs_nonneg C)

/-- **`|𝓛⁺ f(x)| ≤ C/|x|`** on a closed subsector, for `|x| ≥ δ`. -/
theorem ClassA.Lplus_le_div {f : ℂ → ℂ} (hf : ClassA 2 f) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < π)
    (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℂ, |arg (I * x)| ≤ π - ε → δ ≤ ‖x‖ → ‖Lplus f x‖ ≤ C / ‖x‖ := by
  have hsub := sector_subset_Sigma (N := 2) zero_le_two (mem_Icc_upper_sector hε)
  obtain ⟨C, K, hC⟩ := hf.bound (ε / 2) (by positivity)
  obtain ⟨D, hD⟩ := hf.Lplus_decay two_pos one_pos (ClassA.bound_ball hC) hε hε'
  set c := Real.sin (ε / 2) * δ
  have hc : 0 < c := mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) hδ
  set B := |C| * ∫ u in Ioi (0 : ℝ), (1 + u) ^ K * Real.exp (-(c * u))
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg C)
    (setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : (0 : ℝ) ≤ u := le_of_lt hu
      positivity)
  refine ⟨|D| + B, fun x harg hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hδ hx
  rcases le_or_gt 1 ‖x‖ with h1 | h1
  · have h := hD x (norm_pos_iff.mp hx0) harg h1
    rw [zero_add, pow_one, ← div_eq_mul_inv] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hx0.le)
    linarith [le_abs_self D]
  · have hθ := thetaPlus_mem_Icc harg
    have hbd : ‖Lplus f x‖ ≤ B := by
      refine norm_rayL_le_const hc (fun r hr => ?_) ?_
      · have h := hC _ (hsub (ray_mem_sector hr hθ))
        rwa [norm_ray hr] at h
      · have h := sin_mul_norm_le_re_thetaPlus hε harg
        have hs : 0 ≤ Real.sin (ε / 2) :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).le
        calc c = Real.sin (ε / 2) * δ := rfl
          _ ≤ Real.sin (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_left hx hs
          _ ≤ _ := h
    calc ‖Lplus f x‖ ≤ B := hbd
      _ ≤ B / ‖x‖ := by
        rw [le_div_iff₀ hx0]
        exact mul_le_of_le_one_right hB h1.le
      _ ≤ (|D| + B) / ‖x‖ := div_le_div_of_nonneg_right (by linarith [abs_nonneg D]) hx0.le

/-- **`|𝓛⁻ f(x)| ≤ C/|x|`** on a closed subsector, for `|x| ≥ δ`. -/
theorem ClassA.Lminus_le_div {f : ℂ → ℂ} (hf : ClassA 2 f) {ε δ : ℝ} (hε : 0 < ε)
    (hε' : ε < π) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℂ, |arg (-I * x)| ≤ π - ε → δ ≤ ‖x‖ → ‖Lminus f x‖ ≤ C / ‖x‖ := by
  have hsub := sector_subset_Sigma (N := 2) zero_le_two (mem_Icc_lower_sector hε)
  obtain ⟨C, K, hC⟩ := hf.bound (ε / 2) (by positivity)
  obtain ⟨D, hD⟩ := hf.Lminus_decay two_pos one_pos (ClassA.bound_ball hC) hε hε'
  set c := Real.sin (ε / 2) * δ
  have hc : 0 < c := mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) hδ
  set B := |C| * ∫ u in Ioi (0 : ℝ), (1 + u) ^ K * Real.exp (-(c * u))
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg C)
    (setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : (0 : ℝ) ≤ u := le_of_lt hu
      positivity)
  refine ⟨|D| + B, fun x harg hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hδ hx
  rcases le_or_gt 1 ‖x‖ with h1 | h1
  · have h := hD x (norm_pos_iff.mp hx0) harg h1
    rw [zero_add, pow_one, ← div_eq_mul_inv] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hx0.le)
    linarith [le_abs_self D]
  · have hθ := thetaMinus_mem_Icc harg
    have hbd : ‖Lminus f x‖ ≤ B := by
      refine norm_rayL_le_const hc (fun r hr => ?_) ?_
      · have h := hC _ (hsub (ray_mem_sector hr hθ))
        rwa [norm_ray hr] at h
      · have h := sin_mul_norm_le_re_thetaMinus hε harg
        have hs : 0 ≤ Real.sin (ε / 2) :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).le
        calc c = Real.sin (ε / 2) * δ := rfl
          _ ≤ Real.sin (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_left hx hs
          _ ≤ _ := h
    calc ‖Lminus f x‖ ≤ B := hbd
      _ ≤ B / ‖x‖ := by
        rw [le_div_iff₀ hx0]
        exact mul_le_of_le_one_right hB h1.le
      _ ≤ (|D| + B) / ‖x‖ := div_le_div_of_nonneg_right (by linarith [abs_nonneg D]) hx0.le

/-! ## The geometry of the sectors -/

/-- If `Re w < 0` implies `|Im w| ≥ -Re w · tan β`, then `|arg w| ≤ π - β`. -/
theorem abs_arg_le_pi_sub {w : ℂ} {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2)
    (h : w.re < 0 → -w.re * Real.tan β ≤ |w.im|) : |arg w| ≤ π - β := by
  by_cases hre : 0 ≤ w.re
  · have := Complex.abs_arg_le_pi_div_two_iff.mpr hre
    linarith
  rw [not_le] at hre
  have him := h hre
  by_contra hcon
  rw [not_le] at hcon
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hre
  have hcos : Real.cos |arg w| < Real.cos (π - β) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (abs_arg_le_pi w) hcon
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [Real.cos_abs, Complex.cos_arg hw, Real.cos_pi_sub, div_lt_iff₀ hn] at hcos
  have hcb : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ'⟩
  have htan : 0 < Real.tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hβ hβ'
  have htc : Real.tan β * Real.cos β = Real.sin β := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsc := Real.sin_sq_add_cos_sq β
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him2 : (-w.re * Real.tan β) ^ 2 ≤ w.im ^ 2 := by
    have h0 : 0 ≤ -w.re * Real.tan β := by nlinarith
    rw [← sq_abs w.im]
    exact pow_le_pow_left₀ h0 him 2
  have h3 : (-w.re) ^ 2 ≤ (‖w‖ * Real.cos β) ^ 2 := by
    calc (-w.re) ^ 2 = w.re ^ 2 * (Real.sin β ^ 2 + Real.cos β ^ 2) := by rw [hsc]; ring
      _ = (-w.re * Real.tan β) ^ 2 * Real.cos β ^ 2 + w.re ^ 2 * Real.cos β ^ 2 := by
        rw [← htc]
        ring
      _ ≤ w.im ^ 2 * Real.cos β ^ 2 + w.re ^ 2 * Real.cos β ^ 2 := by gcongr
      _ = (‖w‖ * Real.cos β) ^ 2 := by
        rw [mul_pow, hsq]
        ring
  have h4 : -w.re ≤ ‖w‖ * Real.cos β := by
    nlinarith [mul_pos hn hcb]
  linarith

namespace H1

variable {g : ℂ → ℂ} (H : H1 g)

theorem tan_β₂_pos : 0 < Real.tan H.β₂ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [H.hβ₂.1, Real.pi_pos]) H.hβ₂.2

theorem tan_β₀_lt_one : Real.tan H.β₀ < 1 := by
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [H.hβ₀.1, Real.pi_pos])
    (by linarith [Real.pi_pos]) H.hβ₀.2

theorem tan_β₀_pos : 0 < Real.tan H.β₀ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two H.hβ₀.1 (by linarith [H.hβ₀.2, Real.pi_pos])

theorem mem_domU_iff {x : ℂ} : x ∈ H.domU ↔
    H.κ + Real.tan H.β₂ * x.im < x.re ∧ H.κ + Real.tan H.β₀ * x.im < x.re := by
  simp only [domU, sectorU, Set.mem_ofPred_eq, neg_re, neg_im, I_mul_re, I_mul_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem domU_subset_Dplus : H.domU ⊆ Dplus := by
  intro x hx
  rw [H.mem_domU_iff] at hx
  rw [mem_Dplus_iff]
  rintro ⟨hre, him⟩
  have := H.tan_β₂_pos
  nlinarith [H.hκ, hx.1]

theorem half_κ_lt_norm {x : ℂ} (hx : x ∈ H.domU) : H.κ / 2 < ‖x‖ := by
  rw [H.mem_domU_iff] at hx
  have hre := Complex.abs_re_le_norm x
  have him := Complex.abs_im_le_norm x
  have h1 := H.tan_β₀_lt_one
  have h0 := H.tan_β₀_pos
  have h2 := H.tan_β₂_pos
  rcases le_or_gt 0 x.im with hi | hi
  · have : H.κ < x.re := by nlinarith [hx.1]
    have := le_abs_self x.re
    linarith [H.hκ]
  · have : H.κ < x.re - x.im := by nlinarith [hx.2]
    have := le_abs_self x.re
    have := neg_abs_le x.im
    linarith [H.hκ]

theorem abs_arg_I_mul_le {x : ℂ} (hx : x ∈ H.domU) : |arg (I * x)| ≤ π - H.β₂ := by
  rw [H.mem_domU_iff] at hx
  refine abs_arg_le_pi_sub (by linarith [H.hβ₂.1, Real.pi_pos]) H.hβ₂.2 fun h => ?_
  rw [I_mul_re] at h
  rw [I_mul_re, I_mul_im, neg_neg]
  have := H.tan_β₂_pos
  have := le_abs_self x.re
  nlinarith [H.hκ, hx.1]

theorem domS_subset_Dminus : H.domS ⊆ Dminus := by
  intro x hx
  rw [H.mem_domS_iff, H.mem_domU_iff] at hx
  simp only [conj_re, conj_im] at hx
  rw [mem_Dminus_iff]
  rintro ⟨hre, him⟩
  have := H.tan_β₂_pos
  nlinarith [H.hκ, hx.1]

theorem half_κ_lt_norm_S {x : ℂ} (hx : x ∈ H.domS) : H.κ / 2 < ‖x‖ := by
  rw [H.mem_domS_iff] at hx
  have h := H.half_κ_lt_norm hx
  rwa [Complex.norm_conj] at h

theorem abs_arg_neg_I_mul_le {x : ℂ} (hx : x ∈ H.domS) : |arg (-I * x)| ≤ π - H.β₂ := by
  rw [H.mem_domS_iff, H.mem_domU_iff] at hx
  simp only [conj_re, conj_im] at hx
  refine abs_arg_le_pi_sub (by linarith [H.hβ₂.1, Real.pi_pos]) H.hβ₂.2 fun h => ?_
  have hre : (-I * x).re = x.im := by simp
  have him : (-I * x).im = -x.re := by simp
  rw [hre] at h
  rw [hre, him, abs_neg]
  have := H.tan_β₂_pos
  have := le_abs_self x.re
  nlinarith [H.hκ, hx.1]

/-- **The transforms of `𝔸₂` are `O(1/|x|)` on all of `S^u`.** -/
theorem decayU {f : ℂ → ℂ} (hf : ClassA 2 f) : ∃ C : ℝ, ∀ x ∈ H.domU, ‖Lplus f x‖ ≤ C / ‖x‖ := by
  obtain ⟨C, hC⟩ := hf.Lplus_le_div (ε := H.β₂) (δ := H.κ / 2)
    (by linarith [H.hβ₂.1, Real.pi_pos]) (by linarith [H.hβ₂.2, Real.pi_pos])
    (by linarith [H.hκ])
  exact ⟨C, fun x hx => hC x (H.abs_arg_I_mul_le hx) (H.half_κ_lt_norm hx).le⟩

/-- **The transforms of `𝔸₂` are `O(1/|x|)` on all of `S^s`.** -/
theorem decayS {f : ℂ → ℂ} (hf : ClassA 2 f) :
    ∃ C : ℝ, ∀ x ∈ H.domS, ‖Lminus f x‖ ≤ C / ‖x‖ := by
  obtain ⟨C, hC⟩ := hf.Lminus_le_div (ε := H.β₂) (δ := H.κ / 2)
    (by linarith [H.hβ₂.1, Real.pi_pos]) (by linarith [H.hβ₂.2, Real.pi_pos])
    (by linarith [H.hκ])
  exact ⟨C, fun x hx => hC x (H.abs_arg_neg_I_mul_le hx) (H.half_κ_lt_norm_S hx).le⟩

end H1

end Separatrix.Laplace
