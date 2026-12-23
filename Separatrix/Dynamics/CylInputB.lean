module

public import Separatrix.Dynamics.CylInputA

/-!
# S3, second part: the field `E^u` through the modes, and its mean in `θ`

Let `W_k = WT c ω k`, `T₁,k = T1T c ω k` be the modes of a solution `F = TF c ω` with the bounds
`SlowModes C κ h s ω c`.

* `s3_sq_split`: the harmonics `k₂ = 0` of the square of a series.
* `s3_mean_eq`: **the mean of the mode equations**: the equations with `k₂ = 0`, multiplied by
  `e^{ik₁x}` and summed over `k₁`.
* `s3_mE`, `s3_oE`: the mean `⟨E^u⟩(u, x)` and the oscillating part of `E^u = ∂_u F/ψ₀² - 1`;
  `s3_slowS`: the slow part `S(x)` of the profile.
* `s3_mE_le`: **the bound of the mean** `|⟨E^u⟩| ≤ |S(x)| + 2|ν|(s + h)C + (h(1 + |tanh u|)C)²`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The square of a series -/

/-- The Cauchy product over `ℤ²`, with the summability. -/
theorem s3_conv {a b : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖) :
    (∀ k, Summable fun l => a l * b (k - l)) ∧
      HasSum (fun k => ∑' l, a l * b (k - l)) ((∑' k, a k) * ∑' k, b k) := by
  have hP : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) => a p.1 * b p.2 :=
    summable_mul_of_summable_norm ha hb
  have hG : Summable ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => a p.1 * b p.2) ∘ convEquiv) :=
    (convEquiv.summable_iff).mpr hP
  refine ⟨fun k => hG.prod_factor k, ?_⟩
  rw [Two.tsum_mul_tsum2 ha hb]
  exact hG.prod.hasSum

/-- **The square of a series**: the harmonics `k₂ = 0` of `(Σ_k p_k)²` are the square of the slow
part `Σ_{k₂ = 0} p_k` plus a remainder of the size `(Σ_{k₂ ≠ 0} |p_k|)²`. -/
theorem s3_sq_split {p : ℤ × ℤ → ℂ} (hp : Summable fun k => ‖p k‖) :
    ∃ R : ℂ, ‖R‖ ≤ (∑' k : ℤ × ℤ, if k.2 = 0 then 0 else ‖p k‖) ^ 2 ∧
      HasSum (fun k : ℤ × ℤ => if k.2 = 0 then ∑' l, p l * p (k - l) else 0)
        ((∑' k : ℤ × ℤ, if k.2 = 0 then p k else 0) ^ 2 + R) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ → ℂ, a = fun k => if k.2 = 0 then p k else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ × ℤ → ℂ, b = fun k => if k.2 = 0 then 0 else p k := ⟨_, rfl⟩
  have has : Summable fun k => ‖a k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hp
    rw [ha]
    simp only
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hbs : Summable fun k => ‖b k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hp
    rw [hb]
    simp only
    split_ifs
    · rw [norm_zero]
      exact norm_nonneg _
    · exact le_rfl
  have hbn : ∀ k : ℤ × ℤ, ‖b k‖ = if k.2 = 0 then 0 else ‖p k‖ := fun k => by
    rw [hb]
    simp only
    split_ifs
    · exact norm_zero
    · rfl
  obtain ⟨ha1, ha2⟩ := s3_conv has has
  obtain ⟨hb1, hb2⟩ := s3_conv hbs hbs
  -- the convolution of the norms of the fast part
  have h0 : ∀ k, Two.wtS 0 k = 1 := fun k => by
    unfold Two.wtS
    rw [zero_mul, Real.exp_zero]
  have hbs' : Summable fun k => Two.wtS 0 k * ‖b k‖ := hbs.congr fun k => by rw [h0, one_mul]
  obtain ⟨hc1, hc2, hc3⟩ := Two.weighted_conv_le le_rfl (fun k => norm_nonneg (b k))
    (fun k => norm_nonneg (b k)) hbs' hbs'
  simp only [h0, one_mul] at hc2 hc3
  have hbb : ∀ k, ‖∑' l, b l * b (k - l)‖ ≤ ∑' l, ‖b l‖ * ‖b (k - l)‖ := fun k =>
    tsum_of_norm_bounded (hc1 k).hasSum fun l => (norm_mul _ _).le
  have hRb : ∀ k : ℤ × ℤ, ‖if k.2 = 0 then ∑' l, b l * b (k - l) else 0‖
      ≤ ∑' l, ‖b l‖ * ‖b (k - l)‖ := fun k => by
    split_ifs
    · exact hbb k
    · rw [norm_zero]
      exact tsum_nonneg fun l => by positivity
  have hRs : Summable fun k : ℤ × ℤ => if k.2 = 0 then ∑' l, b l * b (k - l) else 0 :=
    Summable.of_norm_bounded hc2 hRb
  refine ⟨∑' k : ℤ × ℤ, if k.2 = 0 then ∑' l, b l * b (k - l) else 0, ?_, ?_⟩
  · refine (tsum_of_norm_bounded hc2.hasSum hRb).trans (hc3.trans (le_of_eq ?_))
    rw [tsum_congr hbn, sq]
  · have hak : ∀ k : ℤ × ℤ, a k = if k.2 = 0 then p k else 0 := fun k => by rw [ha]
    have hbk : ∀ k : ℤ × ℤ, b k = if k.2 = 0 then 0 else p k := fun k => by rw [hb]
    have h1 := ha2.add hRs.hasSum
    rw [← sq, tsum_congr hak] at h1
    refine h1.congr_fun fun k => ?_
    split_ifs with hk
    · rw [← (ha1 k).tsum_add (hb1 k)]
      refine tsum_congr fun l => ?_
      simp only [hak, hbk, Prod.snd_sub, hk, zero_sub, neg_eq_zero]
      split_ifs <;> ring
    · have h2 : ∀ l, a l * a (k - l) = 0 := fun l => by
        simp only [hak, Prod.snd_sub]
        by_cases hl : l.2 = 0
        · have h3 : k.2 - l.2 ≠ 0 := by
            rw [hl, sub_zero]
            exact hk
          rw [ite_eq_right h3, mul_zero]
        · rw [ite_eq_right hl, zero_mul]
      simp only [h2, tsum_zero, add_zero]

/-- **The mean of the mode equations**: the equations with `k₂ = 0` are multiplied by
`e_k = e^{ik₁x}` and summed. -/
theorem s3_mean_eq {W T c e : ℤ × ℤ → ℂ} {P : ℂ} {ω : ℝ × ℝ} (he : ∀ k l, e k = e l * e (k - l))
    (heq : ∀ k, W k + I * lamK ω k * T k = c k * P / 2 - (∑' l, W l * W (k - l)) / (2 * P))
    (hW : Summable fun k => ‖W k * e k‖) (hT : Summable fun k => ‖k.1 * T k * e k‖)
    (hc : Summable fun k => ‖c k * e k‖) :
    ∃ R : ℂ, ‖R‖ ≤ (∑' k : ℤ × ℤ, if k.2 = 0 then 0 else ‖W k * e k‖) ^ 2 ∧
      ∑' k : ℤ × ℤ, (if k.2 = 0 then W k * e k else 0)
        = (∑' k : ℤ × ℤ, if k.2 = 0 then c k * e k else 0) * P / 2
          - I * ω.1 * (∑' k : ℤ × ℤ, if k.2 = 0 then k.1 * T k * e k else 0)
          - ((∑' k : ℤ × ℤ, if k.2 = 0 then W k * e k else 0) ^ 2 + R) / (2 * P) := by
  obtain ⟨R, hR, hsq⟩ := s3_sq_split hW
  refine ⟨R, hR, ?_⟩
  have hsl : ∀ {a : ℤ × ℤ → ℂ}, (Summable fun k => ‖a k‖) →
      Summable fun k : ℤ × ℤ => if k.2 = 0 then a k else 0 := fun {a} ha => by
    refine Summable.of_norm_bounded ha fun k => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have h1 := ((hsl hc).hasSum.mul_right (P / 2)).sub ((hsl hT).hasSum.mul_left (I * ω.1))
  have h2 := h1.sub (hsq.mul_right (2 * P)⁻¹)
  have h3 : HasSum (fun k : ℤ × ℤ => if k.2 = 0 then W k * e k else 0) _ :=
    h2.congr_fun fun k => by
      split_ifs with hk
      · have h4 := heq k
        have h5 : (lamK ω k : ℂ) = k.1 * ω.1 := by
          unfold lamK
          rw [hk]
          push_cast
          ring
        have h6 : ∑' l, W l * e l * (W (k - l) * e (k - l)) = (∑' l, W l * W (k - l)) * e k := by
          rw [← tsum_mul_right]
          refine tsum_congr fun l => ?_
          rw [he k l]
          ring
        rw [h6]
        rw [h5, div_eq_mul_inv _ (2 * P)] at h4
        linear_combination e k * h4
      · ring
  refine h3.tsum_eq.trans ?_
  ring

/-! ## The bounds of the series of the modes -/

/-- A series dominated by `B e^{2|k|} S_k`. -/
theorem s3_series {S : ℤ × ℤ → ℝ} {C B : ℝ} (hSs : Summable fun k => Two.wtS 2 k * S k)
    (hSn : Two.nrmS 2 S ≤ C) (hB : 0 ≤ B) {a : ℤ × ℤ → ℂ}
    (ha : ∀ k, ‖a k‖ ≤ B * (Two.wtS 2 k * S k)) :
    (Summable fun k => ‖a k‖) ∧ ∑' k, ‖a k‖ ≤ B * C ∧ ‖∑' k, a k‖ ≤ B * C := by
  have h1 : Summable fun k => ‖a k‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) ha (hSs.mul_left B)
  have h2 : ∑' k, ‖a k‖ ≤ B * C := by
    refine (h1.tsum_le_tsum ha (hSs.mul_left B)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hSn hB
  exact ⟨h1, h2, (norm_tsum_le_tsum_norm h1).trans h2⟩

/-- `e^{|k|} ≤ e^{2|k|}`. -/
theorem s3_wtS_one_le (k : ℤ × ℤ) : Two.wtS 1 k ≤ Two.wtS 2 k := by
  unfold Two.wtS
  apply Real.exp_le_exp.mpr
  have := kabs_nonneg k
  linarith

/-- `|k₁| e^{|k|} ≤ e^{2|k|}`. -/
theorem s3_abs_mul_wtS_le (k : ℤ × ℤ) : |(k.1 : ℝ)| * Two.wtS 1 k ≤ Two.wtS 2 k := by
  have h1 : |(k.1 : ℝ)| ≤ kabs k := by
    unfold kabs
    linarith [abs_nonneg (k.2 : ℝ)]
  have h2 : kabs k ≤ Real.exp (kabs k) := by linarith [Real.add_one_le_exp (kabs k)]
  unfold Two.wtS
  calc |(k.1 : ℝ)| * Real.exp (1 * kabs k) ≤ Real.exp (kabs k) * Real.exp (1 * kabs k) := by
        gcongr
        exact h1.trans h2
    _ = Real.exp (2 * kabs k) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- `|e^{ik·α}| ≤ e^{2|k|}` for `|Im α| < 1`. -/
theorem s3_norm_eK_le {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) (k : ℤ × ℤ) :
    ‖Two.eK k α‖ ≤ Two.wtS 2 k := (Two.norm_eK_le hα k).trans (s3_wtS_one_le k)

/-- A term `a_k e^{ik·α}` with `|a_k| ≤ B S_k`. -/
theorem s3_term_le {B x s : ℝ} {a e : ℂ} (ha : ‖a‖ ≤ B * s) (he : ‖e‖ ≤ x) :
    ‖a * e‖ ≤ B * (x * s) := by
  rw [norm_mul]
  calc ‖a‖ * ‖e‖ ≤ (B * s) * x := mul_le_mul ha he (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = _ := by ring

/-! ## The mean of `E^u` -/

/-- The mean `⟨E^u⟩(u, x)` of `E^u = W/ψ₀²` in `θ`: the harmonics with `k₂ = 0`. -/
def s3_mE (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (u x : ℂ) : ℂ :=
  (∑' k : ℤ × ℤ, if k.2 = 0 then Two.WT c ω k u * Two.eK k (x, 0) else 0) / psi0 u ^ 2

/-- The oscillating part `E^u - ⟨E^u⟩`: the harmonics with `k₂ ≠ 0`. -/
def s3_oE (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (u x θ : ℂ) : ℂ :=
  (∑' k : ℤ × ℤ, if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k (x, θ)) / psi0 u ^ 2

/-- The slow part `S(x) = Σ_{k₂ = 0} c_k e^{ik₁x}` of the profile. -/
def s3_slowS (c : ℤ × ℤ → ℂ) (x : ℂ) : ℂ :=
  ∑' k : ℤ × ℤ, if k.2 = 0 then c k * Two.eK k (x, 0) else 0

theorem s3_mem_zero {σ : ℝ} {x : ℂ} (hσ : 0 < σ) (hx : |x.im| < σ) : (x, (0 : ℂ)) ∈ polyStrip σ :=
  ⟨hx, by simpa using hσ⟩

/-- `x ≤ q + x²/2` and `0 ≤ x ≤ 1/2` give `x ≤ 4q/3`. -/
theorem s3_absorb {x q : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (h : x ≤ q + x ^ 2 / 2) :
    x ≤ 4 / 3 * q := by
  have h1 : x ^ 2 ≤ x * (1 / 2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hx hx0
  linarith

section

variable {C κ h s : ℝ} {ω : ℝ × ℝ} {c : ℤ × ℤ → ℂ}

/-- **The bound of the mean**: `|⟨E^u⟩| ≤ |S(x)| + 2|ν|(s + h)C + (h(1 + |tanh u|)C)²`. -/
theorem s3_mE_le (H : SlowModes C κ h s ω c) (hh : 0 < h) (hκh : 0 < κ * h) (hs : 0 ≤ s)
    (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {u x : ℂ} (hu : u ∈ Two.Drho (κ * h))
    (hx : |x.im| < 1) (hsm : (s + h * (1 + ‖Complex.tanh u‖)) * C ≤ 1 / 2) :
    ‖s3_mE c ω u x‖ ≤ ‖s3_slowS c x‖ + 2 * |ω.1| * (s + h) * C
      + (h * (1 + ‖Complex.tanh u‖) * C) ^ 2 := by
  obtain ⟨S₁, S₁', HM⟩ := H.modes
  obtain ⟨S, hS0, hSs, hSn, hW, hWf, hT⟩ := H.bound
  have hψ := Two.psi0_ne_zero_Drho hκh.le hu
  have hP : psi0 u ^ 2 ≠ 0 := pow_ne_zero 2 hψ
  obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 u‖ ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    have := norm_pos_iff.mpr hψ
    positivity
  have hPn : ‖psi0 u ^ 2‖ = p := by rw [hp, norm_pow]
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + ‖Complex.tanh u‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have hα := s3_mem_zero one_pos hx
  rw [← ht] at hsm ⊢
  have hW1 : ∀ k, ‖Two.WT c ω k u * Two.eK k (x, 0)‖
      ≤ p * (s + h * t) * (Two.wtS 2 k * S k) := fun k => by
    refine s3_term_le ?_ (s3_norm_eK_le hα k)
    rw [hp, ht]
    exact hW k u hu
  have hT1 : ∀ k : ℤ × ℤ, ‖k.1 * Two.T1T c ω k u * Two.eK k (x, 0)‖
      ≤ p * (s + h) * (Two.wtS 2 k * S k) := fun k => by
    have h1 := hT k u hu
    rw [← hp] at h1
    have h2 : ‖(k.1 : ℂ)‖ * ‖Two.eK k (x, 0)‖ ≤ Two.wtS 2 k := by
      rw [Complex.norm_intCast]
      exact (mul_le_mul_of_nonneg_left (Two.norm_eK_le hα k) (abs_nonneg _)).trans
        (s3_abs_mul_wtS_le k)
    rw [norm_mul, norm_mul]
    calc ‖(k.1 : ℂ)‖ * ‖Two.T1T c ω k u‖ * ‖Two.eK k (x, 0)‖
        = ‖Two.T1T c ω k u‖ * (‖(k.1 : ℂ)‖ * ‖Two.eK k (x, 0)‖) := by ring
      _ ≤ p * (s + h) * S k * Two.wtS 2 k :=
          mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1)
      _ = _ := by ring
  have hc1 : Summable fun k => ‖c k * Two.eK k (x, 0)‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hc
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (s3_norm_eK_le hα k) (norm_nonneg _)
  have hB1 : 0 ≤ p * (s + h * t) := by positivity
  have hB2 : 0 ≤ p * (s + h) := by positivity
  obtain ⟨hWs, -, -⟩ := s3_series hSs hSn hB1 hW1
  obtain ⟨hTs, -, -⟩ := s3_series hSs hSn hB2 hT1
  obtain ⟨R, hR, heq⟩ := s3_mean_eq (W := fun k => Two.WT c ω k u) (T := fun k => Two.T1T c ω k u)
    (c := c) (e := fun k => Two.eK k (x, 0)) (P := psi0 u ^ 2) (ω := ω)
    (fun k l => by rw [← Two.eK_add, add_sub_cancel]) (fun k => HM.eq k u hu) hWs hTs hc1
  -- the bounds of the four terms
  have hC0 : 0 ≤ C := (Two.nrmS_nonneg hS0).trans hSn
  have hm : ‖∑' k : ℤ × ℤ, (if k.2 = 0 then Two.WT c ω k u * Two.eK k (x, 0) else 0)‖
      ≤ p * (s + h * t) * C := by
    refine (s3_series hSs hSn hB1 fun k => ?_).2.2
    split_ifs
    · exact hW1 k
    · rw [norm_zero]
      exact mul_nonneg hB1 (mul_nonneg (Two.wtS_pos 2 k).le (hS0 k))
  have hT2 : ‖∑' k : ℤ × ℤ, (if k.2 = 0 then k.1 * Two.T1T c ω k u * Two.eK k (x, 0) else 0)‖
      ≤ p * (s + h) * C := by
    refine (s3_series hSs hSn hB2 fun k => ?_).2.2
    split_ifs
    · exact hT1 k
    · rw [norm_zero]
      exact mul_nonneg hB2 (mul_nonneg (Two.wtS_pos 2 k).le (hS0 k))
  have hB3 : 0 ≤ p * (h * t) := by positivity
  have hR2 : ∑' k : ℤ × ℤ, (if k.2 = 0 then 0 else ‖Two.WT c ω k u * Two.eK k (x, 0)‖)
      ≤ p * (h * t) * C := by
    have h1 : ∀ k : ℤ × ℤ, ‖(if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k (x, 0) : ℂ)‖
        ≤ p * (h * t) * (Two.wtS 2 k * S k) := fun k => by
      split_ifs with hk
      · rw [norm_zero]
        exact mul_nonneg hB3 (mul_nonneg (Two.wtS_pos 2 k).le (hS0 k))
      · refine s3_term_le ?_ (s3_norm_eK_le hα k)
        refine (hWf k hk u hu).trans (le_of_eq ?_)
        rw [hp, ht]
        unfold mWeight
        ring
    refine le_trans (le_of_eq (tsum_congr fun k => ?_)) (s3_series hSs hSn hB3 h1).2.1
    split_ifs
    · exact norm_zero.symm
    · rfl
  have hR3 : ‖R‖ ≤ (p * (h * t) * C) ^ 2 := by
    refine hR.trans (pow_le_pow_left₀ (tsum_nonneg fun k => ?_) hR2 2)
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  -- the equation for the mean
  obtain ⟨m, hmd⟩ : ∃ m, m = ∑' k : ℤ × ℤ,
    (if k.2 = 0 then Two.WT c ω k u * Two.eK k (x, 0) else 0) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = ∑' k : ℤ × ℤ,
    (if k.2 = 0 then k.1 * Two.T1T c ω k u * Two.eK k (x, 0) else 0) := ⟨_, rfl⟩
  have hSd : ∑' k : ℤ × ℤ, (if k.2 = 0 then c k * Two.eK k (x, 0) else 0) = s3_slowS c x := rfl
  rw [← hmd, ← hTd, hSd] at heq
  rw [← hmd] at hm
  rw [← hTd] at hT2
  have hE : s3_mE c ω u x = m / psi0 u ^ 2 := by rw [hmd]; rfl
  have hEb : ‖s3_mE c ω u x‖ ≤ (s + h * t) * C := by
    rw [hE, norm_div, hPn, div_le_iff₀ hp0]
    refine hm.trans (le_of_eq ?_)
    ring
  have hE2 : s3_mE c ω u x = s3_slowS c x / 2 - I * ω.1 * (T / psi0 u ^ 2)
      - (s3_mE c ω u x ^ 2 + R / (psi0 u ^ 2) ^ 2) / 2 := by
    rw [hE]
    field_simp
    field_simp at heq
    linear_combination heq
  have b1 : ‖T / psi0 u ^ 2‖ ≤ (s + h) * C := by
    rw [norm_div, hPn, div_le_iff₀ hp0]
    refine hT2.trans (le_of_eq ?_)
    ring
  have b2 : ‖R / (psi0 u ^ 2) ^ 2‖ ≤ (h * t * C) ^ 2 := by
    rw [norm_div, norm_pow, hPn, div_le_iff₀ (by positivity)]
    refine hR3.trans (le_of_eq ?_)
    ring
  have b3 : ‖s3_mE c ω u x‖ ≤ ‖s3_slowS c x‖ / 2 + |ω.1| * ((s + h) * C) + (h * t * C) ^ 2 / 2
      + ‖s3_mE c ω u x‖ ^ 2 / 2 := by
    calc ‖s3_mE c ω u x‖ = ‖s3_slowS c x / 2 - I * ω.1 * (T / psi0 u ^ 2)
          - (s3_mE c ω u x ^ 2 + R / (psi0 u ^ 2) ^ 2) / 2‖ := by rw [← hE2]
      _ ≤ ‖s3_slowS c x / 2‖ + ‖I * ω.1 * (T / psi0 u ^ 2)‖
          + ‖(s3_mE c ω u x ^ 2 + R / (psi0 u ^ 2) ^ 2) / 2‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ ‖s3_slowS c x‖ / 2 + |ω.1| * ((s + h) * C)
          + (‖s3_mE c ω u x‖ ^ 2 + (h * t * C) ^ 2) / 2 := by
          refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
          · rw [norm_div, Complex.norm_ofNat]
          · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
          · rw [norm_div, Complex.norm_ofNat]
            refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
            rw [norm_pow]
            exact add_le_add_right b2 _
      _ = _ := by ring
  have b4 := s3_absorb (norm_nonneg _) (hEb.trans hsm) b3
  refine b4.trans ?_
  have b5 : 0 ≤ ‖s3_slowS c x‖ := norm_nonneg _
  have b6 : 0 ≤ |ω.1| * ((s + h) * C) := by positivity
  have b7 : 0 ≤ (h * t * C) ^ 2 := by positivity
  linarith

end

end Separatrix.Dynamics.Cyl
