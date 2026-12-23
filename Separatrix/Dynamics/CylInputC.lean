module

public import Separatrix.Dynamics.CylInputB
public import Separatrix.Dynamics.PaperLemma81

/-!
# S3, third part: the symmetrized field and `𝒟` of one solution

Let `F = TF c ω` be a solution with the bounds `SlowModes C κ h s ω c`, `s ≥ 0`, `0 < κh ≤ 1`.

* `s3_isSol`: `F` is a solution of (6.4) on `D_{κh} × 𝕋²₁` and `∂_u F = wF`.
* `s3_Efun_eq`: `E^u = ⟨E^u⟩ + (the oscillating part)`; `s3_oE_le`: the oscillating part is
  `≤ h(1 + |tanh u|)C`.
* `s3_Esym_le`, `s3_fcoeff_Esym`: the bound of the symmetrized field `E` and its mean in `θ`.
* `s3_DD_le`, `s3_dDD_le`: `|𝒟| ≤ 2|ψ₀|²(s + h)C`, `|∂_u 𝒟| ≤ 2|ψ₀|²(s + h(1 + |tanh u|))C`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

section

variable {C κ h s : ℝ} {ω : ℝ × ℝ} {c : ℤ × ℤ → ℂ}

/-- `𝕋²₁ ⊆ 𝕋²₂`. -/
theorem s3_strip_mono {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) : α ∈ polyStrip 2 :=
  ⟨hα.1.trans one_lt_two, hα.2.trans one_lt_two⟩

/-- **The function `TF c ω` is a solution of (6.4)** on `D_{κh} × 𝕋²₁`, and `∂_u F = wF`. -/
theorem s3_isSol (H : SlowModes C κ h s ω c) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1)
    (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) :
    ∃ B B' : ℝ, Two.IsSol (fun α => 1 + ∑' k, c k * Two.eK k α) ω (Two.Drho (κ * h)) 1 B B'
        (Two.TF c ω) ∧
      ∀ p ∈ Two.Drho (κ * h) ×ˢ polyStrip 1, dirD (1, 0, 0) (Two.TF c ω) p = Two.wF c ω p := by
  obtain ⟨S, S', HM⟩ := H.modes
  obtain ⟨M₁, -, hM⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨C₃, -, hC₃⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨h1, h2⟩ := HM.isSol (Two.isOpen_Drho _) (fun u hu => hM κ h hκh u hu)
    (fun u hu => Two.cosh_ne_zero_Drho hκh.le hu)
    (fun u hu => (le_add_of_nonneg_left zero_le_one).trans (hC₃ κ h hκh hκh1 u hu)) hc
  refine ⟨_, _, ⟨h1.analytic.mono (prod_mono subset_rfl fun α hα => s3_strip_mono hα),
    fun p hp => h1.hj p ⟨hp.1, s3_strip_mono hp.2⟩,
    fun p hp => h1.bound_w p ⟨hp.1, s3_strip_mono hp.2⟩,
    fun p hp => h1.bound_T p ⟨hp.1, s3_strip_mono hp.2⟩⟩,
    fun p hp => h2 p ⟨hp.1, s3_strip_mono hp.2⟩⟩

/-! ## The two parts of `E^u` -/

/-- The series of the modes of `W` at one point. -/
theorem s3_W_series (H : SlowModes C κ h s ω c) (hh : 0 < h) (hs : 0 ≤ s) {u : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    (Summable fun k => ‖Two.WT c ω k u * Two.eK k α‖) ∧
      ‖∑' k, Two.WT c ω k u * Two.eK k α‖
        ≤ ‖psi0 u‖ ^ 2 * (s + h * (1 + ‖Complex.tanh u‖)) * C := by
  obtain ⟨S, hS0, hSs, hSn, hW, -, -⟩ := H.bound
  obtain ⟨h1, -, h2⟩ := s3_series hSs hSn (by positivity) fun k =>
    s3_term_le (hW k u hu) (s3_norm_eK_le hα k)
  exact ⟨h1, h2⟩

/-- The series of the fast modes of `W` at one point. -/
theorem s3_fast_series (H : SlowModes C κ h s ω c) (hh : 0 < h) {u : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    (Summable fun k : ℤ × ℤ => ‖if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k α‖) ∧
      ‖∑' k : ℤ × ℤ, if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k α‖
        ≤ ‖psi0 u‖ ^ 2 * (h * (1 + ‖Complex.tanh u‖)) * C := by
  obtain ⟨S, hS0, hSs, hSn, -, hWf, -⟩ := H.bound
  have hB : 0 ≤ ‖psi0 u‖ ^ 2 * (h * (1 + ‖Complex.tanh u‖)) := by positivity
  obtain ⟨h1, -, h2⟩ := s3_series hSs hSn hB
    (a := fun k : ℤ × ℤ => if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k α) fun k => by
      split_ifs with hk
      · rw [norm_zero]
        exact mul_nonneg hB (mul_nonneg (Two.wtS_pos 2 k).le (hS0 k))
      · refine s3_term_le ((hWf k hk u hu).trans (le_of_eq ?_)) (s3_norm_eK_le hα k)
        unfold mWeight
        ring
  exact ⟨h1, h2⟩

/-- `|E^u - ⟨E^u⟩| ≤ h(1 + |tanh u|)C`. -/
theorem s3_oE_le (H : SlowModes C κ h s ω c) (hh : 0 < h) (hκh : 0 < κ * h) {u x θ : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hα : (x, θ) ∈ polyStrip 1) :
    ‖s3_oE c ω u x θ‖ ≤ h * (1 + ‖Complex.tanh u‖) * C := by
  have hψ := norm_pos_iff.mpr (Two.psi0_ne_zero_Drho hκh.le hu)
  unfold s3_oE
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  refine (s3_fast_series H hh hu hα).2.trans (le_of_eq ?_)
  ring

/-- `Σ_k W_k e^{ik·α}/ψ₀² = ⟨E^u⟩ + (the oscillating part)`. -/
theorem s3_sum_split (H : SlowModes C κ h s ω c) (hh : 0 < h) (hs : 0 ≤ s) {u x θ : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hα : (x, θ) ∈ polyStrip 1) :
    (∑' k, Two.WT c ω k u * Two.eK k (x, θ)) / psi0 u ^ 2 = s3_mE c ω u x + s3_oE c ω u x θ := by
  have h1 := (s3_W_series H hh hs hu hα).1.of_norm
  have h2 := (s3_fast_series H hh hu hα).1.of_norm
  have h3 := h1.sub h2
  have h4 : ∑' k : ℤ × ℤ, (if k.2 = 0 then Two.WT c ω k u * Two.eK k (x, 0) else 0)
      = ∑' k, Two.WT c ω k u * Two.eK k (x, θ)
        - ∑' k : ℤ × ℤ, if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k (x, θ) := by
    rw [← h1.tsum_sub h2]
    refine tsum_congr fun k => ?_
    split_ifs with hk
    · rw [sub_zero]
      unfold Two.eK
      simp only [hk, Int.cast_zero, zero_mul]
    · rw [sub_self]
  unfold s3_mE s3_oE
  rw [h4]
  ring

/-- **The field `E^u`** is the sum of its mean in `θ` and the oscillating part. -/
theorem s3_Efun_eq (H : SlowModes C κ h s ω c) (hh : 0 < h) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1)
    (hs : 0 ≤ s) (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {u x θ : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hα : (x, θ) ∈ polyStrip 1) :
    Two.Efun (Two.TF c ω) (u, x, θ) = s3_mE c ω u x + s3_oE c ω u x θ := by
  obtain ⟨-, -, -, h1⟩ := s3_isSol H hκh hκh1 hc
  have hψ := Two.psi0_ne_zero_Drho hκh.le hu
  rw [← s3_sum_split H hh hs hu hα]
  unfold Two.Efun
  rw [h1 _ ⟨hu, hα⟩]
  unfold Two.wF
  simp only
  field_simp
  ring

/-- **The symmetrized field** through the means and the oscillating parts. -/
theorem s3_Esym_eq (H : SlowModes C κ h s ω c) (hh : 0 < h) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1)
    (hs : 0 ≤ s) (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {u x θ : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hu' : -u ∈ Two.Drho (κ * h)) (hα : (x, θ) ∈ polyStrip 1) :
    Esym (Two.TF c ω) (u, x, θ)
      = (s3_mE c ω u x + s3_oE c ω u x θ
          + (s3_mE c ω (-u) (-x) + s3_oE c ω (-u) (-x) (-θ))) / 2 := by
  unfold Esym
  simp only [Prod.neg_mk]
  rw [s3_Efun_eq H hh hκh hκh1 hs hc hu hα,
    s3_Efun_eq H hh hκh hκh1 hs hc hu' (Two.neg_mem_polyStrip hα)]

/-! ## The mean of the symmetrized field -/

/-- `θ ↦ s3_oE(u, x, ±θ)` is continuous on the real line and has zero mean. -/
theorem s3_fcoeff_oE (H : SlowModes C κ h s ω c) (hh : 0 < h) {u x : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hx : |x.im| < 1) (e : ℤ) (he : e ≠ 0) :
    (Continuous fun θ : ℝ => s3_oE c ω u x (e * (θ : ℂ))) ∧
      fcoeff (fun θ => s3_oE c ω u x (e * θ)) 0 = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ → ℂ, a = fun k => (psi0 u ^ 2)⁻¹ *
    if k.2 = 0 then 0 else Two.WT c ω k u * Two.eK k (x, 0) := ⟨_, rfl⟩
  have has : Summable fun k => ‖a k‖ := by
    have h1 := (s3_fast_series H hh hu (s3_mem_zero one_pos hx)).1.mul_left ‖(psi0 u ^ 2)⁻¹‖
    refine h1.congr fun k => ?_
    rw [ha, norm_mul]
  have h2 : ∀ θ : ℂ, s3_oE c ω u x (e * θ) = ∑' k, a k * cexp (I * ((e * k.2 : ℤ) : ℂ) * θ) := by
    intro θ
    unfold s3_oE
    rw [div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [ha]
    simp only
    split_ifs
    · ring
    · have h3 : Two.eK k (x, e * θ) = Two.eK k (x, 0) * cexp (I * ((e * k.2 : ℤ) : ℂ) * θ) := by
        unfold Two.eK
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h3]
      ring
  constructor
  · simp only [h2]
    refine continuous_tsum (fun k => by fun_prop) has fun k θ => ?_
    have h3 : I * ((e * k.2 : ℤ) : ℂ) * (θ : ℂ) = (((e * k.2 : ℤ) * θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_mul, h3, Complex.norm_exp_ofReal_mul_I, mul_one]
  · simp only [h2]
    rw [s3_fcoeff_tsum has fun k => e * k.2]
    have h4 : ∀ k : ℤ × ℤ, (if e * k.2 = 0 then a k else 0) = 0 := fun k => by
      split_ifs with hk
      · have hk2 : k.2 = 0 := (mul_eq_zero.mp hk).resolve_left he
        rw [ha]
        simp only [hk2, ite_true, mul_zero]
      · rfl
    simp only [h4, tsum_zero]

/-- **The mean of the symmetrized field**: `⟨E⟩ = ½(⟨E^u⟩(u, x) + ⟨E^u⟩(-u, -x))`. -/
theorem s3_fcoeff_Esym (H : SlowModes C κ h s ω c) (hh : 0 < h) (hκh : 0 < κ * h)
    (hκh1 : κ * h ≤ 1) (hs : 0 ≤ s) (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {u x : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hu' : -u ∈ Two.Drho (κ * h)) (hx : |x.im| < 1) :
    fcoeff (fun θ => Esym (Two.TF c ω) (u, x, θ)) 0
      = (s3_mE c ω u x + s3_mE c ω (-u) (-x)) / 2 := by
  have hx' : |(-x).im| < 1 := by rwa [Complex.neg_im, abs_neg]
  obtain ⟨a1, a2⟩ := s3_fcoeff_oE H hh hu hx 1 one_ne_zero
  obtain ⟨b1, b2⟩ := s3_fcoeff_oE H hh hu' hx' (-1) (by decide)
  have h1 : ∀ θ : ℝ, Esym (Two.TF c ω) (u, x, θ)
      = 2⁻¹ * (s3_oE c ω u x (((1 : ℤ) : ℂ) * θ) + s3_oE c ω (-u) (-x) (((-1 : ℤ) : ℂ) * θ))
        + (s3_mE c ω u x + s3_mE c ω (-u) (-x)) / 2 := fun θ => by
    rw [s3_Esym_eq H hh hκh hκh1 hs hc hu hu' ⟨hx, by simp⟩]
    push_cast
    rw [one_mul, neg_one_mul]
    ring
  have h2 : fcoeff (fun _ : ℂ => (s3_mE c ω u x + s3_mE c ω (-u) (-x)) / 2) 0
      = (s3_mE c ω u x + s3_mE c ω (-u) (-x)) / 2 := by
    have hpi : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    unfold fcoeff
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, real_smul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [fcoeff_congr_real (F := fun θ => Esym (Two.TF c ω) (u, x, θ))
    (G := fun θ => 2⁻¹ * (s3_oE c ω u x (((1 : ℤ) : ℂ) * θ)
        + s3_oE c ω (-u) (-x) (((-1 : ℤ) : ℂ) * θ))
        + (s3_mE c ω u x + s3_mE c ω (-u) (-x)) / 2) h1 0,
    fcoeff_add (F := fun θ => 2⁻¹ * (s3_oE c ω u x (((1 : ℤ) : ℂ) * θ)
      + s3_oE c ω (-u) (-x) (((-1 : ℤ) : ℂ) * θ))) (continuous_const.mul (a1.add b1))
      continuous_const, h2, fcoeff_const_mul,
    fcoeff_add (F := fun θ => s3_oE c ω u x (((1 : ℤ) : ℂ) * θ)) a1 b1, a2, b2]
  ring

/-! ## The function `𝒟` -/

/-- The series of the modes `T₁,k` at one point. -/
theorem s3_T_series (H : SlowModes C κ h s ω c) (hh : 0 < h) (hs : 0 ≤ s) {u : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    ‖∑' k, Two.T1T c ω k u * Two.eK k α‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * C := by
  obtain ⟨S, hS0, hSs, hSn, -, -, hT⟩ := H.bound
  exact (s3_series hSs hSn (by positivity) fun k =>
    s3_term_le (hT k u hu) (s3_norm_eK_le hα k)).2.2

/-- **The bound of `𝒟`**: `|𝒟| ≤ 2|ψ₀|²(s + h)C`. -/
theorem s3_DD_le (H : SlowModes C κ h s ω c) (hh : 0 < h) (hs : 0 ≤ s) {u x θ : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hu' : -u ∈ Two.Drho (κ * h)) (hα : (x, θ) ∈ polyStrip 1) :
    ‖DD (Two.TF c ω) (u, x, θ)‖ ≤ 2 * (‖psi0 u‖ ^ 2 * (s + h) * C) := by
  have h1 := s3_T_series H hh hs hu hα
  have h2 := s3_T_series H hh hs hu' (Two.neg_mem_polyStrip hα)
  rw [psi0_neg] at h2
  have e : DD (Two.TF c ω) (u, x, θ) = ∑' k, Two.T1T c ω k u * Two.eK k (x, θ)
      + ∑' k, Two.T1T c ω k (-u) * Two.eK k (-(x, θ)) := by
    unfold DD Two.TF
    simp only [Prod.neg_mk, Complex.tanh_neg]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **The bound of `∂_u 𝒟`**: `|∂_u 𝒟| ≤ 2|ψ₀|²(s + h(1 + |tanh u|))C`. -/
theorem s3_dDD_le (H : SlowModes C κ h s ω c) (hh : 0 < h) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1)
    (hs : 0 ≤ s) (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {u x θ : ℂ}
    (hu : u ∈ Two.Drho (κ * h)) (hu' : -u ∈ Two.Drho (κ * h)) (hα : (x, θ) ∈ polyStrip 1) :
    ‖dirD (1, 0, 0) (DD (Two.TF c ω)) (u, x, θ)‖
      ≤ 2 * (‖psi0 u‖ ^ 2 * (s + h * (1 + ‖Complex.tanh u‖)) * C) := by
  obtain ⟨B, B', hF, hw⟩ := s3_isSol H hκh hκh1 hc
  have hp : (u, x, θ) ∈ Two.Drho (κ * h) ×ˢ polyStrip 1 := ⟨hu, hα⟩
  have hm : -(u, x, θ) ∈ Two.Drho (κ * h) ×ˢ polyStrip 1 := ⟨hu', Two.neg_mem_polyStrip hα⟩
  have h1 := (hF.analytic _ hp).differentiableAt
  have h2 := (hF.analytic _ hm).differentiableAt
  have h3 : HasFDerivAt (fun p : ℂ × ℂ × ℂ => Two.TF c ω (-p))
      (-fderiv ℂ (Two.TF c ω) (-(u, x, θ))) (u, x, θ) := by
    have h4 := HasFDerivAt.comp (g := Two.TF c ω) (f := fun p : ℂ × ℂ × ℂ => -p) (u, x, θ)
      h2.hasFDerivAt (hasFDerivAt_id (𝕜 := ℂ) (u, x, θ)).neg
    refine h4.congr_fderiv ?_
    ext <;> simp
  have e : dirD (1, 0, 0) (DD (Two.TF c ω)) (u, x, θ)
      = ∑' k, Two.WT c ω k u * Two.eK k (x, θ)
        - ∑' k, Two.WT c ω k (-u) * Two.eK k (-(x, θ)) := by
    have h4 : dirD (1, 0, 0) (DD (Two.TF c ω)) (u, x, θ)
        = dirD (1, 0, 0) (Two.TF c ω) (u, x, θ) - dirD (1, 0, 0) (Two.TF c ω) (-(u, x, θ)) := by
      unfold dirD DD
      rw [fderiv_fun_add h1 h3.differentiableAt, h3.fderiv]
      simp only [add_apply, neg_apply]
      ring
    rw [h4, hw _ hp, hw _ hm]
    unfold Two.wF
    simp only [Prod.fst_neg, Prod.snd_neg, psi0_neg]
    ring
  have h5 := (s3_W_series H hh hs hu hα).2
  have h6 := (s3_W_series H hh hs hu' (Two.neg_mem_polyStrip hα)).2
  rw [psi0_neg, Complex.tanh_neg, norm_neg] at h6
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

end

end Separatrix.Dynamics.Cyl
