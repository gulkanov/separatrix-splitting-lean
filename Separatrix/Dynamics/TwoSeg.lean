module

public import Separatrix.Dynamics.TwoSym
public import Separatrix.Dynamics.TwoDet
public import Separatrix.Dynamics.Reversibility
public import Separatrix.Dynamics.Lemma81Straight

/-!
# The solution with the weak term on the segment `u = iy`

The problem with the weak term. The hypotheses of `det_of_transport` (Lemma 7.3) for
`𝒟(u, α) = T(u, α) + T(-u, -α) = T^u - T^s` and `1 + E = (p^u + p^s)/(2ψ₀)`, where `T` is the
solution of `Dynamics/TwoSol.lean`.

* `one_add_tanh_iy_le`, `norm_psi0_iy_le`, `mWeight_iy_le`, `mWeight_neg`: the weight on the
  segment: `1 + |tanh(iy)| ≤ 2a/δ`, `m(iy) ≤ 8a³/δ³`.
* `eMode`: the Fourier modes of `E`; `tsum_eMode`: `1 + Σ_k E_k(u) e^{ik·α} = (∂_u T(u, α) +
  ∂_u T(-u, -α))/(2ψ₀²)`; `norm_eMode_le`, `continuous_eMode_seg`.
* `norm_eMode_zero_le`: the mean `|⟨E⟩| ≤ 2a² ‖S‖² /δ²` for a profile with zero mean.
* `Dsym`, `transport_seg`: **the transport equation (6.5) on the segment** from the
  Hamilton–Jacobi equation for `T(u, α)` and `T(-u, -α)`.
* `seg_growth`, `norm_Dsym_seg_le`: `|𝒟(iy, α)| ≤ C/δ(y)` (Lemma 6.1, item 1).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The weight on the segment -/

theorem aSing_eq : aSing = π / 2 := rfl

/-- `1/cos y ≤ a/δ(y)` (Jordan's inequality). -/
theorem inv_cos_le {y : ℝ} (hy : |y| < aSing) :
    0 < Real.cos y ∧ (Real.cos y)⁻¹ ≤ aSing / dlt aSing y := by
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  have h1 : Real.cos y = Real.sin (dlt aSing y) := by
    unfold dlt
    rw [aSing_eq, Real.sin_pi_div_two_sub, Real.cos_abs]
  have h2 : 2 / π * dlt aSing y ≤ Real.sin (dlt aSing y) := by
    refine Real.mul_le_sin hδ.le ?_
    unfold dlt
    rw [aSing_eq]
    linarith [abs_nonneg y]
  have h3 : 2 / π * dlt aSing y = dlt aSing y / aSing := by
    rw [aSing_eq]
    field_simp
  rw [h3] at h2
  have h4 : 0 < dlt aSing y / aSing := div_pos hδ aSing_pos
  refine ⟨by rw [h1]; linarith, ?_⟩
  rw [h1]
  calc (Real.sin (dlt aSing y))⁻¹ ≤ (dlt aSing y / aSing)⁻¹ := inv_anti₀ h4 h2
    _ = aSing / dlt aSing y := inv_div _ _

theorem one_le_a_div_dlt {y : ℝ} (hy : |y| < aSing) : 1 ≤ aSing / dlt aSing y := by
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  rw [one_le_div hδ]
  unfold dlt
  linarith [abs_nonneg y]

theorem one_add_tanh_iy_le {y : ℝ} (hy : |y| < aSing) :
    1 + ‖Complex.tanh ((y : ℂ) * I)‖ ≤ 2 * aSing / dlt aSing y := by
  obtain ⟨h0, h1⟩ := inv_cos_le hy
  have h2 : ‖Complex.tanh ((y : ℂ) * I)‖ ≤ (Real.cos y)⁻¹ := by
    rw [Complex.tanh_mul_I, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_tan,
      Complex.norm_real, Real.norm_eq_abs, Real.tan_eq_sin_div_cos, abs_div, abs_of_pos h0,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h0.le) (Real.abs_sin_le_one y)
  have h3 := one_le_a_div_dlt hy
  have e : 2 * aSing / dlt aSing y = aSing / dlt aSing y + aSing / dlt aSing y := by ring
  rw [e]
  linarith

theorem mWeight_iy_le {y : ℝ} (hy : |y| < aSing) :
    mWeight ((y : ℂ) * I) ≤ 8 * aSing ^ 3 / dlt aSing y ^ 3 := by
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  have h1 := one_add_tanh_iy_le hy
  have h2 : ‖psi0 ((y : ℂ) * I)‖ ≤ 2 * aSing / dlt aSing y := by
    have := norm_psi0_iy_le hy
    rwa [show 2 * aSing = π by rw [aSing_eq]; ring]
  have ha := aSing_pos
  unfold mWeight
  calc ‖psi0 ((y : ℂ) * I)‖ ^ 2 * (1 + ‖Complex.tanh ((y : ℂ) * I)‖)
      ≤ (2 * aSing / dlt aSing y) ^ 2 * (2 * aSing / dlt aSing y) := by gcongr
    _ = 8 * aSing ^ 3 / dlt aSing y ^ 3 := by field_simp; ring

theorem mWeight_neg (u : ℂ) : mWeight (-u) = mWeight u := by
  unfold mWeight
  rw [psi0_neg, Complex.tanh_neg, norm_neg]

theorem psi0_iy_ne_zero {y : ℝ} (hy : |y| < aSing) : psi0 ((y : ℂ) * I) ≠ 0 := by
  rw [psi0, Complex.cosh_mul_I]
  refine div_ne_zero two_ne_zero ?_
  rw [← Complex.ofReal_cos]
  exact Complex.ofReal_ne_zero.mpr (inv_cos_le hy).1.ne'

/-- `m(iy)/|2ψ₀²| ≤ a/δ(y)`. -/
theorem mWeight_div_iy_le {y : ℝ} (hy : |y| < aSing) :
    mWeight ((y : ℂ) * I) / ‖2 * psi0 ((y : ℂ) * I) ^ 2‖ ≤ aSing / dlt aSing y := by
  have h1 := one_add_tanh_iy_le hy
  have hψ : 0 < ‖psi0 ((y : ℂ) * I)‖ ^ 2 := by
    have := norm_pos_iff.mpr (psi0_iy_ne_zero hy)
    positivity
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  unfold mWeight
  rw [div_le_iff₀ (by positivity)]
  calc ‖psi0 ((y : ℂ) * I)‖ ^ 2 * (1 + ‖Complex.tanh ((y : ℂ) * I)‖)
      ≤ ‖psi0 ((y : ℂ) * I)‖ ^ 2 * (2 * aSing / dlt aSing y) := by gcongr
    _ = aSing / dlt aSing y * (2 * ‖psi0 ((y : ℂ) * I)‖ ^ 2) := by ring

/-- `-iy` in place of `iy`. -/
theorem neg_iy (y : ℝ) : -((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by
  push_cast
  ring

/-- **The growth along the segment**: if `W(0) = 0` and `|W'(v)| ≤ A/(a - |v|)²` for `|v| ≤ Y < a`,
then `|W(y)| ≤ A/(a - |y|)` for `|y| ≤ Y` (compare `zero_mode_bound`). -/
theorem seg_growth {W W' : ℝ → ℂ} {a A Y : ℝ} (hY : Y < a) (hA : 0 ≤ A) (hW0 : W 0 = 0)
    (hd : ∀ v, |v| ≤ Y → HasDerivAt W (W' v) v)
    (hb : ∀ v, |v| ≤ Y → ‖W' v‖ ≤ A / (a - |v|) ^ 2) {y : ℝ} (hy : |y| ≤ Y) :
    ‖W y‖ ≤ A / (a - |y|) := by
  have key : ∀ (V V' : ℝ → ℂ), V 0 = 0 → (∀ v, |v| ≤ Y → HasDerivAt V (V' v) v) →
      (∀ v, |v| ≤ Y → ‖V' v‖ ≤ A / (a - |v|) ^ 2) → ∀ y, 0 ≤ y → y ≤ Y → ‖V y‖ ≤ A / (a - y) := by
    intro V V' hV0 hVd hVb y hy0 hyY
    have ha : 0 < a := by linarith
    have hlt : ∀ v ∈ Icc 0 y, |v| ≤ Y := fun v hv => by
      rw [abs_of_nonneg hv.1]
      exact hv.2.trans hyY
    have hne : ∀ v ∈ Icc 0 y, a - v ≠ 0 := fun v hv => by
      have := hv.2
      linarith
    have hB' : ∀ v ∈ Icc 0 y, HasDerivAt (fun v => A / (a - v) - A / a) (A / (a - v) ^ 2) v :=
      fun v hv => by
      have h1 : HasDerivAt (fun v : ℝ => a - v) (-1) v := (hasDerivAt_id v).const_sub a
      have h2 := (hasDerivAt_const v A).div h1 (hne v hv)
      refine (h2.sub_const (A / a)).congr_deriv ?_
      field_simp
      ring
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := y)
      (f := V) (f' := V') (B := fun v => A / (a - v) - A / a) (B' := fun v => A / (a - v) ^ 2)
      (fun v hv => (hVd v (hlt v hv)).continuousAt.continuousWithinAt)
      (fun v hv => (hVd v (hlt v (Ico_subset_Icc_self hv))).hasDerivWithinAt)
      (by simp [hV0])
      (fun v hv => (hB' v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hB' v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
      (fun v hv => by
        have hv' := Ico_subset_Icc_self hv
        have := hVb v (hlt v hv')
        rwa [abs_of_nonneg hv'.1] at this)
      ⟨hy0, le_refl y⟩
    calc ‖V y‖ ≤ A / (a - y) - A / a := h
      _ ≤ A / (a - y) := by
          have : 0 ≤ A / a := div_nonneg hA ha.le
          linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact key W W' hW0 hd hb y hy0 hy
  · rw [abs_of_neg hy0] at hy ⊢
    have h := key (fun v => W (-v)) (fun v => -W' (-v)) (by simpa using hW0) (fun v hv => by
        have h1 := (hd (-v) (by rwa [abs_neg])).scomp v (hasDerivAt_neg v)
        refine h1.congr_deriv ?_
        simp) (fun v hv => by
        have h1 := hb (-v) (by rwa [abs_neg])
        rwa [abs_neg, ← norm_neg] at h1) (-y) (by linarith) hy
    simpa using h

namespace Two

/-! ## The Fourier modes of `E` -/

/-- The Fourier modes of `E = (∂_u T(u, α) + ∂_u T(-u, -α))/(2ψ₀²) - 1`. -/
def eMode (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  (WT c ω k u + WT c ω (-k) (-u)) / (2 * psi0 u ^ 2)

theorem eK_neg (k : ℤ × ℤ) (α : ℂ × ℂ) : eK (-k) (-α) = eK k α := by
  unfold eK
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

theorem neg_mem_polyStrip {σ : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) : -α ∈ polyStrip σ := by
  refine ⟨?_, ?_⟩
  · rw [Prod.fst_neg, Complex.neg_im, abs_neg]
    exact hα.1
  · rw [Prod.snd_neg, Complex.neg_im, abs_neg]
    exact hα.2

section

variable {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ : ℝ} {S S' : ℤ × ℤ → ℝ}

/-- **The sum of the modes of `E`**. -/
theorem tsum_eMode (H : Modes c ω D σ S S') {u : ℂ} (hu : u ∈ D) (hu' : -u ∈ D)
    (hψ : psi0 u ≠ 0) {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) :
    1 + ∑' k, eMode c ω k u * eK k α
      = (wF c ω (u, α) + wF c ω (-u, -α)) / (2 * psi0 u ^ 2) := by
  have h1 := (summable_modes H.Ss H.bW hu hα).1.of_norm
  have h2 := (summable_modes H.Ss H.bW hu' (neg_mem_polyStrip hα)).1.of_norm
  have h3 : ∑' k, WT c ω (-k) (-u) * eK k α = ∑' k, WT c ω k (-u) * eK k (-α) := by
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (fun k => WT c ω k (-u) * eK k (-α))]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, eK_neg]
  have h2' : Summable fun k => WT c ω (-k) (-u) * eK k α := by
    refine ((Equiv.neg (ℤ × ℤ)).summable_iff.mpr h2).congr fun k => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, eK_neg]
  have h4 : ∑' k, eMode c ω k u * eK k α
      = (∑' k, WT c ω k u * eK k α + ∑' k, WT c ω k (-u) * eK k (-α)) * (2 * psi0 u ^ 2)⁻¹ := by
    rw [← h3, ← h1.tsum_add h2', ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    unfold eMode
    rw [div_eq_mul_inv]
    ring
  rw [h4]
  unfold wF
  simp only
  rw [psi0_neg]
  field_simp
  ring

/-- `|E_k(iy)| ≤ (a/δ(y)) (S_k + S_{-k})`. -/
theorem norm_eMode_le {W : ℤ × ℤ → ℂ → ℂ} (hb : ∀ k, ∀ u ∈ D, ‖W k u‖ ≤ mWeight u * S k)
    (k : ℤ × ℤ) {y : ℝ} (hy : |y| < aSing) (hu : (y : ℂ) * I ∈ D) (hu' : -((y : ℂ) * I) ∈ D) :
    ‖(W k ((y : ℂ) * I) + W (-k) (-((y : ℂ) * I))) / (2 * psi0 ((y : ℂ) * I) ^ 2)‖
      ≤ aSing / dlt aSing y * (S k + S (-k)) := by
  have h1 := hb k _ hu
  have h2 := hb (-k) _ hu'
  rw [mWeight_neg] at h2
  have h3 := mWeight_div_iy_le hy
  have hS : 0 ≤ S k + S (-k) := by
    have h4 : 0 < mWeight ((y : ℂ) * I) := by
      have := norm_pos_iff.mpr (psi0_iy_ne_zero hy)
      unfold mWeight
      positivity
    have h5 := (norm_nonneg _).trans h1
    have h6 := (norm_nonneg _).trans h2
    have h7 : 0 ≤ mWeight ((y : ℂ) * I) * (S k + S (-k)) := by linarith
    exact nonneg_of_mul_nonneg_right h7 h4
  have h0 : 0 < ‖2 * psi0 ((y : ℂ) * I) ^ 2‖ := norm_pos_iff.mpr
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (psi0_iy_ne_zero hy)))
  rw [norm_div]
  calc ‖W k ((y : ℂ) * I) + W (-k) (-((y : ℂ) * I))‖ / ‖2 * psi0 ((y : ℂ) * I) ^ 2‖
      ≤ (mWeight ((y : ℂ) * I) * S k + mWeight ((y : ℂ) * I) * S (-k))
          / ‖2 * psi0 ((y : ℂ) * I) ^ 2‖ := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = mWeight ((y : ℂ) * I) / ‖2 * psi0 ((y : ℂ) * I) ^ 2‖ * (S k + S (-k)) := by ring
    _ ≤ aSing / dlt aSing y * (S k + S (-k)) := mul_le_mul_of_nonneg_right h3 hS

/-- The modes of `E` are continuous along the segment (clamped). -/
theorem continuous_eMode_seg {yS : ℝ} (hyS : 0 ≤ yS) (hyS' : yS < aSing)
    (hseg : ∀ y : ℝ, |y| ≤ yS → (y : ℂ) * I ∈ D) (hWd : ∀ k, DifferentiableOn ℂ (WT c ω k) D)
    (k : ℤ × ℤ) :
    Continuous fun y : ℝ => eMode c ω k ((clampY yS y : ℂ) * I) := by
  have hmem : ∀ y : ℝ, |clampY yS y| ≤ yS := fun y => abs_clampY_le hyS
  have h1 : Continuous fun y : ℝ => ((clampY yS y : ℝ) : ℂ) * I :=
    (Complex.continuous_ofReal.comp (continuous_clampY yS)).mul continuous_const
  have h2 : Continuous fun y : ℝ => WT c ω k (((clampY yS y : ℝ) : ℂ) * I) :=
    (hWd k).continuousOn.comp_continuous h1 fun y => hseg _ (hmem y)
  have h3 : Continuous fun y : ℝ => WT c ω (-k) (-(((clampY yS y : ℝ) : ℂ) * I)) :=
    (hWd (-k)).continuousOn.comp_continuous h1.neg fun y => by
      rw [neg_iy]
      exact hseg _ (by rw [abs_neg]; exact hmem y)
  have h4 : Continuous fun y : ℝ => 2 * psi0 (((clampY yS y : ℝ) : ℂ) * I) ^ 2 := by
    refine continuous_const.mul (Continuous.pow ?_ 2)
    have h5 : Continuous fun y : ℝ => 2 / Complex.cosh (((clampY yS y : ℝ) : ℂ) * I) := by
      refine continuous_const.div (Complex.continuous_cosh.comp h1) fun y h0 => ?_
      have := psi0_iy_ne_zero (lt_of_le_of_lt (hmem y) hyS')
      rw [psi0, h0, div_zero] at this
      exact this rfl
    exact h5
  unfold eMode
  refine (h2.add h3).div h4 fun y => ?_
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (psi0_iy_ne_zero (lt_of_le_of_lt (hmem y) hyS')))

/-- **The mean of `E`**: for a profile with `c_0 = 0`, `|E_0(iy)| ≤ 2a² ‖S‖²/δ(y)²`. -/
theorem norm_eMode_zero_le (H : Modes c ω D σ S S') (hσ : 0 ≤ σ) (hc0 : c 0 = 0) {y : ℝ}
    (hy : |y| < aSing) (hu : (y : ℂ) * I ∈ D) (hu' : -((y : ℂ) * I) ∈ D) :
    ‖eMode c ω 0 ((y : ℂ) * I)‖ ≤ 2 * aSing ^ 2 * nrmS σ S ^ 2 / dlt aSing y ^ 2 := by
  have hδ : 0 < dlt aSing y := by unfold dlt; linarith
  have ha := aSing_pos
  have hn0 : 0 ≤ nrmS σ S := nrmS_nonneg H.S0
  obtain ⟨hconv, hconvs, -⟩ := weighted_conv_le hσ H.S0 H.S0 H.Ss H.Ss
  have hsq : ∑' l, S l * S (0 - l) ≤ nrmS σ S ^ 2 := by
    have h1 := coeff_le_nrmS hσ (a := convS S S)
      (fun k => tsum_nonneg fun l => mul_nonneg (H.S0 l) (H.S0 (k - l))) hconvs 0
    have h2 := nrmS_convS_le hσ H.S0 H.S0 H.Ss H.Ss
    calc ∑' l, S l * S (0 - l) = convS S S 0 := rfl
      _ ≤ nrmS σ (convS S S) := h1
      _ ≤ nrmS σ S * nrmS σ S := h2
      _ = nrmS σ S ^ 2 := by ring
  -- `|W_0(u)| ≤ m(u)² ‖S‖²/|2ψ₀²|`
  have hW0 : ∀ u ∈ D, ‖WT c ω 0 u‖ ≤ mWeight u ^ 2 * nrmS σ S ^ 2 / ‖2 * psi0 u ^ 2‖ := by
    intro u hu
    have h1 := H.eq 0 u hu
    have hl : lamK ω 0 = 0 := by simp [lamK]
    rw [hl, hc0, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_mul, zero_div,
      zero_sub] at h1
    rw [h1, norm_neg, norm_div]
    gcongr
    calc ‖∑' l, WT c ω l u * WT c ω (0 - l) u‖ ≤ mWeight u ^ 2 * ∑' l, S l * S (0 - l) := by
          refine tsum_of_norm_bounded ((hconv 0).hasSum.mul_left _) fun l => ?_
          rw [norm_mul]
          calc ‖WT c ω l u‖ * ‖WT c ω (0 - l) u‖ ≤ (mWeight u * S l) * (mWeight u * S (0 - l)) :=
                mul_le_mul (H.bW l u hu) (H.bW (0 - l) u hu) (norm_nonneg _)
                  (mul_nonneg (mWeight_nonneg u) (H.S0 l))
            _ = mWeight u ^ 2 * (S l * S (0 - l)) := by ring
      _ ≤ mWeight u ^ 2 * nrmS σ S ^ 2 := by gcongr
  have h0 : 0 < ‖2 * psi0 ((y : ℂ) * I) ^ 2‖ := norm_pos_iff.mpr
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (psi0_iy_ne_zero hy)))
  have h1 := hW0 _ hu
  have h2 := hW0 _ hu'
  rw [mWeight_neg, psi0_neg] at h2
  obtain ⟨q, hq⟩ : ∃ q, q = ‖2 * psi0 ((y : ℂ) * I) ^ 2‖ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = mWeight ((y : ℂ) * I) := ⟨_, rfl⟩
  have h3 := mWeight_div_iy_le hy
  rw [← hq, ← hm] at h1 h2 h3
  rw [← hq] at h0
  have hm0 : 0 ≤ m := hm ▸ mWeight_nonneg _
  unfold eMode
  rw [norm_div, neg_zero, ← hq]
  calc ‖WT c ω 0 ((y : ℂ) * I) + WT c ω 0 (-((y : ℂ) * I))‖ / q
      ≤ (m ^ 2 * nrmS σ S ^ 2 / q + m ^ 2 * nrmS σ S ^ 2 / q) / q := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * nrmS σ S ^ 2 * (m / q) ^ 2 := by field_simp; ring
    _ ≤ 2 * nrmS σ S ^ 2 * (aSing / dlt aSing y) ^ 2 := by gcongr
    _ = 2 * aSing ^ 2 * nrmS σ S ^ 2 / dlt aSing y ^ 2 := by field_simp

end

/-! ## The transport equation on the segment -/

/-- `𝒟(u, α) = T(u, α) + T(-u, -α) = T^u - T^s` (formulas (6.1), (6.2)). -/
def Dsym (F : ℂ × ℂ × ℂ → ℂ) (u : ℂ) (α : ℂ × ℂ) : ℂ := F (u, α) + F (-u, -α)

/-- The map `(y, α) ↦ (iy, α)` as a real linear map. -/
def segL : ℝ × (ℂ × ℂ) →L[ℝ] ℂ × ℂ × ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ).flip I ∘L Complex.ofRealCLM ∘L
    ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))

theorem segL_apply (p : ℝ × (ℂ × ℂ)) : segL p = ((p.1 : ℂ) * I, p.2) := by
  simp [segL, mul_comm]

/-- **The transport equation (6.5) on the segment `u = iy`**, `∂_u = -i ∂_y`: for a solution `F` of
(6.4) with an even `K`, `𝒟(iy, α) = F(iy, α) + F(-iy, -α)` satisfies
`(1 + E)(-i ∂_y 𝒟) + ω · ∂_α 𝒟 = 0` with `1 + E = (∂_u F(iy, α) + ∂_u F(-iy, -α))/(2ψ₀²)`. -/
theorem transport_seg {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' : ℝ}
    {F : ℂ × ℂ × ℂ → ℂ} (hF : IsSol K ω D σ B B' F) (hK : ∀ α, K (-α) = K α) {y : ℝ}
    (hy : |y| < aSing) (hu : (y : ℂ) * I ∈ D) (hu' : -((y : ℂ) * I) ∈ D) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) :
    ∃ L : ℝ × (ℂ × ℂ) →L[ℝ] ℂ, ∃ Dα : ℂ × ℂ →L[ℂ] ℂ,
      HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => Dsym F ((p.1 : ℂ) * I) p.2) L (y, α) ∧
      HasFDerivAt (Dsym F ((y : ℂ) * I)) Dα α ∧
      L (1, 0) = I * (dirD (1, 0, 0) F ((y : ℂ) * I, α) - dirD (1, 0, 0) F (-((y : ℂ) * I), -α)) ∧
      (dirD (1, 0, 0) F ((y : ℂ) * I, α) + dirD (1, 0, 0) F (-((y : ℂ) * I), -α))
          / (2 * psi0 ((y : ℂ) * I) ^ 2) * (-I * L (1, 0))
        + Dα ((ω.1 : ℂ), (ω.2 : ℂ)) = 0 := by
  have hp : (((y : ℂ) * I, α) : ℂ × ℂ × ℂ) ∈ D ×ˢ polyStrip σ := ⟨hu, hα⟩
  have hm : ((-((y : ℂ) * I), -α) : ℂ × ℂ × ℂ) ∈ D ×ˢ polyStrip σ :=
    ⟨hu', neg_mem_polyStrip hα⟩
  have hFp := (hF.analytic _ hp).differentiableAt.hasFDerivAt
  have hFm := (hF.analytic _ hm).differentiableAt.hasFDerivAt
  obtain ⟨P, hP⟩ : ∃ P, P = fderiv ℂ F ((y : ℂ) * I, α) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℂ F (-((y : ℂ) * I), -α) := ⟨_, rfl⟩
  rw [← hP] at hFp
  rw [← hQ] at hFm
  have hseg : HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => (((p.1 : ℂ) * I, p.2) : ℂ × ℂ × ℂ)) segL
      (y, α) := by
    have h1 := segL.hasFDerivAt (x := (y, α))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => (segL_apply p).symm)
  have hL1 := (hFp.restrictScalars ℝ).comp (y, α) hseg
  have hL2 := (hFm.restrictScalars ℝ).comp (y, α) hseg.neg
  have hA1 : HasFDerivAt (fun α' : ℂ × ℂ => (((y : ℂ) * I, α') : ℂ × ℂ × ℂ))
      (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ)) α := hasFDerivAt_prodMk_right _ _
  have hA2 : HasFDerivAt (fun α' : ℂ × ℂ => ((-((y : ℂ) * I), -α') : ℂ × ℂ × ℂ))
      (-(ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ))) α := by
    have h1 : HasFDerivAt (fun α' : ℂ × ℂ => ((-((y : ℂ) * I), -α') : ℂ × ℂ × ℂ))
        ((0 : ℂ × ℂ →L[ℂ] ℂ).prod (-(ContinuousLinearMap.id ℂ (ℂ × ℂ)))) α :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id α).neg
    refine h1.congr_fderiv ?_
    ext <;> simp
  have hD1 := hFp.comp α hA1
  have hD2 := hFm.comp α hA2
  refine ⟨_, _, hL1.add hL2, hD1.add hD2, ?_, ?_⟩
  · have e1 : segL (1, 0) = (I, 0) := by rw [segL_apply]; simp
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      neg_apply, e1]
    unfold dirD
    rw [← hP, ← hQ]
    have e2 : ((I, 0) : ℂ × ℂ × ℂ) = I • ((1, 0, 0) : ℂ × ℂ × ℂ) := by ext <;> simp
    rw [map_neg, e2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · have e1 : segL (1, 0) = (I, 0) := by rw [segL_apply]; simp
    have hψ : 2 * psi0 ((y : ℂ) * I) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (psi0_iy_ne_zero hy))
    have h1 := hF.hj _ hp
    have h2 := hF.hj _ hm
    simp only at h1 h2
    rw [hK, psi0_neg] at h2
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      neg_apply, e1, ContinuousLinearMap.inr_apply]
    unfold dirD at h1 h2 ⊢
    rw [← hP] at h1 ⊢
    rw [← hQ] at h2 ⊢
    have e2 : ((I, 0) : ℂ × ℂ × ℂ) = I • ((1, 0, 0) : ℂ × ℂ × ℂ) := by ext <;> simp
    rw [map_neg, map_neg, e2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [div_eq_mul_inv] at h1 h2 ⊢
    obtain ⟨q, hq⟩ : ∃ q, q = (2 * psi0 ((y : ℂ) * I) ^ 2)⁻¹ := ⟨_, rfl⟩
    rw [← hq] at h1 h2 ⊢
    linear_combination h1 - h2 - (P (1, 0, 0) + Q (1, 0, 0)) * q * (P (1, 0, 0) - Q (1, 0, 0))
      * I_mul_I

/-- **The bound of `𝒟` on the segment** (Lemma 6.1, item 1): `|𝒟(iy, α)| ≤ 8B' + (16a³B/κ')/δ(y)`
if `δ ≥ κ'` on the segment considered. -/
theorem norm_Dsym_seg_le {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' : ℝ}
    {F : ℂ × ℂ × ℂ → ℂ} (hF : IsSol K ω D σ B B' F) (hK : ∀ α, K (-α) = K α) (hB : 0 ≤ B)
    {κ' : ℝ} (hκ' : 0 < κ') {y : ℝ} (hy : |y| < aSing)
    (hseg : ∀ v : ℝ, |v| ≤ |y| → (v : ℂ) * I ∈ D) (hδ : κ' ≤ dlt aSing y) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) :
    ‖Dsym F ((y : ℂ) * I) α‖ ≤ 8 * B' + 16 * aSing ^ 3 * B / κ' / dlt aSing y := by
  have ha := aSing_pos
  have hseg' : ∀ v : ℝ, |v| ≤ |y| → -((v : ℂ) * I) ∈ D := fun v hv => by
    rw [neg_iy]
    exact hseg _ (by rwa [abs_neg])
  have h0 : ‖Dsym F 0 α‖ ≤ 8 * B' := by
    have h0D : (0 : ℂ) ∈ D := by simpa using hseg 0 (by simp)
    have h1 := hF.bound_T (0, α) ⟨h0D, hα⟩
    have h2 := hF.bound_T (0, -α) ⟨h0D, neg_mem_polyStrip hα⟩
    simp only [Complex.tanh_zero, mul_zero, sub_zero] at h1 h2
    have h3 : mWeight 0 = 4 := by
      unfold mWeight
      rw [psi0]
      norm_num
    rw [h3] at h1 h2
    unfold Dsym
    rw [neg_zero]
    calc _ ≤ 4 * B' + 4 * B' := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 8 * B' := by ring
  -- the derivative in `y`
  have hd : ∀ v : ℝ, |v| ≤ |y| → HasDerivAt (fun v : ℝ => Dsym F ((v : ℂ) * I) α - Dsym F 0 α)
      (I * (dirD (1, 0, 0) F ((v : ℂ) * I, α) - dirD (1, 0, 0) F (-((v : ℂ) * I), -α))) v := by
    intro v hv
    obtain ⟨L, Dα, hL, -, hL1, -⟩ := transport_seg hF hK (lt_of_le_of_lt hv hy) (hseg v hv)
      (hseg' v hv) hα
    have h1 : HasDerivAt (fun v : ℝ => ((v, α) : ℝ × (ℂ × ℂ))) (1, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v α)
    have h2 := HasFDerivAt.comp_hasDerivAt_of_eq v hL h1 rfl
    rw [hL1] at h2
    exact h2.sub_const _
  have hb : ∀ v : ℝ, |v| ≤ |y| →
      ‖I * (dirD (1, 0, 0) F ((v : ℂ) * I, α) - dirD (1, 0, 0) F (-((v : ℂ) * I), -α))‖
        ≤ 16 * aSing ^ 3 * B / κ' / (aSing - |v|) ^ 2 := by
    intro v hv
    have hva : |v| < aSing := lt_of_le_of_lt hv hy
    have hδv : κ' ≤ dlt aSing v := by
      refine hδ.trans ?_
      unfold dlt
      linarith
    have hδ0 : 0 < dlt aSing v := lt_of_lt_of_le hκ' hδv
    have h1 := hF.bound_w ((v : ℂ) * I, α) ⟨hseg v hv, hα⟩
    have h2 := hF.bound_w (-((v : ℂ) * I), -α) ⟨hseg' v hv, neg_mem_polyStrip hα⟩
    simp only at h1 h2
    rw [mWeight_neg, psi0_neg] at h2
    have h3 := mWeight_iy_le hva
    rw [norm_mul, Complex.norm_I, one_mul]
    have e : dirD (1, 0, 0) F ((v : ℂ) * I, α) - dirD (1, 0, 0) F (-((v : ℂ) * I), -α)
        = (dirD (1, 0, 0) F ((v : ℂ) * I, α) - psi0 ((v : ℂ) * I) ^ 2)
          - (dirD (1, 0, 0) F (-((v : ℂ) * I), -α) - psi0 ((v : ℂ) * I) ^ 2) := by ring
    rw [e]
    calc _ ≤ mWeight ((v : ℂ) * I) * B + mWeight ((v : ℂ) * I) * B :=
          (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * B * mWeight ((v : ℂ) * I) := by ring
      _ ≤ 2 * B * (8 * aSing ^ 3 / dlt aSing v ^ 3) := by gcongr
      _ = 16 * aSing ^ 3 * B / dlt aSing v / dlt aSing v ^ 2 := by field_simp; ring
      _ ≤ 16 * aSing ^ 3 * B / κ' / dlt aSing v ^ 2 := by gcongr
      _ = _ := rfl
  have h1 := seg_growth hy (by positivity : 0 ≤ 16 * aSing ^ 3 * B / κ') (by simp) hd hb le_rfl
  calc ‖Dsym F ((y : ℂ) * I) α‖
      = ‖Dsym F 0 α + (Dsym F ((y : ℂ) * I) α - Dsym F 0 α)‖ := by congr 1; ring
    _ ≤ 8 * B' + 16 * aSing ^ 3 * B / κ' / dlt aSing y :=
        (norm_add_le _ _).trans (add_le_add h0 h1)

end Two

end Separatrix.Dynamics
