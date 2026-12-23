module

public import Separatrix.Dynamics.Lemma51Sym

/-!
# Lemma 5.1, item 2: the distance to both singularities

The paper bounds the distance from `U(t)` to "the nearer of the singularities `±ia`" by `0.49 d(t)`
and to the farther one by `(5/24) d(t)`; in the proof the nearer singularity is `ia` for `Im u₀ ≥ 0`
and `-ia` for `Im u₀ ≤ 0` (this is the form of `lemma_5_1_label_TSol`). In fact both distances are
at least `0.49 d(t)`, so the choice does not matter.

* `lemma_5_1_item2_both`: **`|u - ia| ≥ 0.49 d(t)` and `|u + ia| ≥ 0.49 d(t)`** for
  `u = u₀ + t + ξ`, `u₀ ∈ 𝒰^{1/8}_κ`, `t ≤ 0`, `|ξ| ≤ d(t)/8`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set

/-- If all points `x + ξ`, `|ξ| ≤ r`, are at a distance at least `s ≥ 0` from `p`, `r < s`, then
`|x - p| ≥ s + r`. -/
theorem dist_ge_of_forall {x p : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hrs : 0 < s)
    (h : ∀ ξ : ℂ, ‖ξ‖ ≤ r → s ≤ ‖x + ξ - p‖) : s + r ≤ ‖x - p‖ := by
  have h0 : s ≤ ‖x - p‖ := by simpa using h 0 (by simpa using hr)
  have hpos : 0 < ‖x - p‖ := hrs.trans_le h0
  have hne : (‖x - p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  -- the shift by `ξ` of length `min r |x - p|` towards `p`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min r ‖x - p‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact le_min hr hpos.le
  have h1 := h (-((m : ℂ) / ‖x - p‖ * (x - p))) (by
    rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
      Real.norm_of_nonneg hm0, div_mul_cancel₀ _ hpos.ne', hm]
    exact min_le_left _ _)
  have e : x + -((m : ℂ) / ‖x - p‖ * (x - p)) - p
      = (((‖x - p‖ - m) / ‖x - p‖ : ℝ) : ℂ) * (x - p) := by
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
    have : m ≤ ‖x - p‖ := by rw [hm]; exact min_le_right _ _
    exact div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne'] at h1
  rcases min_choice r ‖x - p‖ with h2 | h2
  · rw [hm, h2] at h1
    linarith
  · rw [hm, h2, sub_self] at h1
    linarith

/-- **Lemma 5.1, item 2, for both singularities**: for `u₀ ∈ 𝒰^{1/8}_κ`, `t ≤ 0`, `|ξ| ≤ d(t)/8`,
`d(t) = δ(u₀) + |t|`, the point `u₀ + t + ξ` is at a distance at least `0.49 d(t)` from `ia` and
from `-ia`. -/
theorem lemma_5_1_item2_both {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 < κ * h) (ht : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) :
    49 / 100 * (dltU u₀ + |t|) ≤ ‖u₀ + t + ξ - aSing * I‖ ∧
      49 / 100 * (dltU u₀ + |t|) ≤ ‖u₀ + t + ξ + aSing * I‖ := by
  have hδ : 0 < dltU u₀ := hκh.trans_le hu₀.1
  have hd : 0 < dltU u₀ + |t| := by positivity
  have ha : 0 < aSing := aSing_pos
  -- the comparison of the two distances of `u₀ + t`
  have hcmp : ∀ w : ℂ, 0 ≤ w.im → ‖w - aSing * I‖ ≤ ‖w + aSing * I‖ := by
    intro w hw
    have h1 : ‖w - aSing * I‖ ^ 2 ≤ ‖w + aSing * I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, sub_zero, add_zero]
      nlinarith
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  have him : (u₀ + (t : ℂ)).im = u₀.im := by simp
  rcases le_total 0 u₀.im with h0 | h0
  · have h1 := fun (η : ℂ) (hη : ‖η‖ ≤ (dltU u₀ + |t|) / 8) =>
      (lemma_5_1_step2 hu₀ hκh.le h0 ht hη).1
    have h2 := dist_ge_of_forall (x := u₀ + t) (p := aSing * I)
      (r := (dltU u₀ + |t|) / 8) (by positivity)
      (by positivity : 0 < 49 / 100 * (dltU u₀ + |t|)) h1
    refine ⟨h1 ξ hξ, ?_⟩
    have h3 := hcmp (u₀ + t) (by rw [him]; exact h0)
    have h4 : u₀ + (t : ℂ) + ξ + aSing * I = (u₀ + t + aSing * I) - (-ξ) := by ring
    rw [h4]
    have h5 := norm_sub_norm_le (u₀ + (t : ℂ) + aSing * I) (-ξ)
    rw [norm_neg] at h5
    linarith
  · have h1 := fun (η : ℂ) (hη : ‖η‖ ≤ (dltU u₀ + |t|) / 8) =>
      (lemma_5_1_step2_neg hu₀ hκh.le h0 ht hη).1
    have h2 := dist_ge_of_forall (x := u₀ + t) (p := -(aSing * I))
      (r := (dltU u₀ + |t|) / 8) (by positivity)
      (by positivity : 0 < 49 / 100 * (dltU u₀ + |t|))
      (fun η hη => by rw [sub_neg_eq_add]; exact h1 η hη)
    refine ⟨?_, h1 ξ hξ⟩
    have h3 := hcmp (-(u₀ + t)) (by rw [Complex.neg_im, him]; linarith)
    have e1 : ‖-(u₀ + (t : ℂ)) - aSing * I‖ = ‖u₀ + (t : ℂ) - -(aSing * I)‖ := by
      rw [← norm_neg]
      congr 1
      ring
    have e2 : ‖-(u₀ + (t : ℂ)) + aSing * I‖ = ‖u₀ + (t : ℂ) - aSing * I‖ := by
      rw [← norm_neg]
      congr 1
      ring
    rw [e1, e2] at h3
    have h4 : u₀ + (t : ℂ) + ξ - aSing * I = (u₀ + t - aSing * I) - (-ξ) := by ring
    rw [h4]
    have h5 := norm_sub_norm_le (u₀ + (t : ℂ) - aSing * I) (-ξ)
    rw [norm_neg] at h5
    linarith

end Separatrix.Dynamics
