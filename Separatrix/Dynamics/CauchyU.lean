module

public import Separatrix.Dynamics.EndLabel

/-!
# Cauchy's inequality on the sets `𝒰^γ_κ`

The paper uses twice that "the disc of radius `δ₀/32` centered at a point
`u₀` of `𝒰^{1/16}_{2κ}` lies in `𝒰^{1/8}_κ`" (proof of Lemma 5.3, step "Inversion") and then
Cauchy's inequality: a function bounded by `C/δ` on `𝒰^{1/8}_κ` has the derivative bounded by
`C'/δ²` on `𝒰^{1/16}_{2κ}` (`|∂_u p^u_B| ≤ C/δ²` in Lemma 5.3, `|∂_u 𝒫^b| ≤ C/δ(u)²` in Step 1
of the proof of Lemma 9.1).

* `disc_subset_Uset`: for `u ∈ 𝒰^{1/16}_{2κ}` the closed disc of radius `δ(u)/32` lies in
  `𝒰^{1/8}_κ`, and `δ ≥ (31/32) δ(u)` on it.
* `norm_deriv_le_on_Uset`: **if `f` is holomorphic on `𝒰^{1/8}_κ` and `|f| ≤ C/δ` there, then
  `|f'| ≤ (1024/31) C/δ²` on `𝒰^{1/16}_{2κ}`**.
* `lemma_5_3_item3_delta`: **Lemma 5.3, item 3**: for `|u| ≤ a/32` the distance `δ(u) ≥ a/2`,
  so the bounds `δ^{-Λ}` of items 1–2 become `(2/a)^Λ`, independent of `h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Metric

/-- The closed disc of radius `δ(u)/32` around `u ∈ 𝒰^{1/16}_{2κ}` lies in `𝒰^{1/8}_κ`, and
`δ ≥ (31/32) δ(u)` on it. -/
theorem disc_subset_Uset {κ h : ℝ} (hκh : 0 ≤ κ * h) {u : ℂ} (hu : u ∈ Uset (1 / 16) (2 * κ) h) :
    ∀ w ∈ closedBall u (dltU u / 32), w ∈ Uset (1 / 8) κ h ∧ 31 / 32 * dltU u ≤ dltU w := by
  intro w hw
  have hu' : 2 * κ * h ≤ dltU u ∧ |u.re| ≤ 1 / 16 * dltU u := hu
  rw [mem_closedBall, dist_eq_norm] at hw
  have him : |w.im| ≤ |u.im| + dltU u / 32 := by
    have h1 := Complex.abs_im_le_norm (w - u)
    rw [Complex.sub_im] at h1
    have h2 := abs_sub_abs_le_abs_sub w.im u.im
    linarith
  have hre : |w.re| ≤ |u.re| + dltU u / 32 := by
    have h1 := Complex.abs_re_le_norm (w - u)
    rw [Complex.sub_re] at h1
    have h2 := abs_sub_abs_le_abs_sub w.re u.re
    linarith
  have hd : 31 / 32 * dltU u ≤ dltU w := by
    unfold dltU at him ⊢
    linarith
  refine ⟨⟨?_, ?_⟩, hd⟩
  · linarith
  · have h0 : 0 ≤ dltU u := by linarith
    linarith

/-- **Cauchy's inequality on `𝒰^γ_κ`**: if `f` is holomorphic on `𝒰^{1/8}_κ` and
`|f| ≤ C/δ` there (`δ(w) = a - |Im w|`), then `|f'(u)| ≤ (1024/31) C/δ(u)²` for
`u ∈ 𝒰^{1/16}_{2κ}`. -/
theorem norm_deriv_le_on_Uset {f : ℂ → ℂ} {κ h C : ℝ} (hκh : 0 < κ * h) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f (Uset (1 / 8) κ h))
    (hb : ∀ w ∈ Uset (1 / 8) κ h, ‖f w‖ ≤ C / dltU w) {u : ℂ}
    (hu : u ∈ Uset (1 / 16) (2 * κ) h) :
    ‖deriv f u‖ ≤ 1024 / 31 * C / dltU u ^ 2 := by
  have hu' : 2 * κ * h ≤ dltU u ∧ |u.re| ≤ 1 / 16 * dltU u := hu
  have hδ : 0 < dltU u := by linarith
  have hsub := disc_subset_Uset hκh.le hu
  have hρ : 0 < dltU u / 32 := by positivity
  have hcl : closedBall u (dltU u / 32) ⊆ Uset (1 / 8) κ h := fun w hw => (hsub w hw).1
  have hbound : ∀ z ∈ closedBall u (dltU u / 32), ‖f z‖ ≤ 32 / 31 * C / dltU u := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hsub z hz
    have h1 := hb z hz1
    have hz0 : 0 < dltU z := lt_of_lt_of_le (by positivity) hz2
    calc ‖f z‖ ≤ C / dltU z := h1
      _ ≤ C / (31 / 32 * dltU u) := div_le_div_of_nonneg_left hC (by positivity) hz2
      _ = 32 / 31 * C / dltU u := by field_simp
  have h := norm_deriv_le_of_closedBall hρ hf hcl hbound
  calc ‖deriv f u‖ ≤ 32 / 31 * C / dltU u / (dltU u / 32) := h
    _ = 1024 / 31 * C / dltU u ^ 2 := by field_simp; ring

/-- **Lemma 5.3, item 3** (the mechanism): for `|u| ≤ a/32` we have `δ(u) ≥ a/2`, hence
`δ(u)^{-Λ} ≤ (2/a)^Λ` for every `Λ`, a constant independent of `h`. -/
theorem lemma_5_3_item3_delta {u : ℂ} (hu : ‖u‖ ≤ aSing / 32) (Λ : ℕ) :
    aSing / 2 ≤ dltU u ∧ (1 / dltU u) ^ Λ ≤ (2 / aSing) ^ Λ := by
  have ha : 0 < aSing := by unfold aSing; positivity
  have him : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
  have hd : aSing / 2 ≤ dltU u := by
    unfold dltU
    linarith
  refine ⟨hd, ?_⟩
  have hd0 : 0 < dltU u := lt_of_lt_of_le (by positivity) hd
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hd0 ha]
  linarith

end Separatrix.Dynamics
