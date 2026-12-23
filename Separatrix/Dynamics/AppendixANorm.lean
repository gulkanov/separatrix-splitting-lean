module

public import Separatrix.Dynamics.AppendixAWeight
public import Separatrix.Dynamics.NormsProps

/-!
# Appendix A.7: the norm of `X` is submultiplicative, and the bound of `N`

The two facts used in the proof of Lemma A.5 for the nonlinearity
`N(w) = w²/(2ψ₀²)`, in the form of the Fourier coefficients: the norm
`‖f‖ = Σ_k e^{σ|k|} sup_D |f_k/m|` of `X` is submultiplicative, and by (m3)
`‖N(w)‖ ≤ (C₃/(2κh))‖w‖²`.

* `wtS`, `wtS_le_mul`: the weight `e^{σ|k|}` and `e^{σ|k|} ≤ e^{σ|l|} e^{σ|k-l|}`.
* the bijection `(k, l) ↦ (l, k - l)` of `ℤ × ℤ` is `convEquiv1` of Section 7.1.
* `weighted_conv_le`: **for nonnegative `a, b` the convolution `c_k = Σ_l a_l b_{k-l}` satisfies
  `Σ_k e^{σ|k|} c_k ≤ (Σ_l e^{σ|l|} a_l)(Σ_m e^{σ|m|} b_m)`**.
* `N_coeff_bound`: **if `|w_l(u)| ≤ m(u) s_l` and `|w'_l(u)| ≤ m(u) s'_l`, then the coefficient
  `Σ_l w_l w'_{k-l}/(2ψ₀²)` of `N(w, w')` is at most `m(u) ((1 + |tanh u|)/2) Σ_l s_l s'_{k-l}`**.
* `lemma_A_5_N_bound`: the two together with (m3): the coefficients of `N(w, w')` are bounded by
  `m(u) (C₃/(2κh)) t_k` with `Σ_k e^{σ|k|} t_k ≤ ‖w‖ ‖w'‖`, that is,
  `‖N(w, w')‖ ≤ (C₃/(2κh)) ‖w‖ ‖w'‖`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex

/-- The weight `e^{σ|k|}` of the norm of `X`. -/
def wtS (σ : ℝ) (k : ℤ) : ℝ := Real.exp (σ * |(k : ℝ)|)

theorem wtS_pos (σ : ℝ) (k : ℤ) : 0 < wtS σ k := Real.exp_pos _

theorem one_le_wtS {σ : ℝ} (hσ : 0 ≤ σ) (k : ℤ) : 1 ≤ wtS σ k :=
  Real.one_le_exp (mul_nonneg hσ (abs_nonneg _))

/-- `e^{σ|k|} ≤ e^{σ|l|} e^{σ|k - l|}`. -/
theorem wtS_le_mul {σ : ℝ} (hσ : 0 ≤ σ) (k l : ℤ) : wtS σ k ≤ wtS σ l * wtS σ (k - l) := by
  unfold wtS
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : |(k : ℝ)| ≤ |(l : ℝ)| + |((k - l : ℤ) : ℝ)| := by
    push_cast
    calc |(k : ℝ)| = |(l : ℝ) + ((k : ℝ) - l)| := by congr 1; ring
      _ ≤ |(l : ℝ)| + |(k : ℝ) - l| := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h hσ]

/-- **The weighted `ℓ¹` norm on `ℤ` is submultiplicative**: for nonnegative `a, b` with
`Σ e^{σ|l|} a_l < ∞` and `Σ e^{σ|m|} b_m < ∞` (`σ ≥ 0`), the convolution `c_k = Σ_l a_l b_{k-l}`
is defined for every `k` and `Σ_k e^{σ|k|} c_k ≤ (Σ_l e^{σ|l|} a_l)(Σ_m e^{σ|m|} b_m)`. -/
theorem weighted_conv_le {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℤ → ℝ} (ha0 : ∀ l, 0 ≤ a l)
    (hb0 : ∀ m, 0 ≤ b m) (ha : Summable fun l => wtS σ l * a l)
    (hb : Summable fun m => wtS σ m * b m) :
    (∀ k, Summable fun l => a l * b (k - l)) ∧
      Summable (fun k => wtS σ k * ∑' l, a l * b (k - l)) ∧
      ∑' k, wtS σ k * ∑' l, a l * b (k - l)
        ≤ (∑' l, wtS σ l * a l) * ∑' m, wtS σ m * b m := by
  have hA0 : 0 ≤ fun l => wtS σ l * a l := fun l => mul_nonneg (wtS_pos σ l).le (ha0 l)
  have hB0 : 0 ≤ fun m => wtS σ m * b m := fun m => mul_nonneg (wtS_pos σ m).le (hb0 m)
  have hP : Summable fun p : ℤ × ℤ => wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2) :=
    ha.mul_of_nonneg hb hA0 hB0
  have hprod : (∑' l, wtS σ l * a l) * (∑' m, wtS σ m * b m)
      = ∑' p : ℤ × ℤ, wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2) := ha.tsum_mul_tsum hb hP
  obtain ⟨G, hG⟩ : ∃ G : ℤ × ℤ → ℝ,
      G = fun p => wtS σ p.2 * a p.2 * (wtS σ (p.1 - p.2) * b (p.1 - p.2)) := ⟨_, rfl⟩
  have hGe : G = (fun p : ℤ × ℤ => wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2)) ∘ convEquiv1 := by
    rw [hG]
    rfl
  have hGs : Summable G := by
    rw [hGe]
    exact (convEquiv1.summable_iff).mpr hP
  have hGt : ∑' p, G p = ∑' p : ℤ × ℤ, wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2) := by
    rw [hGe]
    exact convEquiv1.tsum_eq (fun p : ℤ × ℤ => wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2))
  have hslice : ∀ k, Summable fun l => G (k, l) := fun k => hGs.prod_factor k
  have hGk : Summable fun k => ∑' l, G (k, l) := hGs.prod
  have hsplit : ∑' p, G p = ∑' k, ∑' l, G (k, l) := hGs.tsum_prod
  -- pointwise comparison
  have hpt : ∀ k l, wtS σ k * (a l * b (k - l)) ≤ G (k, l) := by
    intro k l
    rw [hG]
    have h1 := wtS_le_mul hσ k l
    have h2 : 0 ≤ a l * b (k - l) := mul_nonneg (ha0 l) (hb0 (k - l))
    calc wtS σ k * (a l * b (k - l)) ≤ (wtS σ l * wtS σ (k - l)) * (a l * b (k - l)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = wtS σ l * a l * (wtS σ (k - l) * b (k - l)) := by ring
  have hconv : ∀ k, Summable fun l => a l * b (k - l) := by
    intro k
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (ha0 l) (hb0 (k - l))) (fun l => ?_)
      (hslice k)
    have h1 := hpt k l
    have h2 := one_le_wtS hσ k
    have h3 : 0 ≤ a l * b (k - l) := mul_nonneg (ha0 l) (hb0 (k - l))
    nlinarith
  have hrow : ∀ k, wtS σ k * ∑' l, a l * b (k - l) ≤ ∑' l, G (k, l) := by
    intro k
    rw [← tsum_mul_left]
    exact ((hconv k).mul_left _).tsum_le_tsum (fun l => hpt k l) (hslice k)
  have hrow0 : ∀ k, 0 ≤ wtS σ k * ∑' l, a l * b (k - l) := fun k =>
    mul_nonneg (wtS_pos σ k).le (tsum_nonneg fun l => mul_nonneg (ha0 l) (hb0 (k - l)))
  have hsum : Summable fun k => wtS σ k * ∑' l, a l * b (k - l) :=
    Summable.of_nonneg_of_le hrow0 hrow hGk
  refine ⟨hconv, hsum, ?_⟩
  calc ∑' k, wtS σ k * ∑' l, a l * b (k - l) ≤ ∑' k, ∑' l, G (k, l) :=
        hsum.tsum_le_tsum hrow hGk
    _ = ∑' p, G p := hsplit.symm
    _ = _ := by rw [hGt, hprod]

/-- **The coefficients of `N(w, w') = w w'/(2ψ₀²)`**: if `|w_l(u)| ≤ m(u) s_l` and
`|w'_l(u)| ≤ m(u) s'_l`, then
`|Σ_l w_l(u) w'_{k-l}(u)/(2ψ₀(u)²)| ≤ m(u) ((1 + |tanh u|)/2) Σ_l s_l s'_{k-l}`. -/
theorem N_coeff_bound {u : ℂ} {w w' : ℤ → ℂ} {s s' : ℤ → ℝ} {k : ℤ}
    (hw : ∀ l, ‖w l‖ ≤ mWeight u * s l) (hw' : ∀ l, ‖w' l‖ ≤ mWeight u * s' l)
    (hs0 : ∀ l, 0 ≤ s l) (hs0' : ∀ l, 0 ≤ s' l) (hsum : Summable fun l => s l * s' (k - l)) :
    ‖(∑' l, w l * w' (k - l)) / (2 * psi0 u ^ 2)‖
      ≤ mWeight u * ((1 + ‖Complex.tanh u‖) / 2) * ∑' l, s l * s' (k - l) := by
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  have hS0 : 0 ≤ ∑' l, s l * s' (k - l) := tsum_nonneg fun l => mul_nonneg (hs0 l) (hs0' (k - l))
  have hT := norm_nonneg (Complex.tanh u)
  have hbound : ∀ l, ‖w l * w' (k - l)‖ ≤ mWeight u ^ 2 * (s l * s' (k - l)) := by
    intro l
    rw [norm_mul]
    calc ‖w l‖ * ‖w' (k - l)‖ ≤ (mWeight u * s l) * (mWeight u * s' (k - l)) :=
          mul_le_mul (hw l) (hw' (k - l)) (norm_nonneg _) (mul_nonneg hm0 (hs0 l))
      _ = _ := by ring
  have hnorm : ‖∑' l, w l * w' (k - l)‖ ≤ mWeight u ^ 2 * ∑' l, s l * s' (k - l) := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hsum.mul_left _).hasSum hbound
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  by_cases hψ : ‖psi0 u‖ = 0
  · rw [hψ, show (2 : ℝ) * 0 ^ 2 = 0 by norm_num, div_zero]
    positivity
  · have hψ2 : 0 < 2 * ‖psi0 u‖ ^ 2 := by positivity
    rw [div_le_iff₀ hψ2]
    have e : mWeight u * ((1 + ‖Complex.tanh u‖) / 2) * (∑' l, s l * s' (k - l))
        * (2 * ‖psi0 u‖ ^ 2) = mWeight u ^ 2 * ∑' l, s l * s' (k - l) := by
      unfold mWeight
      ring
    rw [e]
    exact hnorm

/-- **The bound of `N` in Lemma A.5** in the form of the coefficients: there is `C₃` such that
for `0 < κh ≤ 1`, if `|w_l(u)| ≤ m(u) s_l` and `|w'_l(u)| ≤ m(u) s'_l` on `D` with
`Σ e^{σ|l|} s_l, Σ e^{σ|l|} s'_l < ∞`, then the coefficients of `N(w, w')` are bounded by
`m(u) (C₃/(2κh)) t_k`, `t_k = Σ_l s_l s'_{k-l}`, and `Σ_k e^{σ|k|} t_k ≤ ‖w‖ ‖w'‖`. -/
theorem lemma_A_5_N_bound {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ h σ : ℝ, 0 < κ * h → κ * h ≤ 1 → 0 ≤ σ →
      ∀ (w w' : ℤ → ℂ → ℂ) (s s' : ℤ → ℝ), (∀ l, 0 ≤ s l) → (∀ l, 0 ≤ s' l) →
      Summable (fun l => wtS σ l * s l) → Summable (fun l => wtS σ l * s' l) →
      (∀ l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w l u‖ ≤ mWeight u * s l) →
      (∀ l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w' l u‖ ≤ mWeight u * s' l) →
      (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        ‖(∑' l, w l u * w' (k - l) u) / (2 * psi0 u ^ 2)‖
          ≤ mWeight u * (C₃ / (2 * (κ * h))) * ∑' l, s l * s' (k - l)) ∧
      ∑' k, wtS σ k * ∑' l, s l * s' (k - l)
        ≤ (∑' l, wtS σ l * s l) * ∑' l, wtS σ l * s' l := by
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  refine ⟨C₃, hC₃, ?_⟩
  intro κ h σ hκh hκh1 hσ w w' s s' hs0 hs0' hs hs' hw hw'
  obtain ⟨hconv, -, hle⟩ := weighted_conv_le hσ hs0 hs0' hs hs'
  refine ⟨fun k u hu => ?_, hle⟩
  have h1 := N_coeff_bound (k := k) (fun l => hw l u hu) (fun l => hw' l u hu) hs0 hs0'
    (hconv k)
  have h2 := hm3 κ h hκh hκh1 u hu
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  have hS0 : 0 ≤ ∑' l, s l * s' (k - l) := tsum_nonneg fun l => mul_nonneg (hs0 l) (hs0' (k - l))
  have h3 : (1 + ‖Complex.tanh u‖) / 2 ≤ C₃ / (2 * (κ * h)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ hκh] at h2
    nlinarith
  calc _ ≤ mWeight u * ((1 + ‖Complex.tanh u‖) / 2) * ∑' l, s l * s' (k - l) := h1
    _ ≤ mWeight u * (C₃ / (2 * (κ * h))) * ∑' l, s l * s' (k - l) := by gcongr

end Separatrix.Dynamics
