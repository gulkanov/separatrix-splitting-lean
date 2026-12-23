module

public import Separatrix.Laplace.Prop111

/-!
# Equality (11.19): `B^u = B^+`, `B^s = B^-` for large real `x`

The end of Step 4 of Section 11.4. The function `B^b_k(x, θ) = -∫_x^∞ 4w^b_k/x'² dx'` of
Section 11.1 (`Sol.B`) and the coefficient `B^±_{k-1}` of the series `B^± = B̃^±(x + 𝒵^±)` have the
same derivative `4w_k/x²` (since `x²∂ₓB^±/4 = W^± = w`), and both tend to zero as `x → +∞`.
Proposition 11.1 does not use this equality: Lemma 11.4 enters in the form with `w`.

* `LapT.SolB_eq`: the general statement for a family of solutions and a transform `𝓛`.
* `eq_11_19_U`, `eq_11_19_S`: **(11.19)** for the families of `H1`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

namespace LapT

variable (L : LapT) {M : TrigPoly} (p : TrigPoly)

/-- `∂ₓ B_k = 4 W_k/x²` in the evaluated form. -/
theorem evC_DxR_Bser {x : ℂ} (hx : x ∈ L.Ω) (hx0 : x ≠ 0) (E : ℕ → Finset ℤ) (k : ℕ)
    (θ : ℝ) : evC (DxR L.isOpen (PowerSeries.coeff k (L.Bser M p E))) x θ
      = 4 * L.Wt p M E k x θ / x ^ 2 := by
  rw [Wt, Wser, PowerSeries.coeff_C_mul, coeff_liftD, pow_two, evC_mul, evC_mul, evC_mul,
    evC_algebraMap hx, evC_coordR hx]
  field_simp

/-- **`B_k` of Section 11.1 equals the coefficient of `B^±`** for real `x > X`, if
`w_k = W_{k-1}` there and the coefficient of `B^±` is `O(x^{-2})`. -/
theorem SolB_eq {Mf pf : ℂ → ℂ} (S : Sol Mf pf) (E : ℕ → Finset ℤ) (k : ℕ) {X : ℝ}
    (hX0 : 0 ≤ X) (hXD : ∀ y : ℝ, X < y → (y : ℂ) ∈ S.Dom (k + 1))
    (hXΩ : ∀ y : ℝ, X < y → (y : ℂ) ∈ L.Ω)
    (hw : ∀ y : ℝ, X < y → ∀ θ : ℝ, S.w (k + 1) y θ = L.Wt p M E k y θ)
    (hB : ∃ C : ℝ, ∀ y : ℝ, X < y → ∀ θ : ℝ,
      ‖evC (PowerSeries.coeff k (L.Bser M p E)) y θ‖ ≤ C / y ^ 2) :
    ∀ x : ℝ, X < x → ∀ θ : ℝ, S.B (k + 1) x θ = evC (PowerSeries.coeff k (L.Bser M p E)) x θ := by
  intro x hx θ
  set P := PowerSeries.coeff k (L.Bser M p E)
  set D : ℝ → ℂ := fun y => S.B (k + 1) y θ - evC P y θ with hD
  -- the derivative of `D` vanishes
  have hderiv : ∀ y : ℝ, X < y → HasDerivAt D 0 y := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_of_le_of_lt hX0 hy).ne'
    have h1 := Sol.hasDerivAt_B hX0 hXD hy θ
    have h2 := (hasDerivAt_evC_x L.isOpen P (hXΩ y hy) θ).comp_ofReal
    have h3 := h1.sub h2
    rw [L.evC_DxR_Bser p (hXΩ y hy) hy0, Sol.bInt, hw y hy θ, sub_self] at h3
    exact h3
  -- the limit of `D` is zero
  obtain ⟨C₁, hC₁⟩ := Sol.norm_B_le (k := k + 1) hX0 hXD
  obtain ⟨C₂, hC₂⟩ := hB
  have hlim : Tendsto D atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg : Tendsto (fun y : ℝ => (C₁ + C₂) * (y ^ 2)⁻¹) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop (two_ne_zero)).inv_tendsto_atTop).const_mul (C₁ + C₂)
      rwa [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hg
    filter_upwards [eventually_gt_atTop X] with y hy
    calc ‖D y‖ ≤ ‖S.B (k + 1) y θ‖ + ‖evC P y θ‖ := norm_sub_le _ _
      _ ≤ C₁ / y ^ 2 + C₂ / y ^ 2 := add_le_add (hC₁ y hy θ) (hC₂ y hy θ)
      _ = (C₁ + C₂) * (y ^ 2)⁻¹ := by ring
  -- `D` is constant on `(X, ∞)`
  have hconst : ∀ y : ℝ, x ≤ y → D y = D x := by
    intro y hxy
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (f' := fun _ => (0 : ℂ))
      (C := 0) (a := x) (b := y)
      (fun z hz => (hderiv z (lt_of_lt_of_le hx hz.1)).hasDerivWithinAt)
      (fun _ _ => by rw [norm_zero]) y ⟨hxy, le_rfl⟩
    rw [zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hDx : D x = 0 := by
    have h : Tendsto (fun _ : ℝ => D x) atTop (𝓝 0) :=
      hlim.congr' (by
        filter_upwards [eventually_ge_atTop x] with y hy
        exact hconst y hy)
    exact tendsto_nhds_unique tendsto_const_nhds h
  exact sub_eq_zero.mp hDx

end LapT

/-! ## (11.19) for the families of `H1` -/

section Family

variable {M p : TrigPoly} (H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ))

/-- The coefficients of `B^±` are `O(x^{-2})` on the half-line `x ≥ 1`. -/
theorem bound_Bser_Rge (L : LapT) (hdec : L.DecayK Rge) (hR : Rge ⊆ L.Ω) (hM : M.Gap)
    (hp0 : p.MeanZero) (E : ℕ → Finset ℤ) (k : ℕ) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → ∀ θ : ℝ,
      ‖evC (PowerSeries.coeff k (L.Bser M p E)) y θ‖ ≤ C / y ^ 2 := by
  have hB := L.coeff_Bser_mem p one_pos hRge hM hp0 hdec E k
  obtain ⟨C, hC⟩ := ClsP.bound_evC hR hB
  refine ⟨C, fun y hy θ => ?_⟩
  have h := hC y (ofReal_mem_Rge hy) θ
  unfold wk at h
  rw [norm_of_mem_Rge (ofReal_mem_Rge hy), ofReal_re, add_zero, inv_pow] at h
  rwa [div_eq_mul_inv]

theorem common_threshold (k : ℕ) : ∃ X : ℝ, 1 ≤ X ∧ ∀ y : ℝ, X < y →
    (y : ℂ) ∈ (solU H).Dom (k + 1) ∧ (y : ℂ) ∈ (solS H).Dom (k + 1) := by
  obtain ⟨x₀, _, -, -, hT⟩ := exists_common H
    ((Finset.range (k + 2)).image fun l : ℕ => (l : ℝ))
  refine ⟨max x₀ 1, le_max_right _ _, fun y hy => ?_⟩
  have hκ : ∀ l ∈ Finset.range (k + 2), (H l).κ < y := fun l hl =>
    ((hT l (Finset.mem_image_of_mem _ hl)).1).trans (lt_of_le_of_lt (le_max_left _ _) hy)
  exact ⟨fun l hl => (H l).ofReal_mem_domU (hκ l hl), fun l hl => (H l).ofReal_mem_domS (hκ l hl)⟩

/-- **Equality (11.19) for `B^u`**: `B^u_{k+1} = B^+_k` for large real `x`. -/
theorem eq_11_19_U (hM0 : M.MeanZero) (hM : M.Gap) (hp0 : p.MeanZero) (k : ℕ) :
    ∃ X : ℝ, ∀ x : ℝ, X < x → ∀ θ : ℝ,
      (solU H).B (k + 1) x θ = evC (PowerSeries.coeff k (lapPlus.Bser M p (Ejump M p))) x θ := by
  obtain ⟨X, hX1, hX⟩ := common_threshold H k
  obtain ⟨C, hC⟩ := bound_Bser_Rge lapPlus decayK_Rge_plus
    (fun y hy => RHP_sub_plus (Rge_subset_RHP hy)) hM hp0 (Ejump M p) k
  refine ⟨X, lapPlus.SolB_eq p (solU H) (Ejump M p) k (by linarith) (fun y hy => (hX y hy).1)
    (fun y hy => ofReal_mem_Dplus (by linarith)) (fun y hy θ => ?_)
    ⟨C, fun y hy θ => hC y (by linarith) θ⟩⟩
  exact eq_W_U H hM0 hM hp0 (Ejump_plus M p) k y (hX y hy).1 θ

/-- **Equality (11.19) for `B^s`**: `B^s_{k+1} = B^-_k` for large real `x`. -/
theorem eq_11_19_S (hM0 : M.MeanZero) (hM : M.Gap) (hp0 : p.MeanZero) (k : ℕ) :
    ∃ X : ℝ, ∀ x : ℝ, X < x → ∀ θ : ℝ,
      (solS H).B (k + 1) x θ = evC (PowerSeries.coeff k (lapMinus.Bser M p (Ejump M p))) x θ := by
  obtain ⟨X, hX1, hX⟩ := common_threshold H k
  obtain ⟨C, hC⟩ := bound_Bser_Rge lapMinus decayK_Rge_minus
    (fun y hy => RHP_sub_minus (Rge_subset_RHP hy)) hM hp0 (Ejump M p) k
  refine ⟨X, lapMinus.SolB_eq p (solS H) (Ejump M p) k (by linarith) (fun y hy => (hX y hy).2)
    (fun y hy => ofReal_mem_Dminus (by linarith)) (fun y hy θ => ?_)
    ⟨C, fun y hy θ => hC y (by linarith) θ⟩⟩
  exact eq_W_S H hM0 hM hp0 (Ejump_minus M p) k y (hX y hy).2 θ

end Family

end Separatrix.Laplace
