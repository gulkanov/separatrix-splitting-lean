module

public import Separatrix.Laplace.SeriesJump

/-!
# Proposition 11.1

* `mode_evC`: the Fourier coefficient of `θ ↦ evC P x θ` is the mode of `P`.
* `tendsto_jump_dB`: **`e^x ∂ₓ[B^+_j - B^-_j]^{[1]}(x) → 2πi Ŝ^{[1]}_{(j)}(1)`** as `x → +∞`
  (Step 5 of Section 11.4).
* `prop_11_1`: **Proposition 11.1.** For `M` with zero mean, all of whose frequencies are multiples
  of an integer `N ≥ 2` (`TrigPoly.Gap`), and `p` with zero mean, if the inner equation has the
  solutions of (E2) for all the profiles `M + t p`, then for every `k ≥ 1` the map
  `t ↦ [z^k] χ[z(M + t p)]` is a polynomial of degree at most `k` whose coefficient of `t` is
  `4π Σ_m p_m Ê^{[1-m]}_{(k-1)}(1)` (formula (11.1), with `k + 1` in place of `k`).
  The chain is: Lemma 11.4 (`lemma_11_4`), `w^u_{k+1} = W^+_k`, `w^s_{k+1} = W^-_k` (Step 4),
  `W = x²∂ₓB/4`, and the jump of `∂ₓB` (Step 5). The analyticity in `Ω_N` is
  `prop_11_1_analytic` (`HatComplex.lean`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

/-! ## Fourier coefficients of `evC P` -/

theorem continuous_evC_θ {Ω : Set ℂ} (P : TR Ω) (x : ℂ) : Continuous fun θ : ℝ => evC P x θ :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_evC_θ P x θ).continuousAt

/-- **The Fourier coefficient of `evC P` is the mode of `P`.** -/
theorem mode_evC {Ω : Set ℂ} (P : TR Ω) (x : ℂ) (n : ℤ) :
    mode n (fun θ => evC P x θ) = 2 * π * extO (P.coeff n).fn x := by
  simp only [evC_eq_sum, Finsupp.sum]
  rw [mode_finsetSum (f := fun m (θ : ℝ) => extO (P.coeff m).fn x * cexp ((m : ℂ) * θ * I)) _
    fun m _ => by fun_prop]
  simp only [mode_const_mul, mode_cexp]
  rw [Finset.sum_congr rfl fun m _ => mul_ite (n = m) _ (2 * π : ℂ) 0]
  simp only [mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · ring
  · rw [Finsupp.notMem_support_iff.mp hn, Hol.fn_zero]
    simp [extO]

/-! ## The modes of `W^±` -/

theorem LapT.mode_Wt (L : LapT) (M p : TrigPoly) (E : ℕ → Finset ℤ) (j : ℕ) {x : ℂ}
    (hx : x ∈ L.Ω) :
    extO ((PowerSeries.coeff j (L.Wser M p E)).coeff 1).fn x
      = 1 / 4 * x ^ 2
        * extO ((DxR L.isOpen (PowerSeries.coeff j (L.Bser M p E))).coeff 1).fn x := by
  rw [extO_of_mem _ hx, extO_of_mem _ hx]
  change mv _ 1 ⟨x, hx⟩ = 1 / 4 * x ^ 2 * mv _ 1 ⟨x, hx⟩
  rw [LapT.Wser, PowerSeries.coeff_C_mul, coeff_liftD, pow_two, mul_assoc, mv_algebraMap_mul,
    mul_assoc, mv_coordR_mul, mv_coordR_mul]
  ring

/-! ## The jump of `∂ₓB` -/

/-- The derivatives of the first modes of `B^±_j` as functions of `x`. -/
def dBplus (M p : TrigPoly) (j : ℕ) (x : ℂ) : ℂ :=
  extO ((DxR lapPlus.isOpen (PowerSeries.coeff j (lapPlus.Bser M p (Ejump M p)))).coeff 1).fn x

def dBminus (M p : TrigPoly) (j : ℕ) (x : ℂ) : ℂ :=
  extO ((DxR lapMinus.isOpen (PowerSeries.coeff j (lapMinus.Bser M p (Ejump M p)))).coeff 1).fn x

/-- **The jump of `∂ₓB_j` in the first mode**: `|∂ₓ[B^+_j - B^-_j]^{[1]}(x) + c_j e^{-x}|
≤ C e^{-x}/x` for real `x ≥ 1`. -/
theorem jump_dB_bound {M : TrigPoly} (p : TrigPoly) (hM : M.Gap) (hp0 : p.MeanZero)
    (j : ℕ) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖dBplus M p j x - dBminus M p j x + cJ M p j * cexp (-(x : ℂ))‖
        ≤ C * (Real.exp (-x) * x⁻¹) := by
  set Q := resP (DxR lapPlus.isOpen (PowerSeries.coeff j (lapPlus.Bser M p (Ejump M p))))
    - resM (DxR lapMinus.isOpen (PowerSeries.coeff j (lapMinus.Bser M p (Ejump M p))))
    + mainB M p j with hQ
  obtain ⟨C, hC⟩ := DxR_Bser_jump_mem p hM hp0 j 1 0
  refine ⟨C, fun x hx => ?_⟩
  have hxR : (x : ℂ) ∈ Rge := ofReal_mem_Rge hx
  have hxH : (x : ℂ) ∈ RHP := Rge_subset_RHP hxR
  have h := hC ⟨x, hxH⟩ hxR
  rw [Function.iterate_zero_apply] at h
  have e : (Q.coeff 1).fn ⟨x, hxH⟩
      = dBplus M p j x - dBminus M p j x + cJ M p j * cexp (-(x : ℂ)) := by
    change mv Q 1 _ = _
    rw [hQ, mv_add, mv_sub, mv_resTR, mv_resTR, mainB, mv_single]
    simp only [↓reduceIte]
    rw [Hol.fn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [dBplus, dBminus]
    rw [extO_of_mem _ (RHP_sub_plus hxH), extO_of_mem _ (RHP_sub_minus hxH)]
    rfl
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  unfold wE1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rfl

/-- **Step 5 of Section 11.4**: `e^x ∂ₓ[B^+_j - B^-_j]^{[1]}(x) → 2πi Ŝ^{[1]}_{(j)}(1)`. -/
theorem tendsto_jump_dB {M : TrigPoly} (p : TrigPoly) (hM : M.Gap) (hp0 : p.MeanZero)
    (j : ℕ) :
    Tendsto (fun x : ℝ => (Real.exp x : ℂ) * (dBplus M p j x - dBminus M p j x)) atTop
      (𝓝 (-cJ M p j)) := by
  obtain ⟨C, hC⟩ := jump_dB_bound p hM hp0 j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ => C * x⁻¹) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.const_mul C
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hb := hC x hx
  have e : (Real.exp x : ℂ) * (dBplus M p j x - dBminus M p j x) - -cJ M p j
      = (Real.exp x : ℂ) * (dBplus M p j x - dBminus M p j x + cJ M p j * cexp (-(x : ℂ))) := by
    have h1 : (Real.exp x : ℂ) * cexp (-(x : ℂ)) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (-cJ M p j) * h1
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
  calc Real.exp x * ‖dBplus M p j x - dBminus M p j x + cJ M p j * cexp (-(x : ℂ))‖
      ≤ Real.exp x * (C * (Real.exp (-x) * x⁻¹)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos x).le
    _ = C * x⁻¹ := by
        rw [Real.exp_neg]
        field_simp

/-! ## Proposition 11.1 -/

section Family

variable {M p : TrigPoly} (H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ))

/-- **Proposition 11.1** (formula (11.1)): for `M` with zero mean whose frequencies are multiples of
some `N ≥ 2` and `p` with zero mean, if the inner equation has the solutions of (E2) for all the
profiles `M + t p`, then for every `k` the map `t ↦ [z^{k+1}] χ[z(M + t p)]` is a polynomial `P` of
degree at most `k + 1` with `P'(0) = 4π Σ_m p_m Ê^{[1-m]}_{(k)}(1)`. -/
theorem prop_11_1 (hM0 : M.MeanZero) (hM : M.Gap) (hp0 : p.MeanZero) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k + 1 ∧
      (∀ t : ℝ, coeffZ (H t).rc (k + 1) (H t).χ = P.eval (t : ℂ)) ∧
      P.coeff 1 = 4 * π * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff m : ℂ) * EhatC M k (1 - m) 1 := by
  obtain ⟨P, hdeg, hval, hlim⟩ := lemma_11_4 H (k + 1)
  refine ⟨P, hdeg, hval, ?_⟩
  -- the same function tends to the value of formula (11.1)
  have hlim2 : Tendsto (fun x : ℝ => -4 * I * Real.exp x / (x : ℂ) ^ 2 *
      ((2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).w (k + 1) x θ - (solS H).w (k + 1) x θ)))
      atTop (𝓝 (4 * π * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff m : ℂ) * EhatC M k (1 - m) 1)) := by
    have hg := (tendsto_jump_dB p hM hp0 k).const_mul (-I)
    have hval' : -I * -cJ M p k
        = 4 * π * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, (p.coeff m : ℂ) * EhatC M k (1 - m) 1 := by
      rw [cJ, SC]
      linear_combination (-(2 * π * (2 * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff m : ℂ) * EhatC M k (1 - m) 1))) * I_mul_I
    rw [hval'] at hg
    refine hg.congr' ?_
    obtain ⟨x₀, _, -, -, hT⟩ := exists_common H
      ((Finset.range (k + 2)).image fun l : ℕ => (l : ℝ))
    filter_upwards [eventually_gt_atTop (max x₀ 1)] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hκ : ∀ l ∈ Finset.range (k + 2), (H l).κ < x := fun l hl =>
      ((hT l (Finset.mem_image_of_mem _ hl)).1).trans (lt_of_le_of_lt (le_max_left _ _) hx)
    have hXU : (x : ℂ) ∈ (solU H).Dom (k + 1) := fun l hl => (H l).ofReal_mem_domU (hκ l hl)
    have hXS : (x : ℂ) ∈ (solS H).Dom (k + 1) := fun l hl => (H l).ofReal_mem_domS (hκ l hl)
    have hwU := eq_W_U H hM0 hM hp0 (Ejump_plus M p) k (x : ℂ) hXU
    have hwS := eq_W_S H hM0 hM hp0 (Ejump_minus M p) k (x : ℂ) hXS
    have hxP : (x : ℂ) ∈ lapPlus.Ω := ofReal_mem_Dplus (by linarith)
    have hxM : (x : ℂ) ∈ lapMinus.Ω := ofReal_mem_Dminus (by linarith)
    have hmode : mode 1 (fun θ => (solU H).w (k + 1) x θ - (solS H).w (k + 1) x θ)
        = 2 * π * (1 / 4 * (x : ℂ) ^ 2 * (dBplus M p k x - dBminus M p k x)) := by
      simp only [hwU, hwS, LapT.Wt]
      rw [mode_sub (continuous_evC_θ _ _) (continuous_evC_θ _ _), mode_evC, mode_evC,
        lapPlus.mode_Wt M p _ k hxP, lapMinus.mode_Wt M p _ k hxM]
      simp only [dBplus, dBminus]
      ring
    rw [hmode]
    have hx0 : (x : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      linarith
    have hπ : (π : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      exact Real.pi_ne_zero
    field_simp
  exact tendsto_nhds_unique hlim hlim2

end Family

end Separatrix.Laplace
