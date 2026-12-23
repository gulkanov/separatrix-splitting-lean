module

public import Separatrix.Dynamics.TwoEntries
public import Separatrix.Dynamics.Prop21
public import Separatrix.Dynamics.Lemma81Cor

/-!
# The inputs of Section 10.1 for the solution with the weak term

The problem with the weak term. For `D(τ) = ∂²_α 𝒟(0, 0)`, where `𝒟` is built from the
solution `TF` with the weak term `τf`, the inputs of `prop_2_1_of_section_10` are proved here.

* `evenPart`: the part `f_E` of `f` with even harmonics in `θ`; `firstVarE_evenPart`,
  `firstVarO_evenPart`.
* `entries_tau`: the entries of `D(τ)` are analytic in `|τ| < e₂` with a bound independent of `h`.
* `entries_zero`: `D₁₁(0) = D₁₂(0) = 0`; `hes22_zero`: `|D₂₂(0)| ≤ C h^{-1} e^{-2a/h}`.

The derivative `D'(0)` and Proposition 2.1 itself are in `Dynamics/TwoProp21.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-! ## The even part of `f` -/

/-- `f_E(x, θ) = Σ_j Σ_{ℓ even} f̂_{j,ℓ} e^{i(jx + ℓθ)}`. -/
def evenPart (f : TrigPoly2) : TrigPoly2 where
  coeff k := if Even k.2 then f.coeff k else 0
  deg := f.deg
  coeff_neg k := by
    have h1 : (-k).2 = -k.2 := rfl
    simp only [h1, even_neg, f.coeff_neg]
  coeff_eq_zero k hk := by
    split_ifs
    · exact f.coeff_eq_zero k hk
    · rfl

theorem evalE_evenPart (f : TrigPoly2) (x θ : ℂ) : (evenPart f).evalE x θ = f.evalE x θ := by
  unfold TrigPoly2.evalE
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases h : Even ℓ <;> simp [evenPart, h]

theorem firstVarE_evenPart (f : TrigPoly2) (ν h : ℝ) (Uu Um : ℂ → ℝ → ℂ) :
    firstVarE (evenPart f) ν h Uu Um = firstVarE f ν h Uu Um := by
  funext p
  unfold firstVarE
  simp only [evalE_evenPart]

theorem firstVarO_evenPart (f : TrigPoly2) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (ν : ℂ) (h : ℝ) (z : ℂ) :
    firstVarO (evenPart f) W ν h z = fun _ => 0 := by
  funext p
  unfold firstVarO
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ => ?_
  rw [Finset.mem_filter] at hℓ
  have h1 : ¬Even ℓ := Int.not_even_iff_odd.mpr hℓ.2
  simp [evenPart, h1]

theorem evenPart_coeff (f : TrigPoly2) (k : ℤ × ℤ) (hk : ¬((2 : ℕ) : ℤ) ∣ k.2) :
    (evenPart f).coeff k = 0 := by
  have h1 : ¬Even k.2 := fun h => hk (by exact_mod_cast h.two_dvd)
  simp [evenPart, h1]

/-! ## The entries as functions of `τ` -/

/-- `D₁₁(τ) = ∂²_x 𝒟(0, 0)`. -/
def D11 (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) (τ : ℂ) : ℂ :=
  hes11 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)

/-- `D₁₂(τ) = ∂_θ ∂_x 𝒟(0, 0)`. -/
def D12 (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) (τ : ℂ) : ℂ :=
  hes12 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)

/-- `D₂₂(τ) = ∂²_θ 𝒟(0, 0)`. -/
def D22 (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) (τ : ℂ) : ℂ :=
  hes22 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)

section

variable {M : TrigPoly} {f : TrigPoly2} {R₀ e₂ C h ν : ℝ}

/-- **The entries of `D(τ)` are analytic in `|τ| < e₂`** and bounded there by `64 C`. -/
theorem entries_tau (H : RealFacts M f R₀ e₂ C h ν) {z : ℂ} (hz : ‖z‖ ≤ R₀) :
    DifferentiableOn ℂ (D11 M f h z ν) (ball 0 e₂) ∧
      DifferentiableOn ℂ (D12 M f h z ν) (ball 0 e₂) ∧
      DifferentiableOn ℂ (D22 M f h z ν) (ball 0 e₂) ∧
      ∀ τ ∈ ball (0 : ℂ) e₂, ‖D11 M f h z ν τ‖ ≤ 64 * C ∧ ‖D12 M f h z ν τ‖ ≤ 64 * C ∧
        ‖D22 M f h z ν τ‖ ≤ 64 * C := by
  obtain ⟨han, hbd⟩ := G3_analytic H hz
  have h0 : ((0, 0) : ℂ × ℂ) ∈ polyStrip 1 := by simp [polyStrip]
  have hline : ∀ τ : ℂ, AnalyticAt ℂ (fun τ : ℂ => ((τ, 0, 0) : ℂ × ℂ × ℂ)) τ := fun τ =>
    analyticAt_id.prod analyticAt_const
  have key : ∀ v w : ℂ × ℂ × ℂ, DifferentiableOn ℂ
      (fun τ : ℂ => dirD v (dirD w (G3 M f z ν h)) (τ, 0, 0)) (ball 0 e₂) := by
    intro v w τ hτ
    have h1 := analyticAt_dirD (analyticAt_dirD (han (τ, 0, 0) ⟨hτ, h0⟩) w) v
    exact (AnalyticAt.comp (g := dirD v (dirD w (G3 M f z ν h)))
      (f := fun τ : ℂ => ((τ, 0, 0) : ℂ × ℂ × ℂ)) (x := τ) h1
      (hline τ)).differentiableAt.differentiableWithinAt
  refine ⟨(key _ _).congr fun τ hτ => (hes_param (han (τ, 0, 0) ⟨hτ, h0⟩)).1,
    (key _ _).congr fun τ hτ => (hes_param (han (τ, 0, 0) ⟨hτ, h0⟩)).2.1,
    (key _ _).congr fun τ hτ => (hes_param (han (τ, 0, 0) ⟨hτ, h0⟩)).2.2, fun τ hτ => ?_⟩
  have hmem : ∀ x θ : ℂ, ‖x‖ ≤ 1 / 2 → ‖θ‖ ≤ 1 / 2 → ((x, θ) : ℂ × ℂ) ∈ polyStrip 1 :=
    fun x θ hx hθ => ⟨lt_of_le_of_lt ((Complex.abs_im_le_norm x).trans hx) (by norm_num),
      lt_of_le_of_lt ((Complex.abs_im_le_norm θ).trans hθ) (by norm_num)⟩
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hbd (τ, 0, 0) ⟨hτ, h0⟩)
    linarith
  obtain ⟨b1, b2, b3⟩ := hessian_cauchy_bidisc (G := fun α => G3 M f z ν h (τ, α)) (r := 1 / 2)
    (B := 8 * C) (by norm_num) (fun α hα => by
      have hα' : α ∈ polyStrip 1 := hmem α.1 α.2 (by simpa using hα.1) (by simpa using hα.2)
      exact AnalyticAt.comp (g := G3 M f z ν h) (f := fun α : ℂ × ℂ => ((τ, α) : ℂ × ℂ × ℂ))
        (x := α) (han (τ, α) ⟨hτ, hα'⟩) (analyticAt_const.prod analyticAt_id))
    (fun x θ hx hθ => hbd (τ, x, θ) ⟨hτ, hmem x θ hx hθ⟩)
  have e1 : 2 * (8 * C) / (1 / 2 : ℝ) ^ 2 = 64 * C := by ring
  have e2 : 8 * C / (1 / 2 : ℝ) ^ 2 = 32 * C := by ring
  rw [e1] at b1 b3
  rw [e2] at b2
  exact ⟨b1, b2.trans (by linarith), b3⟩

/-- The solution does not depend on `x` for `τ = 0`. -/
theorem TF_zero_indep (M : TrigPoly) (f : TrigPoly2) (z : ℂ) (ω : ℝ × ℝ) (u x θ : ℂ) :
    TF (cMf M f z 0) ω (u, x, θ) = TF (cMf M f z 0) ω (u, 0, θ) := by
  have hsupp := WT_support (P := fun k : ℤ × ℤ => k.1 = 0) (fun k l h1 h2 => by
    have h3 : k.1 - l.1 = 0 := h2
    have h4 : l.1 = 0 := h1
    change k.1 = 0
    omega) (c := cMf M f z 0) (ω := ω) (fun k hk => by
    unfold cMf
    rw [ite_eq_right hk]
    ring)
  unfold TF
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : k.1 = 0
  · congr 1
    unfold eK
    simp [hk]
  · rw [(hsupp k hk u).2, zero_mul, zero_mul]

/-- **`D(0) = diag(0, d_B)`**: `D₁₁(0) = D₁₂(0) = 0`. -/
theorem entries_zero (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) :
    D11 M f h z ν 0 = 0 ∧ D12 M f h z ν 0 = 0 := by
  have e : ∀ x θ : ℂ, Dsym (TF (cMf M f z 0) (ν, 1 / h)) 0 (x, θ)
      = Dsym (TF (cMf M f z 0) (ν, 1 / h)) 0 (0, θ) := by
    intro x θ
    unfold Dsym
    rw [Prod.neg_mk, Prod.neg_mk, TF_zero_indep M f z _ 0 x θ,
      TF_zero_indep M f z _ (-0) (-x) (-θ), TF_zero_indep M f z _ (-0) (-0) (-θ)]
  constructor
  · unfold D11 hes11
    simp_rw [e _ 0]
    simp
  · unfold D12 hes12
    simp_rw [fun θ x => e x θ]
    simp

end

/-! ## The entry `D₂₂(0)` -/

/-- **`∂_θ T = ∂_θ T^u` at `τ = 0`**, by the Hamilton–Jacobi equations of the two solutions. -/
theorem dirTh_zero_eq_TSol {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, ∀ θ : ℂ,
      |θ.im| < 1 → HasDerivAt (fun θ' => TF (cMf M f z 0) (ν, 1 / h) (0, 0, θ'))
        (deriv (fun θ' => TSol M h 0 θ' z) θ) θ := by
  obtain ⟨h₁, hh₁, hU⟩ := dirU_zero_eq_TSol hM f hR₀
  obtain ⟨e₂, h₂, C, he₂, hh₂, -, hreal⟩ := exists_real_sol hM f (R₀ := R₀) hR₀.le
  obtain ⟨κ₁, h₃, C_E, hκ₁, hh₃, -, -, hE1⟩ :=
    E1_exists hR₀ hM one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨min (min h₁ h₂) (min h₃ (1 / κ₁)), by positivity, fun h hh hlt z hz ν θ hθ => ?_⟩
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hκh : κ₁ * h < 1 := by
    have h1 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  obtain ⟨S, S', -, -, hone, -⟩ := hreal h hh (hlA.trans_le (min_le_right _ _)) ν
  obtain ⟨-, hIs, -⟩ := hone z 0 hz (by rw [norm_zero]; exact he₂.le)
  have hT := hE1 h hh (hlB.trans_le (min_le_left _ _))
  have hα : ((0, θ) : ℂ × ℂ) ∈ polyStrip 1 := ⟨by simp, hθ⟩
  have hp : ((0, 0, θ) : ℂ × ℂ × ℂ) ∈ Dreal ×ˢ polyStrip 1 := ⟨zero_mem_Dreal, hα⟩
  have hd := (hIs.analytic _ hp).differentiableAt
  have h1 := hasDerivAt_dirZ (F := TF (cMf M f z 0) (ν, 1 / h)) (u := 0) (θ := 0) (z := θ) hd
  refine h1.congr_deriv ?_
  -- `∂_x T = 0`
  have h2 : dirD (0, 1, 0) (TF (cMf M f z 0) (ν, 1 / h)) (0, 0, θ) = 0 := by
    have h3 : deriv (fun x => TF (cMf M f z 0) (ν, 1 / h) (0, x, θ)) 0
        = dirD (0, 1, 0) (TF (cMf M f z 0) (ν, 1 / h)) (0, 0, θ) :=
      (hasDerivAt_dirTh (F := TF (cMf M f z 0) (ν, 1 / h)) (u := 0) (θ := 0) (z := θ) hd).deriv
    rw [← h3]
    simp_rw [fun x => TF_zero_indep M f z (ν, 1 / h) 0 x θ]
    simp
  have h4 := hIs.hj _ hp
  rw [dirD_angles, h2, hU h hh (hlA.trans_le (min_le_left _ _)) z hz ν 0 zero_mem_Dreal _ hα] at h4
  have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    have := seg_mem_D (ϱ₁ := 1) (κ₁ := κ₁) (h := h) (ϱ₂ := 2) two_pos (y := 0)
      (by rw [abs_zero]; linarith [three_half_lt_aSing])
    simpa using this
  have h5 := hT.hj 0 h0D θ hθ z (by rw [mem_ball_zero_iff]; linarith)
  unfold HJ at h5
  have hψ : psi0 0 ≠ 0 := div_ne_zero two_ne_zero (by simp)
  have h6 : deriv (fun u' => TSol M h u' θ z) 0 = psi0 0 ^ 2 * (1 + Eu (TSol M h) 0 θ z) := by
    unfold Eu
    field_simp
    ring
  rw [h6] at h5
  have h7 : KMf M f z 0 (0, θ) = 1 + z * M.evalC θ := by
    unfold KMf
    ring
  simp only [h7] at h4
  push_cast at h4
  have h8 : 1 / (h : ℂ) * dirD (0, 0, 1) (TF (cMf M f z 0) (ν, 1 / h)) (0, 0, θ)
      = 1 / (h : ℂ) * deriv (fun θ' => TSol M h 0 θ' z) θ := by
    linear_combination h4 - h5
  exact mul_left_cancel₀ (one_div_ne_zero hh0) h8

/-- **`|D₂₂(0)| ≤ C h^{-1} e^{-Na/h}`** for `M` of period `2π/N`. -/
theorem hes22_zero_N {M : TrigPoly} (hM : M.MeanZero) {N : ℕ} (hN : 0 < N) (hMN : M.PeriodN N)
    (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ,
      ‖D22 M f h z ν 0‖ ≤ C / h * Real.exp (-(N * aSing / h)) := by
  obtain ⟨h₁, hh₁, hTh⟩ := dirTh_zero_eq_TSol hM f hR₀
  obtain ⟨h₂, C, hh₂, hC, hb⟩ := d2theta_D_bound_TSol hR₀ hM hN hMN
  obtain ⟨κ₁, h₃, C_E, hκ₁, hh₃, -, -, hE1⟩ :=
    E1_exists hR₀ hM one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨C, min (min h₁ h₂) (min h₃ (1 / κ₁)), hC, by positivity, fun h hh hlt z hz ν => ?_⟩
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hκh : κ₁ * h < 1 := by
    have h1 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  have hT := hE1 h hh (hlB.trans_le (min_le_left _ _))
  have hTh' := hTh h hh (hlA.trans_le (min_le_left _ _)) z hz ν
  have h1 := hb h hh (hlA.trans_le (min_le_right _ _)) z hz
  have e : D22 M f h z ν 0 = deriv (fun θ => partTh (fun p : ℂ × ℂ => TSol M h p.1 p.2 z
      + TSol M h (-p.1) (-p.2) z) (0, θ)) 0 := by
    unfold D22 hes22
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_imStrip 1).mem_nhds (by simp : (0 : ℂ) ∈ {θ : ℂ | |θ.im| < 1})]
      with θ hθ
    have hθ' : |(-θ).im| < 1 := by
      rw [Complex.neg_im, abs_neg]
      exact hθ
    -- the left-hand side
    have h2 : HasDerivAt (fun θ' => TF (cMf M f z 0) (ν, 1 / h) (0, 0, θ')
        + TF (cMf M f z 0) (ν, 1 / h) (0, 0, -θ')) _ θ :=
      (hTh' θ hθ).fun_add ((hTh' (-θ) hθ').comp θ (hasDerivAt_neg θ))
    have h3 : (fun θ => Dsym (TF (cMf M f z 0) (ν, 1 / h)) 0 (0, θ))
        = fun θ' => TF (cMf M f z 0) (ν, 1 / h) (0, 0, θ')
          + TF (cMf M f z 0) (ν, 1 / h) (0, 0, -θ') := by
      funext θ'
      simp [Dsym]
    rw [h3, h2.deriv]
    -- the right-hand side
    have h4 := analyticAt_D_zero hT two_pos (by linarith [three_half_lt_aSing] : κ₁ * h < aSing)
      (by linarith : ‖z‖ < R₀ + 1) hθ
    rw [← (hasDerivAt_slice_snd h4.differentiableAt).deriv]
    have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
      have := seg_mem_D (ϱ₁ := 1) (κ₁ := κ₁) (h := h) (ϱ₂ := 2) two_pos (y := 0)
        (by rw [abs_zero]; linarith [three_half_lt_aSing])
      simpa using this
    have hdT : ∀ θ : ℂ, |θ.im| < 1 → DifferentiableAt ℂ (fun θ' => TSol M h 0 θ' z) θ := by
      intro θ hθ
      have h5 := hT.analytic (0, θ, z) ⟨h0D, hθ, by rw [mem_ball_zero_iff]; linarith⟩
      exact (AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => TSol M h p.1 p.2.1 p.2.2)
        (f := fun θ' : ℂ => ((0, θ', z) : ℂ × ℂ × ℂ)) (x := θ) h5
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))).differentiableAt
    have h6 : HasDerivAt (fun θ' => TSol M h 0 θ' z + TSol M h 0 (-θ') z) _ θ :=
      (hdT θ hθ).hasDerivAt.fun_add ((hdT (-θ) hθ').hasDerivAt.comp θ (hasDerivAt_neg θ))
    simp only [neg_zero]
    rw [h6.deriv]
  rw [e]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **`|D₂₂(0)| ≤ C h^{-1} e^{-2a/h}`** for `M` of period `π` (Step 1 of Section 10.1). -/
theorem hes22_zero {M : TrigPoly} (hM : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ,
      ‖D22 M f h z ν 0‖ ≤ C / h * Real.exp (-(2 * aSing / h)) := by
  have h := hes22_zero_N hM two_pos hM2 f hR₀
  push_cast at h
  exact h

end Two

end Separatrix.Dynamics
