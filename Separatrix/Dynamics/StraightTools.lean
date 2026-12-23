module

public import Separatrix.Dynamics.FourierTransport2

/-!
# Tools for Lemma 7.2 in the paper's form

Section 7.2.

* `exists_bound_periodic`: a function continuous on `U × 𝕋²_{r'}` and `2π`-periodic in the angles
  is bounded on `[y₁, y₂] × 𝕋²_r`, `r < r'`.
* `SolTr`: the assumptions of item 5 of Lemma 7.2 on `𝒟` and `S`: `𝒟(y, α)` is of class `C¹`,
  analytic and `2π`-periodic in the angles, and `(1 + E) ∂_u 𝒟 + ω · ∂_α 𝒟 = S` on the segment
  `u = iy` (`∂_u = -i ∂_y`); `SolTr.continuousOn_S`, `SolTr.periodic_S`: then `S` is continuous and
  periodic.
* `cK_evalF`: the Fourier coefficients of `Σ_k f_k(y) e^{ik·α}` are `f_k(y)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

/-- The closed strip over one period is compact. -/
theorem isCompact_cell (r : ℝ) : IsCompact {α : ℂ × ℂ | α.1 ∈ Icc 0 (2 * π) ×ℂ Icc (-r) r ∧
    α.2 ∈ Icc 0 (2 * π) ×ℂ Icc (-r) r} := by
  have h1 : IsCompact (Icc 0 (2 * π) ×ℂ Icc (-r) r) := isCompact_Icc.reProdIm isCompact_Icc
  exact h1.prod h1

/-- Every point of `𝕋²_r` can be shifted by a period to the cell `[0, 2π]²`. -/
theorem exists_shift_cell {r : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip r) :
    ∃ m : ℤ × ℤ, α + angShift m ∈ {α : ℂ × ℂ | α.1 ∈ Icc 0 (2 * π) ×ℂ Icc (-r) r ∧
      α.2 ∈ Icc 0 (2 * π) ×ℂ Icc (-r) r} := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h1 : ∀ x : ℝ, ∃ n : ℤ, x + 2 * π * n ∈ Icc 0 (2 * π) := by
    intro x
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hpi x 0
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, zero_add] at hn
    rw [mul_comm (2 * π) (n : ℝ)]
    exact Ico_subset_Icc_self hn
  obtain ⟨n₁, hn₁⟩ := h1 α.1.re
  obtain ⟨n₂, hn₂⟩ := h1 α.2.re
  have e : ∀ (w : ℂ) (n : ℤ), (w + 2 * (π : ℂ) * n).re = w.re + 2 * π * n ∧
      (w + 2 * (π : ℂ) * n).im = w.im := by
    intro w n
    constructor <;> simp
  refine ⟨(n₁, n₂), ?_, ?_⟩
  · change (α.1 + 2 * (π : ℂ) * n₁) ∈ _
    rw [Complex.mem_reProdIm, (e α.1 n₁).1, (e α.1 n₁).2]
    exact ⟨hn₁, (abs_lt.mp hα.1).1.le, (abs_lt.mp hα.1).2.le⟩
  · change (α.2 + 2 * (π : ℂ) * n₂) ∈ _
    rw [Complex.mem_reProdIm, (e α.2 n₂).1, (e α.2 n₂).2]
    exact ⟨hn₂, (abs_lt.mp hα.2).1.le, (abs_lt.mp hα.2).2.le⟩

/-- **A periodic continuous function is bounded** on `[y₁, y₂] × 𝕋²_r`, `r < r'`. -/
theorem exists_bound_periodic {G : ℝ → ℂ × ℂ → ℂ} {U : Set ℝ} {y₁ y₂ r r' : ℝ} (hr : r < r')
    (hJ : Icc y₁ y₂ ⊆ U)
    (hG : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => G p.1 p.2) (U ×ˢ polyStrip r'))
    (hper : ∀ y ∈ U, ∀ α ∈ polyStrip r', ∀ m, G y (α + angShift m) = G y α) :
    ∃ B, ∀ y ∈ Icc y₁ y₂, ∀ α ∈ polyStrip r, ‖G y α‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := y₁) (b := y₂)).prod (isCompact_cell r)
    |>.exists_bound_of_continuousOn (hG.mono (prod_mono hJ fun α hα => by
      obtain ⟨h1, h2⟩ := hα
      rw [Complex.mem_reProdIm] at h1 h2
      exact ⟨lt_of_le_of_lt (abs_le.mpr h1.2) hr, lt_of_le_of_lt (abs_le.mpr h2.2) hr⟩))
  refine ⟨B, fun y hy α hα => ?_⟩
  obtain ⟨m, hm⟩ := exists_shift_cell hα
  rw [← hper y (hJ hy) α ⟨hα.1.trans hr, hα.2.trans hr⟩ m]
  exact hB (y, α + angShift m) ⟨hy, hm⟩

/-- **The assumptions of Lemma 7.2, item 5**: `𝒟(y, α)` is of class `C¹` on
`(-y_*, y_*) × 𝕋²_ρ`, analytic and `2π`-periodic in the angles, and
`(1 + E) ∂_u 𝒟 + ω · ∂_α 𝒟 = S`, `ω = (ν, 1/h)`, where `∂_u = -i ∂_y` on the segment `u = iy`. -/
structure SolTr (ρ yS ν h : ℝ) (E 𝒟 S : ℝ → ℂ × ℂ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 1 (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (Ioo (-yS) yS ×ˢ polyStrip ρ)
  holo : ∀ y ∈ Ioo (-yS) yS, DifferentiableOn ℂ (𝒟 y) (polyStrip ρ)
  periodic : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ, ∀ m, 𝒟 y (α + angShift m) = 𝒟 y α
  eq : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ,
    (1 + E y α) * (-I * deriv (fun y' => 𝒟 y' α) y)
      + fderiv ℂ (𝒟 y) α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = S y α

section

variable {ρ yS ν h : ℝ} {E 𝒟 S : ℝ → ℂ × ℂ → ℂ}

theorem SolTr.isOpen_dom : IsOpen (Ioo (-yS) yS ×ˢ polyStrip ρ) :=
  isOpen_Ioo.prod (isOpen_polyStrip ρ)

theorem SolTr.hasFDerivAt (H : SolTr ρ yS ν h E 𝒟 S) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip ρ) :
    HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2)
      (fderiv ℝ (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (y, α)) (y, α) :=
  ((H.smooth.contDiffAt (SolTr.isOpen_dom.mem_nhds ⟨hy, hα⟩)).differentiableAt
    (by norm_num)).hasFDerivAt

theorem SolTr.hasFDerivAt_angle (H : SolTr ρ yS ν h E 𝒟 S) {y : ℝ} (hy : y ∈ Ioo (-yS) yS)
    {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ) : HasFDerivAt (𝒟 y) (fderiv ℂ (𝒟 y) α) α :=
  ((H.holo y hy).differentiableAt ((isOpen_polyStrip ρ).mem_nhds hα)).hasFDerivAt

/-- The partial derivatives from the full derivative. -/
theorem SolTr.partials (H : SolTr ρ yS ν h E 𝒟 S) {y : ℝ} (hy : y ∈ Ioo (-yS) yS) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip ρ) :
    HasDerivAt (fun y' => 𝒟 y' α)
      (fderiv ℝ (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (y, α) (1, 0)) y ∧
    ∀ v : ℂ × ℂ, fderiv ℂ (𝒟 y) α v
      = fderiv ℝ (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (y, α) (0, v) := by
  have h0 := H.hasFDerivAt hy hα
  constructor
  · have h1 : HasDerivAt (fun y' : ℝ => ((y', α) : ℝ × (ℂ × ℂ))) (1, 0) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y α)
    exact h0.comp_hasDerivAt y h1
  · intro v
    have h1 : HasFDerivAt (fun α' : ℂ × ℂ => ((y, α') : ℝ × (ℂ × ℂ)))
        (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)) α := hasFDerivAt_prodMk_right y α
    have h2 := h0.comp α h1
    have h3 := (H.hasFDerivAt_angle hy hα).restrictScalars ℝ
    have h4 := h3.unique h2
    have h5 := congrArg (fun L => L v) h4
    simpa using h5

theorem SolTr.continuousOn_S (H : SolTr ρ yS ν h E 𝒟 S)
    (hE : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => E p.1 p.2) (Ioo (-yS) yS ×ˢ polyStrip ρ)) :
    ContinuousOn (fun p : ℝ × (ℂ × ℂ) => S p.1 p.2) (Ioo (-yS) yS ×ˢ polyStrip ρ) := by
  have hL := H.smooth.continuousOn_fderiv_of_isOpen SolTr.isOpen_dom le_rfl
  have h1 : ContinuousOn (fun p : ℝ × (ℂ × ℂ) =>
      (1 + E p.1 p.2) * (-I * fderiv ℝ (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) p (1, 0))
        + fderiv ℝ (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) p (0, ((ν : ℂ), ((1 / h : ℝ) : ℂ))))
      (Ioo (-yS) yS ×ˢ polyStrip ρ) :=
    ((continuousOn_const.add hE).mul (continuousOn_const.mul
      (hL.clm_apply continuousOn_const))).add (hL.clm_apply continuousOn_const)
  refine h1.congr fun p hp => ?_
  obtain ⟨h2, h3⟩ := H.partials hp.1 hp.2
  rw [← H.eq p.1 hp.1 p.2 hp.2, h2.deriv, h3]

theorem SolTr.periodic_S (H : SolTr ρ yS ν h E 𝒟 S)
    (hE : ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ, ∀ m, E y (α + angShift m) = E y α) :
    ∀ y ∈ Ioo (-yS) yS, ∀ α ∈ polyStrip ρ, ∀ m, S y (α + angShift m) = S y α := by
  intro y hy α hα m
  have hα' := polyStrip_add_angShift hα m
  rw [← H.eq y hy _ hα', ← H.eq y hy α hα, hE y hy α hα m]
  have h1 : deriv (fun y' => 𝒟 y' (α + angShift m)) y = deriv (fun y' => 𝒟 y' α) y := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
    exact H.periodic y' hy' α hα m
  have h2 : fderiv ℂ (𝒟 y) (α + angShift m) = fderiv ℂ (𝒟 y) α := by
    rw [← fderiv_comp_add_right]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_polyStrip ρ).mem_nhds hα] with β hβ
    exact H.periodic y hy β hβ m
  rw [h1, h2]

end

/-! ## The Fourier coefficients of a series -/

/-- `c_n(e^{imw}) = δ_{mn}`. -/
theorem fcoeff_exp (m n : ℤ) : fcoeff (fun w => cexp (I * (m * w))) n = if m = n then 1 else 0 := by
  unfold fcoeff
  have hpi : (2 * (π : ℂ)) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this]
  have e : ∀ x : ℝ, cexp (I * (m * x)) * cexp (-(I * n * x)) = cexp (I * (m - n) * x) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [e]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero]
    rw [Complex.real_smul]
    push_cast
    field_simp
  · have hc : I * ((m : ℂ) - n) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)
      exact_mod_cast hmn
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (I * ((m : ℂ) - n) * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show I * ((m : ℂ) - n) * ((2 * π : ℝ) : ℂ) = ((m - n : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1]
    simp

/-- The harmonic `e^{ij·α}` has the coefficients `δ_{jk}`. -/
theorem cK_exp (j k : ℤ × ℤ) :
    cK (fun α => cexp (I * (j.1 * α.1 + j.2 * α.2))) k = if j = k then 1 else 0 := by
  unfold cK
  rw [fcoeff2_eq]
  have e : (fun w₂ : ℂ => fcoeff (fun w₁ : ℂ => cexp (I * (j.1 * w₁ + j.2 * w₂))) k.1)
      = fun w₂ => (if j.1 = k.1 then 1 else 0) * cexp (I * (j.2 * w₂)) := by
    funext w₂
    rw [← fcoeff_exp, mul_comm (fcoeff _ _), ← fcoeff_const_mul]
    congr 1
    funext w₁
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e, fcoeff_const_mul, fcoeff_exp]
  by_cases h1 : j.1 = k.1 <;> by_cases h2 : j.2 = k.2 <;> simp [h1, h2, Prod.ext_iff]

theorem continuous_harmonic (j : ℤ × ℤ) (c : ℂ) :
    Continuous fun p : ℝ × ℝ => c * cexp (I * (j.1 * (p.1 : ℂ) + j.2 * (p.2 : ℂ))) := by
  fun_prop

theorem norm_harmonic_real (j : ℤ × ℤ) (x : ℝ × ℝ) :
    ‖cexp (I * (j.1 * (x.1 : ℂ) + j.2 * (x.2 : ℂ)))‖ = 1 := by
  rw [show I * ((j.1 : ℂ) * (x.1 : ℂ) + j.2 * (x.2 : ℂ))
    = ((j.1 * x.1 + j.2 * x.2 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- **The Fourier coefficients of an absolutely convergent series** `Σ_j c_j e^{ij·α}` are
`c_k`. -/
theorem cK_tsum {c : ℤ × ℤ → ℂ} (hc : Summable fun j => ‖c j‖) (k : ℤ × ℤ) :
    cK (fun α => ∑' j : ℤ × ℤ, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) k = c k := by
  have hb : ∀ (j : ℤ × ℤ) (x : ℝ × ℝ),
      ‖c j * cexp (I * (j.1 * (x.1 : ℂ) + j.2 * (x.2 : ℂ)))‖ ≤ ‖c j‖ := fun j x => by
    rw [norm_mul, norm_harmonic_real, mul_one]
  have hs : ∀ x : ℝ × ℝ, Summable fun j : ℤ × ℤ =>
      c j * cexp (I * (j.1 * (x.1 : ℂ) + j.2 * (x.2 : ℂ))) := fun x =>
    Summable.of_norm_bounded hc fun j => hb j x
  have hcont : Continuous fun x : ℝ × ℝ => ∑' j : ℤ × ℤ,
      c j * cexp (I * (j.1 * (x.1 : ℂ) + j.2 * (x.2 : ℂ))) :=
    continuous_tsum (fun j => continuous_harmonic j (c j)) hc fun j x => hb j x
  -- the finite sums
  have hfin : ∀ s : Finset (ℤ × ℤ),
      cK (fun α => ∑ j ∈ s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) k
        = ∑ j ∈ s, if j = k then c j else 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h1 := cK_const_mul 0 (fun _ => (0 : ℂ)) k
      simpa using h1
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ← ih]
      have e : (fun α : ℂ × ℂ => ∑ j ∈ insert i s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2)))
          = fun α => c i * cexp (I * (i.1 * α.1 + i.2 * α.2))
            + ∑ j ∈ s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2)) := by
        funext α
        rw [Finset.sum_insert hi]
      rw [e, cK_add (F := fun α => c i * cexp (I * (i.1 * α.1 + i.2 * α.2)))
        (G := fun α => ∑ j ∈ s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2)))
        (continuous_harmonic i (c i))
        (continuous_finsetSum _ fun j _ => continuous_harmonic j (c j)), cK_const_mul, cK_exp]
      split_ifs <;> simp
  -- the passage to the limit
  have hlim : HasSum (fun j => if j = k then c j else 0)
      (cK (fun α => ∑' j : ℤ × ℤ, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) k) := by
    rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
      (tendsto_tsum_compl_atTop_zero fun j => ‖c j‖)
    rw [← hfin s, norm_sub_rev]
    have hcs : Continuous fun x : ℝ × ℝ => ∑ j ∈ s,
        c j * cexp (I * (j.1 * (x.1 : ℂ) + j.2 * (x.2 : ℂ))) :=
      continuous_finsetSum _ fun j _ => continuous_harmonic j (c j)
    have e1 : cK (fun α => ∑' j : ℤ × ℤ, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) k
        - cK (fun α => ∑ j ∈ s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) k
        = cK (fun α => (∑' j : ℤ × ℤ, c j * cexp (I * (j.1 * α.1 + j.2 * α.2)))
          + (-1) * ∑ j ∈ s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) k := by
      rw [cK_add (F := fun α => ∑' j : ℤ × ℤ, c j * cexp (I * (j.1 * α.1 + j.2 * α.2)))
        (G := fun α => (-1) * ∑ j ∈ s, c j * cexp (I * (j.1 * α.1 + j.2 * α.2))) hcont
        (continuous_const.mul hcs), cK_const_mul]
      ring
    rw [e1]
    refine norm_cK_le (hcont.add (continuous_const.mul hcs)) (fun x => ?_) k
    have h1 := (hs x).sum_add_tsum_compl (s := s)
    simp only
    rw [← h1]
    have h2 : ∀ a b : ℂ, a + b + (-1) * a = b := fun a b => by ring
    rw [h2]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (hc.subtype _).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => hb j x
    · exact Summable.tsum_le_tsum (fun j => hb j x)
        ((hc.subtype _).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => hb j x) (hc.subtype _)
  have h1 : HasSum (fun j => if j = k then c j else 0) (c k) := by
    have := hasSum_ite_eq k (c k)
    refine this.congr_fun fun j => ?_
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  exact hlim.unique h1

/-- **The Fourier coefficients of `Σ_k f_k(y) e^{ik·α}`** are `f_k(y)`. -/
theorem cK_evalF {ρ yS : ℝ} (hρ : 0 ≤ ρ) {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) (k : ℤ × ℤ) : cK (fun α => evalF f y α) k = f k y := by
  unfold evalF
  refine cK_tsum (c := fun j => f j y) ?_ k
  refine hf.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
  have h1 : 1 ≤ Real.exp (ρ * kabs j) := Real.one_le_exp (mul_nonneg hρ (kabs_nonneg j))
  have h2 := le_supY (hf.cont j) hy
  calc ‖f j y‖ = 1 * ‖f j y‖ := (one_mul _).symm
    _ ≤ Real.exp (ρ * kabs j) * supY yS (f j) := by gcongr

end Separatrix.Dynamics
