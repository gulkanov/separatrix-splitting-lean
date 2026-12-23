module

public import Separatrix.Laplace.GammaJ
public import Separatrix.Laplace.SeriesB

/-!
# Lemma 11.4: the coefficients of `χ` (Section 11.1)

For the profiles `g_t = M + t p` with the hypothesis `H t : H1 (M + t p)` for every real `t`:

`lemma_11_4`: for every `k`, `t ↦ [z^k] χ[z(M + t p)]` is a polynomial `P` of degree at most `k`,
and its coefficient of `t` is `lim_{x → +∞} (-4i e^x/x²) [w^u_k - w^s_k]^{[1]}(x)`.
`lemma_11_4_B` is the form of the paper, with the limit `lim (-i e^x) ∂ₓ[B^u_k - B^s_k]^{[1]}(x)`
(`∂ₓB^b_k = 4w^b_k/x²`, `SeriesB.lean`).

The proof follows the paper. `χ_x(z) = i e^x 𝓙^{[1]}(x; z)` is bounded by `C₈` and tends to
`χ[zg]` (items 1, 2 of Lemma 8.2), so its Taylor coefficients, Cauchy integrals over a circle,
converge by dominated convergence (the paper uses Vitali's theorem here).
By Fubini, `[z^k] χ_x = -4i e^x x^{-2} [γ^u_k - γ^s_k]^{[1]}(x)`, which is a
polynomial in `t` by `Sol.interp`; its values at the nodes `t = 0, …, k` determine it.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## Modes and Taylor coefficients -/

theorem mode_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (n : ℤ) :
    mode n (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, mode n (f i) := by
  simp only [mode, Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi =>
    ((continuous_cexp_mode n).mul (hf i hi)).intervalIntegrable _ _

/-- **Fubini** for continuous functions on a rectangle. -/
theorem intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {G : ℝ → ℝ → ℂ}
    (hG : Continuous (Function.uncurry G)) :
    ∫ x in a..b, ∫ y in c..d, G x y = ∫ y in c..d, ∫ x in a..b, G x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- **A Taylor coefficient of a Fourier mode is the mode of the Taylor coefficients.** -/
theorem coeffZ_mode {r : ℝ} (hr : 0 < r) (k : ℕ) (n : ℤ) {J : ℝ → ℂ → ℂ}
    (hJ : ContinuousOn (fun q : ℝ × ℂ => J q.1 q.2) (univ ×ˢ sphere (0 : ℂ) r)) :
    coeffZ r k (fun z => mode n fun θ => J θ z) = mode n fun θ => coeffZ r k (J θ) := by
  have hsph : ∀ θ' : ℝ, circleMap 0 r θ' ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le
  set G : ℝ → ℝ → ℂ := fun θ' θ => circleMap 0 r θ' * I * ((circleMap 0 r θ' ^ (k + 1))⁻¹ *
    (cexp (-((n : ℂ) * θ * I)) * J θ (circleMap 0 r θ'))) with hGdef
  have hJc : Continuous fun q : ℝ × ℝ => J q.2 (circleMap 0 r q.1) :=
    hJ.comp_continuous (continuous_snd.prodMk ((continuous_circleMap 0 r).comp continuous_fst))
      fun q => ⟨mem_univ _, hsph q.1⟩
  have hG : Continuous (Function.uncurry G) :=
    (((continuous_circleMap 0 r).comp continuous_fst).mul continuous_const).mul
      (((continuous_inv_circleMap_pow hr (k + 1)).comp continuous_fst).mul
        (((continuous_cexp_mode n).comp continuous_snd).mul hJc))
  have hswap := intervalIntegral_swap Real.two_pi_pos.le Real.two_pi_pos.le hG
  simp only [coeffZ_eq_integral, mode]
  calc _ = (2 * π * I)⁻¹ * ∫ θ' in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, G θ' θ := by
          congr 1
          refine intervalIntegral.integral_congr fun θ' _ => ?_
          simp only [hGdef]
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    _ = (2 * π * I)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ∫ θ' in (0 : ℝ)..2 * π, G θ' θ := by rw [hswap]
    _ = _ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          simp only [hGdef]
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ' _ => ?_
          ring

/-- A mode is continuous in a parameter. -/
theorem continuousOn_mode {V : Set ℂ} {J : ℝ → ℂ → ℂ}
    (hJ : ContinuousOn (fun q : ℝ × ℂ => J q.1 q.2) (univ ×ˢ V)) (n : ℤ) :
    ContinuousOn (fun z => mode n fun θ => J θ z) V := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hG : Continuous fun q : V × ℝ => J q.2 q.1 :=
    hJ.comp_continuous (f := fun q : V × ℝ => (q.2, (q.1 : ℂ)))
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))
      fun q => ⟨mem_univ _, q.1.property⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : V) (θ : ℝ) => cexp (-((n : ℂ) * θ * I)) * J θ z)
    (((continuous_cexp_mode n).comp continuous_snd).mul hG) 0 (2 * π)

/-! ## The functions `χ_x` -/

namespace H1

variable {g : ℂ → ℂ} (H : H1 g)

/-- `χ_x(z) = i e^x 𝓙^{[1]}(x; z)`; it tends to `χ[zg]` as `x → +∞` (item 2 of Lemma 8.2). -/
def χx (x : ℝ) (z : ℂ) : ℂ :=
  I * Real.exp x * ((2 * π : ℂ)⁻¹ *
    mode 1 (fun θ : ℝ => H.φu (-(I * x)) θ z - H.φs (-(I * x)) θ z))

theorem analytic3_φu : Analytic3 (sectorU H.κ H.β₀ H.β₂) H.σ H.R₀ H.φu := H.analytic_u

theorem analytic3_φs : Analytic3 (sectorS H.κ H.β₀ H.β₂) H.σ H.R₀ H.φs := H.analytic_s

/-- `𝓙(x, θ; z)` is continuous in `(θ, z)` for real `x > κ₆`. -/
theorem continuousOn_J {x : ℝ} (hx : H.κ < x) :
    ContinuousOn (fun q : ℝ × ℂ => H.φu (-(I * x)) q.1 q.2 - H.φs (-(I * x)) q.1 q.2)
      (univ ×ˢ ball (0 : ℂ) H.R₀) := by
  have hm : ∀ {D : Set ℂ}, -(I * (x : ℂ)) ∈ D → Set.MapsTo
      (fun q : ℝ × ℂ => (-(I * (x : ℂ)), (q.1 : ℂ), q.2)) (univ ×ˢ ball (0 : ℂ) H.R₀)
      (D ×ˢ strip H.σ ×ˢ ball (0 : ℂ) H.R₀) := fun hD q hq =>
    ⟨hD, ofReal_mem_strip H.hσ q.1, hq.2⟩
  have hc : Continuous fun q : ℝ × ℂ => (-(I * (x : ℂ)), (q.1 : ℂ), q.2) :=
    continuous_const.prodMk ((continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
  exact (H.analytic3_φu.continuousOn.comp hc.continuousOn (hm (neg_I_mul_mem_sectorU hx))).sub
    (H.analytic3_φs.continuousOn.comp hc.continuousOn (hm (neg_I_mul_mem_sectorS hx)))

theorem continuousOn_χx {x : ℝ} (hx : H.κ < x) : ContinuousOn (H.χx x) (ball (0 : ℂ) H.R₀) :=
  continuousOn_const.mul (continuousOn_const.mul (continuousOn_mode (H.continuousOn_J hx) 1))

/-- `|χ_x| ≤ C₈` for `x ≥ x₈` (item 1 of Lemma 8.2). -/
theorem norm_χx_le {x : ℝ} (hx : H.x₈ ≤ x) {z : ℂ} (hz : z ∈ ball (0 : ℂ) H.R₀) :
    ‖H.χx x z‖ ≤ H.C₈ := by
  have hm : ‖mode 1 (fun θ : ℝ => H.φu (-(I * x)) θ z - H.φs (-(I * x)) θ z)‖
      ≤ H.C₈ * Real.exp (-x) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul, norm_cexp_mode, one_mul]
    exact H.stokes_bound x hx θ z hz
  have hπ : 0 < 2 * π := Real.two_pi_pos
  rw [sub_zero, abs_of_pos hπ] at hm
  have he : ‖((Real.exp x : ℝ) : ℂ)‖ = Real.exp x := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [χx, norm_mul, norm_mul, norm_I, one_mul, he, norm_mul, norm_inv, h2π]
  calc Real.exp x * ((2 * π)⁻¹ * ‖mode 1 (fun θ : ℝ => H.φu (-(I * x)) θ z
          - H.φs (-(I * x)) θ z)‖)
      ≤ Real.exp x * ((2 * π)⁻¹ * (H.C₈ * Real.exp (-x) * (2 * π))) := by gcongr
    _ = H.C₈ := by
        rw [Real.exp_neg]
        field_simp

/-- **The Taylor coefficients of `χ_x` converge** to those of `χ[zg]` (dominated convergence on
the circle `|z| = R₀/2`). -/
theorem tendsto_coeffZ_χx (k : ℕ) :
    Tendsto (fun x : ℝ => coeffZ H.rc k (H.χx x)) atTop (𝓝 (coeffZ H.rc k H.χ)) := by
  have hsph : ∀ θ' : ℝ, circleMap 0 H.rc θ' ∈ sphere (0 : ℂ) H.rc :=
    circleMap_mem_sphere 0 H.rc_pos.le
  have hball : ∀ θ' : ℝ, circleMap 0 H.rc θ' ∈ ball (0 : ℂ) H.R₀ :=
    fun θ' => sphere_subset_ball H.rc_lt (hsph θ')
  simp only [coeffZ_eq_integral]
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => H.rc * (H.rc ^ (k + 1))⁻¹ * H.C₈) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_gt_atTop H.κ] with x hx
    exact (continuous_coeffZ_integrand H.rc_pos k
      ((H.continuousOn_χx hx).mono (sphere_subset_ball H.rc_lt))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop H.x₈] with x hx
    refine Eventually.of_forall fun θ' _ => ?_
    have h1 : ‖circleMap 0 H.rc θ' * I *
          ((circleMap 0 H.rc θ' ^ (k + 1))⁻¹ * H.χx x (circleMap 0 H.rc θ'))‖
        = H.rc * (H.rc ^ (k + 1))⁻¹ * ‖H.χx x (circleMap 0 H.rc θ')‖ := by
      simp only [norm_mul, norm_inv, norm_pow, norm_circleMap_zero, norm_I, abs_of_pos H.rc_pos,
        mul_one]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (H.norm_χx_le hx (hball θ'))
      (by have := H.rc_pos; positivity)
  · refine Eventually.of_forall fun θ' _ => ?_
    exact ((H.stokes_limit _ (hball θ')).const_mul _).const_mul _

/-- `[z^k] φ^u(-ix, θ, ·) = -4 x^{-2} γ^u_k(x, θ)`. -/
theorem coeffZ_φu (k : ℕ) {x : ℝ} (hx : H.κ < x) (θ : ℝ) :
    coeffZ H.rc k (H.φu (-(I * x)) θ) = -4 / (x : ℂ) ^ 2 * H.gU k x θ := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [H.hκ])
  have h : H.gU k x θ = (-(I * x)) ^ 2 / 4 * coeffZ H.rc k (H.φu (-(I * x)) θ) :=
    coeffZ_const_mul _ _ _ _
  rw [h, neg_I_mul_sq]
  field_simp

theorem coeffZ_φs (k : ℕ) {x : ℝ} (hx : H.κ < x) (θ : ℝ) :
    coeffZ H.rc k (H.φs (-(I * x)) θ) = -4 / (x : ℂ) ^ 2 * H.gS k x θ := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [H.hκ])
  have h : H.gS k x θ = (-(I * x)) ^ 2 / 4 * coeffZ H.rc k (H.φs (-(I * x)) θ) :=
    coeffZ_const_mul _ _ _ _
  rw [h, neg_I_mul_sq]
  field_simp

/-- **`[z^k] χ_x = -4i e^x x^{-2} [γ^u_k - γ^s_k]^{[1]}(x)`** for real `x > κ₆`. -/
theorem coeffZ_χx (k : ℕ) {x : ℝ} (hx : H.κ < x) :
    coeffZ H.rc k (H.χx x)
      = -4 * I * Real.exp x / (x : ℂ) ^ 2 *
        ((2 * π : ℂ)⁻¹ * mode 1 (fun θ => H.gU k x θ - H.gS k x θ)) := by
  have hJ := H.continuousOn_J hx
  have e : H.χx x = fun z => (I * Real.exp x * (2 * π : ℂ)⁻¹) *
      mode 1 (fun θ : ℝ => H.φu (-(I * x)) θ z - H.φs (-(I * x)) θ z) := by
    funext z
    simp only [χx]
    ring
  rw [e, coeffZ_const_mul, coeffZ_mode H.rc_pos k 1 (hJ.mono (prod_mono le_rfl
    (sphere_subset_ball H.rc_lt)))]
  have hθ : ∀ θ : ℝ, coeffZ H.rc k (fun z => H.φu (-(I * x)) θ z - H.φs (-(I * x)) θ z)
      = -4 / (x : ℂ) ^ 2 * (H.gU k x θ - H.gS k x θ) := by
    intro θ
    rw [coeffZ_sub H.rc_pos H.rc_lt
      (H.analytic3_φu.differentiableOn_z (neg_I_mul_mem_sectorU hx) (ofReal_mem_strip H.hσ θ))
      (H.analytic3_φs.differentiableOn_z (neg_I_mul_mem_sectorS hx) (ofReal_mem_strip H.hσ θ)),
      H.coeffZ_φu k hx θ, H.coeffZ_φs k hx θ]
    ring
  simp only [hθ]
  rw [mode_const_mul]
  ring

end H1

/-! ## Lemma 11.4 -/

section Family

variable {M p : ℂ → ℂ} (H : ∀ t : ℝ, H1 (fun θ => M θ + t * p θ))

/-- For real `x` beyond the vertices of the sectors of `t` and of the nodes, `[z^k] χ_x(t)` is the
interpolant of its values at the nodes. -/
theorem coeffZ_χx_interp (k : ℕ) (t : ℝ) {x : ℝ} (hxt : (H t).κ < x)
    (hxl : ∀ l ∈ Finset.range (k + 1), (H l).κ < x) :
    coeffZ (H t).rc k ((H t).χx x)
      = ∑ l ∈ Finset.range (k + 1), lag k l t * coeffZ (H l).rc k ((H l).χx x) := by
  have hU : (x : ℂ) ∈ (solU H).Dom k := fun l hl => (H l).ofReal_mem_domU (hxl l hl)
  have hS : (x : ℂ) ∈ (solS H).Dom k := fun l hl => (H l).ofReal_mem_domS (hxl l hl)
  have hcont : ∀ l ∈ Finset.range (k + 1),
      Continuous fun θ => lag k l t * ((H l).gU k x θ - (H l).gS k x θ) := fun l hl =>
    continuous_const.mul ((((H l).reg_gU k).continuous_θ ((H l).ofReal_mem_domU (hxl l hl))).sub
      (((H l).reg_gS k).continuous_θ ((H l).ofReal_mem_domS (hxl l hl))))
  have hdiff : (fun θ => (H t).gU k x θ - (H t).gS k x θ)
      = fun θ => ∑ l ∈ Finset.range (k + 1), lag k l t * ((H l).gU k x θ - (H l).gS k x θ) := by
    funext θ
    have h1 := (solU H).interp k t x ((H t).ofReal_mem_domU hxt) hU θ
    have h2 := (solS H).interp k t x ((H t).ofReal_mem_domS hxt) hS θ
    change (H t).gU k x θ = ∑ l ∈ Finset.range (k + 1), lag k l t * (H l).gU k x θ at h1
    change (H t).gS k x θ = ∑ l ∈ Finset.range (k + 1), lag k l t * (H l).gS k x θ at h2
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [(H t).coeffZ_χx k hxt, hdiff, mode_finsetSum _ hcont]
  simp only [mode_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(H l).coeffZ_χx k (hxl l hl)]
  ring

/-- **Lemma 11.4.** For every `k`, `t ↦ [z^k] χ[z(M + t p)]` is a polynomial `P` of degree at most
`k`, and its coefficient of `t` is `lim_{x → +∞} (-4i e^x/x²) [w^u_k - w^s_k]^{[1]}(x)`. -/
theorem lemma_11_4 (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧
      (∀ t : ℝ, coeffZ (H t).rc k (H t).χ = P.eval (t : ℂ)) ∧
      Tendsto (fun x : ℝ => -4 * I * Real.exp x / (x : ℂ) ^ 2 *
          ((2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).w k x θ - (solS H).w k x θ)))
        atTop (𝓝 (P.coeff 1)) := by
  set L : ℕ → ℂ := fun l => coeffZ (H l).rc k (H l).χ with hL
  refine ⟨∑ l ∈ Finset.range (k + 1), Polynomial.C (L l) * lagB k l, ?_, fun t => ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_lagB hl).le
  · -- the value at `t`
    obtain ⟨x₀, _, -, -, hT⟩ := exists_common H
      (insert t ((Finset.range (k + 1)).image fun l : ℕ => (l : ℝ)))
    have hev : ∀ᶠ x : ℝ in atTop, coeffZ (H t).rc k ((H t).χx x)
        = ∑ l ∈ Finset.range (k + 1), lag k l t * coeffZ (H l).rc k ((H l).χx x) := by
      filter_upwards [eventually_gt_atTop x₀] with x hx
      refine coeffZ_χx_interp H k t ?_ fun l hl => ?_
      · exact ((hT t (Finset.mem_insert_self _ _)).1).trans hx
      · exact ((hT l (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl))).1).trans hx
    have h1 := (H t).tendsto_coeffZ_χx k
    have h2 : Tendsto (fun x : ℝ => ∑ l ∈ Finset.range (k + 1),
        lag k l t * coeffZ (H l).rc k ((H l).χx x)) atTop
        (𝓝 (∑ l ∈ Finset.range (k + 1), lag k l t * L l)) :=
      tendsto_finsetSum _ fun l _ => ((H l).tendsto_coeffZ_χx k).const_mul _
    have h3 := tendsto_nhds_unique (h1.congr' hev) h2
    rw [h3, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, lag, mul_comm]
  · -- the coefficient of `t`
    obtain ⟨x₀, _, -, -, hT⟩ := exists_common H
      ((Finset.range (k + 1)).image fun l : ℕ => (l : ℝ))
    have hcoeff : (∑ l ∈ Finset.range (k + 1), Polynomial.C (L l) * lagB k l).coeff 1
        = ∑ l ∈ Finset.range (k + 1), (lagB k l).coeff 1 * L l := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_C_mul, mul_comm]
    rw [hcoeff]
    have h2 : Tendsto (fun x : ℝ => ∑ l ∈ Finset.range (k + 1),
        (lagB k l).coeff 1 * coeffZ (H l).rc k ((H l).χx x)) atTop
        (𝓝 (∑ l ∈ Finset.range (k + 1), (lagB k l).coeff 1 * L l)) :=
      tendsto_finsetSum _ fun l _ => ((H l).tendsto_coeffZ_χx k).const_mul _
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hxl : ∀ l ∈ Finset.range (k + 1), (H l).κ < x := fun l hl =>
      ((hT l (Finset.mem_image_of_mem _ hl)).1).trans hx
    have hcont : ∀ l ∈ Finset.range (k + 1), Continuous fun θ =>
        (lagB k l).coeff 1 * ((H l).gU k x θ - (H l).gS k x θ) := fun l hl =>
      continuous_const.mul ((((H l).reg_gU k).continuous_θ ((H l).ofReal_mem_domU (hxl l hl))).sub
        (((H l).reg_gS k).continuous_θ ((H l).ofReal_mem_domS (hxl l hl))))
    have hw : (fun θ => (solU H).w k x θ - (solS H).w k x θ)
        = fun θ => ∑ l ∈ Finset.range (k + 1),
          (lagB k l).coeff 1 * ((H l).gU k x θ - (H l).gS k x θ) := by
      funext θ
      change ∑ l ∈ Finset.range (k + 1), (lagB k l).coeff 1 * (H l).gU k x θ
          - ∑ l ∈ Finset.range (k + 1), (lagB k l).coeff 1 * (H l).gS k x θ = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hw, mode_finsetSum _ hcont]
    simp only [mode_const_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(H l).coeffZ_χx k (hxl l hl)]
    ring

/-- **Lemma 11.4** in the form of the paper:
`[t^1][z^k] χ[z(M + t p)] = lim_{x → +∞} (-i e^x) ∂ₓ[B^u_k - B^s_k]^{[1]}(x)`. -/
theorem lemma_11_4_B (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧
      (∀ t : ℝ, coeffZ (H t).rc k (H t).χ = P.eval (t : ℂ)) ∧
      Tendsto (fun x : ℝ => -I * Real.exp x * deriv (fun y : ℝ =>
          (2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).B k y θ - (solS H).B k y θ)) x)
        atTop (𝓝 (P.coeff 1)) := by
  obtain ⟨P, hdeg, hval, hlim⟩ := lemma_11_4 H k
  refine ⟨P, hdeg, hval, hlim.congr' ?_⟩
  obtain ⟨x₀, _, -, -, hT⟩ := exists_common H
    ((Finset.range (k + 1)).image fun l : ℕ => (l : ℝ))
  have hX0 : (0 : ℝ) ≤ max x₀ 0 := le_max_right _ _
  have hκ : ∀ l ∈ Finset.range (k + 1), ∀ y : ℝ, max x₀ 0 < y → (H l).κ < y := fun l hl y hy =>
    ((hT l (Finset.mem_image_of_mem _ hl)).1).trans (lt_of_le_of_lt (le_max_left _ _) hy)
  have hXU : ∀ y : ℝ, max x₀ 0 < y → (y : ℂ) ∈ (solU H).Dom k := fun y hy l hl =>
    (H l).ofReal_mem_domU (hκ l hl y hy)
  have hXS : ∀ y : ℝ, max x₀ 0 < y → (y : ℂ) ∈ (solS H).Dom k := fun y hy l hl =>
    (H l).ofReal_mem_domS (hκ l hl y hy)
  filter_upwards [eventually_gt_atTop (max x₀ 0)] with x hx
  have hdU := Sol.hasDerivAt_mode_B hX0 hXU 1 hx
  have hdS := Sol.hasDerivAt_mode_B hX0 hXS 1 hx
  have e : (fun y : ℝ => (2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).B k y θ - (solS H).B k y θ))
      =ᶠ[𝓝 x] fun y => (2 * π : ℂ)⁻¹ *
        ((mode 1 fun θ => (solU H).B k y θ) - mode 1 fun θ => (solS H).B k y θ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [mode_sub (Sol.continuous_B hX0 hXU hy) (Sol.continuous_B hX0 hXS hy)]
  have hd : HasDerivAt (fun y : ℝ => (2 * π : ℂ)⁻¹ *
      ((mode 1 fun θ => (solU H).B k y θ) - mode 1 fun θ => (solS H).B k y θ))
      ((2 * π : ℂ)⁻¹ *
        ((mode 1 fun θ => (solU H).bInt k θ x) - mode 1 fun θ => (solS H).bInt k θ x)) x :=
    (hdU.sub hdS).const_mul _
  rw [e.deriv_eq, hd.deriv,
    ← mode_sub (Sol.continuous_bInt_θ hXU hx) (Sol.continuous_bInt_θ hXS hx)]
  have hb : (fun θ => (solU H).bInt k θ x - (solS H).bInt k θ x)
      = fun θ => 4 / (x : ℂ) ^ 2 * ((solU H).w k x θ - (solS H).w k x θ) := by
    funext θ
    simp only [Sol.bInt]
    ring
  rw [hb, mode_const_mul]
  ring

end Family

end Separatrix.Laplace
