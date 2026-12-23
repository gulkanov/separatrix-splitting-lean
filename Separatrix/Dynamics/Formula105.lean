module

public import Separatrix.Dynamics.KernelFourier
public import Separatrix.Dynamics.Prop22Remainder
public import Separatrix.Dynamics.Theorems23

/-!
# Formula (10.5): the even part of the first variation

Step 3 of Section 10.1. The paper: the first variation for `f_E` on the
section `u = 0` is the sum of the integrals over the two background half-trajectories with the
integrand `f_E(α + ωt)`; by Lemma 10.1 it equals `∫ f_E(α + ωt) 2 cosh^{-2} t dt + O(h)`
uniformly on `𝕋²_{σ/2}`, and
`∫ f_E(α + ωt) 2 cosh^{-2} t dt = Σ_j Σ_{ℓ even} f̂_{j,ℓ} e^{i(jx + ℓθ)} K̂(jν + ℓ/h)
= 4 ⟨f⟩_θ(x) + O(h²)`. Cauchy's inequality transfers this to the second derivatives at zero:
`H_E = diag(4 A_f, 0) + O(h)`.

* `TrigPoly2.evalE`, `TrigPoly2.meanC`, `TrigPoly2.wnorm`: `f_E(x, θ)` at complex arguments,
  `⟨f⟩_θ(x)` and `Σ |f̂_{j,ℓ}| e^{(|j| + |ℓ|) r}`.
* `integral_evalE_kerC`: the expansion in modes with `K̂(jν + ℓ/h)`.
* `norm_integral_evalE_sub_mean`: `|∫ f_E(α + ωt) 2 cosh^{-2} t dt - 4 ⟨f⟩_θ(x)| ≤ C h²` for
  `|Im x|, |Im θ| ≤ r` and `|ν| ≤ ν₀ h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory Separatrix.Borel Separatrix.Laplace

namespace TrigPoly2

/-- `f_E(x, θ) = Σ_j Σ_{ℓ even} f̂_{j,ℓ} e^{i(jx + ℓθ)}` at complex arguments. -/
def evalE (f : TrigPoly2) (x θ : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    (if Even ℓ then (f.coeff (j, ℓ) : ℂ) else 0) * cexp (I * (j * x + ℓ * θ))

/-- `⟨f⟩_θ(x) = Σ_j f̂_{j,0} e^{ijx}`. -/
def meanC (f : TrigPoly2) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, 0) : ℂ) * cexp (I * (j * x))

/-- `‖f‖_r = Σ_{j,ℓ} |f̂_{j,ℓ}| e^{(|j| + |ℓ|) r}`. -/
def wnorm (f : TrigPoly2) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    |f.coeff (j, ℓ)| * Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * r)

theorem wnorm_nonneg (f : TrigPoly2) (r : ℝ) : 0 ≤ f.wnorm r := by
  unfold wnorm
  positivity

end TrigPoly2

/-- `|e^{i(jX + ℓΘ)}| ≤ e^{(|j| + |ℓ|) r}` for `|Im X|, |Im Θ| ≤ r`. -/
theorem norm_cexp_mode_le2 (j ℓ : ℤ) {X Θ : ℂ} {r : ℝ} (hX : |X.im| ≤ r) (hΘ : |Θ.im| ≤ r) :
    ‖cexp (I * (j * X + ℓ * Θ))‖ ≤ Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * r) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (I * ((j : ℂ) * X + (ℓ : ℂ) * Θ)).re = -((j : ℝ) * X.im + (ℓ : ℝ) * Θ.im) := by
    simp
  rw [hre]
  have h1 : -((j : ℝ) * X.im) ≤ |(j : ℝ)| * r := by
    have := neg_abs_le ((j : ℝ) * X.im)
    rw [abs_mul] at this
    have h2 : |(j : ℝ)| * |X.im| ≤ |(j : ℝ)| * r := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    linarith
  have h3 : -((ℓ : ℝ) * Θ.im) ≤ |(ℓ : ℝ)| * r := by
    have := neg_abs_le ((ℓ : ℝ) * Θ.im)
    rw [abs_mul] at this
    have h2 : |(ℓ : ℝ)| * |Θ.im| ≤ |(ℓ : ℝ)| * r := mul_le_mul_of_nonneg_left hΘ (abs_nonneg _)
    linarith
  linarith

/-- `e^{ist} k(t)` is integrable. -/
theorem integrable_cexp_mul_kerC (s : ℝ) : Integrable fun t : ℝ => cexp (I * s * t) * kerC t :=
  integrable_kerC.norm.mono' ((continuous_cexp_I_mul s).mul continuous_kerC).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [norm_mul, norm_cexp_I_mul, one_mul])

/-- **The expansion in modes**:
`∫ f_E(x + νt, θ + t/h) 2 cosh^{-2} t dt = Σ_j Σ_{ℓ even} f̂_{j,ℓ} e^{i(jx + ℓθ)} K̂(jν + ℓ/h)`. -/
theorem integral_evalE_kerC (f : TrigPoly2) (x θ : ℂ) (ν h : ℝ) :
    ∫ t : ℝ, f.evalE (x + ν * t) (θ + t / h) * kerC t
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
          (if Even ℓ then (f.coeff (j, ℓ) : ℂ) else 0) * cexp (I * (j * x + ℓ * θ))
            * Khat ((j : ℝ) * ν + (ℓ : ℝ) / h) := by
  have hmode : ∀ t : ℝ, f.evalE (x + ν * t) (θ + t / h) * kerC t
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
          (if Even ℓ then (f.coeff (j, ℓ) : ℂ) else 0) * cexp (I * (j * x + ℓ * θ))
            * (cexp (I * (((j : ℝ) * ν + (ℓ : ℝ) / h : ℝ) : ℂ) * t) * kerC t) := by
    intro t
    unfold TrigPoly2.evalE
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have e : I * ((j : ℂ) * (x + (ν : ℂ) * (t : ℂ)) + (ℓ : ℂ) * (θ + (t : ℂ) / (h : ℂ)))
        = I * ((j : ℂ) * x + (ℓ : ℂ) * θ)
          + I * (((j : ℝ) * ν + (ℓ : ℝ) / h : ℝ) : ℂ) * t := by
      push_cast
      ring
    rw [e, Complex.exp_add]
    ring
  simp_rw [hmode]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
    (integrable_cexp_mul_kerC _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun ℓ _ => (integrable_cexp_mul_kerC _).const_mul _]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul]
  rfl

/-- `4 ⟨f⟩_θ(x)` as a double sum over the modes with `ℓ = 0`. -/
theorem four_meanC_eq (f : TrigPoly2) (x θ : ℂ) :
    4 * f.meanC x
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
          (if ℓ = 0 then 4 * (f.coeff (j, ℓ) : ℂ) * cexp (I * (j * x + ℓ * θ)) else 0) := by
  unfold TrigPoly2.meanC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq' (Finset.Icc (-(f.deg : ℤ)) f.deg) (0 : ℤ)]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  simp only [h0, ↓reduceIte, Int.cast_zero, zero_mul, add_zero]
  ring

/-- **`∫ f_E(α + ωt) 2 cosh^{-2} t dt = 4 ⟨f⟩_θ(x) + O(h²)`**: for `|Im x|, |Im θ| ≤ r`,
`0 < h`, `|ν| ≤ ν₀ h` and `deg · ν₀ h² ≤ 1` the difference is at most
`‖f‖_r (16 deg² ν₀² + 32) h²`. -/
theorem norm_integral_evalE_sub_mean (f : TrigPoly2) {r ν₀ h ν : ℝ} {x θ : ℂ}
    (hh : 0 < h) (hν : |ν| ≤ ν₀ * h) (hsmall : (f.deg : ℝ) * ν₀ * h ^ 2 ≤ 1)
    (hx : |x.im| ≤ r) (hθ : |θ.im| ≤ r) :
    ‖(∫ t : ℝ, f.evalE (x + ν * t) (θ + t / h) * kerC t) - 4 * f.meanC x‖
      ≤ f.wnorm r * (16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 + 32) * h ^ 2 := by
  rw [integral_evalE_kerC, four_meanC_eq f x θ, ← Finset.sum_sub_distrib]
  set M : ℝ := 16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 + 32 with hM
  have hM0 : 0 ≤ M := by positivity
  unfold TrigPoly2.wnorm
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
  have hjd : |(j : ℝ)| ≤ f.deg := by
    rw [Finset.mem_Icc] at hj
    have : |j| ≤ (f.deg : ℤ) := abs_le.mpr hj
    exact_mod_cast this
  have hℓd : |(ℓ : ℝ)| ≤ f.deg := by
    rw [Finset.mem_Icc] at hℓ
    have : |ℓ| ≤ (f.deg : ℤ) := abs_le.mpr hℓ
    exact_mod_cast this
  have hexp := norm_cexp_mode_le2 j ℓ hx hθ
  set c : ℂ := (f.coeff (j, ℓ) : ℂ) with hc
  have hcn : ‖c‖ = |f.coeff (j, ℓ)| := by rw [hc, Complex.norm_real, Real.norm_eq_abs]
  set e : ℂ := cexp (I * (j * x + ℓ * θ)) with he
  have hh2 : 0 < h ^ 2 := by positivity
  -- the bound of the kernel factor
  have hK : ‖(if Even ℓ then c else 0) * e * Khat ((j : ℝ) * ν + (ℓ : ℝ) / h)
      - (if ℓ = 0 then 4 * c * e else 0)‖ ≤ ‖c‖ * ‖e‖ * (M * h ^ 2) := by
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      have h0e : Even (0 : ℤ) := ⟨0, rfl⟩
      simp only [h0e, ↓reduceIte, Int.cast_zero, zero_div, add_zero]
      rw [show c * e * Khat ((j : ℝ) * ν) - 4 * c * e = c * e * (Khat ((j : ℝ) * ν) - 4) by ring,
        norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_Khat_sub_four _).trans ?_) (by positivity)
      have h1 : ((j : ℝ) * ν) ^ 2 ≤ (f.deg : ℝ) ^ 2 * (ν₀ * h) ^ 2 := by
        rw [mul_pow]
        have hj2 : (j : ℝ) ^ 2 ≤ (f.deg : ℝ) ^ 2 := by
          rw [← sq_abs (j : ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) hjd 2
        have hν2 : ν ^ 2 ≤ (ν₀ * h) ^ 2 := by
          rw [← sq_abs ν]
          exact pow_le_pow_left₀ (abs_nonneg _) hν 2
        exact mul_le_mul hj2 hν2 (sq_nonneg _) (sq_nonneg _)
      calc 16 * ((j : ℝ) * ν) ^ 2 ≤ 16 * ((f.deg : ℝ) ^ 2 * (ν₀ * h) ^ 2) := by linarith
        _ = 16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 * h ^ 2 := by ring
        _ ≤ M * h ^ 2 :=
            mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (by positivity)
    · simp only [hℓ0, ↓reduceIte, sub_zero]
      by_cases hev : Even ℓ
      · simp only [hev, ↓reduceIte]
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        -- `|jν + ℓ/h| ≥ 1/h`
        have hℓ2 : 2 ≤ |(ℓ : ℝ)| := by
          obtain ⟨k, hk⟩ := hev
          have hk0 : k ≠ 0 := by
            rintro rfl
            rw [add_zero] at hk
            exact hℓ0 hk
          have : 2 ≤ |ℓ| := by
            rw [hk, show k + k = 2 * k by ring, abs_mul]
            have : 1 ≤ |k| := Int.one_le_abs hk0
            norm_num
            omega
          exact_mod_cast this
        have hs : 1 / h ≤ |(j : ℝ) * ν + (ℓ : ℝ) / h| := by
          have h1 : |(ℓ : ℝ) / h| = |(ℓ : ℝ)| / h := by rw [abs_div, abs_of_pos hh]
          have h2 : |(j : ℝ) * ν| ≤ (f.deg : ℝ) * (ν₀ * h) := by
            rw [abs_mul]
            exact mul_le_mul hjd hν (abs_nonneg _) (by positivity)
          have h3 : (f.deg : ℝ) * (ν₀ * h) ≤ 1 / h := by
            rw [le_div_iff₀ hh]
            nlinarith
          have h4 : |(ℓ : ℝ) / h| ≤ |(j : ℝ) * ν + (ℓ : ℝ) / h| + |(j : ℝ) * ν| := by
            have := abs_sub_abs_le_abs_sub ((ℓ : ℝ) / h) (-((j : ℝ) * ν))
            rw [abs_neg, sub_neg_eq_add, add_comm] at this
            linarith
          have h5 : 2 / h ≤ |(ℓ : ℝ)| / h := by gcongr
          have h6 : 2 / h = 1 / h + 1 / h := by ring
          linarith
        have hs0 : (j : ℝ) * ν + (ℓ : ℝ) / h ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hs
          have : 0 < 1 / h := by positivity
          linarith
        refine (norm_Khat_le _ hs0).trans ?_
        have hsq : (1 / h) ^ 2 ≤ ((j : ℝ) * ν + (ℓ : ℝ) / h) ^ 2 := by
          rw [← sq_abs ((j : ℝ) * ν + (ℓ : ℝ) / h)]
          exact pow_le_pow_left₀ (by positivity) hs 2
        have hpos : 0 < ((j : ℝ) * ν + (ℓ : ℝ) / h) ^ 2 := by positivity
        calc 32 / ((j : ℝ) * ν + (ℓ : ℝ) / h) ^ 2 ≤ 32 / (1 / h) ^ 2 := by gcongr
          _ = 32 * h ^ 2 := by field_simp
          _ ≤ M * h ^ 2 := by
              have : 0 ≤ 16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (by positivity)
      · simp only [hev, ↓reduceIte, zero_mul, norm_zero]
        positivity
  refine hK.trans ?_
  rw [hcn]
  calc |f.coeff (j, ℓ)| * ‖e‖ * (M * h ^ 2)
      ≤ |f.coeff (j, ℓ)| * Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * r) * (M * h ^ 2) := by
        gcongr
    _ = |f.coeff (j, ℓ)| * Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * r) * M * h ^ 2 := by ring

/-! ## Cauchy's inequality for the Hessian on a bidisc -/

/-- `∂²_x E(0)`. -/
def hes11 (E : ℂ × ℂ → ℂ) : ℂ := deriv (deriv fun x => E (x, 0)) 0

/-- `∂_θ ∂_x E(0)`: first in `x`, then in `θ`. -/
def hes12 (E : ℂ × ℂ → ℂ) : ℂ := deriv (fun θ => deriv (fun x => E (x, θ)) 0) 0

/-- `∂²_θ E(0)`. -/
def hes22 (E : ℂ × ℂ → ℂ) : ℂ := deriv (deriv fun θ => E (0, θ)) 0

/-- Cauchy's inequality for the second derivative: `|g''(0)| ≤ 2B/r²`. -/
theorem norm_deriv_deriv_le {g : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 r)) (hB : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖g z‖ ≤ B) :
    ‖deriv (deriv g) 0‖ ≤ 2 * B / r ^ 2 := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hg hB
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  simpa using h

/-- **Cauchy's inequality for the Hessian**: if `G` is analytic on the closed bidisc of radius
`r` and `|G| ≤ B` there, then `|∂²_x G(0)|, |∂²_θ G(0)| ≤ 2B/r²` and `|∂_θ ∂_x G(0)| ≤ B/r²`. -/
theorem hessian_cauchy_bidisc {G : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r))
    (hB : ∀ x θ : ℂ, ‖x‖ ≤ r → ‖θ‖ ≤ r → ‖G (x, θ)‖ ≤ B) :
    ‖hes11 G‖ ≤ 2 * B / r ^ 2 ∧ ‖hes12 G‖ ≤ B / r ^ 2 ∧ ‖hes22 G‖ ≤ 2 * B / r ^ 2 := by
  have hF' : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (fun s r' => G (s, r')) p.1 p.2)
      (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) := hG
  have h0 : ‖(0 : ℂ)‖ ≤ r := by rw [norm_zero]; exact hr.le
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖z‖ ≤ r := fun z hz =>
    (mem_sphere_zero_iff_norm.mp hz).le
  refine ⟨?_, ?_, ?_⟩
  · have hd : DiffContOnCl ℂ (fun x => G (x, 0)) (Metric.ball 0 r) :=
      (bidisc_slice_s (F := fun s r' => G (s, r')) hF' h0).diffContOnCl_ball subset_rfl
    exact norm_deriv_deriv_le hr hd (fun z hz => hB z 0 (hsph z hz) h0)
  · have hbd : DifferentiableOn ℂ (fun θ => deriv (fun x => G (x, θ)) 0)
        (Metric.closedBall 0 r) :=
      bidisc_dsF_differentiableOn (F := fun s r' => G (s, r')) hr.le hF'
    have hbB : ∀ θ : ℂ, ‖θ‖ ≤ r → ‖deriv (fun x => G (x, θ)) 0‖ ≤ B / r := by
      intro θ hθ
      have hd : DiffContOnCl ℂ (fun x => G (x, θ)) (Metric.ball 0 r) :=
        (bidisc_slice_s (F := fun s r' => G (s, r')) hF' hθ).diffContOnCl_ball subset_rfl
      exact norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
        (fun z hz => hB z θ (hsph z hz) hθ)
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le hr (hbd.diffContOnCl_ball subset_rfl)
      (fun z hz => hbB z (hsph z hz))
    unfold hes12
    calc _ ≤ B / r / r := h
      _ = B / r ^ 2 := by ring
  · have hd : DiffContOnCl ℂ (fun θ => G (0, θ)) (Metric.ball 0 r) :=
      (bidisc_slice_r (F := fun s r' => G (s, r')) hF' h0).diffContOnCl_ball subset_rfl
    exact norm_deriv_deriv_le hr hd (fun z hz => hB 0 z h0 (hsph z hz))

/-- Subtracting a function of `x` alone: `∂²_x` changes by `Q''(0)`, the other two entries do not
change. -/
theorem hes_sub_fst {E : ℂ × ℂ → ℂ} {Q : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r))
    (hQ : Differentiable ℂ Q) :
    hes11 (fun α => E α - Q α.1) = hes11 E - deriv (deriv Q) 0 ∧
      hes12 (fun α => E α - Q α.1) = hes12 E ∧ hes22 (fun α => E α - Q α.1) = hes22 E := by
  have hF' : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (fun s r' => E (s, r')) p.1 p.2)
      (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) := hE
  have h0 : ‖(0 : ℂ)‖ ≤ r := by rw [norm_zero]; exact hr.le
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr
  have hQd : DifferentiableOn ℂ (deriv Q) Set.univ :=
    (hQ.differentiableOn).deriv isOpen_univ
  refine ⟨?_, ?_, ?_⟩
  · -- `∂²_x`
    have hg : DifferentiableOn ℂ (fun x => E (x, 0)) (Metric.closedBall 0 r) :=
      bidisc_slice_s (F := fun s r' => E (s, r')) hF' h0
    have hgo : DifferentiableOn ℂ (fun x => E (x, 0)) (Metric.ball 0 r) :=
      hg.mono Metric.ball_subset_closedBall
    have hev : deriv (fun x => E (x, 0) - Q x)
        =ᶠ[𝓝 (0 : ℂ)] fun x => deriv (fun x => E (x, 0)) x - deriv Q x := by
      filter_upwards [hball] with x hx
      exact deriv_sub ((hgo x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
        (hQ x)
    have h1 : DifferentiableAt ℂ (deriv fun x => E (x, 0)) 0 :=
      ((hgo.deriv Metric.isOpen_ball) 0 (Metric.mem_ball_self hr)).differentiableAt hball
    have h2 : DifferentiableAt ℂ (deriv Q) 0 :=
      (hQd 0 (Set.mem_univ _)).differentiableAt Filter.univ_mem
    unfold hes11
    change deriv (deriv fun x => E (x, 0) - Q x) 0 = _
    rw [hev.deriv_eq, deriv_fun_sub h1 h2]
  · -- `∂_θ ∂_x`
    have hev : (fun θ => deriv (fun x => E (x, θ) - Q x) 0)
        =ᶠ[𝓝 (0 : ℂ)] fun θ => deriv (fun x => E (x, θ)) 0 - deriv Q 0 := by
      filter_upwards [hball] with θ hθ
      have hθ' : ‖θ‖ ≤ r := (mem_ball_zero_iff.mp hθ).le
      have hs := bidisc_slice_s (F := fun s r' => E (s, r')) hF' hθ'
      exact deriv_sub ((hs 0 (Metric.mem_closedBall_self hr.le)).differentiableAt
        (Metric.closedBall_mem_nhds 0 hr)) (hQ 0)
    unfold hes12
    change deriv (fun θ => deriv (fun x => E (x, θ) - Q x) 0) 0 = _
    rw [hev.deriv_eq, deriv_sub_const]
  · -- `∂²_θ`
    unfold hes22
    have e : (deriv fun θ => E (0, θ) - Q 0) = deriv fun θ => E (0, θ) := by
      funext θ
      exact deriv_sub_const _
    change deriv (deriv fun θ => E (0, θ) - Q 0) 0 = _
    rw [e]

/-! ## The second derivative of the mean -/

theorem hasDerivAt_meanC (f : TrigPoly2) (x : ℂ) :
    HasDerivAt f.meanC (∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      (f.coeff (j, 0) : ℂ) * (I * j) * cexp (I * (j * x))) x := by
  unfold TrigPoly2.meanC
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hl : HasDerivAt (fun y : ℂ => I * ((j : ℂ) * y)) (I * (j : ℂ)) x := by
    have h0 := (hasDerivAt_id (x : ℂ)).const_mul (I * (j : ℂ))
    simpa [mul_assoc] using h0
  have h := hl.cexp.const_mul (f.coeff (j, 0) : ℂ)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_meanC' (f : TrigPoly2) (x : ℂ) :
    HasDerivAt (fun x => ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      (f.coeff (j, 0) : ℂ) * (I * j) * cexp (I * (j * x)))
      (∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
        (f.coeff (j, 0) : ℂ) * (I * j) * (I * j) * cexp (I * (j * x))) x := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hl : HasDerivAt (fun y : ℂ => I * ((j : ℂ) * y)) (I * (j : ℂ)) x := by
    have h0 := (hasDerivAt_id (x : ℂ)).const_mul (I * (j : ℂ))
    simpa [mul_assoc] using h0
  have h := hl.cexp.const_mul ((f.coeff (j, 0) : ℂ) * (I * j))
  refine h.congr_deriv ?_
  ring

theorem differentiable_meanC (f : TrigPoly2) : Differentiable ℂ f.meanC := fun x =>
  (hasDerivAt_meanC f x).differentiableAt

/-- `(4 ⟨f⟩_θ)''(0) = 4 A_f`. -/
theorem deriv_deriv_four_meanC (f : TrigPoly2) :
    deriv (deriv fun x => 4 * f.meanC x) 0 = 4 * (f.Af : ℂ) := by
  have e1 : (deriv fun x => 4 * f.meanC x) = fun x => 4 * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      (f.coeff (j, 0) : ℂ) * (I * j) * cexp (I * (j * x)) := by
    funext x
    exact ((hasDerivAt_meanC f x).const_mul 4).deriv
  rw [e1, ((hasDerivAt_meanC' f 0).const_mul 4).deriv]
  unfold TrigPoly2.Af
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_zero, Complex.exp_zero, mul_one]
  have hI : I * I = -1 := I_mul_I
  linear_combination ((f.coeff (j, 0) : ℂ) * (j : ℂ) ^ 2) * hI

/-- **Formula (10.5) from a bound for the first variation**: if `E` is analytic on the closed
bidisc of radius `r` and `|E(x, θ) - 4 ⟨f⟩_θ(x)| ≤ B` there, then
`|∂²_x E(0) - 4 A_f| ≤ 2B/r²`, `|∂_θ ∂_x E(0)| ≤ B/r²` and `|∂²_θ E(0)| ≤ 2B/r²`. -/
theorem formula_10_5_of_bound {f : TrigPoly2} {E : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r))
    (hB : ∀ x θ : ℂ, ‖x‖ ≤ r → ‖θ‖ ≤ r → ‖E (x, θ) - 4 * f.meanC x‖ ≤ B) :
    ‖hes11 E - 4 * (f.Af : ℂ)‖ ≤ 2 * B / r ^ 2 ∧ ‖hes12 E‖ ≤ B / r ^ 2 ∧
      ‖hes22 E‖ ≤ 2 * B / r ^ 2 := by
  have hQ : Differentiable ℂ fun x => 4 * f.meanC x :=
    (differentiable_meanC f).const_mul 4
  have hG : AnalyticOnNhd ℂ (fun α : ℂ × ℂ => E α - (fun x => 4 * f.meanC x) α.1)
      (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) := by
    intro α hα
    have hQa : AnalyticAt ℂ (fun x => 4 * f.meanC x) α.1 :=
      hQ.differentiableOn.analyticAt Filter.univ_mem
    exact (hE α hα).sub (hQa.comp_of_eq analyticAt_fst rfl)
  obtain ⟨h11, h12, h22⟩ := hessian_cauchy_bidisc hr hG hB
  obtain ⟨e11, e12, e22⟩ := hes_sub_fst hr hE hQ
  rw [e11, deriv_deriv_four_meanC] at h11
  rw [e12] at h12
  rw [e22] at h22
  exact ⟨h11, h12, h22⟩

/-! ## Formula (10.5) from Lemma 10.1 -/

/-- `|f_E(X, Θ)| ≤ ‖f‖_r` for `|Im X|, |Im Θ| ≤ r`. -/
theorem norm_evalE_le (f : TrigPoly2) {X Θ : ℂ} {r : ℝ} (hX : |X.im| ≤ r) (hΘ : |Θ.im| ≤ r) :
    ‖f.evalE X Θ‖ ≤ f.wnorm r := by
  unfold TrigPoly2.evalE TrigPoly2.wnorm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have hexp := norm_cexp_mode_le2 j ℓ hX hΘ
  by_cases hev : Even ℓ
  · simp only [hev, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  · simp only [hev, ↓reduceIte, zero_mul, norm_zero]
    positivity

theorem continuous_evalE_line (f : TrigPoly2) (x θ : ℂ) (ν h : ℝ) :
    Continuous fun t : ℝ => f.evalE (x + ν * t) (θ + t / h) := by
  unfold TrigPoly2.evalE
  fun_prop

/-- **Formula (10.5) from Lemma 10.1**: let `E` be analytic on the closed bidisc of radius `r`,
and let `E(x, θ)` be the first variation for `f_E` on the section `u = 0`: the sum of the integrals
of `f_E(α + ωt)(1 - cos q)` over the half-trajectories `q^u(t) = q⁰(U^u(t))`, `t ≤ 0`, and
`q^s(t) = 2π - q⁰(U^m(-t))`, `t ≥ 0`, with `|U(t) - t| ≤ ε (1 + |t|)`, `ε ≤ 1/10`. Then for
`|ν| ≤ ν₀ h`, `deg · ν₀ h² ≤ 1` and
`B = 1000 ‖f‖_r ε + ‖f‖_r (16 deg² ν₀² + 32) h²`:
`|∂²_x E(0) - 4 A_f| ≤ 2B/r²`, `|∂_θ ∂_x E(0)| ≤ B/r²`, `|∂²_θ E(0)| ≤ 2B/r²`. -/
theorem formula_10_5 {f : TrigPoly2} {E : ℂ × ℂ → ℂ} {r ν₀ h ν ε : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hν : |ν| ≤ ν₀ * h) (hsmall : (f.deg : ℝ) * ν₀ * h ^ 2 ≤ 1)
    (hε : ε ≤ 1 / 10)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r))
    (hrep : ∀ x θ : ℂ, ‖x‖ ≤ r → ‖θ‖ ≤ r → ∃ Uu Um : ℝ → ℂ,
      (∀ t : ℝ, t ≤ 0 → ‖Uu t - t‖ ≤ ε * (1 + |t|)) ∧
      (∀ t : ℝ, t ≤ 0 → ‖Um t - t‖ ≤ ε * (1 + |t|)) ∧
      (∀ t : ℝ, t ≤ 0 → ContinuousAt (fun s => q0C (Uu s)) t) ∧
      (∀ t : ℝ, t ≤ 0 → ContinuousAt (fun s => q0C (Um s)) t) ∧
      E (x, θ) = (∫ t in Iic (0 : ℝ), f.evalE (x + ν * t) (θ + t / h)
          * (1 - Complex.cos (q0C (Uu t))))
        + ∫ t in Ioi (0 : ℝ), f.evalE (x + ν * t) (θ + t / h)
          * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um (-t))))) :
    ‖hes11 E - 4 * (f.Af : ℂ)‖
        ≤ 2 * (1000 * f.wnorm r * ε + f.wnorm r * (16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 + 32) * h ^ 2)
          / r ^ 2 ∧
      ‖hes12 E‖
        ≤ (1000 * f.wnorm r * ε + f.wnorm r * (16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 + 32) * h ^ 2)
          / r ^ 2 ∧
      ‖hes22 E‖
        ≤ 2 * (1000 * f.wnorm r * ε + f.wnorm r * (16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 + 32) * h ^ 2)
          / r ^ 2 := by
  refine formula_10_5_of_bound hr hE fun x θ hx hθ => ?_
  obtain ⟨Uu, Um, hUu, hUm, hqu, hqm, hEq⟩ := hrep x θ hx hθ
  have hxi : |x.im| ≤ r := (Complex.abs_im_le_norm x).trans hx
  have hθi : |θ.im| ≤ r := (Complex.abs_im_le_norm θ).trans hθ
  set Ψ : ℝ → ℂ := fun t => f.evalE (x + ν * t) (θ + t / h) with hΨ
  have hΨc : Continuous Ψ := continuous_evalE_line f x θ ν h
  have hΨb : ∀ t : ℝ, ‖Ψ t‖ ≤ f.wnorm r := by
    intro t
    refine norm_evalE_le f ?_ ?_
    · have : (x + (ν : ℂ) * (t : ℂ)).im = x.im := by simp
      rw [this]
      exact hxi
    · have : (θ + (t : ℂ) / (h : ℂ)).im = θ.im := by
        simp [Complex.div_ofReal_im]
      rw [this]
      exact hθi
  have h1 := lemma_10_1_paper_of_label hε hΨc hΨb hUu hUm hqu hqm
  have h2 := norm_integral_evalE_sub_mean f hh hν hsmall hxi hθi
  have e : (∫ t : ℝ, Ψ t * kerC t) = ∫ t : ℝ, Ψ t * (2 * (Complex.cosh (t : ℂ))⁻¹ ^ 2) := rfl
  rw [hEq]
  have e2 : ∀ a b c : ℂ, a - 4 * b = (a - c) + (c - 4 * b) := fun a b c => by ring
  rw [e2 _ _ (∫ t : ℝ, Ψ t * kerC t)]
  refine (norm_add_le _ _).trans ?_
  rw [e] at h2 ⊢
  exact add_le_add h1 h2

/-- **Formula (10.5) for the solution of (E1)** (Step 3 of Section 10.1): for `R₀ > 0`, a profile
`g` with zero mean, `σ, ϱ₁ > 0`, `t_* ≥ ϱ₁ + 2`, a trigonometric polynomial `f` of two angles,
`0 < r < σ` and `ν₀ ≥ 0` there are `h₃ > 0`, `C ≥ 0` and `K` such that for `0 < h < h₃` and
`|z| ≤ R₀`: for every phase `θ ∈ 𝕋_σ` there is a background half-trajectory with the label bound
`|U(t) - t| ≤ C h (1 + |t|)` (`halfTraj_TSol`), and for any families of such half-trajectories
`U^u(θ)`, `U^m(θ)` (phases `θ` and `-θ`), every `|ν| ≤ ν₀ h` and every `E` analytic on the closed
bidisc of radius `r` which is the first variation for `f_E` along them,
`|∂²_x E(0) - 4 A_f| ≤ K h`, `|∂_θ ∂_x E(0)| ≤ K h`, `|∂²_θ E(0)| ≤ K h`, that is,
`H_E = diag(4 A_f, 0) + O(h)`. -/
theorem formula_10_5_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (f : TrigPoly2) {r ν₀ : ℝ}
    (hr : 0 < r) (hrσ : r < σ) (hν₀ : 0 ≤ ν₀) :
    ∃ h₃ C K : ℝ, 0 < h₃ ∧ 0 ≤ C ∧
      (∀ h : ℝ, 0 < h → h < h₃ → ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ U : ℝ → ℂ, IsHalfTraj g h θ z U ∧ ∀ t : ℝ, t ≤ 0 → ‖U t - t‖ ≤ C * h * (1 + |t|)) ∧
      ∀ h : ℝ, 0 < h → h < h₃ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ Uu Um : ℂ → ℝ → ℂ,
        (∀ θ ∈ strip σ, IsHalfTraj g h θ z (Uu θ) ∧ IsHalfTraj g h (-θ) z (Um θ) ∧
          (∀ t : ℝ, t ≤ 0 → ‖Uu θ t - t‖ ≤ C * h * (1 + |t|)) ∧
          (∀ t : ℝ, t ≤ 0 → ‖Um θ t - t‖ ≤ C * h * (1 + |t|))) →
        ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ E : ℂ × ℂ → ℂ,
          AnalyticOnNhd ℂ E (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) →
          (∀ x θ : ℂ, ‖x‖ ≤ r → ‖θ‖ ≤ r →
            E (x, θ) = (∫ t in Iic (0 : ℝ), f.evalE (x + ν * t) (θ + t / h)
                * (1 - Complex.cos (q0C (Uu θ t))))
              + ∫ t in Ioi (0 : ℝ), f.evalE (x + ν * t) (θ + t / h)
                * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (Um θ (-t))))) →
          ‖hes11 E - 4 * (f.Af : ℂ)‖ ≤ K * h ∧ ‖hes12 E‖ ≤ K * h ∧ ‖hes22 E‖ ≤ K * h := by
  obtain ⟨h₃, C, hh₃, hC, hht⟩ := halfTraj_TSol hR₀ hg hσ hϱ₁ htS
  set W : ℝ := f.wnorm r with hW
  have hW0 : 0 ≤ W := f.wnorm_nonneg r
  set M : ℝ := 16 * (f.deg : ℝ) ^ 2 * ν₀ ^ 2 + 32 with hM
  have hM0 : 0 ≤ M := by positivity
  have hd0 : 0 ≤ (f.deg : ℝ) * ν₀ := by positivity
  have h0 : (0 : ℂ) ∈ strip σ := by
    change |(0 : ℂ).im| < σ
    simpa using hσ
  refine ⟨min h₃ (1 / ((f.deg : ℝ) * ν₀ + 1)), C, 2 * (1000 * W * C + W * M) / r ^ 2,
    lt_min hh₃ (by positivity), hC, fun h hh hlt θ hθ z hz => ?_,
    fun h hh hlt z hz Uu Um hUU ν hν E hE hrepE => ?_⟩
  · obtain ⟨U, hU, -, hUb⟩ := hht h hh (hlt.trans_le (min_le_left _ _)) θ hθ z hz
    exact ⟨U, hU, hUb⟩
  have hlt₃ : h < h₃ := hlt.trans_le (min_le_left _ _)
  have hlt₁ : h < 1 / ((f.deg : ℝ) * ν₀ + 1) := hlt.trans_le (min_le_right _ _)
  have hh1 : h ≤ 1 := by
    have : 1 / ((f.deg : ℝ) * ν₀ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hsmall : (f.deg : ℝ) * ν₀ * h ^ 2 ≤ 1 := by
    have h1 : h * ((f.deg : ℝ) * ν₀ + 1) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hlt₁
      exact hlt₁
    have h2 : h ^ 2 ≤ h := by nlinarith
    nlinarith
  have hε : C * h ≤ 1 / 10 := by
    obtain ⟨-, -, hε, -⟩ := hht h hh hlt₃ 0 h0 z hz
    exact hε
  have hstrip : ∀ θ : ℂ, ‖θ‖ ≤ r → θ ∈ strip σ := fun θ hθ =>
    lt_of_le_of_lt ((Complex.abs_im_le_norm θ).trans hθ) hrσ
  have hb := formula_10_5 (E := E) (f := f) (ε := C * h) hr hh hν hsmall hε hE
    fun x θ hx hθ => ⟨Uu θ, Um θ, (hUU θ (hstrip θ hθ)).2.2.1, (hUU θ (hstrip θ hθ)).2.2.2,
      fun t ht => ((hUU θ (hstrip θ hθ)).1.eqA_q t ht).continuousAt,
      fun t ht => ((hUU θ (hstrip θ hθ)).2.1.eqA_q t ht).continuousAt, hrepE x θ hx hθ⟩
  obtain ⟨b11, b12, b22⟩ := hb
  have hBle : 1000 * W * (C * h) + W * M * h ^ 2 ≤ (1000 * W * C + W * M) * h := by
    have : W * M * h ^ 2 ≤ W * M * h := by
      have h2 : h ^ 2 ≤ h := by nlinarith
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hB0 : 0 ≤ 1000 * W * (C * h) + W * M * h ^ 2 := by positivity
  have hK : 2 * (1000 * W * C + W * M) / r ^ 2 * h * r ^ 2
      = 2 * ((1000 * W * C + W * M) * h) := by
    field_simp
  refine ⟨b11.trans ?_, b12.trans ?_, b22.trans ?_⟩
  · rw [div_le_iff₀ hr2, hK]
    linarith
  · rw [div_le_iff₀ hr2, hK]
    linarith
  · rw [div_le_iff₀ hr2, hK]
    linarith

end Separatrix.Dynamics
