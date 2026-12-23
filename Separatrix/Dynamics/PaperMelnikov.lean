module

public import Separatrix.Dynamics.PaperLemma64
public import Separatrix.Dynamics.PaperRemarks12
public import Separatrix.Dynamics.PaperSec13

/-!
# Section 13.1: the first-order formula and the Melnikov potential

The paper, Section 13.1, paragraph "The first-order formula", formulas (13.1) and (13.2). There is
no strong term (`μ = 0`), so `K = 1 + τ f(x, θ)`, `ω = (ν, 1/h)`, the trajectory for `τ = 0` is the
separatrix `q⁰(t) = 4 arctan e^t`, and `1 - cos q⁰(t) = 2 cosh^{-2} t`.

* `KhatF`: `K̂(σ) = 2πσ/sinh(πσ/2)`, `K̂(0) = 4`. It is the Fourier transform of `2 cosh^{-2} t`
  (`Khat_eq_KhatF`), even (`KhatF_neg`), positive and continuous, with `|K̂(σ) - 4| ≤ 16σ²`
  (`abs_KhatF_sub_four`) and `K̂(σ) = 4π|σ| e^{-π|σ|/2} (1 + O(e^{-π|σ|}))` (`abs_KhatF_sub_exp`).
* `melnikov`, `eq_13_1`: **formula (13.1)**, the Melnikov potential and its Fourier expansion.
* `melnikov_factors`: the factors of the harmonics: `4 + O(h²)` for `ℓ = 0`, `4π L_h (1 + O(h))` for
  `ℓ = ±1`, `O(h^{-1} e^{-2a/h})` for `|ℓ| ≥ 2`.
* `Hfirst`: the matrix `𝐇`; `first_order_theory`: **the Melnikov potential is the first variation of
  `𝒟(0, α)` with respect to `τ`**, `𝐇 = ∂²_α ℳ_f(0)`, and `F = τ² det 𝐇 + O(τ³)`.
* `eq_13_2`: **formula (13.2)**, the entries of `𝐇` and `det 𝐇 = -32π A_f p̂_{f,1} L_h + O(h L_h)`.
* `first_order_splitDet`: for real `τ` the trajectories exist and are unique, and
  `F = τ² det 𝐇 + O(τ³)` for the determinant (2.5) of the actions along them.
* `eq_13_3_leading`: the conversion of `τ² det 𝐇` to the original variables.
* `eq_13_3_first_order`: **formula (13.3)** as the prediction of first-order perturbation theory:
  for the Hamiltonian system (1.1) with `ε' = 0` the splitting `Δ` is the right-hand side of (13.3)
  times `1 + O(√η)`, plus `O(ε³)`. The statement for `ε = η^c` is `Main.first_order_asymptotics`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The function `K̂` -/

/-- `K̂(σ) = 2πσ/sinh(πσ/2)` with the value `4` at `σ = 0` (formula (13.1)). In Lean `0/0 = 0`, so
the value at zero is given separately; the function is continuous (`continuous_KhatF`). -/
def KhatF (σ : ℝ) : ℝ := if σ = 0 then 4 else 2 * π * σ / Real.sinh (π * σ / 2)

theorem KhatF_zero : KhatF 0 = 4 := by simp [KhatF]

/-- `K̂` is the Fourier transform of the kernel: `∫ e^{iσt} 2 cosh^{-2} t dt = K̂(σ)` for all real
`σ`. -/
theorem Khat_eq_KhatF (σ : ℝ) : Khat σ = (KhatF σ : ℂ) := by
  by_cases h : σ = 0
  · subst h
    have h1 := norm_Khat_sub_four 0
    rw [zero_pow two_ne_zero, mul_zero] at h1
    have h2 : Khat 0 - 4 = 0 := norm_le_zero_iff.mp h1
    rw [KhatF_zero, Complex.ofReal_ofNat]
    exact sub_eq_zero.mp h2
  · rw [Khat_eq σ h, KhatF, ite_eq_right h]

/-- `K̂` is even. -/
theorem KhatF_neg (σ : ℝ) : KhatF (-σ) = KhatF σ := by
  unfold KhatF
  by_cases h : σ = 0
  · simp [h]
  · have h1 : -σ ≠ 0 := neg_ne_zero.mpr h
    rw [ite_eq_right h, ite_eq_right h1, show π * -σ / 2 = -(π * σ / 2) by ring, Real.sinh_neg]
    ring

theorem KhatF_abs (σ : ℝ) : KhatF |σ| = KhatF σ := by
  rcases abs_choice σ with h | h
  · rw [h]
  · rw [h, KhatF_neg]

/-- `K̂(σ) = 4 + O(σ²)` as `σ → 0`: `|K̂(σ) - 4| ≤ 16 σ²` for all real `σ`. -/
theorem abs_KhatF_sub_four (σ : ℝ) : |KhatF σ - 4| ≤ 16 * σ ^ 2 := by
  have h := norm_Khat_sub_four σ
  rw [Khat_eq_KhatF, show ((KhatF σ : ℝ) : ℂ) - 4 = ((KhatF σ - 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The exact form for `σ > 0`: `K̂(σ) = 4πσ e^{-πσ/2}/(1 - e^{-πσ})`. -/
theorem KhatF_eq_exp {σ : ℝ} (hσ : 0 < σ) :
    KhatF σ = 4 * π * σ * Real.exp (-(π * σ / 2)) / (1 - Real.exp (-(π * σ))) := by
  have hE : Real.exp (-(π * σ)) = Real.exp (-(π * σ / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hE1 : Real.exp (-(π * σ / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hσ])
  have hE0 := Real.exp_pos (-(π * σ / 2))
  have hinv : Real.exp (π * σ / 2) = (Real.exp (-(π * σ / 2)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [KhatF, ite_eq_right hσ.ne', Real.sinh_eq, hE, hinv]
  obtain ⟨E, hEE⟩ : ∃ E, E = Real.exp (-(π * σ / 2)) := ⟨_, rfl⟩
  rw [← hEE] at hE0 hE1 ⊢
  have h1 : 1 - E ^ 2 ≠ 0 := by nlinarith
  have h2 : (E⁻¹ - E) / 2 ≠ 0 := by
    have : 1 < E⁻¹ := (one_lt_inv₀ hE0).mpr hE1
    have : 0 < (E⁻¹ - E) / 2 := by linarith
    exact this.ne'
  rw [div_eq_div_iff h2 h1]
  field_simp
  ring

/-- **`K̂(σ) = 4π|σ| e^{-π|σ|/2} (1 + O(e^{-π|σ|}))` as `|σ| → ∞`**: for `|σ| ≥ 1` the relative
error is at most `2 e^{-π|σ|}`. -/
theorem abs_KhatF_sub_exp {σ : ℝ} (hσ : 1 ≤ |σ|) :
    |KhatF σ - 4 * π * |σ| * Real.exp (-(π * |σ| / 2))|
      ≤ 4 * π * |σ| * Real.exp (-(π * |σ| / 2)) * (2 * Real.exp (-(π * |σ|))) := by
  rw [← KhatF_abs]
  obtain ⟨s, hs⟩ : ∃ s, s = |σ| := ⟨_, rfl⟩
  rw [← hs] at hσ ⊢
  have hs0 : 0 < s := by linarith
  have hπ := Real.pi_gt_three
  have hE : Real.exp (-(π * s)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(π * s)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 := Real.exp_neg_one_lt_d9
    linarith
  have hE0 := Real.exp_pos (-(π * s))
  rw [KhatF_eq_exp hs0]
  have hA : 0 ≤ 4 * π * s * Real.exp (-(π * s / 2)) := by positivity
  have h1 : 0 < 1 - Real.exp (-(π * s)) := by linarith
  have e : 4 * π * s * Real.exp (-(π * s / 2)) / (1 - Real.exp (-(π * s)))
      - 4 * π * s * Real.exp (-(π * s / 2))
      = 4 * π * s * Real.exp (-(π * s / 2))
        * (Real.exp (-(π * s)) / (1 - Real.exp (-(π * s)))) := by
    field_simp
    ring
  rw [e, abs_of_nonneg (mul_nonneg hA (by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [div_le_iff₀ h1]
  nlinarith

/-- `K̂ > 0`. -/
theorem KhatF_pos (σ : ℝ) : 0 < KhatF σ := by
  rw [← KhatF_abs]
  rcases (abs_nonneg σ).eq_or_lt with h | h
  · rw [← h, KhatF_zero]
    norm_num
  · rw [KhatF_eq_exp h]
    have h1 : Real.exp (-(π * |σ|)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos h])
    have h2 : 0 < 1 - Real.exp (-(π * |σ|)) := by linarith
    positivity

theorem continuous_KhatF : Continuous KhatF := by
  rw [continuous_iff_continuousAt]
  intro σ
  by_cases h : σ = 0
  · subst h
    rw [ContinuousAt, KhatF_zero, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun s : ℝ => 16 * s ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => 16 * s ^ 2 := by fun_prop
      simpa using this.tendsto 0
    exact squeeze_zero (fun s => norm_nonneg _) (fun s => abs_KhatF_sub_four s) h1
  · have h1 : KhatF =ᶠ[𝓝 σ] fun s => 2 * π * s / Real.sinh (π * s / 2) := by
      filter_upwards [isOpen_ne.mem_nhds h] with s hs
      rw [KhatF, ite_eq_right hs]
    refine ContinuousAt.congr ?_ h1.symm
    refine ContinuousAt.div (by fun_prop) (Real.continuous_sinh.continuousAt.comp (by fun_prop)) ?_
    rw [Ne, Real.sinh_eq_zero]
    have := Real.pi_pos
    intro h0
    rcases mul_eq_zero.mp (by linarith : π * σ = 0) with h2 | h2
    · exact this.ne' h2
    · exact h h2

/-! ## The Melnikov potential and its expansion in harmonics -/

/-- **The Melnikov potential** (formula (13.1)):
`ℳ_f(α) = ∫_{-∞}^{∞} f(α + ωt) 2 cosh^{-2} t dt`, `α = (x, θ)`, `ω = (ν, 1/h)`. -/
def melnikov (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) : ℂ :=
  ∫ t : ℝ, f.evalC (Two.shiftA α (ν, 1 / h) t) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)

/-- The integrand of (13.1) as a sum over the harmonics. -/
theorem s13_melnikov_integrand (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) (t : ℝ) :
    f.evalC (Two.shiftA α (ν, 1 / h) t) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
          (f.coeff (j, ℓ) : ℂ) * cexp (I * (j * α.1 + ℓ * α.2))
            * (cexp (I * (((j : ℝ) * ν + (ℓ : ℝ) / h : ℝ) : ℂ) * t) * kerC t) := by
  rw [← kerC_eq]
  unfold TrigPoly2.evalC
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have e : I * ((j : ℂ) * (Two.shiftA α (ν, 1 / h) t).1 + (ℓ : ℂ) * (Two.shiftA α (ν, 1 / h) t).2)
      = I * ((j : ℂ) * α.1 + (ℓ : ℂ) * α.2) + I * (((j : ℝ) * ν + (ℓ : ℝ) / h : ℝ) : ℂ) * t := by
    unfold Two.shiftA
    push_cast
    ring
  rw [e, Complex.exp_add]
  ring

theorem integrable_melnikov (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) :
    Integrable fun t : ℝ => f.evalC (Two.shiftA α (ν, 1 / h) t)
      * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := by
  simp_rw [s13_melnikov_integrand]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
    (integrable_cexp_mul_kerC _).const_mul _

/-- **Formula (13.1)**: the integral converges absolutely, and
`ℳ_f(x, θ) = ∫ f(x + νt, θ + t/h) 2 cosh^{-2} t dt = Σ_{j,ℓ} f̂_{j,ℓ} K̂(jν + ℓ/h) e^{i(jx + ℓθ)}`
for all complex `x`, `θ`. The sum is over `|j|, |ℓ| ≤ deg f`, the other coefficients are zero. -/
theorem eq_13_1 (f : TrigPoly2) (h ν : ℝ) (x θ : ℂ) :
    Integrable (fun t : ℝ => f.evalC (x + ν * t, θ + t / h)
        * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)) ∧
      melnikov f h ν (x, θ)
        = ∫ t : ℝ, f.evalC (x + ν * t, θ + t / h) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) ∧
      melnikov f h ν (x, θ)
        = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
          (f.coeff (j, ℓ) : ℂ) * (KhatF (j * ν + ℓ / h) : ℂ) * cexp (I * (j * x + ℓ * θ)) := by
  have hsh : ∀ t : ℝ, ((x + ν * t, θ + t / h) : ℂ × ℂ) = Two.shiftA (x, θ) (ν, 1 / h) t := by
    intro t
    unfold Two.shiftA
    ext
    · simp only
      ring
    · simp only
      push_cast
      ring
  simp_rw [hsh]
  refine ⟨integrable_melnikov f h ν (x, θ), rfl, ?_⟩
  unfold melnikov
  simp_rw [s13_melnikov_integrand]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
    (integrable_cexp_mul_kerC _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun ℓ _ => (integrable_cexp_mul_kerC _).const_mul _]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul]
  have e : ∫ t : ℝ, cexp (I * (((j : ℝ) * ν + (ℓ : ℝ) / h : ℝ) : ℂ) * t) * kerC t
      = Khat ((j : ℝ) * ν + (ℓ : ℝ) / h) := rfl
  rw [e, Khat_eq_KhatF]
  ring

/-! ## The second derivatives of a trigonometric polynomial -/

/-- The set of the harmonics `(j, ℓ)` with `|j|, |ℓ| ≤ deg f`. -/
def harmS (f : TrigPoly2) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(f.deg : ℤ)) f.deg ×ˢ Finset.Icc (-(f.deg : ℤ)) f.deg

theorem melnikov_eq_sum (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) :
    melnikov f h ν α = ∑ k ∈ harmS f,
      ((f.coeff k * KhatF (k.1 * ν + k.2 / h) : ℝ) : ℂ) * Two.eK k α := by
  obtain ⟨x, θ⟩ := α
  rw [(eq_13_1 f h ν x θ).2.2]
  unfold harmS
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
  unfold Two.eK
  push_cast
  ring

theorem s13_analyticAt_eK (k : ℤ × ℤ) (α : ℂ × ℂ) : AnalyticAt ℂ (Two.eK k) α := by
  unfold Two.eK
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_fst).add
    (analyticAt_const.mul analyticAt_snd))).cexp

theorem s13_analyticAt_trigSum (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (α : ℂ × ℂ) :
    AnalyticAt ℂ (fun α => ∑ k ∈ S, c k * Two.eK k α) α :=
  Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (s13_analyticAt_eK k α)

/-- The second derivatives at zero of `Σ_k c_k e^{ik·α}`. -/
theorem s13_hes_trigSum (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    hes11 (fun α => ∑ k ∈ S, c k * Two.eK k α) = -∑ k ∈ S, (k.1 : ℂ) ^ 2 * c k ∧
      hes12 (fun α => ∑ k ∈ S, c k * Two.eK k α) = -∑ k ∈ S, (k.1 : ℂ) * k.2 * c k ∧
      hes22 (fun α => ∑ k ∈ S, c k * Two.eK k α) = -∑ k ∈ S, (k.2 : ℂ) ^ 2 * c k := by
  have h0 : ∀ k : ℤ × ℤ, Two.eK k (0, 0) = 1 := fun k => by simp [Two.eK]
  have hI : I * I = -1 := I_mul_I
  have dx : ∀ x θ : ℂ, HasDerivAt (fun x => ∑ k ∈ S, c k * Two.eK k (x, θ))
      (∑ k ∈ S, c k * (I * k.1 * Two.eK k (x, θ))) x := fun x θ =>
    HasDerivAt.fun_sum fun k _ => (Two.hasDerivAt_eK_fst k x θ).const_mul (c k)
  have dθ : ∀ x θ : ℂ, HasDerivAt (fun θ => ∑ k ∈ S, c k * Two.eK k (x, θ))
      (∑ k ∈ S, c k * (I * k.2 * Two.eK k (x, θ))) θ := fun x θ =>
    HasDerivAt.fun_sum fun k _ => (Two.hasDerivAt_eK_snd k x θ).const_mul (c k)
  refine ⟨?_, ?_, ?_⟩
  · unfold hes11
    have e1 : (deriv fun x => ∑ k ∈ S, c k * Two.eK k (x, 0))
        = fun x => ∑ k ∈ S, c k * (I * k.1 * Two.eK k (x, 0)) := funext fun x => (dx x 0).deriv
    have h2 : HasDerivAt (fun x => ∑ k ∈ S, c k * (I * k.1 * Two.eK k (x, 0)))
        (∑ k ∈ S, c k * (I * k.1 * (I * k.1 * Two.eK k (0, 0)))) 0 :=
      HasDerivAt.fun_sum fun k _ =>
        ((Two.hasDerivAt_eK_fst k 0 0).const_mul (I * (k.1 : ℂ))).const_mul (c k)
    rw [e1, h2.deriv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h0]
    linear_combination (c k * (k.1 : ℂ) ^ 2) * hI
  · unfold hes12
    have e1 : (fun θ => deriv (fun x => ∑ k ∈ S, c k * Two.eK k (x, θ)) 0)
        = fun θ => ∑ k ∈ S, c k * (I * k.1 * Two.eK k (0, θ)) := funext fun θ => (dx 0 θ).deriv
    have h2 : HasDerivAt (fun θ => ∑ k ∈ S, c k * (I * k.1 * Two.eK k (0, θ)))
        (∑ k ∈ S, c k * (I * k.1 * (I * k.2 * Two.eK k (0, 0)))) 0 :=
      HasDerivAt.fun_sum fun k _ =>
        ((Two.hasDerivAt_eK_snd k 0 0).const_mul (I * (k.1 : ℂ))).const_mul (c k)
    rw [e1, h2.deriv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h0]
    linear_combination (c k * (k.1 : ℂ) * k.2) * hI
  · unfold hes22
    have e1 : (deriv fun θ => ∑ k ∈ S, c k * Two.eK k (0, θ))
        = fun θ => ∑ k ∈ S, c k * (I * k.2 * Two.eK k (0, θ)) := funext fun θ => (dθ 0 θ).deriv
    have h2 : HasDerivAt (fun θ => ∑ k ∈ S, c k * (I * k.2 * Two.eK k (0, θ)))
        (∑ k ∈ S, c k * (I * k.2 * (I * k.2 * Two.eK k (0, 0)))) 0 :=
      HasDerivAt.fun_sum fun k _ =>
        ((Two.hasDerivAt_eK_snd k 0 0).const_mul (I * (k.2 : ℂ))).const_mul (c k)
    rw [e1, h2.deriv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h0]
    linear_combination (c k * (k.2 : ℂ) ^ 2) * hI

/-- The entries of the Hessian matrix at zero through `hes11`, `hes12`, `hes22`. -/
theorem s13_hessM_entries {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    hessM F 0 0 0 = hes11 F ∧ hessM F 0 0 1 = hes12 F ∧ hessM F 0 1 0 = hes12 F ∧
      hessM F 0 1 1 = hes22 F := by
  obtain ⟨h1, h2, h3⟩ := Two.hes_eq_dir2 hF
  have e0 : e2 0 = (1, 0) := rfl
  have e1 : e2 1 = (0, 1) := rfl
  rw [hessM_eq_dir2 hF, hessM_eq_dir2 hF, hessM_eq_dir2 hF, hessM_eq_dir2 hF, e0, e1,
    dir2_comm hF (1, 0) (0, 1), h1, h2, h3]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem analyticAt_melnikov (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) :
    AnalyticAt ℂ (melnikov f h ν) α := by
  rw [show melnikov f h ν = _ from funext (melnikov_eq_sum f h ν)]
  exact s13_analyticAt_trigSum _ _ α

/-- The matrix `𝐇 = ∂²_α ℳ_f(0)` through the Fourier coefficients of `f`:
`𝐇₁₁ = -Σ j² f̂_{j,ℓ} K̂(jν + ℓ/h)`, `𝐇₁₂ = 𝐇₂₁ = -Σ jℓ f̂_{j,ℓ} K̂(jν + ℓ/h)`,
`𝐇₂₂ = -Σ ℓ² f̂_{j,ℓ} K̂(jν + ℓ/h)`. -/
theorem hessM_melnikov (f : TrigPoly2) (h ν : ℝ) :
    hessM (melnikov f h ν) 0 0 0
        = ((-∑ k ∈ harmS f, (k.1 : ℝ) ^ 2 * (f.coeff k * KhatF (k.1 * ν + k.2 / h)) : ℝ) : ℂ) ∧
      hessM (melnikov f h ν) 0 0 1
        = ((-∑ k ∈ harmS f, (k.1 : ℝ) * k.2 * (f.coeff k * KhatF (k.1 * ν + k.2 / h)) : ℝ) : ℂ) ∧
      hessM (melnikov f h ν) 0 1 0
        = ((-∑ k ∈ harmS f, (k.1 : ℝ) * k.2 * (f.coeff k * KhatF (k.1 * ν + k.2 / h)) : ℝ) : ℂ) ∧
      hessM (melnikov f h ν) 0 1 1
        = ((-∑ k ∈ harmS f, (k.2 : ℝ) ^ 2 * (f.coeff k * KhatF (k.1 * ν + k.2 / h)) : ℝ) : ℂ) := by
  obtain ⟨a1, a2, a3, a4⟩ := s13_hessM_entries (analyticAt_melnikov f h ν 0)
  rw [a1, a2, a3, a4, show melnikov f h ν = _ from funext (melnikov_eq_sum f h ν)]
  obtain ⟨b1, b2, b3⟩ := s13_hes_trigSum (harmS f)
    fun k => ((f.coeff k * KhatF (k.1 * ν + k.2 / h) : ℝ) : ℂ)
  rw [b1, b2, b3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> rfl

/-! ## The factors `K̂(jν + ℓ/h)` for `|ν| ≤ ν₀ h` -/

/-- `s e^{-bs}` decreases for `bs ≥ 1`. -/
theorem s13_mul_exp_neg_anti {b s₀ s : ℝ} (hb : 0 < b) (h1 : 1 ≤ b * s₀) (hs : s₀ ≤ s) :
    s * Real.exp (-(b * s)) ≤ s₀ * Real.exp (-(b * s₀)) := by
  have hs0 : 0 < s₀ := by
    by_contra h
    nlinarith [not_lt.mp h]
  have h2 : s ≤ s₀ * Real.exp (b * (s - s₀)) := by
    have h3 := Real.add_one_le_exp (b * (s - s₀))
    have h4 : s - s₀ ≤ s₀ * (b * (s - s₀)) := by nlinarith
    nlinarith
  calc s * Real.exp (-(b * s)) ≤ s₀ * Real.exp (b * (s - s₀)) * Real.exp (-(b * s)) := by gcongr
    _ = s₀ * Real.exp (-(b * s₀)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- `L_h ≤ 2h²`. -/
theorem s13_Lh_le_sq {h : ℝ} (hh : 0 < h) : Lh h ≤ 2 * h ^ 2 := by
  have ha := three_half_lt_aSing
  have h1 := exp_neg_le_factorial_div (div_pos aSing_pos hh) 3
  have h2 : ((Nat.factorial 3 : ℕ) : ℝ) / (aSing / h) ^ 3 = 6 / aSing ^ 3 * h ^ 3 := by
    norm_num [Nat.factorial]
    field_simp
  rw [h2] at h1
  have h3 : 6 / aSing ^ 3 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (3 / 2 : ℝ) ^ 3 ≤ aSing ^ 3 := by gcongr
    nlinarith
  unfold Lh
  calc h⁻¹ * Real.exp (-(aSing / h)) ≤ h⁻¹ * (2 * h ^ 3) := by
        have : 0 < h ^ 3 := by positivity
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right h3 this.le)
    _ = 2 * h ^ 2 := by field_simp

/-- `e^{-a/h} ≤ h`. -/
theorem s13_exp_neg_le {h : ℝ} (hh : 0 < h) : Real.exp (-(aSing / h)) ≤ h := by
  have h1 := exp_neg_le_inv (div_pos aSing_pos hh)
  refine h1.trans ?_
  rw [inv_div, div_le_iff₀ aSing_pos]
  nlinarith [one_le_aSing]

/-- `h^{-1} e^{-2a/h} ≤ h L_h`. -/
theorem s13_inv_mul_exp_two_le {h : ℝ} (hh : 0 < h) :
    h⁻¹ * Real.exp (-(2 * aSing / h)) ≤ h * Lh h := by
  have h1 := s13_exp_neg_le hh
  have e : h⁻¹ * Real.exp (-(2 * aSing / h)) = Real.exp (-(aSing / h)) * Lh h := by
    unfold Lh
    rw [show -(2 * aSing / h) = -(aSing / h) + -(aSing / h) by ring, Real.exp_add]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Lh_pos hh).le

/-- The harmonics with `ℓ = 1`: for `σ = 1/h + s`, `|s| ≤ A h`, `7Ah ≤ 1`, `h ≤ 1/4`
`|K̂(σ) - 4π L_h| ≤ (16π + 28πA) h L_h`. -/
theorem s13_abs_KhatF_one_sub {A h s : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 4) (hA : 7 * A * h ≤ 1)
    (hs : |s| ≤ A * h) :
    |KhatF (s + 1 / h) - 4 * π * Lh h| ≤ (16 * π + 28 * π * A) * (h * Lh h) := by
  have hπ := Real.pi_pos
  have hL := Lh_pos hh
  have ha2 := aSing_lt_two
  have ha0 := aSing_pos
  have hs0 := abs_nonneg s
  have hs7 : 7 * |s| ≤ 1 := by linarith
  have has : aSing * |s| ≤ 2 * |s| := mul_le_mul_of_nonneg_right ha2.le hs0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s + 1 / h := ⟨_, rfl⟩
  have hinv : 4 ≤ 1 / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hσ1 : 1 / h / 2 ≤ σ := by
    rw [hσ]
    have := neg_abs_le s
    linarith
  have hσ2 : 1 ≤ σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have habs : |σ| = σ := abs_of_pos hσ0
  -- `σ e^{-aσ} = L_h (1 + hs) e^{-as}`
  have e1 : σ * Real.exp (-(π * σ / 2)) = Lh h * ((1 + h * s) * Real.exp (-(aSing * s))) := by
    have h1 : -(π * σ / 2) = -(aSing / h) + -(aSing * s) := by
      rw [hσ, aSing]
      field_simp
      ring
    rw [h1, Real.exp_add, hσ]
    unfold Lh
    field_simp
    ring
  -- `|(1 + hs) e^{-as} - 1| ≤ 7Ah`
  have h2 : |Real.exp (-(aSing * s)) - 1| ≤ 4 * |s| := by
    have h3 : |-(aSing * s)| ≤ 1 := by
      rw [abs_neg, abs_mul, abs_of_pos ha0]
      linarith
    refine (Real.abs_exp_sub_one_le h3).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos ha0]
    linarith
  have h3 : |(1 + h * s) * Real.exp (-(aSing * s)) - 1| ≤ 7 * |s| := by
    have e2 : (1 + h * s) * Real.exp (-(aSing * s)) - 1
        = (Real.exp (-(aSing * s)) - 1) + h * s * Real.exp (-(aSing * s)) := by ring
    have h4 : Real.exp (-(aSing * s)) ≤ 3 := by
      have := (abs_le.mp h2).2
      linarith
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have h5 : |h * s * Real.exp (-(aSing * s))| ≤ 3 * |s| := by
      rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (Real.exp_pos _)]
      calc h * |s| * Real.exp (-(aSing * s)) ≤ 1 * |s| * 3 := by
            gcongr
            linarith
        _ = 3 * |s| := by ring
    linarith
  -- the main part
  have h6 : |4 * π * σ * Real.exp (-(π * σ / 2)) - 4 * π * Lh h| ≤ 28 * π * A * (h * Lh h) := by
    have e3 : 4 * π * σ * Real.exp (-(π * σ / 2)) - 4 * π * Lh h
        = 4 * π * Lh h * ((1 + h * s) * Real.exp (-(aSing * s)) - 1) := by
      rw [show 4 * π * σ * Real.exp (-(π * σ / 2)) = 4 * π * (σ * Real.exp (-(π * σ / 2))) by ring,
        e1]
      ring
    rw [e3, abs_mul, abs_of_pos (by positivity)]
    calc 4 * π * Lh h * |(1 + h * s) * Real.exp (-(aSing * s)) - 1|
        ≤ 4 * π * Lh h * (7 * (A * h)) := by gcongr; linarith
      _ = 28 * π * A * (h * Lh h) := by ring
  -- the correction
  have h7 : σ * Real.exp (-(π * σ / 2)) ≤ 2 * Lh h := by
    rw [e1, mul_comm 2]
    have := (abs_le.mp h3).2
    exact mul_le_mul_of_nonneg_left (by linarith) hL.le
  have h8 : Real.exp (-(π * σ)) ≤ h := by
    refine (exp_neg_le_inv (mul_pos hπ hσ0)).trans ?_
    rw [inv_le_comm₀ (by positivity) hh, ← one_div]
    have := Real.pi_gt_three
    calc 1 / h ≤ 2 * σ := by linarith
      _ ≤ π * σ := mul_le_mul_of_nonneg_right (by linarith) hσ0.le
  have h9 := abs_KhatF_sub_exp (σ := σ) (by rw [habs]; exact hσ2)
  rw [habs] at h9
  have h10 : 4 * π * σ * Real.exp (-(π * σ / 2)) * (2 * Real.exp (-(π * σ)))
      ≤ 16 * π * (h * Lh h) := by
    calc 4 * π * σ * Real.exp (-(π * σ / 2)) * (2 * Real.exp (-(π * σ)))
        = 4 * π * (σ * Real.exp (-(π * σ / 2))) * (2 * Real.exp (-(π * σ))) := by ring
      _ ≤ 4 * π * (2 * Lh h) * (2 * h) := by gcongr
      _ = 16 * π * (h * Lh h) := by ring
  rw [← hσ]
  have e4 : KhatF σ - 4 * π * Lh h = (KhatF σ - 4 * π * σ * Real.exp (-(π * σ / 2)))
      + (4 * π * σ * Real.exp (-(π * σ / 2)) - 4 * π * Lh h) := by ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ 16 * π * (h * Lh h) + 28 * π * A * (h * Lh h) := add_le_add (h9.trans h10) h6
    _ = (16 * π + 28 * π * A) * (h * Lh h) := by ring

/-- The harmonics with `|ℓ| ≥ 2`: for `|s| ≤ A h`, `7Ah ≤ 1`, `h ≤ 1/4`
`0 < K̂(s + ℓ/h) ≤ 72π h^{-1} e^{-2a/h}`. -/
theorem s13_KhatF_high_le {A h s : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 4) (hA : 7 * A * h ≤ 1)
    (hs : |s| ≤ A * h) {ℓ : ℤ} (hℓ : 2 ≤ |ℓ|) :
    KhatF (s + ℓ / h) ≤ 72 * π * (h⁻¹ * Real.exp (-(2 * aSing / h))) := by
  have hπ := Real.pi_pos
  have ha2 := aSing_lt_two
  have ha0 := aSing_pos
  have ha1 := one_le_aSing
  have hs0 := abs_nonneg s
  have hs7 : 7 * |s| ≤ 1 := by linarith
  have has : aSing * |s| ≤ 2 * |s| := mul_le_mul_of_nonneg_right ha2.le hs0
  have hinv : 4 ≤ 1 / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hℓ' : (2 : ℝ) ≤ |(ℓ : ℝ)| := by exact_mod_cast hℓ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = |s + ℓ / h| := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = 2 / h - |s| := ⟨_, rfl⟩
  have h2h : 2 / h = 2 * (1 / h) := by ring
  have h1 : s₀ ≤ σ := by
    have h2 : |(ℓ : ℝ) / h| = |(ℓ : ℝ)| / h := by rw [abs_div, abs_of_pos hh]
    have h3 : 2 / h ≤ |(ℓ : ℝ)| / h := by gcongr
    have h4 : |(ℓ : ℝ) / h| ≤ |s + ℓ / h| + |s| := by
      have := abs_sub (s + ℓ / h) s
      rwa [add_sub_cancel_left] at this
    rw [hs₀, hσ]
    linarith
  have hs₀1 : 1 ≤ s₀ := by
    rw [hs₀, h2h]
    linarith [abs_nonneg s]
  have h5 := abs_KhatF_sub_exp (σ := s + ℓ / h) (by rw [← hσ]; linarith)
  rw [← hσ] at h5
  have hσ0 : 0 ≤ σ := by linarith
  have hE : Real.exp (-(π * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hπ.le hσ0])
  have hX : 0 ≤ 4 * π * σ * Real.exp (-(π * σ / 2)) := by positivity
  have h6 : KhatF (s + ℓ / h) ≤ 3 * (4 * π * σ * Real.exp (-(π * σ / 2))) := by
    have h7 := (abs_le.mp h5).2
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE two_pos.le) hX
    linarith
  have h8 := s13_mul_exp_neg_anti (b := aSing) ha0
    (by linarith [mul_le_mul_of_nonneg_right ha1 (by linarith : 0 ≤ s₀)]) h1
  have h9 : s₀ * Real.exp (-(aSing * s₀)) ≤ 2 / h * (Real.exp (-(2 * aSing / h)) * 3) := by
    have e1 : -(aSing * s₀) = -(2 * aSing / h) + aSing * |s| := by
      rw [hs₀]
      ring
    have h10 : Real.exp (aSing * |s|) ≤ 3 := by
      have h11 : aSing * |s| ≤ 1 := by linarith
      have h12 := Real.exp_le_exp.mpr h11
      have h13 := Real.exp_one_lt_d9
      linarith
    rw [e1, Real.exp_add]
    have h14 : s₀ ≤ 2 / h := by
      rw [hs₀]
      linarith [abs_nonneg s]
    gcongr
  have e2 : 3 * (4 * π * σ * Real.exp (-(π * σ / 2))) = 12 * π * (σ * Real.exp (-(aSing * σ))) := by
    have : π * σ / 2 = aSing * σ := by
      rw [aSing]
      ring
    rw [this]
    ring
  rw [e2] at h6
  calc KhatF (s + ℓ / h) ≤ 12 * π * (σ * Real.exp (-(aSing * σ))) := h6
    _ ≤ 12 * π * (2 / h * (Real.exp (-(2 * aSing / h)) * 3)) :=
        mul_le_mul_of_nonneg_left (h8.trans h9) (by positivity)
    _ = 72 * π * (h⁻¹ * Real.exp (-(2 * aSing / h))) := by
        field_simp
        ring

/-- **The factors of the harmonics in (13.1)**: for `|ν| ≤ ν₀ h` and `|j| ≤ d`
* the harmonics with `ℓ = 0` have the factor `K̂(jν) = 4 + O(h²)`;
* the harmonics with `ℓ = ±1` have the factor `K̂(jν ± 1/h) = 4π L_h (1 + O(h))`;
* the harmonics with `|ℓ| ≥ 2` have factors `O(h^{-1} e^{-2a/h})`, uniformly in `ℓ`. -/
theorem melnikov_factors (d : ℕ) {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ j : ℤ, |j| ≤ d →
        |KhatF (j * ν) - 4| ≤ C * h ^ 2 ∧
        |KhatF (j * ν + 1 / h) - 4 * π * Lh h| ≤ C * h * (4 * π * Lh h) ∧
        |KhatF (j * ν - 1 / h) - 4 * π * Lh h| ≤ C * h * (4 * π * Lh h) ∧
        ∀ ℓ : ℤ, 2 ≤ |ℓ| → |KhatF (j * ν + ℓ / h)| ≤ C * (h⁻¹ * Real.exp (-(2 * aSing / h))) := by
  have hπ := Real.pi_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = d * ν₀ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨h₀, hh₀, hsm⟩ := exists_threshold ((eventually_mul_le (7 * A) one_pos).and
    (eventually_mul_le 1 (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨16 * A ^ 2 + (4 + 7 * A) + 72 * π, h₀, by positivity, hh₀, fun h hh hlt ν hν j hj => ?_⟩
  obtain ⟨s1, s2⟩ := hsm h hh hlt
  rw [one_mul] at s2
  have hL := Lh_pos hh
  have hjν : ∀ j : ℤ, |j| ≤ d → |(j : ℝ) * ν| ≤ A * h := by
    intro j hj
    have h1 : |(j : ℝ)| ≤ d := by exact_mod_cast hj
    rw [abs_mul, hA]
    calc |(j : ℝ)| * |ν| ≤ d * (ν₀ * h) := by gcongr
      _ = d * ν₀ * h := by ring
  have hs := hjν j hj
  have hone : ∀ s : ℝ, |s| ≤ A * h → |KhatF (s + 1 / h) - 4 * π * Lh h|
      ≤ (16 * A ^ 2 + (4 + 7 * A) + 72 * π) * h * (4 * π * Lh h) := by
    intro s hs
    refine (s13_abs_KhatF_one_sub hh s2 s1 hs).trans ?_
    calc (16 * π + 28 * π * A) * (h * Lh h) = (4 + 7 * A) * h * (4 * π * Lh h) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hh.le) (by positivity)
          have : 0 ≤ 16 * A ^ 2 := by positivity
          linarith
  refine ⟨?_, hone _ hs, ?_, fun ℓ hℓ => ?_⟩
  · refine (abs_KhatF_sub_four _).trans ?_
    calc 16 * ((j : ℝ) * ν) ^ 2 = 16 * |(j : ℝ) * ν| ^ 2 := by rw [sq_abs]
      _ ≤ 16 * (A * h) ^ 2 := by gcongr
      _ = 16 * A ^ 2 * h ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ (4 + 7 * A) + 72 * π := by positivity
          linarith
  · have h1 := hone (-((j : ℝ) * ν)) (by rw [abs_neg]; exact hs)
    rwa [show -((j : ℝ) * ν) + 1 / h = -((j : ℝ) * ν - 1 / h) by ring, KhatF_neg] at h1
  · rw [abs_of_pos (KhatF_pos _)]
    refine (s13_KhatF_high_le hh s2 s1 hs hℓ).trans ?_
    have h1 : 0 ≤ h⁻¹ * Real.exp (-(2 * aSing / h)) := by positivity
    refine mul_le_mul_of_nonneg_right ?_ h1
    have : 0 ≤ 16 * A ^ 2 + (4 + 7 * A) := by positivity
    linarith

/-- **The evenness of `f`** gives `Σ_j f̂_{j,1} = Σ_j f̂_{j,-1} = p̂_{f,1}`. -/
theorem s13_sum_coeff_one (f : TrigPoly2) :
    ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, 1) = f.pf.coeff 1 ∧
      ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, -1) = f.pf.coeff 1 := by
  have h1 : ∀ ℓ : ℤ, ℓ % 2 = 1 → f.pf.coeff ℓ
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) := fun ℓ hℓ => by
    change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0) = _
    rw [ite_eq_left hℓ]
  refine ⟨(h1 1 (by norm_num)).symm, ?_⟩
  rw [← h1 (-1) (by norm_num)]
  exact f.pf.coeff_neg 1

/-- `Σ_{|j|,|ℓ| ≤ d} c(ℓ) f̂_{j,ℓ}` over the harmonics with `ℓ = ±1`. -/
theorem s13_sum_harm_one (f : TrigPoly2) (X : ℝ) :
    ∑ k ∈ harmS f, (if |k.2| = 1 then f.coeff k * X else 0) = 2 * f.pf.coeff 1 * X := by
  unfold harmS
  rw [Finset.sum_product]
  obtain ⟨e1, e2'⟩ := s13_sum_coeff_one f
  have hpt : ∀ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (if |ℓ| = 1 then f.coeff (j, ℓ) * X else 0)
        = f.coeff (j, 1) * X + f.coeff (j, -1) * X := by
    intro j _
    have h1 : ∀ ℓ : ℤ, (if |ℓ| = 1 then f.coeff (j, ℓ) * X else 0)
        = (if ℓ = 1 then f.coeff (j, ℓ) * X else 0)
          + (if ℓ = -1 then f.coeff (j, ℓ) * X else 0) := by
      intro ℓ
      by_cases h1 : ℓ = 1
      · subst h1
        simp
      · by_cases h2 : ℓ = -1
        · subst h2
          simp
        · have h3 : |ℓ| ≠ 1 := by
            rw [Ne, abs_eq (by norm_num)]
            tauto
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    by_cases hd : 1 ≤ f.deg
    · have m1 : (1 : ℤ) ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
        rw [Finset.mem_Icc]
        constructor <;> omega
      have m2 : (-1 : ℤ) ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
        rw [Finset.mem_Icc]
        constructor <;> omega
      rw [ite_eq_left m1, ite_eq_left m2]
    · have hd0 : (f.deg : ℤ) < 1 := by omega
      have c1 : f.coeff (j, 1) = 0 := f.coeff_eq_zero _ (Or.inr (by simpa using hd0))
      have c2 : f.coeff (j, -1) = 0 := f.coeff_eq_zero _ (Or.inr (by simpa using hd0))
      rw [c1, c2]
      simp
  change ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    (if |ℓ| = 1 then f.coeff (j, ℓ) * X else 0) = _
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, e1,
    e2']
  ring

/-- `4A_f = -Σ_j j² f̂_{j,0} · 4` as a sum over the harmonics. -/
theorem s13_sum_harm_zero (f : TrigPoly2) :
    -∑ k ∈ harmS f, (if k.2 = 0 then (k.1 : ℝ) ^ 2 * (f.coeff k * 4) else 0) = 4 * f.Af := by
  unfold harmS TrigPoly2.Af
  rw [Finset.sum_product, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    (if ℓ = 0 then (j : ℝ) ^ 2 * (f.coeff (j, ℓ) * 4) else 0) = _
  rw [Finset.sum_ite_eq', ite_eq_left (by rw [Finset.mem_Icc]; constructor <;> omega)]
  ring

/-- A weighted sum of small errors over the harmonics. -/
theorem s13_abs_sum_harm_le (f : TrigPoly2) {w e : ℤ × ℤ → ℝ} {B : ℝ}
    (hw : ∀ k ∈ harmS f, |w k * e k| ≤ (k.1 ^ 2 + |(k.1 : ℝ) * k.2| + k.2 ^ 2) * B) :
    |∑ k ∈ harmS f, w k * (f.coeff k * e k)|
      ≤ (∑ k ∈ harmS f, ((k.1 : ℝ) ^ 2 + |(k.1 : ℝ) * k.2| + (k.2 : ℝ) ^ 2) * |f.coeff k|) * B := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [show w k * (f.coeff k * e k) = f.coeff k * (w k * e k) by ring, abs_mul]
  calc |f.coeff k| * |w k * e k|
      ≤ |f.coeff k| * ((k.1 ^ 2 + |(k.1 : ℝ) * k.2| + k.2 ^ 2) * B) :=
        mul_le_mul_of_nonneg_left (hw k hk) (abs_nonneg _)
    _ = _ := by ring

/-! ## The entries of the matrix `𝐇` -/

/-- The factors `K̂(jν + ℓ/h)` of the harmonics of `f`, compared with their leading values. -/
theorem s13_harm_factor_errors (f : TrigPoly2) {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ k ∈ harmS f,
        |KhatF (k.1 * ν + k.2 / h) - (if k.2 = 0 then 4 else 0)| ≤ C * h ^ 2 ∧
        (k.2 ≠ 0 → |KhatF (k.1 * ν + k.2 / h)| ≤ C * Lh h ∧
          |KhatF (k.1 * ν + k.2 / h) - (if |k.2| = 1 then 4 * π * Lh h else 0)|
            ≤ C * (h * Lh h)) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, h₁, hC₁, hh₁, H⟩ := melnikov_factors f.deg hν₀
  refine ⟨2 * (4 * π * (1 + C₁) + C₁), min h₁ 1, by positivity, by positivity, min_le_right _ _,
    fun h hh hlt ν hν k hk => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have hL := Lh_pos hh
  have hL2 := s13_Lh_le_sq hh
  have hk1 : |k.1| ≤ (f.deg : ℤ) := by
    have h1 := (Finset.mem_product.mp hk).1
    rw [Finset.mem_Icc] at h1
    exact abs_le.mpr h1
  obtain ⟨a0, a1, a2, a3⟩ := H h hh l1 ν hν k.1 hk1
  have hhL : h * Lh h ≤ Lh h := mul_le_of_le_one_left hL.le l2.le
  have hC4 : 0 ≤ 4 * π * (1 + C₁) := by positivity
  rcases eq_or_ne k.2 0 with h0 | h0
  · -- `ℓ = 0`
    rw [h0, Int.cast_zero, zero_div, add_zero]
    simp only [ite_true, ne_eq, not_true_eq_false, false_imp_iff, and_true]
    refine a0.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  rw [ite_eq_right h0, sub_zero]
  have key : |KhatF (k.1 * ν + k.2 / h)| ≤ (4 * π * (1 + C₁) + C₁) * Lh h ∧
      |KhatF (k.1 * ν + k.2 / h) - (if |k.2| = 1 then 4 * π * Lh h else 0)|
        ≤ (4 * π * (1 + C₁) + C₁) * (h * Lh h) := by
    by_cases h1 : |k.2| = 1
    · -- `ℓ = ±1`
      have b1 : |KhatF (k.1 * ν + k.2 / h) - 4 * π * Lh h| ≤ C₁ * h * (4 * π * Lh h) := by
        rcases (abs_eq (by norm_num)).mp h1 with h2 | h2
        · rw [h2, Int.cast_one]
          exact a1
        · rw [h2, show (k.1 : ℝ) * ν + ((-1 : ℤ) : ℝ) / h = k.1 * ν - 1 / h by push_cast; ring]
          exact a2
      rw [ite_eq_left h1]
      constructor
      · have h3 := abs_sub_abs_le_abs_sub (KhatF (k.1 * ν + k.2 / h)) (4 * π * Lh h)
        rw [abs_of_pos (show 0 < 4 * π * Lh h by positivity)] at h3
        have h4 : C₁ * h * (4 * π * Lh h) ≤ C₁ * 1 * (4 * π * Lh h) := by gcongr
        have h5 : (4 * π * (1 + C₁) + C₁) * Lh h
            = 4 * π * Lh h + C₁ * 1 * (4 * π * Lh h) + C₁ * Lh h := by ring
        rw [h5]
        linarith [mul_pos hC₁ hL]
      · refine b1.trans ?_
        have h5 : (4 * π * (1 + C₁) + C₁) * (h * Lh h)
            = C₁ * h * (4 * π * Lh h) + (4 * π + C₁) * (h * Lh h) := by ring
        rw [h5]
        have h6 : 0 ≤ (4 * π + C₁) * (h * Lh h) := by positivity
        linarith
    · -- `|ℓ| ≥ 2`
      have h2 : 2 ≤ |k.2| := by
        have := Int.one_le_abs h0
        omega
      have b1 := (a3 k.2 h2).trans (mul_le_mul_of_nonneg_left (s13_inv_mul_exp_two_le hh) hC₁.le)
      have h5 : 0 < h * Lh h := by positivity
      rw [ite_eq_right h1, sub_zero]
      constructor
      · calc _ ≤ C₁ * (h * Lh h) := b1
          _ ≤ C₁ * Lh h := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL.le
      · exact b1.trans (mul_le_mul_of_nonneg_right (by linarith) h5.le)
  obtain ⟨c1, c2⟩ := key
  have hK : 0 ≤ 4 * π * (1 + C₁) + C₁ := by positivity
  refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
  · calc _ ≤ (4 * π * (1 + C₁) + C₁) * Lh h := c1
      _ ≤ (4 * π * (1 + C₁) + C₁) * (2 * h ^ 2) := by gcongr
      _ = _ := by ring
  · exact c1.trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  · exact c2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **The second derivatives of the Melnikov potential**: formula (13.2) for the matrix
`∂²_α ℳ_f(0)`. By `first_order_theory` this is the matrix `𝐇` of the paper, see `eq_13_2`. -/
theorem melnikov_hessian_asymp (f : TrigPoly2) {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖hessM (melnikov f h ν) 0 0 0 - 4 * f.Af‖ ≤ C * h ^ 2 ∧
      ‖hessM (melnikov f h ν) 0 1 1 - -8 * π * f.pf.coeff 1 * Lh h‖ ≤ C * (h * Lh h) ∧
      ‖hessM (melnikov f h ν) 0 0 1‖ ≤ C * Lh h ∧ ‖hessM (melnikov f h ν) 0 1 0‖ ≤ C * Lh h ∧
      ‖(hessM (melnikov f h ν) 0).det - -32 * π * f.Af * f.pf.coeff 1 * Lh h‖
        ≤ C * (h * Lh h) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, h₁, hC₁, hh₁, h₁1, H⟩ := s13_harm_factor_errors f hν₀
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ k ∈ harmS f,
      ((k.1 : ℝ) ^ 2 + |(k.1 : ℝ) * k.2| + (k.2 : ℝ) ^ 2) * |f.coeff k| := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = W * C₁ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨p, hp⟩ : ∃ p, p = f.pf.coeff 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = B + B * (8 * π * |p| + B) + 4 * |f.Af| * B + 2 * B ^ 2 + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hBC : B ≤ C := by
    have h1 : 0 ≤ B * (8 * π * |p| + B) + 4 * |f.Af| * B + 2 * B ^ 2 + 1 := by positivity
    rw [hC]
    linarith
  refine ⟨C, h₁, hC0, hh₁, fun h hh hlt ν hν => ?_⟩
  have hL := Lh_pos hh
  have hLh := Lh_le_two_mul hh
  have hh1 : h ≤ 1 := by linarith
  have Hk := H h hh hlt ν hν
  obtain ⟨e11, e12, e21, e22⟩ := hessM_melnikov f h ν
  rw [Matrix.det_fin_two, e11, e12, e21, e22, ← hp]
  obtain ⟨K, hK⟩ : ∃ K : ℤ × ℤ → ℝ, K = fun k => KhatF (k.1 * ν + k.2 / h) := ⟨_, rfl⟩
  have hKk : ∀ k : ℤ × ℤ, KhatF (k.1 * ν + k.2 / h) = K k := fun k => by rw [hK]
  simp only [hKk] at Hk ⊢
  have hq : ∀ k : ℤ × ℤ, 0 ≤ (k.1 : ℝ) ^ 2 ∧ 0 ≤ |(k.1 : ℝ) * k.2| ∧ 0 ≤ (k.2 : ℝ) ^ 2 :=
    fun k => ⟨sq_nonneg _, abs_nonneg _, sq_nonneg _⟩
  -- the entry `𝐇₁₁`
  have b11 : |(-∑ k ∈ harmS f, (k.1 : ℝ) ^ 2 * (f.coeff k * K k)) - 4 * f.Af| ≤ B * h ^ 2 := by
    have e : (-∑ k ∈ harmS f, (k.1 : ℝ) ^ 2 * (f.coeff k * K k)) - 4 * f.Af
        = -∑ k ∈ harmS f, (k.1 : ℝ) ^ 2 * (f.coeff k * (K k - if k.2 = 0 then 4 else 0)) := by
      rw [← s13_sum_harm_zero f, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [e, abs_neg]
    refine (s13_abs_sum_harm_le f (B := C₁ * h ^ 2) fun k hk => ?_).trans
      (le_of_eq (by rw [hB, hW]; ring))
    obtain ⟨q1, q2, q3⟩ := hq k
    rw [abs_mul, abs_of_nonneg q1]
    calc (k.1 : ℝ) ^ 2 * |K k - if k.2 = 0 then 4 else 0| ≤ (k.1 : ℝ) ^ 2 * (C₁ * h ^ 2) :=
          mul_le_mul_of_nonneg_left (Hk k hk).1 q1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the entry `𝐇₂₂`
  have b22 : |(-∑ k ∈ harmS f, (k.2 : ℝ) ^ 2 * (f.coeff k * K k)) - -8 * π * p * Lh h|
      ≤ B * (h * Lh h) := by
    have e : (-∑ k ∈ harmS f, (k.2 : ℝ) ^ 2 * (f.coeff k * K k)) - -8 * π * p * Lh h
        = -∑ k ∈ harmS f, (k.2 : ℝ) ^ 2
          * (f.coeff k * (K k - if |k.2| = 1 then 4 * π * Lh h else 0)) := by
      have h1 := s13_sum_harm_one f (4 * π * Lh h)
      rw [← hp] at h1
      rw [show -8 * π * p * Lh h = -(2 * p * (4 * π * Lh h)) by ring, ← h1, sub_neg_eq_add,
        neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h2
      · have h3 : (k.2 : ℝ) ^ 2 = 1 := by
          have h4 : |(k.2 : ℝ)| = 1 := by exact_mod_cast h2
          rw [← sq_abs, h4, one_pow]
        rw [h3]
        ring
      · ring
    rw [e, abs_neg]
    refine (s13_abs_sum_harm_le f (B := C₁ * (h * Lh h)) fun k hk => ?_).trans
      (le_of_eq (by rw [hB, hW]; ring))
    obtain ⟨q1, q2, q3⟩ := hq k
    rw [abs_mul, abs_of_nonneg q3]
    rcases eq_or_ne k.2 0 with h0 | h0
    · rw [h0]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero, abs_zero, add_zero]
      positivity
    · calc (k.2 : ℝ) ^ 2 * |K k - if |k.2| = 1 then 4 * π * Lh h else 0|
          ≤ (k.2 : ℝ) ^ 2 * (C₁ * (h * Lh h)) :=
            mul_le_mul_of_nonneg_left ((Hk k hk).2 h0).2 q3
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the entry `𝐇₁₂`
  have b12 : |-∑ k ∈ harmS f, (k.1 : ℝ) * k.2 * (f.coeff k * K k)| ≤ B * Lh h := by
    rw [abs_neg]
    refine (s13_abs_sum_harm_le f (B := C₁ * Lh h) fun k hk => ?_).trans
      (le_of_eq (by rw [hB, hW]; ring))
    obtain ⟨q1, q2, q3⟩ := hq k
    rw [abs_mul]
    rcases eq_or_ne k.2 0 with h0 | h0
    · rw [h0]
      simp only [Int.cast_zero, mul_zero, abs_zero, zero_mul]
      positivity
    · calc |(k.1 : ℝ) * k.2| * |K k| ≤ |(k.1 : ℝ) * k.2| * (C₁ * Lh h) :=
            mul_le_mul_of_nonneg_left ((Hk k hk).2 h0).1 q2
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨H₁, hH₁⟩ : ∃ x, x = -∑ k ∈ harmS f, (k.1 : ℝ) ^ 2 * (f.coeff k * K k) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ x, x = -∑ k ∈ harmS f, (k.2 : ℝ) ^ 2 * (f.coeff k * K k) := ⟨_, rfl⟩
  obtain ⟨H₃, hH₃⟩ : ∃ x, x = -∑ k ∈ harmS f, (k.1 : ℝ) * k.2 * (f.coeff k * K k) := ⟨_, rfl⟩
  rw [← hH₁] at b11 ⊢
  rw [← hH₂] at b22 ⊢
  rw [← hH₃] at b12 ⊢
  -- the determinant
  have bdet : |H₁ * H₂ - H₃ * H₃ - -32 * π * f.Af * p * Lh h| ≤ C * (h * Lh h) := by
    have e : H₁ * H₂ - H₃ * H₃ - -32 * π * f.Af * p * Lh h
        = (H₁ - 4 * f.Af) * H₂ + 4 * f.Af * (H₂ - -8 * π * p * Lh h) - H₃ * H₃ := by ring
    have hH2 : |H₂| ≤ (8 * π * |p| + B) * Lh h := by
      have h1 := abs_sub_abs_le_abs_sub H₂ (-8 * π * p * Lh h)
      have h2 : |-8 * π * p * Lh h| = 8 * π * |p| * Lh h := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hπ, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      rw [h2] at h1
      have h3 : B * (h * Lh h) ≤ B * Lh h :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL.le hh1) hB0
      have h4 : (8 * π * |p| + B) * Lh h = 8 * π * |p| * Lh h + B * Lh h := by ring
      rw [h4]
      linarith
    have t1 : |(H₁ - 4 * f.Af) * H₂| ≤ B * (8 * π * |p| + B) * (h * Lh h) := by
      rw [abs_mul]
      calc |H₁ - 4 * f.Af| * |H₂| ≤ (B * h ^ 2) * ((8 * π * |p| + B) * Lh h) :=
            mul_le_mul b11 hH2 (abs_nonneg _) (by positivity)
        _ = B * (8 * π * |p| + B) * (h * Lh h) * h := by ring
        _ ≤ B * (8 * π * |p| + B) * (h * Lh h) * 1 := by gcongr
        _ = _ := mul_one _
    have t2 : |4 * f.Af * (H₂ - -8 * π * p * Lh h)| ≤ 4 * |f.Af| * B * (h * Lh h) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |f.Af| * |H₂ - -8 * π * p * Lh h| ≤ 4 * |f.Af| * (B * (h * Lh h)) := by gcongr
        _ = _ := by ring
    have t3 : |H₃ * H₃| ≤ 2 * B ^ 2 * (h * Lh h) := by
      rw [abs_mul]
      calc |H₃| * |H₃| ≤ (B * Lh h) * (B * Lh h) :=
            mul_le_mul b12 b12 (abs_nonneg _) (by positivity)
        _ = B ^ 2 * Lh h * Lh h := by ring
        _ ≤ B ^ 2 * Lh h * (2 * h) := by gcongr
        _ = _ := by ring
    rw [e]
    calc _ ≤ |(H₁ - 4 * f.Af) * H₂| + |4 * f.Af * (H₂ - -8 * π * p * Lh h)| + |H₃ * H₃| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ B * (8 * π * |p| + B) * (h * Lh h) + 4 * |f.Af| * B * (h * Lh h)
          + 2 * B ^ 2 * (h * Lh h) := by gcongr
      _ = (C - B - 1) * (h * Lh h) := by rw [hC]; ring
      _ ≤ C * (h * Lh h) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (H₁ : ℂ) - 4 * (f.Af : ℂ) = ((H₁ - 4 * f.Af : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact b11.trans (by gcongr)
  · rw [show (H₂ : ℂ) - -8 * (π : ℂ) * (p : ℂ) * (Lh h : ℂ)
        = ((H₂ - -8 * π * p * Lh h : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact b22.trans (by gcongr)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact b12.trans (by gcongr)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact b12.trans (by gcongr)
  · rw [show (H₁ : ℂ) * H₂ - H₃ * H₃ - -32 * (π : ℂ) * (f.Af : ℂ) * (p : ℂ) * (Lh h : ℂ)
        = ((H₁ * H₂ - H₃ * H₃ - -32 * π * f.Af * p * Lh h : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact bdet

/-! ## The Melnikov potential is the first variation -/

/-- The zero background. -/
def zeroTP : TrigPoly := ⟨fun _ => 0, 0, fun _ => rfl, fun _ _ => rfl⟩

/-- For `μ = 0` the coefficients of `K - 1` do not depend on `M`. -/
theorem s13_cMf_zero_amp (M : TrigPoly) (f : TrigPoly2) (τ : ℂ) :
    Two.cMf M f 0 τ = Two.cMf zeroTP f 0 τ := by
  funext k
  unfold Two.cMf
  simp

/-- One weak term in the notation of Lemma 6.1. -/
theorem s13_cW_unit (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) :
    cW M (fun _ : Unit => f) z (fun _ => τ) = Two.cMf M f z τ := by
  funext k
  unfold cW Two.cMf
  simp

/-- `𝒟(0, α) = T(0, α) + T(0, -α) + const` for `K = 1 + μM + τf`. -/
theorem s13_DW_unit (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (z τ : ℂ) (α : ℂ × ℂ) :
    DW M (fun _ : Unit => f) h ν z (fun _ => τ) (0, α)
      = Two.Dsym (Two.TF (Two.cMf M f z τ) (ν, 1 / h)) 0 α + 8 := by
  rw [DW_zero_eq]
  unfold FW
  rw [s13_cW_unit]

/-- For `K = 1` the solution is `T₀ = 4 tanh u`, `∂_u T₀ = ψ₀²`. -/
theorem s13_wF_zero (M : TrigPoly) (f : TrigPoly2) (ω : ℝ × ℝ) (p : ℂ × ℂ × ℂ) :
    Two.wF (Two.cMf M f 0 0) ω p = psi0 p.1 ^ 2 := by
  have hc : ∀ k, ¬(fun _ : ℤ × ℤ => False) k → Two.cMf M f 0 0 k = 0 := fun k _ => by
    unfold Two.cMf
    simp
  have h := Two.WT_support (P := fun _ => False) (fun _ _ h _ => h) (ω := ω) hc
  unfold Two.wF
  simp [fun k => (h k id p.1).1]

/-- The integral over `t ≤ 0` for `α` and for `-α` together: the integral over the whole line. -/
theorem s13_melnikov_halves (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) :
    (∫ t in Iic (0 : ℝ), f.evalC (Two.shiftA α (ν, 1 / h) t) * (psi0 (t : ℂ) ^ 2 / 2))
      + ∫ t in Iic (0 : ℝ), f.evalC (Two.shiftA (-α) (ν, 1 / h) t) * (psi0 (t : ℂ) ^ 2 / 2)
      = melnikov f h ν α := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t => f.evalC (Two.shiftA α (ν, 1 / h) t)
      * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hψ : ∀ t : ℝ, psi0 (t : ℂ) ^ 2 / 2 = ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := by
    intro t
    have : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
    rw [psi0_ofReal]
    push_cast
    push_cast at this
    field_simp
  have e1 : (fun t : ℝ => f.evalC (Two.shiftA α (ν, 1 / h) t) * (psi0 (t : ℂ) ^ 2 / 2)) = g := by
    funext t
    rw [hg, hψ]
  have e2 : (fun t : ℝ => f.evalC (Two.shiftA (-α) (ν, 1 / h) t) * (psi0 (t : ℂ) ^ 2 / 2))
      = fun t => g (-t) := by
    funext t
    have h1 : Two.shiftA (-α) (ν, 1 / h) t = -Two.shiftA α (ν, 1 / h) (-t) := by
      unfold Two.shiftA
      ext
      · simp only [Prod.fst_neg]
        push_cast
        ring
      · simp only [Prod.snd_neg]
        push_cast
        ring
    rw [hg, hψ, h1, evalC2_neg]
    simp only [Real.cosh_neg]
  have hgi : Integrable g := by
    rw [hg]
    exact integrable_melnikov f h ν α
  have h2 := integral_comp_neg_Iic (0 : ℝ) g
  rw [neg_zero] at h2
  rw [e1, e2, h2, intervalIntegral.integral_Iic_add_Ioi hgi.integrableOn hgi.integrableOn, hg]
  rfl

/-- **The first variation for zero background** in terms of the solution `TF`. -/
theorem s13_hasDerivAt_Dsym (M : TrigPoly) {f : TrigPoly2} {R₀ e₂ C h ν : ℝ} (hR₀ : 0 ≤ R₀)
    (he₂ : 0 < e₂) (H : Two.RealFacts M f R₀ e₂ C h ν) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    HasDerivAt (fun τ => Two.Dsym (Two.TF (Two.cMf M f 0 τ) (ν, 1 / h)) 0 α)
      (melnikov f h ν α) 0 := by
  obtain ⟨S, S', -, -, hone, hpar⟩ := H
  have hz : ‖(0 : ℂ)‖ ≤ R₀ := by rw [norm_zero]; exact hR₀
  obtain ⟨CU, CT, hfacts⟩ := Two.traj_facts
  -- the unperturbed trajectory `U(t) = t`
  have hU := hfacts (fun t : ℝ => (t : ℂ)) (fun t _ => by rw [sub_self, norm_zero]; norm_num)
    (fun t ht => by rw [Complex.ofReal_re]; linarith)
  have key : ∀ β ∈ polyStrip 1, HasDerivAt
      (fun s => Two.TF (Two.cMf M f 0 s) (ν, 1 / h) (((0 : ℝ) : ℂ), β))
      (∫ t in Iic (0 : ℝ), f.evalC (Two.shiftA β (ν, 1 / h) t) * (psi0 (t : ℂ) ^ 2 / 2)) 0 := by
    intro β hβ
    refine (Two.deriv_tau_TF (U := fun t : ℝ => (t : ℂ)) he₂ (fun τ hτ => hone 0 τ hz hτ)
      (fun k u hu => (hpar 0 hz k u hu).1) hβ (fun t ht => ⟨(hU t ht).1, (hU t ht).2.1,
        (hU t ht).2.2.1⟩) (fun t ht => ?_)).2
    have hψ : psi0 (t : ℂ) ≠ 0 := div_ne_zero two_ne_zero (Two.cosh_ne_zero_Dreal (hU t ht).1)
    rw [(hone 0 0 hz (by rw [norm_zero]; exact he₂.le)).2.2 _
      ⟨(hU t ht).1, Two.shiftA_mem hβ _ t⟩, s13_wF_zero, div_self (pow_ne_zero 2 hψ)]
    exact (hasDerivAt_id t).ofReal_comp
  have h1 := (key α hα).add (key (-α) (Two.neg_mem_polyStrip hα))
  rw [s13_melnikov_halves] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  unfold Two.Dsym
  simp

/-! ## The splitting determinant without a strong term -/

/-- **The determinant of `𝐃(τ) = τ𝐇 + O(τ²)`**: if the entries are analytic and bounded by `B` for
`|τ| < e` and vanish at `τ = 0`, then `|det 𝐃(τ) - τ² det 𝐇| ≤ 96 B² e^{-3} |τ|³` for
`|τ| ≤ e/4`. -/
theorem s13_det_first_order {d₁₁ d₁₂ d₂₂ : ℂ → ℂ} {e B : ℝ} (he : 0 < e)
    (h11 : DifferentiableOn ℂ d₁₁ (ball 0 e)) (h12 : DifferentiableOn ℂ d₁₂ (ball 0 e))
    (h22 : DifferentiableOn ℂ d₂₂ (ball 0 e))
    (hb : ∀ τ ∈ ball (0 : ℂ) e, ‖d₁₁ τ‖ ≤ B ∧ ‖d₁₂ τ‖ ≤ B ∧ ‖d₂₂ τ‖ ≤ B)
    (z11 : d₁₁ 0 = 0) (z12 : d₁₂ 0 = 0) (z22 : d₂₂ 0 = 0) {τ : ℂ} (hτ : ‖τ‖ ≤ e / 4) :
    ‖d₁₁ τ * d₂₂ τ - d₁₂ τ * d₁₂ τ
        - τ ^ 2 * (deriv d₁₁ 0 * deriv d₂₂ 0 - deriv d₁₂ 0 * deriv d₁₂ 0)‖
      ≤ 96 * B ^ 2 / e ^ 3 * ‖τ‖ ^ 3 := by
  have hr : 0 < e / 2 := by positivity
  have hsub : closedBall (0 : ℂ) (e / 2) ⊆ ball 0 e := closedBall_subset_ball (by linarith)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (mem_ball_self he)).1
  -- one entry
  have key : ∀ d : ℂ → ℂ, DifferentiableOn ℂ d (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, ‖d τ‖ ≤ B) →
      d 0 = 0 → ‖deriv d 0‖ ≤ 2 * B / e ∧
        ∃ r : ℂ, d τ = τ * deriv d 0 + r ∧ ‖r‖ ≤ 8 * B / e ^ 2 * ‖τ‖ ^ 2 := by
    intro d hd hdb hd0
    have hs : ∀ z ∈ sphere (0 : ℂ) (e / 2), ‖d z‖ ≤ B := fun z hz =>
      hdb z (hsub (sphere_subset_closedBall hz))
    have hc := hd.diffContOnCl_ball hsub
    refine ⟨(norm_deriv_le_of_forall_mem_sphere_norm_le hr hc hs).trans (le_of_eq ?_),
      d τ - τ * deriv d 0, by ring, ?_⟩
    · field_simp
    · have h1 := taylor_one_remainder hr hc hs (τ := τ) (by linarith)
      rw [hd0, sub_zero, mul_comm (deriv d 0) τ] at h1
      refine h1.trans (le_of_eq ?_)
      field_simp
      ring
  obtain ⟨a11, r11, e11, b11⟩ := key d₁₁ h11 (fun τ h => (hb τ h).1) z11
  obtain ⟨a12, r12, e12, b12⟩ := key d₁₂ h12 (fun τ h => (hb τ h).2.1) z12
  obtain ⟨a22, r22, e22, b22⟩ := key d₂₂ h22 (fun τ h => (hb τ h).2.2) z22
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * B / e := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * B / e ^ 2 * ‖τ‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA] at a11 a12 a22
  rw [← hR] at b11 b12 b22
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [e11, e12, e22]
  have e1 : (τ * deriv d₁₁ 0 + r11) * (τ * deriv d₂₂ 0 + r22)
      - (τ * deriv d₁₂ 0 + r12) * (τ * deriv d₁₂ 0 + r12)
      - τ ^ 2 * (deriv d₁₁ 0 * deriv d₂₂ 0 - deriv d₁₂ 0 * deriv d₁₂ 0)
      = τ * (deriv d₁₁ 0 * r22 + deriv d₂₂ 0 * r11 - 2 * (deriv d₁₂ 0 * r12))
        + (r11 * r22 - r12 * r12) := by ring
  rw [e1]
  have t : ∀ {x y : ℂ} {X Y : ℝ}, ‖x‖ ≤ X → ‖y‖ ≤ Y → ‖x * y‖ ≤ X * Y := fun {x y X Y} hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have h1 : ‖deriv d₁₁ 0 * r22 + deriv d₂₂ 0 * r11 - 2 * (deriv d₁₂ 0 * r12)‖ ≤ 4 * (A * R) := by
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_add_le (deriv d₁₁ 0 * r22) (deriv d₂₂ 0 * r11)
    have h3 := t a11 b22
    have h4 := t a22 b11
    have h5 := t a12 b12
    have h6 : ‖(2 : ℂ) * (deriv d₁₂ 0 * r12)‖ = 2 * ‖deriv d₁₂ 0 * r12‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    linarith
  have h2 : ‖r11 * r22 - r12 * r12‖ ≤ 2 * (R * R) := by
    refine (norm_sub_le _ _).trans ?_
    have h3 := t b11 b22
    have h4 := t b12 b12
    linarith
  calc _ ≤ ‖τ‖ * (4 * (A * R)) + 2 * (R * R) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ h2)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 64 * B ^ 2 / e ^ 3 * ‖τ‖ ^ 3 + 128 * B ^ 2 / e ^ 4 * ‖τ‖ ^ 3 * ‖τ‖ := by
        rw [hA, hR]
        field_simp
        ring
    _ ≤ 64 * B ^ 2 / e ^ 3 * ‖τ‖ ^ 3 + 128 * B ^ 2 / e ^ 4 * ‖τ‖ ^ 3 * (e / 4) := by gcongr
    _ = 96 * B ^ 2 / e ^ 3 * ‖τ‖ ^ 3 := by
        field_simp
        ring

/-- A constant does not change the Hessian matrix. -/
theorem s13_hessM_add_const (F : ℂ × ℂ → ℂ) (c : ℂ) (x : ℂ × ℂ) :
    hessM (fun α => F α + c) x = hessM F x := by
  have h2 : fderiv ℂ (fun α => F α + c) = fderiv ℂ F := by
    funext y
    rw [fderiv_add_const]
  unfold hessM
  rw [h2]

/-- The matrix `𝐃(τ) = ∂²_α 𝒟(0, 0)` for `K = 1 + μM + τf` with `μ = 0`, that is, for `K = 1 + τf`
(no strong term). `𝒟 = T^u - T^s` is the function of Lemma 6.1 with one weak term `τf`. -/
def Dmat (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hessM (fun α => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) 0

/-- **The matrix `𝐇` of Section 13.1**: the second derivative in `α` at zero of the first variation
`∂_τ 𝒟(0, α)|_{τ = 0}` of the difference of the generating functions with respect to `τ`, for
`μ = 0`. -/
def Hfirst (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hessM (fun α => deriv (fun τ : ℂ => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) 0) 0

/-- **Section 13.1, the first-order formula.** Let `μ = 0`, so that `K = 1 + τf` (the polynomial `M`
does not matter). There are `e, h₁, C > 0` such that for `0 < h < h₁` and every real `ν`:
1. **the Melnikov potential (13.1) is the first variation of `𝒟(0, α)` with respect to `τ`**:
   `∂_τ 𝒟(0, α)|_{τ = 0} = ℳ_f(α)` for all `α ∈ 𝕋²_σ` (`σ = 1`);
2. `𝐃(0) = 0`, `𝐇 = ∂²_α ℳ_f(0)`, and `𝐇` is the derivative of `𝐃(τ) = ∂²_α 𝒟(0, 0)` at `τ = 0`;
3. **`F(τ) = det 𝐃(τ) = τ² det 𝐇 + O(τ³)`**: `[τ²] F = det 𝐇`, and `|F(τ) - τ² det 𝐇| ≤ C|τ|³` for
   complex `|τ| ≤ e`. The constant `C` does not depend on `h` and `ν` (the paper: for fixed `h`). -/
theorem first_order_theory (M : TrigPoly) (f : TrigPoly2) :
    ∃ e h₁ C : ℝ, 0 < e ∧ 0 < h₁ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      (∀ α ∈ polyStrip 1, HasDerivAt
        (fun τ : ℂ => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) (melnikov f h ν α) 0) ∧
      (Dmat M f h ν 0 = 0 ∧ Hfirst M f h ν = hessM (melnikov f h ν) 0 ∧
        ∀ i j, HasDerivAt (fun τ => Dmat M f h ν τ i j) (Hfirst M f h ν i j) 0) ∧
      iteratedDeriv 2 (fun τ : ℂ => FdetW M (fun _ : Unit => f) h ν 0 (fun _ => τ)) 0 / 2
        = (Hfirst M f h ν).det ∧
      ∀ τ : ℂ, ‖τ‖ ≤ e → ‖FdetW M (fun _ : Unit => f) h ν 0 (fun _ => τ)
        - τ ^ 2 * (Hfirst M f h ν).det‖ ≤ C * ‖τ‖ ^ 3 := by
  obtain ⟨e₂, h₁, C₀, he₂, hh₁, hC₀, hreal⟩ := Two.exists_real_sol (M := zeroTP) rfl f (R₀ := 0)
    le_rfl
  refine ⟨e₂ / 4, h₁, 96 * (64 * C₀) ^ 2 / e₂ ^ 3, by positivity, hh₁, by positivity,
    fun h hh hlt ν => ?_⟩
  have H : Two.RealFacts zeroTP f 0 e₂ C₀ h ν := hreal h hh hlt ν
  have hz : ‖(0 : ℂ)‖ ≤ (0 : ℝ) := by rw [norm_zero]
  have hDW : ∀ (τ : ℂ) (α : ℂ × ℂ), DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)
      = Two.Dsym (Two.TF (Two.cMf zeroTP f 0 τ) (ν, 1 / h)) 0 α + 8 := fun τ α => by
    rw [s13_DW_unit, s13_cMf_zero_amp]
  have hvar : ∀ α ∈ polyStrip 1, HasDerivAt
      (fun τ : ℂ => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) (melnikov f h ν α) 0 := by
    intro α hα
    simp_rw [hDW]
    exact (s13_hasDerivAt_Dsym zeroTP le_rfl he₂ H hα).add_const 8
  have hDm : ∀ τ : ℂ, Dmat M f h ν τ
      = hessM (Two.Dsym (Two.TF (Two.cMf zeroTP f 0 τ) (ν, 1 / h)) 0) 0 := fun τ => by
    unfold Dmat
    simp_rw [hDW]
    exact s13_hessM_add_const _ 8 0
  have h0n : (-(0 : ℂ)) ∈ Two.Dreal := by rw [neg_zero]; exact Two.zero_mem_Dreal
  have h00 : (0 : ℂ × ℂ) ∈ polyStrip 1 := Two.zero_mem_polyStrip one_pos
  -- the entries of `𝐃(τ)`
  have hent : ∀ τ ∈ ball (0 : ℂ) e₂, Dmat M f h ν τ 0 0 = Two.D11 zeroTP f h 0 ν τ ∧
      Dmat M f h ν τ 0 1 = Two.D12 zeroTP f h 0 ν τ ∧
      Dmat M f h ν τ 1 0 = Two.D12 zeroTP f h 0 ν τ ∧
      Dmat M f h ν τ 1 1 = Two.D22 zeroTP f h 0 ν τ := by
    intro τ hτ
    obtain ⟨S, S', -, -, hone, -⟩ := H
    rw [hDm]
    exact s13_hessM_entries (Two.Dsym_analyticAt (hone 0 τ hz (mem_ball_zero_iff.mp hτ).le).2.1
      Two.zero_mem_Dreal h0n 0 h00)
  have h0e : (0 : ℂ) ∈ ball (0 : ℂ) e₂ := mem_ball_self he₂
  obtain ⟨d11, d12, d22, hbd⟩ := Two.entries_tau H hz
  -- `𝐃(0) = 0`: for `K = 1` the function `𝒟` is constant
  have hD0 : ∀ α : ℂ × ℂ, Two.Dsym (Two.TF (Two.cMf zeroTP f 0 0) (ν, 1 / h)) 0 α = 0 := by
    intro α
    have hc : ∀ k, ¬(fun _ : ℤ × ℤ => False) k → Two.cMf zeroTP f 0 0 k = 0 := fun k _ => by
      unfold Two.cMf
      simp
    have h1 := Two.WT_support (P := fun _ => False) (fun _ _ h _ => h) (ω := (ν, 1 / h)) hc
    have h2 : ∀ k, Two.T1T (Two.cMf zeroTP f 0 0) (ν, 1 / h) k 0 = 0 := fun k => (h1 k id 0).2
    unfold Two.Dsym Two.TF
    rw [neg_zero]
    simp only [h2, zero_mul, tsum_zero, Complex.tanh_zero, mul_zero, add_zero]
  have hD0' : Dmat M f h ν 0 = 0 := by
    rw [hDm]
    have e1 : Two.Dsym (Two.TF (Two.cMf zeroTP f 0 0) (ν, 1 / h)) 0 = fun _ => 0 := funext hD0
    rw [e1]
    ext i j
    unfold hessM
    simp
  obtain ⟨z1, z2, -, z4⟩ := hent 0 h0e
  rw [hD0', Matrix.zero_apply] at z1 z2 z4
  -- the derivatives of the entries at `τ = 0`
  have hG := (Two.G3_analytic H hz).1 (0, 0, 0) ⟨h0e, h00⟩
  have hV : ∀ᶠ α in 𝓝 (0 : ℂ × ℂ), HasDerivAt (fun τ => Two.G3 zeroTP f 0 ν h (τ, α))
      (melnikov f h ν α) 0 := by
    filter_upwards [(isOpen_polyStrip 1).mem_nhds h00] with α hα
    exact s13_hasDerivAt_Dsym zeroTP le_rfl he₂ H hα
  obtain ⟨g1, g2, g3⟩ := Two.deriv_hes_param hG hV
  obtain ⟨m1, m2, m3, m4⟩ := s13_hessM_entries (analyticAt_melnikov f h ν 0)
  have a1 : deriv (Two.D11 zeroTP f h 0 ν) 0 = hessM (melnikov f h ν) 0 0 0 := by
    rw [m1]
    exact g1
  have a2 : deriv (Two.D12 zeroTP f h 0 ν) 0 = hessM (melnikov f h ν) 0 0 1 := by
    rw [m2]
    exact g2
  have a3 : deriv (Two.D12 zeroTP f h 0 ν) 0 = hessM (melnikov f h ν) 0 1 0 := by
    rw [m3]
    exact g2
  have a4 : deriv (Two.D22 zeroTP f h 0 ν) 0 = hessM (melnikov f h ν) 0 1 1 := by
    rw [m4]
    exact g3
  have hev := isOpen_ball.mem_nhds h0e
  have hder : ∀ {d : ℂ → ℂ} {i j : Fin 2}, DifferentiableOn ℂ d (ball 0 e₂) →
      (∀ τ ∈ ball (0 : ℂ) e₂, Dmat M f h ν τ i j = d τ) →
      deriv d 0 = hessM (melnikov f h ν) 0 i j →
      HasDerivAt (fun τ => Dmat M f h ν τ i j) (hessM (melnikov f h ν) 0 i j) 0 := by
    intro d i j hd he hv
    rw [← hv]
    refine ((hd 0 h0e).differentiableAt hev).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hev] with τ hτ
    exact he τ hτ
  have hHf : Hfirst M f h ν = hessM (melnikov f h ν) 0 := by
    refine hessM_congr ?_
    filter_upwards [(isOpen_polyStrip 1).mem_nhds h00] with α hα
    exact (hvar α hα).deriv
  have hF : ∀ τ : ℂ, FdetW M (fun _ : Unit => f) h ν 0 (fun _ => τ) = (Dmat M f h ν τ).det :=
    fun τ => rfl
  rw [hHf]
  refine ⟨hvar, ⟨hD0', rfl, fun i j => ?_⟩, ?_, fun τ hτ => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact hder d11 (fun τ hτ => (hent τ hτ).1) a1
    · exact hder d12 (fun τ hτ => (hent τ hτ).2.1) a2
    · exact hder d12 (fun τ hτ => (hent τ hτ).2.2.1) a3
    · exact hder d22 (fun τ hτ => (hent τ hτ).2.2.2) a4
  · -- the coefficient of `τ²`, formula (10.2) with `d_B = 0`
    have h1 : (fun τ : ℂ => FdetW M (fun _ : Unit => f) h ν 0 (fun _ => τ)) =ᶠ[𝓝 0] fun τ =>
        Two.D11 zeroTP f h 0 ν τ * Two.D22 zeroTP f h 0 ν τ - Two.D12 zeroTP f h 0 ν τ ^ 2 := by
      filter_upwards [hev] with τ hτ
      obtain ⟨q1, q2, q3, q4⟩ := hent τ hτ
      rw [hF, Matrix.det_fin_two, q1, q2, q3, q4]
      ring
    rw [h1.iteratedDeriv_eq 2, (det_coeffs he₂ d11 d12 d22 z1.symm z2.symm).2.2, ← z4,
      Matrix.det_fin_two, ← a1, ← a2, ← a3, ← a4]
    ring
  · have hτb : τ ∈ ball (0 : ℂ) e₂ := by
      rw [mem_ball_zero_iff]
      linarith
    obtain ⟨q1, q2, q3, q4⟩ := hent τ hτb
    have h1 := s13_det_first_order he₂ d11 d12 d22 (fun τ hτ => hbd τ hτ) z1.symm z2.symm z4.symm hτ
    rw [hF, Matrix.det_fin_two, Matrix.det_fin_two, q1, q2, q3, q4, ← a1, ← a2, ← a3, ← a4]
    exact h1

/-- **Formula (13.2)**: let `μ = 0`, `ω = (ν, 1/h)`. For fixed `ν₀`, uniformly in `|ν| ≤ ν₀ h`, as
`h → 0`,
`𝐇₁₁ = 4A_f + O(h²)`, `𝐇₂₂ = -8π p̂_{f,1} L_h + O(h L_h)`, `𝐇₁₂ = 𝐇₂₁ = O(L_h)`, and therefore
`det 𝐇 = -32π A_f p̂_{f,1} L_h + O(h L_h)`. -/
theorem eq_13_2 (M : TrigPoly) (f : TrigPoly2) {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖Hfirst M f h ν 0 0 - 4 * f.Af‖ ≤ C * h ^ 2 ∧
      ‖Hfirst M f h ν 1 1 - -8 * π * f.pf.coeff 1 * Lh h‖ ≤ C * (h * Lh h) ∧
      ‖Hfirst M f h ν 0 1‖ ≤ C * Lh h ∧ ‖Hfirst M f h ν 1 0‖ ≤ C * Lh h ∧
      ‖(Hfirst M f h ν).det - -32 * π * f.Af * f.pf.coeff 1 * Lh h‖ ≤ C * (h * Lh h) := by
  obtain ⟨C, h₀, hC, hh₀, H⟩ := melnikov_hessian_asymp f hν₀
  obtain ⟨e, h₁, C', -, hh₁, -, H'⟩ := first_order_theory M f
  refine ⟨C, min h₀ h₁, hC, by positivity, fun h hh hlt ν hν => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  rw [(H' h hh l2 ν).2.1.2.1]
  exact H h hh l1 ν hν

/-! ## Real trajectories and the original variables -/

/-- Along the unperturbed trajectory `q⁰(t) = 4 arctan e^t`, `q⁰(0) = π`, one has
`1 - cos q⁰(t) = 2 cosh^{-2} t`, so `ℳ_f(α) = ∫ f(α + ωt) (1 - cos q⁰(t)) dt`, as in formula
(6.3). -/
theorem melnikov_eq_separatrix (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) :
    q0 0 = π ∧ (∀ t : ℝ, 1 - Real.cos (q0 t) = 2 / Real.cosh t ^ 2) ∧
      melnikov f h ν α = ∫ t : ℝ, f.evalC (Two.shiftA α (ν, 1 / h) t)
        * ((1 - Real.cos (q0 t) : ℝ) : ℂ) := by
  have h1 : ∀ t : ℝ, 1 - Real.cos (q0 t) = 2 / Real.cosh t ^ 2 := by
    intro t
    have := Real.cosh_pos t
    rw [one_sub_cos_q0]
    field_simp
  refine ⟨q0_zero, h1, ?_⟩
  simp_rw [h1]
  rfl

/-- The matrix `𝐇` is real. -/
theorem s13_det_Hfirst_real (M : TrigPoly) (f : TrigPoly2) {h ν : ℝ}
    (hH : Hfirst M f h ν = hessM (melnikov f h ν) 0) :
    (((Hfirst M f h ν).det.re : ℝ) : ℂ) = (Hfirst M f h ν).det := by
  obtain ⟨e11, e12, e21, e22⟩ := hessM_melnikov f h ν
  rw [hH, Matrix.det_fin_two, e11, e12, e21, e22, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re]

/-- **The first-order formula for the trajectories**: for real `τ`, `|τ| ≤ e`, and small `h` the
trajectories of the unstable and stable manifolds of the equation `q'' = (1 + τ f(α + ωt)) sin q`
exist and are unique, and the determinant (2.5) of the derivatives of the actions along them is
`F = τ² det 𝐇 + O(τ³)` (`SplitAtDim`). -/
theorem first_order_splitDet (M : TrigPoly) (f : TrigPoly2) :
    ∃ e h₁ C : ℝ, 0 < e ∧ 0 < h₁ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν τ : ℝ, |τ| ≤ e →
      SplitAtDim (fun β => τ * trigR2 f β) (ν, 1 / h) (τ ^ 2 * (Hfirst M f h ν).det.re)
        (C * |τ| ^ 3) := by
  obtain ⟨e₁, h₁, C, he₁, hh₁, hC, H⟩ := first_order_theory M f
  obtain ⟨e₂, h₂, he₂, hh₂, he1, H'⟩ := exists_smallW (M := zeroTP) rfl (fun _ : Unit => f)
    (R₀ := 1) one_pos
  refine ⟨min e₁ e₂, min h₁ h₂, C, by positivity, by positivity, hC, fun h hh hlt ν τ hτ => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  obtain ⟨t1, t2⟩ := le_min_iff.mp hτ
  have hV : VrW zeroTP (fun _ : Unit => f) 0 (fun _ => τ) = fun β => τ * trigR2 f β := by
    funext β
    unfold VrW
    simp
  have hz : ‖((0 : ℝ) : ℂ)‖ ≤ 1 := by simp
  have hε : epsN (epsC fun _ : Unit => τ) ≤ e₂ := by
    unfold epsN epsC
    simpa using t2
  have h2 := (H h hh l1 ν).2.2.2 (τ : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact t1)
  have h3 : FdetW M (fun _ : Unit => f) h ν 0 (fun _ => (τ : ℂ))
      = FdetW zeroTP (fun _ : Unit => f) h ν ((0 : ℝ) : ℂ) (epsC fun _ => τ) := by
    unfold FdetW epsC
    rw [Complex.ofReal_zero]
    simp_rw [s13_DW_unit]
    rw [s13_cMf_zero_amp]
  rw [h3, FdetW_eq, Complex.norm_real, Real.norm_eq_abs] at h2
  rw [← hV]
  refine (H' h hh l2 ν _ hz _ hε).splitAtDim (analyticOnNhd_KzV _ _ _ _ _)
    (norm_KzV_le _ _ hz (hε.trans he1)) (fun α _ => conj_KzV _ _ _ _ _) (KzV_toC _ _ _ _)
    (VrW_neg _ _ _ _) ?_
  rw [Complex.ofReal_mul, s13_det_Hfirst_real M f (H h hh l1 ν).2.1.2.1, Complex.ofReal_pow]
  exact h2

/-- **Formula (13.3) from formula (13.2)**: in the original variables (2.1), `h = g√η/ω̄₂`,
`ν = ω̄₁√η/g`, `τ = ε/(Jg²)`, `Δ = (Jg)² F` (formula (2.6)), `ω̄₂ > 0`, the term `τ² det 𝐇` of first
order gives
`(Jg)² τ² det 𝐇 = -(32πω̄₂/g³) A_f p̂_{f,1} ε² η^{-1/2} exp[-πω̄₂/(2g√η)] (1 + O(√η))`, where the
remainder is `O(√η) ε² η^{-1/2} exp[-πω̄₂/(2g√η)]` uniformly in `ε`. -/
theorem eq_13_3_leading (M : TrigPoly) (f : TrigPoly2) {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g)
    (hω₂ : 0 < ω₂) :
    ∃ C η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ,
      ‖((J * g) ^ 2 * (ε / (J * g ^ 2)) ^ 2 : ℝ)
            * (Hfirst M f (g * √η / ω₂) (ω₁ * √η / g)).det
          - (-(32 * π * ω₂ / g ^ 3) * f.Af * f.pf.coeff 1
            * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) : ℝ)‖
        ≤ C * √η * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
  obtain ⟨C, h₁, hC, hh₁, H⟩ := eq_13_2 M f (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (by positivity)
  obtain ⟨η₀, hη₀, hp⟩ := exists_threshold (eventually_params' (ω₁ := ω₁) hg hω₂ hh₁)
  refine ⟨C / g ^ 2, η₀, by positivity, hη₀, fun η hη hlt ε => ?_⟩
  obtain ⟨-, hh, hhl, hν⟩ := hp η hη hlt
  have hs : 0 < √η := Real.sqrt_pos.mpr hη
  have h1 := (H _ hh hhl _ hν).2.2.2.2
  have hL := Lh_original hJ hg hω₂ hη ε ε
  obtain ⟨D, hD⟩ : ∃ D, D = (Hfirst M f (g * √η / ω₂) (ω₁ * √η / g)).det := ⟨_, rfl⟩
  obtain ⟨L, hLe⟩ : ∃ L, L = Lh (g * √η / ω₂) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η))) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (J * g) ^ 2 * (ε / (J * g ^ 2)) ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hD, ← hLe] at h1
  rw [← hLe] at hL
  have hL' : T * L = ω₂ / g ^ 3 * X := by
    rw [hT, hX]
    calc _ = (J * g) ^ 2 * (ε / (J * g ^ 2) * (ε / (J * g ^ 2)) * L) := by ring
      _ = _ := by rw [hL]; ring
  rw [← hD, ← hX, ← hT]
  have e1 : (-(32 * π * ω₂ / g ^ 3) * f.Af * f.pf.coeff 1 * X : ℝ)
      = T * (-32 * π * f.Af * f.pf.coeff 1 * L) := by
    calc _ = -32 * π * f.Af * f.pf.coeff 1 * (ω₂ / g ^ 3 * X) := by ring
      _ = _ := by rw [← hL']; ring
  rw [e1]
  have e2 : (T : ℂ) * D - ((T * (-32 * π * f.Af * f.pf.coeff 1 * L) : ℝ) : ℂ)
      = (T : ℂ) * (D - -32 * π * f.Af * f.pf.coeff 1 * L) := by
    push_cast
    ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT0]
  calc T * ‖D - -32 * π * f.Af * f.pf.coeff 1 * L‖ ≤ T * (C * (g * √η / ω₂ * L)) := by gcongr
    _ = C * (g * √η / ω₂) * (T * L) := by ring
    _ = C / g ^ 2 * √η * X := by
        rw [hL']
        field_simp

/-- A change of the main term and of the bound in `SplitAt`. -/
theorem s13_SplitAt_mono {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω : ℝ × ℝ} {D D' E E' : ℝ}
    (h : SplitAt J g V ω D E) (hD : E + |D - D'| ≤ E') : SplitAt J g V ω D' E' := by
  refine ⟨h.1, fun φu Iu φs Is hu hs => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 φu Iu φs Is hu hs
  refine ⟨h1, ?_⟩
  have e : splitDet V ω φu φs - D' = (splitDet V ω φu φs - D) + (D - D') := by ring
  rw [e]
  exact ((abs_add_le _ _).trans (by linarith)).trans hD

/-- `eq_13_3_first_order` for `ω̄₂ > 0`. -/
theorem s13_first_order_pos (f : TrigPoly2) {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g)
    (hω₂ : 0 < ω₂) :
    ∃ C η₀ e : ℝ, 0 < C ∧ 0 < η₀ ∧ 0 < e ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, |ε| ≤ e →
      SplitAt J g (fun α => ε * trigR2 f α) (omegaH ω₁ ω₂ η)
        (-(32 * π * ω₂ / g ^ 3) * f.Af * f.pf.coeff 1
          * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))))
        (C * √η * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) + C * |ε| ^ 3) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨C₁, η₁, hC₁, hη₁, H₁⟩ := eq_13_3_leading zeroTP f (ω₁ := ω₁) hJ hg hω₂
  obtain ⟨e₁, h₁, C₂, he₁, hh₁, hC₂, H₂⟩ := first_order_splitDet zeroTP f
  obtain ⟨e₃, h₃, C₃, -, hh₃, -, H₃⟩ := first_order_theory zeroTP f
  obtain ⟨η₂, hη₂, hp⟩ := exists_threshold (eventually_params' (ω₁ := ω₁) hg hω₂
    (lt_min hh₁ hh₃))
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = (J * g) ^ 2 * C₂ / (J * g ^ 2) ^ 3 := ⟨_, rfl⟩
  have hC₄0 : 0 < C₄ := by rw [hC₄]; positivity
  refine ⟨max C₁ C₄, min η₁ η₂, e₁ * (J * g ^ 2), lt_max_of_lt_left hC₁, by positivity,
    by positivity, fun η hη hlt ε hε => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  obtain ⟨-, hh, hhl, -⟩ := hp η hη l2
  obtain ⟨m1, m2⟩ := lt_min_iff.mp hhl
  have hs : 0 < √η := Real.sqrt_pos.mpr hη
  have hτ : |ε / (J * g ^ 2)| ≤ e₁ := by
    rw [abs_div, abs_of_pos hJg, div_le_iff₀ hJg]
    exact hε
  have h1 := H₂ _ hh m1 (ω₁ * √η / g) (ε / (J * g ^ 2)) hτ
  have hV : (fun α => ε * trigR2 f α) = (J * g ^ 2) • fun β => ε / (J * g ^ 2) * trigR2 f β := by
    funext α
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 := splitAt_of_dimless hJ hg hV (omegaH_scale (ω₁ := ω₁) hg hη hω₂.ne')
    (fun β => by rw [trigR2_neg]) h1
  have h3 := H₁ η hη l1 ε
  rw [← s13_det_Hfirst_real zeroTP f (H₃ _ hh m2 (ω₁ * √η / g)).2.1.2.1, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hX] at h3 ⊢
  refine s13_SplitAt_mono h2 ?_
  have e1 : (J * g) ^ 2 * (C₂ * |ε / (J * g ^ 2)| ^ 3) = C₄ * |ε| ^ 3 := by
    rw [abs_div, abs_of_pos hJg, hC₄]
    field_simp
  rw [e1, ← mul_assoc, add_comm]
  refine add_le_add (h3.trans ?_) ?_
  · have := le_max_left C₁ C₄
    gcongr
  · have := le_max_right C₁ C₄
    gcongr

/-- **Formula (13.3), the prediction of first-order perturbation theory**, for the Hamiltonian
system (1.1) with `ε' = 0`: for small `η` and `|ε| ≤ e` the trajectories exist and are unique, and
the splitting (1.4) is
`Δ = -(32π|ω̄₂|/g³) A_f p̂_{f,1} ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)] (1 + O(√η)) + O(ε³)`.
The constants do not depend on `η` and `ε`. For a fixed `η` the last term is small compared with the
first one as `ε → 0` (if `A_f p̂_{f,1} ≠ 0`). That the formula holds for `ε = η^c` is Theorem 1
(`Main.first_order_asymptotics`). -/
theorem eq_13_3_first_order (f : TrigPoly2) (m : TrigPoly) {J g ω₁ ω₂ : ℝ} (hJ : 0 < J)
    (hg : 0 < g) (hω₂ : ω₂ ≠ 0) :
    ∃ C η₀ e : ℝ, 0 < C ∧ 0 < η₀ ∧ 0 < e ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, |ε| ≤ e →
      SplitAt J g (Vpert ε 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
        (-(32 * π * |ω₂| / g ^ 3) * f.Af * f.pf.coeff 1
          * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
        (C * √η * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))) + C * |ε| ^ 3) := by
  have hVp : ∀ ε : ℝ, Vpert ε 0 (trigR2 f) (trigR m) = fun α => ε * trigR2 f α := by
    intro ε
    funext α
    unfold Vpert
    rw [zero_mul, add_zero]
  simp_rw [hVp]
  rcases lt_or_gt_of_ne hω₂ with h | h
  · obtain ⟨C, η₀, e, hC, hη₀, he, H⟩ := s13_first_order_pos (reflTP f) (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg
      (by linarith)
    refine ⟨C, η₀, e, hC, hη₀, he, fun η hη hlt ε hε => ?_⟩
    have h3 := H η hη hlt ε hε
    rw [abs_of_neg h]
    have e1 : (fun α => ε * trigR2 (reflTP f) α) = (fun α => ε * trigR2 f α) ∘ reflE := by
      rw [trigR2_reflTP]
      rfl
    rw [e1, omegaH_reflect, Af_reflTP, pf_reflTP] at h3
    exact h3.of_reflect
  · rw [abs_of_pos h]
    exact s13_first_order_pos f hJ hg h

end Separatrix.Dynamics
