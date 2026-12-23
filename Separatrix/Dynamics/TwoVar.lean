module

public import Separatrix.Dynamics.TwoUnique
public import Separatrix.Dynamics.Formula1034
public import Separatrix.Dynamics.LabelUnique

/-!
# The derivative in the weak amplitude is the first variation of Section 10.1

The problem with the weak term. For `τ = 0` the solution is the background solution, and
its label trajectories are those of `TSol` (`IsLabelFam`). By `first_variation` the derivative of
`T(0, α)` in `τ` at `τ = 0` is `∫_{-∞}^0 f(α + ωt) (1 - cos q⁰(W(0, θ, z)(t))) dt`, and for the
difference `𝒟(0, α) = T(0, α) + T(0, -α)` it is the sum of the functions `firstVarE` and `firstVarO`
of formulas (10.5) and (10.3).

* `traj_facts`: the background trajectories stay in `Dreal`, with `m(U(t)) ≤ C e^t`.
* `wF_lipschitz_tau`: `|∂_u T(τ) - ∂_u T(0)| ≤ C|τ| m`.
* `deriv_tau_TF`: **the second formula (6.3) at `τ = 0`**.
* `Eplus`, `Oplus`, `firstVarE_eq`, `firstVarO_eq`: the sum over the harmonics; the terms of `f`
  even and odd in `θ` give `firstVarE` and `firstVarO`.
* `hes_param`, `deriv_hes_param`: the entries of `∂²_α` are holomorphic in a parameter, and the
  derivative in the parameter can be taken under `∂²_α`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-! ## The background trajectories -/

/-- **The background trajectories in `Dreal`**: if `|U(t) - t| ≤ 1/10` on `[-3, 0]` and
`Re U(t) ≤ -2 + 0.9 (t + 3)` for `t ≤ -3`, then `U(t) ∈ Dreal`, `m(U(t)) ≤ C_U e^t` and
`1 + |tanh U(t)| ≤ C_T` for `t ≤ 0`. -/
theorem traj_facts : ∃ CU CT : ℝ, ∀ U : ℝ → ℂ, (∀ t ∈ Icc (-3 : ℝ) 0, ‖U t - t‖ ≤ 1 / 10) →
    (∀ t ≤ (-3 : ℝ), (U t).re ≤ -1 - 1 + 9 / 10 * (t + 3)) → ∀ t ≤ (0 : ℝ),
      U t ∈ Dreal ∧ mWeight (U t) ≤ CU * Real.exp t ∧ 1 + ‖Complex.tanh (U t)‖ ≤ CT ∧
        ((U t).re < 0 ∨ |(U t).im| < Real.pi / 2) := by
  obtain ⟨M₁, μ₁, hμ, hM, hw⟩ := weight_m1_m2 one_pos one_lt_two
  obtain ⟨M₂, hM₂, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  have ha := three_half_lt_aSing
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₂ * max 1 ((Real.sqrt 2 / (1 / (4 * 1) * 1)) ^ 3) := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  refine ⟨M₁ * Real.exp 2 + Mb * Real.exp 3, C₃ / (1 / (4 * 1) * 1), fun U h1 h2 t ht => ?_⟩
  have hD : U t ∈ Dreal := by
    rcases le_or_gt t (-3) with h3 | h3
    · left
      change (U t).re < -1
      linarith [h2 t h3]
    · have h4 := h1 t ⟨h3.le, ht⟩
      have h5 := (Complex.abs_re_le_norm _).trans h4
      have h6 := (Complex.abs_im_le_norm _).trans h4
      rw [Complex.sub_re, Complex.ofReal_re] at h5
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h6
      obtain ⟨h7, h8⟩ := abs_le.mp h5
      rcases lt_or_ge (U t).re (-1) with h9 | h9
      · exact Or.inl h9
      · right
        exact ⟨by linarith, by linarith⟩
  have hD' : U t ∈ Dloc 1 ∪ Dout 2 (1 / (4 * 1)) 1 := by
    rw [Dreal_eq one_ne_zero]
    exact hD
  refine ⟨hD, ?_, hm3 (1 / (4 * 1)) 1 (by norm_num) (by norm_num) _ hD', ?_⟩
  · rcases le_or_gt t (-3) with h3 | h3
    · have h4 := (hw 0 0 (by simp)).2.1 (U t) (by linarith [h2 t h3])
      refine h4.trans ?_
      have h5 : Real.exp (2 * (U t).re) ≤ Real.exp 2 * Real.exp t := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [h2 t h3]
      calc M₁ * Real.exp (2 * (U t).re) ≤ M₁ * (Real.exp 2 * Real.exp t) := by gcongr
        _ ≤ (M₁ * Real.exp 2 + Mb * Real.exp 3) * Real.exp t := by
            have : 0 ≤ Mb * Real.exp 3 * Real.exp t := by positivity
            linarith
    · have h4 := hmbd (1 / (4 * 1)) 1 (by norm_num) (U t) hD'
      rw [← hMb] at h4
      refine h4.trans ?_
      have h5 : 1 ≤ Real.exp 3 * Real.exp t := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc Mb = Mb * 1 := (mul_one Mb).symm
        _ ≤ Mb * (Real.exp 3 * Real.exp t) := by gcongr
        _ ≤ (M₁ * Real.exp 2 + Mb * Real.exp 3) * Real.exp t := by
            have : 0 ≤ M₁ * Real.exp 2 * Real.exp t := by positivity
            linarith
  · rcases le_or_gt t (-3) with h3 | h3
    · left
      linarith [h2 t h3]
    · right
      have h4 := h1 t ⟨h3.le, ht⟩
      have h6 := (Complex.abs_im_le_norm _).trans h4
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h6
      have : Real.pi / 2 = aSing := rfl
      linarith

/-! ## The dependence on `τ` -/

/-- **`∂_u T` is Lipschitz in `τ` at `τ = 0`** with the constant `C m(u)`. -/
theorem wF_lipschitz_tau {M : TrigPoly} {f : TrigPoly2} {z : ℂ} {ω : ℝ × ℝ} {D : Set ℂ}
    {S S' : ℤ × ℤ → ℝ} {e₂ : ℝ} (he₂ : 0 < e₂)
    (hone : ∀ τ : ℂ, ‖τ‖ ≤ e₂ → Modes (cMf M f z τ) ω D 1 S S')
    (hpar : ∀ k, ∀ u ∈ D, DifferentiableOn ℂ (fun τ => WT (cMf M f z τ) ω k u) (ball 0 e₂))
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) (e₂ / 2)) {p : ℂ × ℂ × ℂ} (hp : p ∈ D ×ˢ polyStrip 1) :
    ‖wF (cMf M f z s) ω p - wF (cMf M f z 0) ω p‖
      ≤ 2 * nrmS 1 S / e₂ * ‖s‖ * mWeight p.1 := by
  rw [mem_ball_zero_iff] at hs
  have H := hone s (by linarith)
  have H₀ := hone 0 (by rw [norm_zero]; exact he₂.le)
  have h1 := (summable_modes H.Ss H.bW hp.1 hp.2).1.of_norm
  have h2 := (summable_modes H₀.Ss H₀.bW hp.1 hp.2).1.of_norm
  have e : wF (cMf M f z s) ω p - wF (cMf M f z 0) ω p
      = ∑' k, (WT (cMf M f z s) ω k p.1 - WT (cMf M f z 0) ω k p.1) * eK k p.2 := by
    unfold wF
    rw [add_sub_add_left_eq_sub, ← h1.tsum_sub h2]
    exact tsum_congr fun k => by ring
  have hdiff : ∀ k, ∀ u ∈ D, ‖WT (cMf M f z s) ω k u - WT (cMf M f z 0) ω k u‖
      ≤ mWeight u * (2 * ‖s‖ / e₂ * S k) := by
    intro k u hu
    refine (norm_sub_zero_le (f := fun τ => WT (cMf M f z τ) ω k u) (r := e₂)
      (M := mWeight u * S k) he₂ (hpar k u hu) (fun τ' hτ' =>
        (hone τ' (mem_ball_zero_iff.mp hτ').le).bW k u hu) hs).trans (le_of_eq ?_)
    ring
  have h3 := (summable_modes (S := fun k => 2 * ‖s‖ / e₂ * S k)
    (W := fun k u => WT (cMf M f z s) ω k u - WT (cMf M f z 0) ω k u)
    ((H.Ss.mul_left (2 * ‖s‖ / e₂)).congr fun k => by ring) hdiff hp.1 hp.2).2
  rw [e]
  refine h3.trans (le_of_eq ?_)
  rw [nrmS_smul]
  ring

theorem TrigPoly2.continuous_evalC (f : TrigPoly2) : Continuous f.evalC := by
  unfold Separatrix.Dynamics.TrigPoly2.evalC
  fun_prop

theorem TrigPoly2.norm_evalC_le (f : TrigPoly2) {σ : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) :
    ‖f.evalC α‖ ≤ f.wnorm σ := by
  unfold Separatrix.Dynamics.TrigPoly2.evalC TrigPoly2.wnorm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_cexp_mode_le2 j ℓ hα.1.le hα.2.le) (abs_nonneg _)

/-- **The derivative of the solution in the weak amplitude at `τ = 0`** (formula (6.3)): for a
trajectory `U` of the background solution
`∂_τ T(U(0), α) = ∫_{-∞}^0 f(α + ωt) ψ₀(U(t))²/2 dt`. -/
theorem deriv_tau_TF {M : TrigPoly} {f : TrigPoly2} {z : ℂ} {ω : ℝ × ℝ} {S S' : ℤ × ℤ → ℝ}
    {e₂ CU CT : ℝ} (he₂ : 0 < e₂)
    (hone : ∀ τ : ℂ, ‖τ‖ ≤ e₂ → Modes (cMf M f z τ) ω Dreal 1 S S' ∧
      IsSol (KMf M f z τ) ω Dreal 1 (nrmS 1 S) (nrmS 1 S') (TF (cMf M f z τ) ω) ∧
      ∀ p ∈ Dreal ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (cMf M f z τ) ω) p = wF (cMf M f z τ) ω p)
    (hpar : ∀ k, ∀ u ∈ Dreal,
      DifferentiableOn ℂ (fun τ => WT (cMf M f z τ) ω k u) (ball 0 e₂))
    {U : ℝ → ℂ} {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (hU : ∀ t ≤ (0 : ℝ), U t ∈ Dreal ∧ mWeight (U t) ≤ CU * Real.exp t ∧
      1 + ‖Complex.tanh (U t)‖ ≤ CT)
    (hUd : ∀ t ≤ (0 : ℝ), HasDerivAt U (dirD (1, 0, 0) (TF (cMf M f z 0) ω) (U t, shiftA α ω t)
      / psi0 (U t) ^ 2) t) :
    IntegrableOn (fun t : ℝ => f.evalC (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) (Iic 0) ∧
      HasDerivAt (fun s => TF (cMf M f z s) ω (U 0, α))
        (∫ t in Iic (0 : ℝ), f.evalC (shiftA α ω t) * (psi0 (U t) ^ 2 / 2)) 0 := by
  have hle : ∀ s ∈ ball (0 : ℂ) (e₂ / 2), ‖s‖ ≤ e₂ := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    linarith
  have h0 : ‖(0 : ℂ)‖ ≤ e₂ := by rw [norm_zero]; exact he₂.le
  refine first_variation (F := fun s => TF (cMf M f z s) ω) (K := fun s => KMf M f z s)
    (k := f.evalC) (D := Dreal) (r := e₂ / 2) (B := nrmS 1 S) (B' := nrmS 1 S')
    (CL := 2 * nrmS 1 S / e₂) (CK := 0) (Ck := f.wnorm 1) (CU := CU) (CT := CT) (by positivity)
    (fun s hs => (hone s (hle s hs)).2.1) le_rfl (fun s hs p hp => ?_) (fun s _ α _ => ?_)
    (TrigPoly2.continuous_evalC f).continuousOn (fun α hα => TrigPoly2.norm_evalC_le f hα) hα
    (fun t ht => (hU t ht).1)
    (fun t ht => div_ne_zero two_ne_zero (cosh_ne_zero_Dreal (hU t ht).1)) hUd
    (fun t ht => (hU t ht).2.1) (fun t ht => (hU t ht).2.2)
  · rw [(hone s (hle s hs)).2.2 p hp, (hone 0 h0).2.2 p hp]
    exact wF_lipschitz_tau he₂ (fun τ hτ => (hone τ hτ).1) hpar hs hp
  · have e : KMf M f z s α - KMf M f z 0 α - s * f.evalC α = 0 := by
      unfold KMf
      ring
    rw [e, norm_zero, zero_mul]

/-! ## The even and the odd harmonics -/

/-- `f_O(x, θ) = Σ_j Σ_{ℓ odd} f̂_{j,ℓ} e^{i(jx + ℓθ)}`. -/
def evalO (f : TrigPoly2) (α : ℂ × ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd,
    (f.coeff (j, ℓ) : ℂ) * cexp (I * (j * α.1 + ℓ * α.2))

theorem evalC_eq_add (f : TrigPoly2) (α : ℂ × ℂ) :
    f.evalC α = f.evalE α.1 α.2 + evalO f α := by
  unfold Separatrix.Dynamics.TrigPoly2.evalC TrigPoly2.evalE evalO
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases hℓ : Even ℓ
  · have h1 : ¬Odd ℓ := Int.not_odd_iff_even.mpr hℓ
    simp [hℓ, h1]
  · have h1 : Odd ℓ := Int.not_even_iff_odd.mp hℓ
    simp [hℓ, h1]

/-- `ψ₀(U)²/2` is integrable along a trajectory with a bounded continuous factor. -/
theorem integrableOn_traj {U φ : ℝ → ℂ} {Cφ CU : ℝ} (hφ : Continuous φ)
    (hφb : ∀ t ≤ (0 : ℝ), ‖φ t‖ ≤ Cφ) (hUc : ContinuousOn U (Iic 0))
    (hUD : ∀ t ≤ (0 : ℝ), U t ∈ Dreal) (hdec : ∀ t ≤ (0 : ℝ), mWeight (U t) ≤ CU * Real.exp t) :
    IntegrableOn (fun t : ℝ => φ t * (psi0 (U t) ^ 2 / 2)) (Iic 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp t) (Iic 0) := integrableOn_exp_Iic 0
  have hCφ : 0 ≤ Cφ := (norm_nonneg _).trans (hφb 0 le_rfl)
  refine Integrable.mono' (hexp.const_mul (Cφ * CU)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
    refine hφ.continuousOn.mul ((ContinuousOn.pow ?_ 2).div_const 2)
    intro t ht
    have h1 : ContinuousAt psi0 (U t) := by
      have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
      rw [e]
      exact continuousAt_const.div Complex.continuous_cosh.continuousAt
        (cosh_ne_zero_Dreal (hUD t ht))
    exact h1.comp_continuousWithinAt (hUc t ht)
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 : ‖psi0 (U t) ^ 2 / 2‖ ≤ CU * Real.exp t := by
      refine le_trans ?_ (hdec t ht)
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      unfold mWeight
      have h1 := norm_nonneg (Complex.tanh (U t))
      nlinarith [sq_nonneg ‖psi0 (U t)‖]
    rw [norm_mul]
    calc ‖φ t‖ * ‖psi0 (U t) ^ 2 / 2‖ ≤ Cφ * (CU * Real.exp t) :=
          mul_le_mul (hφb t ht) h1 (norm_nonneg _) hCφ
      _ = Cφ * CU * Real.exp t := by ring

/-- `𝒫^s_{j,ℓ}(0, x, θ) = -𝒫^u_{-j,-ℓ}(0, -x, -θ)`. -/
theorem Ps_eq_Pu_neg (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z x θ : ℂ) :
    Ps_fun W j ℓ ν h z (0, x, θ) = -Pu_fun W (-j) (-ℓ) ν h z (0, -x, -θ) := by
  rw [Ps_fun_eq]
  simp only [reflUX_apply, neg_zero]
  congr 1
  unfold Pu_fun
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  congr 2
  push_cast
  ring

section

variable {f : TrigPoly2} {W : ℂ × ℂ × ℂ → ℝ → ℂ} {ν h CU : ℝ} {z : ℂ}

/-- `E⁺(α) = ∫_{-∞}^0 f_E(α + ωt) ψ₀(W(0, θ, z)(t))²/2 dt`. -/
def Eplus (f : TrigPoly2) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (ν h : ℝ) (z : ℂ) (α : ℂ × ℂ) : ℂ :=
  ∫ t in Iic (0 : ℝ), f.evalE (α.1 + ν * t) (α.2 + t / h) * (psi0 (W (0, α.2, z) t) ^ 2 / 2)

/-- `O⁺(α) = Σ_j Σ_{ℓ odd} f̂_{j,ℓ} 𝒫^u_{j,ℓ}(0, α)`. -/
def Oplus (f : TrigPoly2) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (ν h : ℝ) (z : ℂ) (α : ℂ × ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd,
    (f.coeff (j, ℓ) : ℂ) * Pu_fun W j ℓ ν h z (0, α.1, α.2)

theorem firstVarO_eq (f : TrigPoly2) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (ν h : ℝ) (z : ℂ) (α : ℂ × ℂ) :
    firstVarO f W ν h z α = Oplus f W ν h z α + Oplus f W ν h z (-α) := by
  have hrefl : ∀ (S : Finset ℤ), (∀ a ∈ S, -a ∈ S) → ∀ g : ℤ → ℂ,
      ∑ a ∈ S, g (-a) = ∑ a ∈ S, g a := fun S hS g =>
    Finset.sum_nbij' (fun a => -a) (fun a => -a) hS hS (fun a _ => neg_neg a) (fun a _ => neg_neg a)
      (fun a _ => rfl)
  have hI : ∀ a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, -a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  have hO : ∀ a ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd,
      -a ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hI a ha.1, ha.2.neg⟩
  have h1 : Oplus f W ν h z (-α) = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      ∑ ℓ ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd,
        (f.coeff (j, ℓ) : ℂ) * Pu_fun W (-j) (-ℓ) ν h z (0, -α.1, -α.2) := by
    unfold Oplus
    rw [← hrefl _ hI]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hrefl _ hO]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have h2 : f.coeff (-j, -ℓ) = f.coeff (j, ℓ) := f.coeff_neg (j, ℓ)
    rw [h2]
    rfl
  rw [h1]
  unfold firstVarO Oplus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Ps_eq_Pu_neg]
  ring

theorem evalE_neg (f : TrigPoly2) (x θ : ℂ) : f.evalE (-x) (-θ) = f.evalE x θ := by
  unfold TrigPoly2.evalE
  have hI : ∀ a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, -a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun j _ => ?_
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun ℓ _ => ?_
  have h2 : f.coeff (-j, -ℓ) = f.coeff (j, ℓ) := f.coeff_neg (j, ℓ)
  simp only [even_neg, h2]
  congr 2
  push_cast
  ring

theorem firstVarE_eq (hcos : ∀ θ : ℂ, |θ.im| < 1 → ∀ t ≤ (0 : ℝ),
      (W (0, θ, z) t).re < 0 ∨ |(W (0, θ, z) t).im| < Real.pi / 2) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) :
    firstVarE f ν h (fun θ => W (0, θ, z)) (fun θ => W (0, -θ, z)) α
      = Eplus f W ν h z α + Eplus f W ν h z (-α) := by
  have hc : ∀ θ : ℂ, |θ.im| < 1 → ∀ t ≤ (0 : ℝ),
      1 - Complex.cos (q0C (W (0, θ, z) t)) = psi0 (W (0, θ, z) t) ^ 2 / 2 := by
    intro θ hθ t ht
    rw [one_sub_cos_q0C (hcos θ hθ t ht), psi0]
    ring
  have hα' : |(-α.2).im| < 1 := by
    rw [Complex.neg_im, abs_neg]
    exact hα.2
  unfold firstVarE Eplus
  congr 1
  · refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    simp only
    rw [hc α.2 hα.2 t ht]
  · have hsub := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ =>
      f.evalE (α.1 + ν * t) (α.2 + t / h)
        * (1 - Complex.cos (2 * (Real.pi : ℂ) - q0C (W (0, -α.2, z) (-t)))))
    rw [neg_zero] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    simp only [neg_neg]
    rw [Complex.cos_two_pi_sub, hc (-α.2) hα' t ht, Prod.fst_neg, Prod.snd_neg,
      ← evalE_neg f (α.1 + ν * ((-t : ℝ) : ℂ))]
    congr 2 <;> · push_cast; ring

/-- **`∫_{-∞}^0 f(α + ωt) ψ₀²/2 dt = E⁺(α) + O⁺(α)`**. -/
theorem integral_evalC_eq {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (hUc : ContinuousOn (W (0, α.2, z)) (Iic 0))
    (hUD : ∀ t ≤ (0 : ℝ), W (0, α.2, z) t ∈ Dreal)
    (hdec : ∀ t ≤ (0 : ℝ), mWeight (W (0, α.2, z) t) ≤ CU * Real.exp t) :
    ∫ t in Iic (0 : ℝ), f.evalC (shiftA α (ν, 1 / h) t) * (psi0 (W (0, α.2, z) t) ^ 2 / 2)
      = Eplus f W ν h z α + Oplus f W ν h z α := by
  have hsh : ∀ t : ℝ, shiftA α (ν, 1 / h) t = (α.1 + ν * t, α.2 + t / h) := by
    intro t
    unfold shiftA
    ext
    · simp only
      ring
    · simp only
      push_cast
      ring
  have hmem : ∀ t : ℝ, ((α.1 + ν * t, α.2 + t / h) : ℂ × ℂ) ∈ polyStrip 1 := fun t => by
    rw [← hsh]
    exact shiftA_mem hα _ t
  -- the modes
  have hmode : ∀ j ℓ : ℤ, IntegrableOn (fun t : ℝ =>
      cexp (I * (j * (α.1 + ν * t) + ℓ * (α.2 + t / h))) * (psi0 (W (0, α.2, z) t) ^ 2 / 2))
      (Iic 0) := fun j ℓ =>
    integrableOn_traj (Cφ := Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * 1)) (by fun_prop) (fun t _ =>
      norm_cexp_mode_le2 j ℓ (hmem t).1.le (hmem t).2.le) hUc hUD hdec
  have hOi : ∀ t : ℝ, evalO f (shiftA α (ν, 1 / h) t) * (psi0 (W (0, α.2, z) t) ^ 2 / 2)
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd,
        (f.coeff (j, ℓ) : ℂ) * (cexp (I * (j * (α.1 + ν * t) + ℓ * (α.2 + t / h)))
          * (psi0 (W (0, α.2, z) t) ^ 2 / 2)) := by
    intro t
    rw [hsh]
    unfold evalO
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hOint : ∫ t in Iic (0 : ℝ), evalO f (shiftA α (ν, 1 / h) t)
      * (psi0 (W (0, α.2, z) t) ^ 2 / 2) = Oplus f W ν h z α := by
    simp_rw [hOi]
    unfold Oplus
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
      (hmode j ℓ).const_mul (f.coeff (j, ℓ) : ℂ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun ℓ _ => (hmode j ℓ).const_mul (f.coeff (j, ℓ) : ℂ)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [integral_const_mul]
    congr 1
    unfold Pu_fun
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    unfold cosq0
    ring
  have hOI : IntegrableOn (fun t : ℝ => evalO f (shiftA α (ν, 1 / h) t)
      * (psi0 (W (0, α.2, z) t) ^ 2 / 2)) (Iic 0) := by
    simp_rw [hOi]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
      (hmode j ℓ).const_mul (f.coeff (j, ℓ) : ℂ)
  have hEI : IntegrableOn (fun t : ℝ => f.evalE (α.1 + ν * t) (α.2 + t / h)
      * (psi0 (W (0, α.2, z) t) ^ 2 / 2)) (Iic 0) := by
    have hcE : Continuous fun t : ℝ => f.evalE (α.1 + ν * t) (α.2 + t / h) := by
      unfold TrigPoly2.evalE
      fun_prop
    exact integrableOn_traj hcE (fun t _ => norm_evalE_le f (hmem t).1.le (hmem t).2.le) hUc hUD
      hdec
  rw [← hOint]
  unfold Eplus
  rw [← integral_add hEI hOI]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [evalC_eq_add, hsh]
  ring

end

/-! ## The Hessian as a function of `τ` -/

/-- The Hessian entries of `G(τ, ·)` at `0` through the directional derivatives of `G`. -/
theorem hes_param {G : ℂ × ℂ × ℂ → ℂ} {τ : ℂ} (hG : AnalyticAt ℂ G (τ, 0, 0)) :
    hes11 (fun α => G (τ, α)) = dirD (0, 1, 0) (dirD (0, 1, 0) G) (τ, 0, 0) ∧
      hes12 (fun α => G (τ, α)) = dirD (0, 0, 1) (dirD (0, 1, 0) G) (τ, 0, 0) ∧
      hes22 (fun α => G (τ, α)) = dirD (0, 0, 1) (dirD (0, 0, 1) G) (τ, 0, 0) := by
  have hx : Tendsto (fun x : ℂ => ((τ, x, 0) : ℂ × ℂ × ℂ)) (𝓝 0) (𝓝 (τ, 0, 0)) := by
    have : Continuous fun x : ℂ => ((τ, x, 0) : ℂ × ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  have hθ : Tendsto (fun θ : ℂ => ((τ, 0, θ) : ℂ × ℂ × ℂ)) (𝓝 0) (𝓝 (τ, 0, 0)) := by
    have : Continuous fun θ : ℂ => ((τ, 0, θ) : ℂ × ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · have h1 : deriv (fun x => G (τ, x, 0)) =ᶠ[𝓝 0] fun x => dirD (0, 1, 0) G (τ, x, 0) := by
      filter_upwards [hx.eventually hG.eventually_analyticAt] with x hx'
      exact (hasDerivAt_dirTh hx'.differentiableAt).deriv
    unfold hes11
    rw [h1.deriv_eq]
    exact (hasDerivAt_dirTh (analyticAt_dirD hG (0, 1, 0)).differentiableAt).deriv
  · have h1 : (fun θ => deriv (fun x => G (τ, x, θ)) 0) =ᶠ[𝓝 0]
        fun θ => dirD (0, 1, 0) G (τ, 0, θ) := by
      filter_upwards [hθ.eventually hG.eventually_analyticAt] with θ hθ'
      exact (hasDerivAt_dirTh hθ'.differentiableAt).deriv
    unfold hes12
    rw [h1.deriv_eq]
    exact (hasDerivAt_dirZ (analyticAt_dirD hG (0, 1, 0)).differentiableAt).deriv
  · have h1 : deriv (fun θ => G (τ, 0, θ)) =ᶠ[𝓝 0] fun θ => dirD (0, 0, 1) G (τ, 0, θ) := by
      filter_upwards [hθ.eventually hG.eventually_analyticAt] with θ hθ'
      exact (hasDerivAt_dirZ hθ'.differentiableAt).deriv
    unfold hes22
    rw [h1.deriv_eq]
    exact (hasDerivAt_dirZ (analyticAt_dirD hG (0, 0, 1)).differentiableAt).deriv

/-- **The derivative of the Hessian in the parameter is the Hessian of the derivative.** -/
theorem deriv_hes_param {G : ℂ × ℂ × ℂ → ℂ} (hG : AnalyticAt ℂ G (0, 0, 0)) {V : ℂ × ℂ → ℂ}
    (hV : ∀ᶠ α in 𝓝 (0 : ℂ × ℂ), HasDerivAt (fun τ => G (τ, α)) (V α) 0) :
    deriv (fun τ => hes11 fun α => G (τ, α)) 0 = hes11 V ∧
      deriv (fun τ => hes12 fun α => G (τ, α)) 0 = hes12 V ∧
      deriv (fun τ => hes22 fun α => G (τ, α)) 0 = hes22 V := by
  have hτ : Tendsto (fun τ : ℂ => ((τ, 0, 0) : ℂ × ℂ × ℂ)) (𝓝 0) (𝓝 (0, 0, 0)) := by
    have : Continuous fun τ : ℂ => ((τ, 0, 0) : ℂ × ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  have hev := hτ.eventually hG.eventually_analyticAt
  -- `V = ∂_τ G(0, ·)` near `0`
  obtain ⟨G', hG'⟩ : ∃ G', G' = dirD (1, 0, 0) G := ⟨_, rfl⟩
  have hG'an : AnalyticAt ℂ G' (0, 0, 0) := hG' ▸ analyticAt_dirD hG _
  have hα : Tendsto (fun α : ℂ × ℂ => ((0, α) : ℂ × ℂ × ℂ)) (𝓝 0) (𝓝 (0, 0, 0)) := by
    have : Continuous fun α : ℂ × ℂ => ((0, α) : ℂ × ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  have hVG : V =ᶠ[𝓝 0] fun α => G' (0, α) := by
    filter_upwards [hV, hα.eventually hG.eventually_analyticAt] with α h1 h2
    rw [hG']
    exact h1.unique (hasDerivAt_dirU (F := G) (u := 0) (θ := α.1) (z := α.2) h2.differentiableAt)
  have hswap : ∀ v w : ℂ × ℂ × ℂ, dirD (1, 0, 0) (dirD v (dirD w G)) (0, 0, 0)
      = dirD v (dirD w G') (0, 0, 0) := by
    intro v w
    rw [dirD_comm (analyticAt_dirD hG w) (1, 0, 0) v]
    refine dirD_congr ?_ v
    filter_upwards [hG.eventually_analyticAt] with q hq
    rw [hG', dirD_comm hq (1, 0, 0) w]
  have key : ∀ (H : (ℂ × ℂ → ℂ) → ℂ) (v w : ℂ × ℂ × ℂ),
      (∀ τ : ℂ, AnalyticAt ℂ G (τ, 0, 0) → H (fun α => G (τ, α)) = dirD v (dirD w G) (τ, 0, 0)) →
      deriv (fun τ => H fun α => G (τ, α)) 0 = dirD v (dirD w G') (0, 0, 0) := by
    intro H v w hH
    have h1 : (fun τ => H fun α => G (τ, α)) =ᶠ[𝓝 0] fun τ => dirD v (dirD w G) (τ, 0, 0) := by
      filter_upwards [hev] with τ hτ'
      exact hH τ hτ'
    rw [h1.deriv_eq, (hasDerivAt_dirU (analyticAt_dirD (analyticAt_dirD hG w)
      v).differentiableAt).deriv, hswap]
  -- the Hessian depends only on the germ
  have hx : Tendsto (fun x : ℂ => ((x, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun x : ℂ => ((x, 0) : ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  have hθ : Tendsto (fun θ : ℂ => ((0, θ) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun θ : ℂ => ((0, θ) : ℂ × ℂ) := by fun_prop
    exact this.tendsto 0
  obtain ⟨e1, e2', e3⟩ := hes_param hG'an
  have c1 : hes11 V = hes11 fun α => G' (0, α) := by
    unfold hes11
    have h : (fun x : ℂ => V (x, 0)) =ᶠ[𝓝 0] fun x => G' (0, x, 0) := hx.eventually hVG
    exact h.deriv.deriv_eq
  have c2 : hes12 V = hes12 fun α => G' (0, α) := by
    unfold hes12
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hθ.eventually hVG.eventuallyEq_nhds] with θ hθ'
    refine Filter.EventuallyEq.deriv_eq ?_
    have h2 : Tendsto (fun x : ℂ => ((x, θ) : ℂ × ℂ)) (𝓝 0) (𝓝 (0, θ)) := by
      have : Continuous fun x : ℂ => ((x, θ) : ℂ × ℂ) := by fun_prop
      exact this.tendsto 0
    exact h2.eventually hθ'
  have c3 : hes22 V = hes22 fun α => G' (0, α) := by
    unfold hes22
    have h : (fun θ : ℂ => V (0, θ)) =ᶠ[𝓝 0] fun θ => G' (0, 0, θ) := hθ.eventually hVG
    exact h.deriv.deriv_eq
  rw [c1, c2, c3, e1, e2', e3]
  exact ⟨key hes11 _ _ fun τ h => (hes_param h).1, key hes12 _ _ fun τ h => (hes_param h).2.1,
    key hes22 _ _ fun τ h => (hes_param h).2.2⟩

end Two

end Separatrix.Dynamics
