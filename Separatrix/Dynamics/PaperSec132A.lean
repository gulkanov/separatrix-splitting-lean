module

public import Separatrix.Dynamics.TwoAmp
public import Separatrix.Dynamics.TwoUnique

/-!
# Section 13.2: the change of time

The heuristic argument of Section 13.2 on the exponent `c` freezes the slow angle and removes the
constant part of the slow term by a change of time. This step is exact. For
`K = (1 + s) + μM(θ) + r cos θ` the change `t ↦ t√(1 + s)` leads to the problem with `s = 0` and
`h' = h√(1 + s)`, `μ' = μ/(1 + s)`, `r' = r/(1 + s)`, and multiplies the generating functions by
`√(1 + s)`.

* `sec132_time_change`: the solutions of `q'' = K(θ₀ + t/h) sin q`.
* `sec132_action`: the action (6.1) along a half-trajectory.
* `s133_unique`: uniqueness of the solution of the Hamilton-Jacobi equation (6.4) with `F → -4` as
  `Re u → -∞`; `sec132_HJ`: **the solutions of (6.4) for `(K, ω)` and `(K/(1 + s), ω/√(1 + s))`**.
* `cResc`, `sec132_TF`: the same for `Two.TF` and for the entries of `∂²_α 𝒟(0, 0)`.
* `cPer`, `Kc_cPer`, `sec132_periodic`: the periodic problem with the parameters of the paper.

The generating function (6.1) vanishes as `Re u → -∞`. In Lean it is `Two.TF + 4`, because
`Two.TF = 4 tanh u + ⋯` tends to `-4`; so it is `Two.TF + 4` that is multiplied by `√(1 + s)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Section 13.2: the change of time -/

/-- **The change of time of Section 13.2** in the periodic problem with
`K = (1 + s) + μM(θ) + r cos θ`: if `q'' = K(θ₀ + t/h) sin q`, then `Q(t') = q(t'/√(1 + s))` solves
the same equation with `s = 0` and the parameters `h' = h√(1 + s)`, `μ' = μ/(1 + s)`,
`r' = r/(1 + s)`. -/
theorem sec132_time_change {M : ℝ → ℝ} {s μ r h θ₀ : ℝ} (hs : 0 < 1 + s) {q p : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p (((1 + s) + μ * M (θ₀ + t / h) + r * Real.cos (θ₀ + t / h))
      * Real.sin (q t)) t) :
    (∀ t, HasDerivAt (fun t' => q (t' / √(1 + s))) (p (t / √(1 + s)) / √(1 + s)) t) ∧
      ∀ t, HasDerivAt (fun t' => p (t' / √(1 + s)) / √(1 + s))
        ((1 + μ / (1 + s) * M (θ₀ + t / (h * √(1 + s)))
          + r / (1 + s) * Real.cos (θ₀ + t / (h * √(1 + s)))) * Real.sin (q (t / √(1 + s)))) t := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs
  have hρ2 : ρ * ρ = 1 + s := by rw [hρ]; exact Real.mul_self_sqrt hs.le
  rw [← hρ]
  have hd : ∀ t : ℝ, HasDerivAt (fun t' : ℝ => t' / ρ) (1 / ρ) t := fun t =>
    (hasDerivAt_id t).div_const ρ
  refine ⟨fun t => ((hq (t / ρ)).comp t (hd t)).congr_deriv (by ring), fun t => ?_⟩
  refine (((hp (t / ρ)).comp t (hd t)).div_const ρ).congr_deriv ?_
  have e : t / ρ / h = t / (h * ρ) := by rw [div_div, mul_comm ρ h]
  rw [e, ← hρ2]
  field_simp

open scoped Pointwise in
/-- **The generating function (6.1) is multiplied by `√(1 + s)`**: the action along the
half-trajectory `(q, p)` of `q'' = k(t) sin q` is `√(1 + s)` times the action along the
half-trajectory `Q(t') = q(t'/√(1 + s))`, `P = Q'` for `k'(t') = k(t'/√(1 + s))/(1 + s)`. -/
theorem sec132_action {s : ℝ} (hs : 0 < 1 + s) (k q p : ℝ → ℝ) :
    ∫ t in Iic (0 : ℝ), (p t ^ 2 / 2 + k t * (1 - Real.cos (q t)))
      = √(1 + s) * ∫ t in Iic (0 : ℝ), ((p (t / √(1 + s)) / √(1 + s)) ^ 2 / 2
        + k (t / √(1 + s)) / (1 + s) * (1 - Real.cos (q (t / √(1 + s))))) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hs
  have hρ2 : ρ * ρ = 1 + s := by rw [hρ]; exact Real.mul_self_sqrt hs.le
  rw [← hρ]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => p t ^ 2 / 2 + k t * (1 - Real.cos (q t)) := ⟨_, rfl⟩
  have h1 : ∀ t : ℝ, (p (t / ρ) / ρ) ^ 2 / 2 + k (t / ρ) / (1 + s) * (1 - Real.cos (q (t / ρ)))
      = (ρ * ρ)⁻¹ * f (ρ⁻¹ • t) := by
    intro t
    rw [hf, ← hρ2, smul_eq_mul, ← div_eq_inv_mul]
    field_simp
  have h2 := Measure.setIntegral_comp_smul_of_pos volume f (Iic (0 : ℝ)) (inv_pos.mpr hρ0)
  have h3 : ρ⁻¹ • Iic (0 : ℝ) = Iic 0 := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hρ0.ne'), inv_inv, smul_eq_mul, mem_Iic,
      mem_Iic]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hρ0,
      fun h => mul_nonpos_of_nonneg_of_nonpos hρ0.le h⟩
  rw [h3, Module.finrank_self, pow_one, inv_inv, smul_eq_mul] at h2
  simp_rw [h1]
  rw [integral_const_mul, h2, ← hf]
  field_simp

/-! ## The solutions of the Hamilton-Jacobi equation -/

/-- `F + 4` decays along the real axis as `Re u → -∞` for a solution of (6.4). -/
theorem s133_decay {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ}
    (hF : Two.IsSol K ω D σ B B' F) (hD : Dloc 1 ⊆ D) {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 < L → ‖F (((-L : ℝ) : ℂ), α) + 4‖ ≤ C * Real.exp (-L) := by
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  refine ⟨25 * (2 + 1 / Real.sinh 1) * |B'| + 10, fun L hL => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ((-L : ℝ) : ℂ) := ⟨_, rfl⟩
  have hre : u.re = -L := by rw [hu, Complex.ofReal_re]
  have huD : u ∈ Dloc 1 := by
    change u.re < -1
    linarith
  rw [← hu]
  have hψ := norm_psi0_le_of_re_le (u := u) (by linarith)
  rw [hre] at hψ
  have hexp : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE := Real.exp_pos (-L)
  have hcosh : Complex.cosh u ≠ 0 := by
    intro h0
    have h1 := Two.psi0_ne_zero_Dloc huD
    exact h1 (by unfold psi0; rw [h0, div_zero])
  have htanh : Complex.tanh u + 1 = Complex.exp u * psi0 u / 2 := by
    unfold psi0
    rw [Complex.tanh_eq_sinh_div_cosh, ← Complex.cosh_add_sinh]
    field_simp
    ring
  have h1 := hF.bound_T (u, α) ⟨hD huD, hα⟩
  have h2 := tanh_le_of_re_le one_pos (u := u) (by linarith)
  have h3 : mWeight u ≤ 25 * (2 + 1 / Real.sinh 1) * Real.exp (-L) := by
    unfold mWeight
    have h4 : ‖psi0 u‖ ^ 2 ≤ 25 * Real.exp (-L) := by
      calc ‖psi0 u‖ ^ 2 ≤ (5 * Real.exp (-L)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψ 2
        _ = 25 * Real.exp (-L) * Real.exp (-L) := by ring
        _ ≤ 25 * Real.exp (-L) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 25 * Real.exp (-L) := mul_one _
    calc ‖psi0 u‖ ^ 2 * (1 + ‖Complex.tanh u‖)
        ≤ 25 * Real.exp (-L) * (2 + 1 / Real.sinh 1) :=
          mul_le_mul h4 h2 (by positivity) (by positivity)
      _ = 25 * (2 + 1 / Real.sinh 1) * Real.exp (-L) := by ring
  have h5 : ‖(4 : ℂ) * (Complex.tanh u + 1)‖ ≤ 10 * Real.exp (-L) := by
    rw [htanh, norm_mul, norm_div, norm_mul, Complex.norm_exp, hre, Complex.norm_ofNat,
      Complex.norm_ofNat]
    calc 4 * (Real.exp (-L) * ‖psi0 u‖ / 2) ≤ 4 * (1 * (5 * Real.exp (-L)) / 2) := by gcongr
      _ = 10 * Real.exp (-L) := by ring
  have e : F (u, α) + 4 = (F (u, α) - 4 * Complex.tanh u) + 4 * (Complex.tanh u + 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h6 : ‖F (u, α) - 4 * Complex.tanh u‖ ≤ 25 * (2 + 1 / Real.sinh 1) * Real.exp (-L) * |B'| :=
    h1.trans ((mul_le_mul_of_nonneg_left (le_abs_self B') (Two.mWeight_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)))
  linarith

/-- **Uniqueness of the solution of (6.4) normalized by `F → -4`** as `Re u → -∞`, on a connected
domain. -/
theorem s133_unique {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ C₁ C₂ : ℝ}
    {F₁ F₂ : ℂ × ℂ × ℂ → ℂ} (h₁ : Two.HJfar K ω σ F₁) (h₂ : Two.HJfar K ω σ F₂) (hDo : IsOpen D)
    (hDc : IsPreconnected D) (hD : Dloc 1 ⊆ D) (ha₁ : AnalyticOnNhd ℂ F₁ (D ×ˢ polyStrip σ))
    (ha₂ : AnalyticOnNhd ℂ F₂ (D ×ˢ polyStrip σ)) {α : ℂ × ℂ} (hα : α ∈ polyStrip σ)
    (hd₁ : ∀ L : ℝ, 1 < L → ‖F₁ (((-L : ℝ) : ℂ), α) + 4‖ ≤ C₁ * Real.exp (-L))
    (hd₂ : ∀ L : ℝ, 1 < L → ‖F₂ (((-L : ℝ) : ℂ), α) + 4‖ ≤ C₂ * Real.exp (-L)) {u : ℂ}
    (hu : u ∈ D) : F₁ (u, α) = F₂ (u, α) := by
  have hdir : ∀ F : ℂ × ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F (D ×ˢ polyStrip σ) → ∀ x ∈ D,
      HasDerivAt (fun x => F (x, α)) (dirD (1, 0, 0) F (x, α)) x := fun F hF x hx =>
    hasDerivAt_dirU (F := F) (u := x) (θ := α.1) (z := α.2) (hF (x, α) ⟨hx, hα⟩).differentiableAt
  have hg : ∀ x ∈ D, HasDerivAt (fun x => F₁ (x, α) - F₂ (x, α)) 0 x := by
    intro x hx
    refine ((hdir F₁ ha₁ x hx).sub (hdir F₂ ha₂ x hx)).congr_deriv ?_
    rw [Two.unique_on h₁ h₂ hDc hD ha₁ ha₂ hα hx, sub_self]
  have hconst : ∀ L : ℝ, 1 < L → F₁ (u, α) - F₂ (u, α)
      = F₁ (((-L : ℝ) : ℂ), α) - F₂ (((-L : ℝ) : ℂ), α) := by
    intro L hL
    refine hDo.is_const_of_deriv_eq_zero hDc
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg x hx).deriv) hu (hD ?_)
    change ((-L : ℝ) : ℂ).re < -1
    rw [Complex.ofReal_re]
    linarith
  have hlim : Tendsto (fun L : ℝ => (C₁ + C₂) * Real.exp (-L)) atTop (𝓝 0) := by
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C₁ + C₂)
    rwa [mul_zero] at h3
  have hle : ‖F₁ (u, α) - F₂ (u, α)‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 1] with L hL
    rw [hconst L hL]
    have e : F₁ (((-L : ℝ) : ℂ), α) - F₂ (((-L : ℝ) : ℂ), α)
        = (F₁ (((-L : ℝ) : ℂ), α) + 4) - (F₂ (((-L : ℝ) : ℂ), α) + 4) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hd₁ L hL, hd₂ L hL]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- `|√(1 + s) - 1| ≤ 1/20` and `√(1 + s) ≤ 21/20` for `|s| ≤ 1/20`. -/
theorem s133_sqrt {s : ℝ} (hs : |s| ≤ 1 / 20) :
    0 < 1 + s ∧ 0 < √(1 + s) ∧ √(1 + s) * √(1 + s) = 1 + s ∧ |√(1 + s) - 1| ≤ 3 / 100 ∧
      √(1 + s) ≤ 21 / 20 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  have h3 : 0 < 1 + s := by linarith
  have h4 : 0 < √(1 + s) := Real.sqrt_pos.mpr h3
  have h5 : √(1 + s) * √(1 + s) = 1 + s := Real.mul_self_sqrt h3.le
  refine ⟨h3, h4, h5, abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- **The change of time for the solutions of the Hamilton-Jacobi equation (6.4).** Let `F` be the
solution for `(K, ω)` and `F₁` the solution for `(K/(1 + s), ω/√(1 + s))`, `|s| ≤ 1/20`, both close
to the unperturbed one. Then the generating functions `F + 4`, `F₁ + 4` (normalized as in (6.1):
they vanish as `Re u → -∞`) differ by the factor `√(1 + s)`. -/
theorem sec132_HJ {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' B₁ B₁' s : ℝ}
    {F F₁ : ℂ × ℂ × ℂ → ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hD : Dloc 1 ⊆ D)
    (hs : |s| ≤ 1 / 20) (hF : Two.IsSol K ω D σ B B' F)
    (hF₁ : Two.IsSol (fun α => K α / (1 + s)) (ω.1 / √(1 + s), ω.2 / √(1 + s)) D σ B₁ B₁' F₁)
    (hB : 0 ≤ B) (hB1 : (2 + 1 / Real.sinh 1) * B ≤ 1 / 10) (hB₁ : 0 ≤ B₁)
    (hB₁1 : (2 + 1 / Real.sinh 1) * B₁ ≤ 1 / 20) {u : ℂ} (hu : u ∈ D) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) : F (u, α) + 4 = (√(1 + s) : ℝ) * (F₁ (u, α) + 4) := by
  obtain ⟨hs0, hρ0, hρ2, hρ1, hρ3⟩ := s133_sqrt hs
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 + s) := ⟨_, rfl⟩
  rw [← hρ] at hF₁ hρ0 hρ2 hρ1 hρ3 ⊢
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hρ2C : (ρ : ℂ) * ρ = 1 + s := by exact_mod_cast hρ2
  have hsC : (1 : ℂ) + s ≠ 0 := by rw [← hρ2C]; exact mul_ne_zero hρC hρC
  -- the rescaled solution
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℂ × ℂ × ℂ → ℂ, F₂ = fun p => (ρ : ℂ) * F₁ p + 4 * ((ρ : ℂ) - 1) :=
    ⟨_, rfl⟩
  have ha₂ : AnalyticOnNhd ℂ F₂ (D ×ˢ polyStrip σ) := by
    rw [hF₂]
    exact fun p hp => ((hF₁.analytic p hp).const_smul (c := (ρ : ℂ))).add analyticAt_const
  have hdir : ∀ v : ℂ × ℂ × ℂ, ∀ p ∈ D ×ˢ polyStrip σ,
      dirD v F₂ p = ρ * dirD v F₁ p := by
    intro v p hp
    have h1 := (((hF₁.analytic p hp).differentiableAt.hasFDerivAt).const_mul (ρ : ℂ)).add_const
      (4 * ((ρ : ℂ) - 1))
    unfold dirD
    rw [hF₂, h1.fderiv]
    simp
  have hsub : Dloc 1 ×ˢ polyStrip σ ⊆ D ×ˢ polyStrip σ := prod_mono hD subset_rfl
  have hfar₁ := hF.far hD hB hB1
  have hfar₂ : Two.HJfar K ω σ F₂ := by
    refine ⟨ha₂.mono hsub, fun p hp => ?_, fun p hp => ?_⟩
    · have h1 := hF₁.hj p (hsub hp)
      rw [hdir _ p (hsub hp), hdir _ p (hsub hp)]
      simp only at h1
      rw [Two.dirD_angles] at h1 ⊢
      push_cast at h1
      have hψ : psi0 p.1 ≠ 0 := Two.psi0_ne_zero_Dloc hp.1
      have h2 : (ρ : ℂ) * (ω.1 * dirD (0, 1, 0) F₁ p + ω.2 * dirD (0, 0, 1) F₁ p)
          + (ρ * dirD (1, 0, 0) F₁ p) ^ 2 / (2 * psi0 p.1 ^ 2) - K p.2 * psi0 p.1 ^ 2 / 2
          = (ρ * ρ) * (ω.1 / ρ * dirD (0, 1, 0) F₁ p + ω.2 / ρ * dirD (0, 0, 1) F₁ p
            + dirD (1, 0, 0) F₁ p ^ 2 / (2 * psi0 p.1 ^ 2)
            - K p.2 / (1 + s) * psi0 p.1 ^ 2 / 2) := by
        rw [← hρ2C]
        field_simp
      rw [h2, h1, mul_zero]
    · have h1 := (hF₁.far hD hB₁ (hB₁1.trans (by norm_num))).bound p hp
      have h2 := hF₁.bound_w p (hsub hp)
      have h3 := tanh_le_of_re_le one_pos (u := p.1) (le_of_lt hp.1)
      have h4 : ‖dirD (1, 0, 0) F₁ p - psi0 p.1 ^ 2‖ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 20) := by
        refine h2.trans ?_
        unfold mWeight
        calc ‖psi0 p.1‖ ^ 2 * (1 + ‖Complex.tanh p.1‖) * B₁
            ≤ ‖psi0 p.1‖ ^ 2 * (2 + 1 / Real.sinh 1) * B₁ := by gcongr
          _ = ‖psi0 p.1‖ ^ 2 * ((2 + 1 / Real.sinh 1) * B₁) := by ring
          _ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 20) := by gcongr
      rw [hdir _ p (hsub hp)]
      have e : (ρ : ℂ) * dirD (1, 0, 0) F₁ p - psi0 p.1 ^ 2
          = ρ * (dirD (1, 0, 0) F₁ p - psi0 p.1 ^ 2) + ((ρ - 1 : ℝ) : ℂ) * psi0 p.1 ^ 2 := by
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hρ0]
      have h5 : 0 ≤ ‖psi0 p.1‖ ^ 2 := by positivity
      calc ρ * ‖dirD (1, 0, 0) F₁ p - psi0 p.1 ^ 2‖ + |ρ - 1| * ‖psi0 p.1‖ ^ 2
          ≤ 21 / 20 * (‖psi0 p.1‖ ^ 2 * (1 / 20)) + 3 / 100 * ‖psi0 p.1‖ ^ 2 := by gcongr
        _ ≤ ‖psi0 p.1‖ ^ 2 / 10 := by linarith
  obtain ⟨C₁, hC₁⟩ := s133_decay hF hD hα
  obtain ⟨C₂, hC₂⟩ := s133_decay hF₁ hD hα
  have key := s133_unique hfar₁ hfar₂ hDo hDc hD hF.analytic ha₂ hα hC₁ (C₂ := ρ * C₂)
    (fun L hL => by
      have e : F₂ (((-L : ℝ) : ℂ), α) + 4 = ρ * (F₁ (((-L : ℝ) : ℂ), α) + 4) := by
        rw [hF₂]
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC₂ L hL) hρ0.le) hu
  rw [key, hF₂]
  ring

/-! ## The change of time for the solutions `TF` -/

/-- The Fourier coefficients of `K/(1 + s) - 1` for `K = 1 + Σ_k c_k e^{ik·α}` with `c_0 = s`:
`c_k/(1 + s)` for `k ≠ 0`, and `0` for `k = 0`. -/
def cResc (s : ℝ) (c : ℤ × ℤ → ℂ) (k : ℤ × ℤ) : ℂ := if k = 0 then 0 else c k / (1 + s)

/-- `1 + Σ c'_k e^{ik·α} = (1 + Σ c_k e^{ik·α})/(1 + s)`. -/
theorem Kc_cResc {s : ℝ} (hs : 0 < 1 + s) {c : ℤ × ℤ → ℂ} (hc0 : c 0 = s) {α : ℂ × ℂ}
    (hsum : Summable fun k => c k * Two.eK k α) :
    Two.Kc (cResc s c) α = Two.Kc c α / (1 + s) := by
  have hsC : (1 : ℂ) + s ≠ 0 := by
    have h1 : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast at h1
    exact h1
  have he : Two.eK 0 α = 1 := by
    unfold Two.eK
    simp
  have h1 : (fun k => cResc s c k * Two.eK k α) = fun k =>
      c k * Two.eK k α * (1 + s : ℂ)⁻¹ - if k = 0 then (s : ℂ) * (1 + s : ℂ)⁻¹ else 0 := by
    funext k
    unfold cResc
    split_ifs with hk
    · rw [hk, he, hc0]
      ring
    · rw [div_eq_mul_inv]
      ring
  have h2 : Summable fun k : ℤ × ℤ => if k = 0 then (s : ℂ) * (1 + s : ℂ)⁻¹ else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      rw [ite_eq_right hk]
  unfold Two.Kc
  rw [h1, (hsum.mul_right _).tsum_sub h2, tsum_mul_right, tsum_ite_eq]
  field_simp
  ring

/-- The entries of the Hessian of `aG + b`. -/
theorem s133_hes_affine (G : ℂ × ℂ → ℂ) (a b : ℂ) :
    hes11 (fun α => a * G α + b) = a * hes11 G ∧ hes12 (fun α => a * G α + b) = a * hes12 G ∧
      hes22 (fun α => a * G α + b) = a * hes22 G := by
  have key : ∀ g : ℂ → ℂ, deriv (fun x => a * g x + b) = fun x => a * deriv g x := by
    intro g
    funext x
    rw [deriv_add_const, deriv_const_mul_field]
  refine ⟨?_, ?_, ?_⟩
  · unfold hes11
    rw [key, deriv_const_mul_field]
  · unfold hes12
    have h1 : (fun θ => deriv (fun x => a * G (x, θ) + b) 0)
        = fun θ => a * deriv (fun x => G (x, θ)) 0 := by
      funext θ
      rw [key]
    rw [h1, deriv_const_mul_field]
  · unfold hes22
    rw [key, deriv_const_mul_field]

/-- **The change of time multiplies the generating functions by `√(1 + s)`** (Section 13.2). Let
`K = 1 + Σ_k c_k e^{ik·α}`, `c_0 = s`, with a background of zero mean and a small weak part. Then
for small `h`, `|s|` and every real `ν`
`T[K, ω] = √(1 + s) T[K/(1 + s), ω/√(1 + s)]`, `ω = (ν, 1/h)`, for the generating functions
`T = TF + 4` (normalized as in (6.1)), and the entries of `∂²_α 𝒟(0, 0)` are multiplied by
`√(1 + s)`. The second problem has the parameters `h' = h√(1 + s)`, `c'_k = c_k/(1 + s)`,
`k ≠ 0`, and `c'_0 = 0`. -/
theorem sec132_TF {M : TrigPoly} (hM : M.MeanZero) {b : ℤ × ℤ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hbs : Summable fun k => Two.wtS 1 k * b k) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ r₀ h₁ : ℝ, 0 < r₀ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν s : ℝ, |s| ≤ r₀ →
      ∀ c : ℤ × ℤ → ℂ, Two.ProfBd M R₀ b r₀ c → c 0 = s →
        (∀ u ∈ Two.Dreal, ∀ α ∈ polyStrip 1, Two.TF c (ν, 1 / h) (u, α) + 4
          = (√(1 + s) : ℝ)
            * (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s))) (u, α) + 4)) ∧
        hes11 (Two.Dsym (Two.TF c (ν, 1 / h)) 0) = (√(1 + s) : ℝ)
          * hes11 (Two.Dsym (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s)))) 0) ∧
        hes12 (Two.Dsym (Two.TF c (ν, 1 / h)) 0) = (√(1 + s) : ℝ)
          * hes12 (Two.Dsym (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s)))) 0) ∧
        hes22 (Two.Dsym (Two.TF c (ν, 1 / h)) 0) = (√(1 + s) : ℝ)
          * hes22 (Two.Dsym (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s)))) 0) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := Two.exists_gen_sol (M := M) (b := b) (R₀ := 2 * R₀) hM hb0 hbs
    (by positivity)
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 + 1 / Real.sinh 1 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 20 + 16 * K₀ + 160 * (Q * C) := ⟨_, rfl⟩
  have hQC : 0 < Q * C := by positivity
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨1 / X, 1 / X, by positivity, by positivity, ?_⟩
  intro h hh hlt ν s hs c hc hc0
  have hXi : 1 / X * X = 1 := by field_simp
  have hx0 : 0 < 1 / X := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / X := ⟨_, rfl⟩
  rw [← hx] at hs hlt hc hXi hx0
  have hx1 : 20 * x ≤ 1 := by
    rw [hX] at hXi
    nlinarith
  have hx2 : 16 * K₀ * x ≤ 1 := by
    rw [hX] at hXi
    nlinarith [mul_pos hx0 hQC, mul_pos hx0 (by linarith : 0 < K₀)]
  have hx3 : 160 * (Q * C) * x ≤ 1 := by
    rw [hX] at hXi
    nlinarith [mul_pos hx0 hQC, mul_pos hx0 (by linarith : 0 < K₀)]
  obtain ⟨hs0, hρ0, hρ2, -, hρ3⟩ := s133_sqrt (s := s) (by linarith)
  have hsabs := abs_le.mp hs
  -- the solutions for the two problems
  have hsolve : ∀ h' : ℝ, 0 < h' → h' ≤ 2 * x → ∀ ν' : ℝ, ∀ c' : ℤ × ℤ → ℂ,
      Two.ProfBd M (2 * R₀) b (2 * x) c' → ∃ B B' : ℝ, 0 ≤ B ∧ Q * B ≤ 1 / 20 ∧
        Two.IsSol (Two.Kc c') (ν', 1 / h') Two.Dreal 1 B B' (Two.TF c' (ν', 1 / h')) := by
    intro h' hh' hlt' ν' c' hc'
    have e : 1 / (4 * h') * h' = 1 / 4 := by field_simp
    obtain ⟨S, S', hnS, -, hone, -⟩ := hsol (1 / (4 * h')) h' (2 * x) hh' (by linarith)
      (by rw [e]; norm_num) (by rw [e]; norm_num) (by positivity) (by
        rw [e]
        nlinarith) ν'
    rw [Two.Dreal_eq hh'.ne'] at hone
    obtain ⟨H, hIs, -⟩ := hone c' hc'
    refine ⟨Two.nrmS 1 S, Two.nrmS 1 S', Two.nrmS_nonneg H.S0, ?_, hIs⟩
    calc Q * Two.nrmS 1 S ≤ Q * (C * (h' + 2 * x)) := mul_le_mul_of_nonneg_left hnS hQ0.le
      _ = Q * C * (h' + 2 * x) := by ring
      _ ≤ Q * C * (4 * x) := mul_le_mul_of_nonneg_left (by linarith) hQC.le
      _ ≤ 1 / 20 := by linarith
  have haM : ∀ k, 0 ≤ Two.aM M R₀ k := fun k => by
    unfold Two.aM
    split_ifs
    · positivity
    · exact le_rfl
  have haM2 : ∀ k, Two.aM M (2 * R₀) k = 2 * Two.aM M R₀ k := fun k => by
    unfold Two.aM
    split_ifs <;> ring
  have hc1 : Two.ProfBd M (2 * R₀) b (2 * x) c := fun k => by
    have h1 := hc k
    have h2 := mul_nonneg hx0.le (hb0 k)
    rw [haM2]
    linarith [haM k]
  have hsC : ‖((1 : ℂ) + s)⁻¹‖ ≤ 2 := by
    have e : (1 : ℂ) + s = ((1 + s : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    rw [inv_le_comm₀ hs0 two_pos]
    linarith
  have hc2 : Two.ProfBd M (2 * R₀) b (2 * x) (cResc s c) := fun k => by
    have h1 := hc k
    have h2 := mul_nonneg hx0.le (hb0 k)
    rw [haM2]
    unfold cResc
    split_ifs with hk
    · rw [norm_zero]
      linarith [haM k]
    · rw [div_eq_mul_inv, norm_mul]
      have h3 : ‖c k‖ * ‖((1 : ℂ) + s)⁻¹‖ ≤ ‖c k‖ * 2 :=
        mul_le_mul_of_nonneg_left hsC (norm_nonneg _)
      linarith
  obtain ⟨B, B', hB0, hB, hIs⟩ := hsolve h hh (by linarith) ν c hc1
  obtain ⟨B₁, B₁', hB₁0, hB₁, hIs₁⟩ := hsolve (h * √(1 + s)) (by positivity) (by nlinarith)
    (ν / √(1 + s)) (cResc s c) hc2
  -- `K' = K/(1 + s)` on the strip
  have hsum : ∀ α ∈ polyStrip 1, Summable fun k => c k * Two.eK k α := by
    intro α hα
    have h1 : Summable fun k => Two.wtS 1 k * Two.aM M R₀ k + x * (Two.wtS 1 k * b k) :=
      (Two.summable_aM M R₀ 1).add (hbs.mul_left x)
    refine Summable.of_norm_bounded h1 fun k => ?_
    rw [norm_mul]
    calc ‖c k‖ * ‖Two.eK k α‖ ≤ (Two.aM M R₀ k + x * b k) * Two.wtS 1 k :=
          mul_le_mul (hc k) (Two.norm_eK_le hα k) (norm_nonneg _)
            ((norm_nonneg _).trans (hc k))
      _ = _ := by ring
  have hIs₂ : Two.IsSol (fun α => Two.Kc c α / (1 + s)) (ν / √(1 + s), 1 / h / √(1 + s)) Two.Dreal 1
      B₁ B₁' (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s)))) := by
    refine ⟨hIs₁.analytic, fun p hp => ?_, hIs₁.bound_w, hIs₁.bound_T⟩
    have h1 := hIs₁.hj p hp
    rw [Kc_cResc hs0 hc0 (hsum p.2 hp.2)] at h1
    rw [div_div]
    exact h1
  have key : ∀ u ∈ Two.Dreal, ∀ α ∈ polyStrip 1, Two.TF c (ν, 1 / h) (u, α) + 4
      = (√(1 + s) : ℝ)
        * (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s))) (u, α) + 4) := fun u hu α hα =>
    sec132_HJ Two.isOpen_Dreal Two.isPreconnected_Dreal Two.Dloc_subset_Dreal (by linarith) hIs hIs₂
      hB0 (by rw [← hQ]; linarith) hB₁0 (by rw [← hQ]; exact hB₁) hu hα
  -- the second derivatives
  have hev : Two.Dsym (Two.TF c (ν, 1 / h)) 0 =ᶠ[𝓝 0] fun α => ((√(1 + s) : ℝ) : ℂ)
      * Two.Dsym (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s)))) 0 α
        + 8 * (((√(1 + s) : ℝ) : ℂ) - 1) := by
    filter_upwards [(isOpen_polyStrip 1).mem_nhds (Two.zero_mem_polyStrip one_pos)] with α hα
    have h1 := key 0 Two.zero_mem_Dreal α hα
    have h2 := key (-0) (by rw [neg_zero]; exact Two.zero_mem_Dreal) (-α)
      (Two.neg_mem_polyStrip hα)
    unfold Two.Dsym
    linear_combination h1 + h2
  have han : AnalyticAt ℂ (Two.Dsym (Two.TF c (ν, 1 / h)) 0) 0 :=
    Two.Dsym_analyticAt hIs Two.zero_mem_Dreal (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0
      (Two.zero_mem_polyStrip one_pos)
  obtain ⟨e1, e2, e3⟩ := Two.hes_congr han hev
  obtain ⟨f1, f2, f3⟩ := s133_hes_affine
    (Two.Dsym (Two.TF (cResc s c) (ν / √(1 + s), 1 / (h * √(1 + s)))) 0) ((√(1 + s) : ℝ) : ℂ)
    (8 * (((√(1 + s) : ℝ) : ℂ) - 1))
  exact ⟨key, e1.trans f1, e2.trans f2, e3.trans f3⟩

/-! ## The periodic problem of Section 13.2 -/

/-- The Fourier coefficients of `s + μM(θ) + r cos θ`. -/
def cPer (M : TrigPoly) (μ s r : ℝ) (k : ℤ × ℤ) : ℂ :=
  if k.1 = 0 then (if k.2 = 0 then (s : ℂ) else 0) + μ * M.coeff k.2
    + r * (TrigPoly.cos 1).coeff k.2 else 0

/-- The trigonometric polynomial `cos 1` is `cos θ`. -/
theorem evalC_cos_one (θ : ℂ) : (TrigPoly.cos 1).evalC θ = Complex.cos θ := by
  unfold TrigPoly.evalC
  have h1 : Finset.Icc (-((TrigPoly.cos 1).deg : ℤ)) (TrigPoly.cos 1).deg = {-1, 0, 1} := by decide
  rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Complex.cos]
  simp [TrigPoly.cos]
  ring

/-- **The profile of Section 13.2**: `1 + Σ_k c_k e^{ik·α} = (1 + s) + μM(θ) + r cos θ`. -/
theorem Kc_cPer (M : TrigPoly) (μ s r : ℝ) (α : ℂ × ℂ) :
    Two.Kc (cPer M μ s r) α = (1 + s) + μ * M.evalC α.2 + r * Complex.cos α.2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max |α.1.im| |α.2.im| + 1 := ⟨_, rfl⟩
  have hα : α ∈ polyStrip σ :=
    ⟨by rw [hσ]; linarith [le_max_left |α.1.im| |α.2.im|],
      by rw [hσ]; linarith [le_max_right |α.1.im| |α.2.im|]⟩
  have hsum : ∀ (N : TrigPoly) (z : ℂ), Summable fun k => Two.cMf N fEx z 0 k * Two.eK k α := by
    intro N z
    refine Summable.of_norm_bounded (Two.summable_cMf N fEx z 0 σ) fun k => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Two.norm_eK_le hα k) (norm_nonneg _)
  have h0 : Summable fun k : ℤ × ℤ => if k = 0 then (s : ℂ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      rw [ite_eq_right hk]
  have he : Two.eK 0 α = 1 := by
    unfold Two.eK
    simp
  have h1 : (fun k => cPer M μ s r k * Two.eK k α) = fun k =>
      ((if k = 0 then (s : ℂ) else 0) + Two.cMf M fEx μ 0 k * Two.eK k α)
        + Two.cMf (TrigPoly.cos 1) fEx r 0 k * Two.eK k α := by
    funext k
    obtain ⟨a, b⟩ := k
    unfold cPer Two.cMf
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha hb
        have h2 : ((0, 0) : ℤ × ℤ) = 0 := rfl
        rw [h2, he]
        simp
      · have h2 : ((a, b) : ℤ × ℤ) ≠ 0 := fun h => hb (congrArg Prod.snd h)
        simp only [ha, hb, ite_true, ite_false]
        rw [ite_eq_right (by rw [← ha]; exact h2)]
        ring
    · have h2 : ((a, b) : ℤ × ℤ) ≠ 0 := fun h => ha (congrArg Prod.fst h)
      simp only [ha, ite_false]
      rw [ite_eq_right h2]
      ring
  unfold Two.Kc
  rw [h1, (h0.add (hsum M μ)).tsum_add (hsum _ r), h0.tsum_add (hsum M μ), tsum_ite_eq,
    Two.tsum_cMf, Two.tsum_cMf, evalC_cos_one]
  ring

/-- `K/(1 + s)` for the profile of Section 13.2: the parameters `μ/(1 + s)`, `r/(1 + s)`. -/
theorem cResc_cPer {M : TrigPoly} (hM : M.MeanZero) (μ s r : ℝ) :
    cResc s (cPer M μ s r) = cPer M (μ / (1 + s)) 0 (r / (1 + s)) := by
  have hM0 : M.coeff 0 = 0 := hM
  funext k
  obtain ⟨a, b⟩ := k
  unfold cResc cPer
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst ha hb
      simp [hM0, TrigPoly.cos]
    · have h2 : ((a, b) : ℤ × ℤ) ≠ 0 := fun h => hb (congrArg Prod.snd h)
      rw [ite_eq_right h2]
      simp only [ha, hb, ite_true, ite_false]
      push_cast
      ring
  · have h2 : ((a, b) : ℤ × ℤ) ≠ 0 := fun h => ha (congrArg Prod.fst h)
    rw [ite_eq_right h2]
    simp only [ha, ite_false, zero_div]

/-- **The change of time in the periodic problem of Section 13.2**,
`K = (1 + s) + μM(θ) + r cos θ`, `|μ| ≤ R₀`: for small `h`, `|s|`, `|r|` the generating function
`T = TF + 4` is `√(1 + s)` times the generating function of the problem with the parameters
`h' = h√(1 + s)`, `μ' = μ/(1 + s)`, `r' = r/(1 + s)`, `s' = 0`, and the same is true of the fast
entry `∂²_θ 𝒟(0, 0)`. -/
theorem sec132_periodic {M : TrigPoly} (hM : M.MeanZero) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ r₀ h₁ : ℝ, 0 < r₀ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ μ s r : ℝ, |μ| ≤ R₀ → |s| ≤ r₀ →
      |r| ≤ r₀ →
        (∀ u ∈ Two.Dreal, ∀ α ∈ polyStrip 1, Two.TF (cPer M μ s r) (0, 1 / h) (u, α) + 4
          = (√(1 + s) : ℝ) * (Two.TF (cPer M (μ / (1 + s)) 0 (r / (1 + s)))
            (0, 1 / (h * √(1 + s))) (u, α) + 4)) ∧
        hes22 (Two.Dsym (Two.TF (cPer M μ s r) (0, 1 / h)) 0) = (√(1 + s) : ℝ)
          * hes22 (Two.Dsym (Two.TF (cPer M (μ / (1 + s)) 0 (r / (1 + s)))
            (0, 1 / (h * √(1 + s)))) 0) := by
  have hb0 : ∀ k : ℤ × ℤ, (0 : ℝ) ≤ if k ∈ ({0, (0, 1), (0, -1)} : Finset (ℤ × ℤ)) then 1 else 0 :=
    fun k => by split_ifs <;> norm_num
  obtain ⟨r₀, h₁, hr₀, hh₁, H⟩ := sec132_TF hM
    (b := fun k => if k ∈ ({0, (0, 1), (0, -1)} : Finset (ℤ × ℤ)) then 1 else 0) hb0
    (summable_of_ne_finset_zero (s := {0, (0, 1), (0, -1)}) fun k hk => by
      rw [ite_eq_right hk, mul_zero]) hR₀
  refine ⟨r₀, h₁, hr₀, hh₁, fun h hh hlt μ s r hμ hs hr => ?_⟩
  have hM0 : M.coeff 0 = 0 := hM
  have hprof : Two.ProfBd M R₀
      (fun k => if k ∈ ({0, (0, 1), (0, -1)} : Finset (ℤ × ℤ)) then 1 else 0) r₀
      (cPer M μ s r) := by
    rintro ⟨a, b⟩
    unfold cPer Two.aM
    by_cases ha : a = 0
    · subst ha
      simp only [ite_true]
      have h1 : ‖(μ : ℂ) * M.coeff b‖ ≤ R₀ * |M.coeff b| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
      by_cases hb : b = 0
      · subst hb
        have h2 : ((0, 0) : ℤ × ℤ) ∈ ({0, (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by decide
        rw [ite_eq_left h2, hM0]
        simpa [TrigPoly.cos] using hs
      · rw [ite_eq_right hb, zero_add]
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hb1 : b = 1 ∨ b = -1
        · have h2 : ((0, b) : ℤ × ℤ) ∈ ({0, (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
            rcases hb1 with rfl | rfl <;> decide
          have h3 : |(TrigPoly.cos 1).coeff b| ≤ 1 := by
            rcases hb1 with rfl | rfl <;> norm_num [TrigPoly.cos]
          rw [ite_eq_left h2]
          exact mul_le_mul hr h3 (abs_nonneg _) hr₀.le
        · rw [not_or] at hb1
          have h3 : (TrigPoly.cos 1).coeff b = 0 := by simp [TrigPoly.cos, hb1.1, hb1.2]
          rw [h3, abs_zero, mul_zero]
          exact mul_nonneg hr₀.le (hb0 _)
    · simp only [ha, ite_false, norm_zero, zero_add]
      exact mul_nonneg hr₀.le (hb0 _)
  have hc0 : cPer M μ s r 0 = s := by
    unfold cPer
    simp [hM0, TrigPoly.cos]
  obtain ⟨h1, -, -, h2⟩ := H h hh hlt 0 s hs (cPer M μ s r) hprof hc0
  rw [cResc_cPer hM, zero_div] at h1 h2
  exact ⟨h1, h2⟩

end Separatrix.Dynamics
