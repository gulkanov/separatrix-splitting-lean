module

public import Separatrix.Laplace.Interp
public import Separatrix.Laplace.InnerH1

/-!
# The coefficients `γ^b_j` of the solutions of Lemma 11.2 (Section 11.1)

For a profile `g` with the hypothesis `H : H1 g`:
* the sectors `S^u`, `S^s` are open and convex, and so are the domains `H.domU`, `H.domS` of the
  `x`-plane; they contain the rays `x₁ + s` and `x₁ + s e^{∓i(π/2 + δ)}`, `s ≥ 0`, for real
  `x₁ > κ₆` and `0 < δ < β₀` (`H1.ray_mem_domU`, `H1.ray_mem_domS`);
* `H.ΓU (x, θ, z) = (-ix)² φ^u(-ix, θ, z)/4` is analytic in `(x, θ, z)` (`H1.analytic3_ΓU`), and
  `H.gU j = [z^j] γ^u` is its Taylor coefficient, computed on the circle `|z| = R₀/2`;
* `|γ^u_j| ≤ C_j/|x|` (`H1.norm_gU_le`, Cauchy's inequality and (11.3)), `γ^u_0 = 0`, the
  regularity of Lemma 11.3 (`H1.reg_gU`) and **equation (11.7)** (`H1.gU_eq`); the same for `γ^s`.

For the profiles `M + t p` with `H t : H1 (M + t p)` for all real `t`, `solU H` and `solS H` are the
corresponding solution families `Sol M p` of `Interp.lean`, to which the polynomial structure in `t`
and the series `v`, `w` apply.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

/-! ## Geometry of the sectors -/

theorem isOpen_sectorU (κ β₀ β₂ : ℝ) : IsOpen (sectorU κ β₀ β₂) := by
  have h1 : IsOpen {ζ : ℂ | ζ.im < -Real.tan β₂ * ζ.re - κ} :=
    isOpen_lt continuous_im ((continuous_const.mul continuous_re).sub continuous_const)
  have h2 : IsOpen {ζ : ℂ | ζ.im < -Real.tan β₀ * ζ.re - κ} :=
    isOpen_lt continuous_im ((continuous_const.mul continuous_re).sub continuous_const)
  exact h1.inter h2

theorem convex_comb_lt {a b u₁ u₂ v₁ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : u₁ < v₁) (h₂ : u₂ < v₂) : a * u₁ + b * u₂ < a * v₁ + b * v₂ := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · linarith [mul_lt_mul_of_pos_left h₁ h, mul_le_mul_of_nonneg_left h₂.le hb]

theorem convex_sectorU (κ β₀ β₂ : ℝ) : Convex ℝ (sectorU κ β₀ β₂) := by
  intro ζ₁ h₁ ζ₂ h₂ a b ha hb hab
  have hre : (a • ζ₁ + b • ζ₂).re = a * ζ₁.re + b * ζ₂.re := by simp
  have him : (a • ζ₁ + b • ζ₂).im = a * ζ₁.im + b * ζ₂.im := by simp
  obtain ⟨h₁a, h₁b⟩ := h₁
  obtain ⟨h₂a, h₂b⟩ := h₂
  refine ⟨?_, ?_⟩
  · rw [hre, him]
    have h := convex_comb_lt ha hb hab h₁a h₂a
    linear_combination h - κ * hab
  · rw [hre, him]
    have h := convex_comb_lt ha hb hab h₁b h₂b
    linear_combination h - κ * hab

namespace H1

variable {g : ℂ → ℂ} (H : H1 g)

theorem isOpen_domU : IsOpen H.domU :=
  (isOpen_sectorU _ _ _).preimage (by fun_prop : Continuous fun x : ℂ => -(I * x))

theorem isOpen_domS : IsOpen H.domS :=
  (isOpen_sectorU _ _ _).preimage
    ((continuous_conj.comp (by fun_prop : Continuous fun x : ℂ => -(I * x))).neg)

theorem convex_domU : Convex ℝ H.domU := by
  intro x₁ h₁ x₂ h₂ a b ha hb hab
  have e : -(I * (a • x₁ + b • x₂)) = a • (-(I * x₁)) + b • (-(I * x₂)) := by
    simp only [Complex.real_smul]
    ring
  change -(I * (a • x₁ + b • x₂)) ∈ sectorU H.κ H.β₀ H.β₂
  rw [e]
  exact convex_sectorU _ _ _ h₁ h₂ ha hb hab

theorem convex_domS : Convex ℝ H.domS := by
  intro x₁ h₁ x₂ h₂ a b ha hb hab
  have e : -(starRingEnd ℂ (-(I * (a • x₁ + b • x₂))))
      = a • (-(starRingEnd ℂ (-(I * x₁)))) + b • (-(starRingEnd ℂ (-(I * x₂)))) := by
    simp only [Complex.real_smul, map_neg, map_mul, map_add, Complex.conj_ofReal]
    ring
  change -(starRingEnd ℂ (-(I * (a • x₁ + b • x₂)))) ∈ sectorU H.κ H.β₀ H.β₂
  rw [e]
  exact convex_sectorU _ _ _ h₁ h₂ ha hb hab

theorem mem_domS_iff {x : ℂ} : x ∈ H.domS ↔ starRingEnd ℂ x ∈ H.domU := by
  change -(starRingEnd ℂ (-(I * x))) ∈ sectorU H.κ H.β₀ H.β₂
    ↔ -(I * starRingEnd ℂ x) ∈ sectorU H.κ H.β₀ H.β₂
  have e : -(starRingEnd ℂ (-(I * x))) = -(I * starRingEnd ℂ x) := by
    simp [map_neg, map_mul, Complex.conj_I]
  rw [e]

/-- **Rays in `x`-domain of `γ^u`**: `x₁ + s` and `x₁ + s e^{-i(π/2 + δ)}`, `s ≥ 0`, for real
`x₁ > κ₆` and `0 < δ < β₀`. -/
theorem ray_mem_domU {x₁ : ℝ} (hx₁ : H.κ < x₁) {δ : ℝ} (hδ : 0 < δ) (hδβ : δ < H.β₀) {s : ℝ}
    (hs : 0 ≤ s) :
    (x₁ : ℂ) + s ∈ H.domU ∧ (x₁ : ℂ) + s * cexp (((-(π / 2) - δ : ℝ) : ℂ) * I) ∈ H.domU := by
  refine ⟨by rw [← ofReal_add]; exact H.ofReal_mem_domU (by linarith), ?_⟩
  have hcos : Real.cos (-(π / 2) - δ) = -Real.sin δ := by
    rw [show -(π / 2) - δ = -(δ + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
  have hsin : Real.sin (-(π / 2) - δ) = -Real.cos δ := by
    rw [show -(π / 2) - δ = -(δ + π / 2) by ring, Real.sin_neg, Real.sin_add_pi_div_two]
  have hβ₀ := H.hβ₀
  have hβ₂ := H.hβ₂
  have hcδ : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htan : ∀ β : ℝ, δ < β → β < π / 2 → Real.sin δ < Real.tan β * Real.cos δ := by
    intro β hδβ' hβ
    have h1 : Real.tan δ < Real.tan β :=
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) hβ hδβ'
    have h2 : Real.tan δ * Real.cos δ = Real.sin δ := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcδ.ne']
    nlinarith
  have h₂ := htan H.β₂ (by linarith) hβ₂.2
  have h₀ := htan H.β₀ hδβ (by linarith)
  change -(I * ((x₁ : ℂ) + s * cexp (((-(π / 2) - δ : ℝ) : ℂ) * I))) ∈ sectorU H.κ H.β₀ H.β₂
  set α : ℝ := -(π / 2) - δ with hα
  have hre' : (cexp ((α : ℂ) * I)).re = -Real.sin δ := by rw [exp_ofReal_mul_I_re, hcos]
  have him' : (cexp ((α : ℂ) * I)).im = -Real.cos δ := by rw [exp_ofReal_mul_I_im, hsin]
  have hre : (-(I * ((x₁ : ℂ) + s * cexp ((α : ℂ) * I)))).re = -(s * Real.cos δ) := by
    simp only [neg_re, mul_re, I_re, I_im, add_re, add_im, ofReal_re, ofReal_im, im_ofReal_mul,
      hre', him']
    ring
  have him : (-(I * ((x₁ : ℂ) + s * cexp ((α : ℂ) * I)))).im = -(x₁ - s * Real.sin δ) := by
    simp only [neg_im, mul_im, I_re, I_im, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul,
      hre', him']
    ring
  refine ⟨?_, ?_⟩
  · rw [hre, him]
    nlinarith [mul_le_mul_of_nonneg_left h₂.le hs]
  · rw [hre, him]
    nlinarith [mul_le_mul_of_nonneg_left h₀.le hs]

/-- **Rays in `x`-domain of `γ^s`**: `x₁ + s` and `x₁ + s e^{i(π/2 + δ)}`, `s ≥ 0`. -/
theorem ray_mem_domS {x₁ : ℝ} (hx₁ : H.κ < x₁) {δ : ℝ} (hδ : 0 < δ) (hδβ : δ < H.β₀) {s : ℝ}
    (hs : 0 ≤ s) :
    (x₁ : ℂ) + s ∈ H.domS ∧ (x₁ : ℂ) + s * cexp (((π / 2 + δ : ℝ) : ℂ) * I) ∈ H.domS := by
  rw [H.mem_domS_iff, H.mem_domS_iff]
  have he : starRingEnd ℂ (((π / 2 + δ : ℝ) : ℂ) * I) = ((-(π / 2) - δ : ℝ) : ℂ) * I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hc : starRingEnd ℂ ((x₁ : ℂ) + s * cexp (((π / 2 + δ : ℝ) : ℂ) * I))
      = (x₁ : ℂ) + s * cexp (((-(π / 2) - δ : ℝ) : ℂ) * I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, he]
  have hc' : starRingEnd ℂ ((x₁ : ℂ) + s) = (x₁ : ℂ) + s := by
    rw [map_add, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [hc, hc']
  exact H.ray_mem_domU hx₁ hδ hδβ hs

/-! ## The coefficients `γ^b_j` -/

/-- `Γ^u(x, θ, z) = (-ix)² φ^u(-ix, θ, z)/4` for complex `θ`; `γ^u = Γ^u` at real `θ`. -/
def ΓU : ℂ → ℂ → ℂ → ℂ := fun x θ z => (-(I * x)) ^ 2 / 4 * H.φu (-(I * x)) θ z

/-- `Γ^s(x, θ, z) = (-ix)² φ^s(-ix, θ, z)/4`. -/
def ΓS : ℂ → ℂ → ℂ → ℂ := fun x θ z => (-(I * x)) ^ 2 / 4 * H.φs (-(I * x)) θ z

theorem analytic3_ΓU : Analytic3 H.domU H.σ H.R₀ H.ΓU := by
  intro q hq
  have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => (-(I * q.1), q.2)) q := by
    have h1 : AnalyticAt ℂ (fun x : ℂ => -(I * x)) q.1 :=
      Differentiable.analyticAt (by fun_prop) q.1
    exact (h1.comp analyticAt_fst).prod analyticAt_snd
  have hφ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => H.φu (-(I * q.1)) q.2.1 q.2.2) q :=
    (H.analytic_u (-(I * q.1), q.2) ⟨hq.1, hq.2⟩).comp_of_eq hlin rfl
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => (-(I * q.1)) ^ 2 / 4) q := by
    have h1 : AnalyticAt ℂ (fun x : ℂ => (-(I * x)) ^ 2 / 4) q.1 :=
      Differentiable.analyticAt (by fun_prop) q.1
    exact h1.comp analyticAt_fst
  exact hc.mul hφ

theorem analytic3_ΓS : Analytic3 H.domS H.σ H.R₀ H.ΓS := by
  intro q hq
  have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => (-(I * q.1), q.2)) q := by
    have h1 : AnalyticAt ℂ (fun x : ℂ => -(I * x)) q.1 :=
      Differentiable.analyticAt (by fun_prop) q.1
    exact (h1.comp analyticAt_fst).prod analyticAt_snd
  have hφ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => H.φs (-(I * q.1)) q.2.1 q.2.2) q :=
    (H.analytic_s (-(I * q.1), q.2) ⟨hq.1, hq.2⟩).comp_of_eq hlin rfl
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => (-(I * q.1)) ^ 2 / 4) q := by
    have h1 : AnalyticAt ℂ (fun x : ℂ => (-(I * x)) ^ 2 / 4) q.1 :=
      Differentiable.analyticAt (by fun_prop) q.1
    exact h1.comp analyticAt_fst
  exact hc.mul hφ

/-- The radius `R₀/2` of the circle on which the Taylor coefficients are computed. -/
def rc : ℝ := H.R₀ / 2

theorem rc_pos : 0 < H.rc := by
  have := H.hR₀
  rw [rc]
  linarith

theorem rc_lt : H.rc < H.R₀ := by
  have := H.hR₀
  rw [rc]
  linarith

/-- `γ^u_j(x, θ) = [z^j] γ^u(x, θ, z)`. -/
def gU (j : ℕ) : ℂ → ℝ → ℂ := coeffFn H.rc H.ΓU j

/-- `γ^s_j(x, θ) = [z^j] γ^s(x, θ, z)`. -/
def gS (j : ℕ) : ℂ → ℝ → ℂ := coeffFn H.rc H.ΓS j

theorem periodic_ΓU {x : ℂ} (hx : x ∈ H.domU) (θ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) H.R₀) :
    H.ΓU x ((θ + 2 * π : ℝ) : ℂ) z = H.ΓU x θ z := by
  simp only [ΓU]
  rw [H.periodic_u _ hx θ z hz]

theorem periodic_ΓS {x : ℂ} (hx : x ∈ H.domS) (θ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) H.R₀) :
    H.ΓS x ((θ + 2 * π : ℝ) : ℂ) z = H.ΓS x θ z := by
  simp only [ΓS]
  rw [H.periodic_s _ hx θ z hz]

theorem reg_gU (j : ℕ) : Reg H.domU (H.gU j) :=
  reg_coeffFn H.analytic3_ΓU H.isOpen_domU H.hσ H.rc_pos H.rc_lt
    (fun _ hx θ _ hz => H.periodic_ΓU hx θ hz) j

theorem reg_gS (j : ℕ) : Reg H.domS (H.gS j) :=
  reg_coeffFn H.analytic3_ΓS H.isOpen_domS H.hσ H.rc_pos H.rc_lt
    (fun _ hx θ _ hz => H.periodic_ΓS hx θ hz) j

/-- `|γ^u_j| ≤ C_j/|x|`, from (11.3) and Cauchy's inequality. -/
theorem norm_gU_le (j : ℕ) {x : ℂ} (hx : x ∈ H.domU) (θ : ℝ) :
    ‖H.gU j x θ‖ ≤ H.C₀ / 4 * H.rc / H.rc ^ j / ‖x‖ := by
  have h := norm_coeffFn_le H.rc_pos (Φ := H.ΓU) (x := x) (θ := θ) (M := H.C₀ / 4 * H.rc / ‖x‖)
    (fun z hz => by
      have h1 := H.norm_gammaU_le hx θ (sphere_subset_ball H.rc_lt hz)
      rw [mem_sphere_zero_iff_norm.mp hz] at h1
      exact h1) j
  calc ‖H.gU j x θ‖ ≤ H.C₀ / 4 * H.rc / ‖x‖ / H.rc ^ j := h
    _ = H.C₀ / 4 * H.rc / H.rc ^ j / ‖x‖ := by ring

theorem norm_gS_le (j : ℕ) {x : ℂ} (hx : x ∈ H.domS) (θ : ℝ) :
    ‖H.gS j x θ‖ ≤ H.C₀ / 4 * H.rc / H.rc ^ j / ‖x‖ := by
  have h := norm_coeffFn_le H.rc_pos (Φ := H.ΓS) (x := x) (θ := θ) (M := H.C₀ / 4 * H.rc / ‖x‖)
    (fun z hz => by
      have h1 := H.norm_gammaS_le hx θ (sphere_subset_ball H.rc_lt hz)
      rw [mem_sphere_zero_iff_norm.mp hz] at h1
      exact h1) j
  calc ‖H.gS j x θ‖ ≤ H.C₀ / 4 * H.rc / ‖x‖ / H.rc ^ j := h
    _ = H.C₀ / 4 * H.rc / H.rc ^ j / ‖x‖ := by ring

/-- `γ^u_0 = 0`. -/
theorem gU_zero {x : ℂ} (hx : x ∈ H.domU) (θ : ℝ) : H.gU 0 x θ = 0 := by
  have h := coeffZ_zero H.rc_pos H.rc_lt
    (H.analytic3_ΓU.differentiableOn_z hx (ofReal_mem_strip H.hσ θ))
  have h0 := H.norm_gammaU_le hx θ (mem_ball_self H.hR₀)
  rw [norm_zero, mul_zero, zero_div, norm_le_zero_iff] at h0
  exact h.trans h0

theorem gS_zero {x : ℂ} (hx : x ∈ H.domS) (θ : ℝ) : H.gS 0 x θ = 0 := by
  have h := coeffZ_zero H.rc_pos H.rc_lt
    (H.analytic3_ΓS.differentiableOn_z hx (ofReal_mem_strip H.hσ θ))
  have h0 := H.norm_gammaS_le hx θ (mem_ball_self H.hR₀)
  rw [norm_zero, mul_zero, zero_div, norm_le_zero_iff] at h0
  exact h.trans h0

/-- **Equation (11.7)** for `γ^u_j`:
`x (∂ₓ - i∂_θ) γ_j - 2γ_j = x Σ_{a+b=j} γ_a ∂ₓγ_b - Σ_{a+b=j} γ_a γ_b + g δ_{j1}`. -/
theorem gU_eq {x : ℂ} (hx : x ∈ H.domU) (θ : ℝ) (j : ℕ) :
    x * (deriv (fun y => H.gU j y θ) x - I * deriv (fun θ' => H.gU j x θ') θ) - 2 * H.gU j x θ
      = x * ∑ kl ∈ Finset.antidiagonal j, H.gU kl.1 x θ * deriv (fun y => H.gU kl.2 y θ) x
        - ∑ kl ∈ Finset.antidiagonal j, H.gU kl.1 x θ * H.gU kl.2 x θ
        + if j = 1 then g θ else 0 := by
  refine coeffFn_eq H.analytic3_ΓU H.isOpen_domU H.hσ H.rc_pos H.rc_lt hx θ (fun z hz => ?_) j
  have h := H.gammaU_eq hx θ hz
  have e1 : deriv (fun y => H.gammaU y θ z) x = Analytic3.dx H.ΓU x θ z := rfl
  have e2 : deriv (fun θ' : ℝ => H.gammaU x θ' z) θ = Analytic3.dθ H.ΓU x θ z :=
    (H.analytic3_ΓU.hasDerivAt_θ_real H.hσ hx hz θ).deriv
  rw [e1, e2] at h
  exact h

/-- **Equation (11.7)** for `γ^s_j`. -/
theorem gS_eq {x : ℂ} (hx : x ∈ H.domS) (θ : ℝ) (j : ℕ) :
    x * (deriv (fun y => H.gS j y θ) x - I * deriv (fun θ' => H.gS j x θ') θ) - 2 * H.gS j x θ
      = x * ∑ kl ∈ Finset.antidiagonal j, H.gS kl.1 x θ * deriv (fun y => H.gS kl.2 y θ) x
        - ∑ kl ∈ Finset.antidiagonal j, H.gS kl.1 x θ * H.gS kl.2 x θ
        + if j = 1 then g θ else 0 := by
  refine coeffFn_eq H.analytic3_ΓS H.isOpen_domS H.hσ H.rc_pos H.rc_lt hx θ (fun z hz => ?_) j
  have h := H.gammaS_eq hx θ hz
  have e1 : deriv (fun y => H.gammaS y θ z) x = Analytic3.dx H.ΓS x θ z := rfl
  have e2 : deriv (fun θ' : ℝ => H.gammaS x θ' z) θ = Analytic3.dθ H.ΓS x θ z :=
    (H.analytic3_ΓS.hasDerivAt_θ_real H.hσ hx hz θ).deriv
  rw [e1, e2] at h
  exact h

end H1

/-! ## The families for the profiles `M + t p` -/

section Family

variable {M p : ℂ → ℂ} (H : ∀ t : ℝ, H1 (fun θ => M θ + t * p θ))

/-- Common parameters of finitely many sectors: a vertex beyond all `κ₆` and an angle below all
`β₀`. -/
theorem exists_common (T : Finset ℝ) :
    ∃ x₀ : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < π / 4 ∧ ∀ t ∈ T, (H t).κ < x₀ ∧ δ < (H t).β₀ := by
  obtain ⟨δ, hδ, hδπ, hδT⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < π / 4 ∧ ∀ t ∈ T, δ < (H t).β₀ := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨π / 8, by positivity, by linarith [Real.pi_pos], by simp [hT]⟩
    · obtain ⟨t₀, _, hmin⟩ := T.exists_min_image (fun t => (H t).β₀) hT
      have h1 := (H t₀).hβ₀
      exact ⟨(H t₀).β₀ / 2, by linarith, by linarith, fun t ht => by linarith [hmin t ht]⟩
  refine ⟨∑ t ∈ T, (H t).κ + 1, δ, hδ, hδπ, fun t ht => ⟨?_, hδT t ht⟩⟩
  have := Finset.single_le_sum (fun t _ => (H t).hκ.le) ht
  linarith

/-- The family `γ^u_j(t)` as a solution family of (11.7). -/
def solU : Sol M p where
  D t := (H t).domU
  γ t j := (H t).gU j
  isOpen t := (H t).isOpen_domU
  convex t := (H t).convex_domU
  rays T := by
    obtain ⟨x₀, δ, hδ, hδπ, hT⟩ := exists_common H T
    refine ⟨x₀, -(π / 2) - δ, ?_, fun t ht s hs =>
      (H t).ray_mem_domU (hT t ht).1 hδ (hT t ht).2 hs⟩
    rw [show -(π / 2) - δ = -(δ + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
    linarith [Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])]
  reg t j := (H t).reg_gU j
  bound t j := ⟨_, fun x hx θ => (H t).norm_gU_le j hx θ⟩
  zero t x hx θ := (H t).gU_zero hx θ
  eq t x hx θ j := (H t).gU_eq hx θ j

/-- The family `γ^s_j(t)` as a solution family of (11.7). -/
def solS : Sol M p where
  D t := (H t).domS
  γ t j := (H t).gS j
  isOpen t := (H t).isOpen_domS
  convex t := (H t).convex_domS
  rays T := by
    obtain ⟨x₀, δ, hδ, hδπ, hT⟩ := exists_common H T
    refine ⟨x₀, π / 2 + δ, ?_, fun t ht s hs =>
      (H t).ray_mem_domS (hT t ht).1 hδ (hT t ht).2 hs⟩
    rw [add_comm, Real.cos_add_pi_div_two]
    linarith [Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])]
  reg t j := (H t).reg_gS j
  bound t j := ⟨_, fun x hx θ => (H t).norm_gS_le j hx θ⟩
  zero t x hx θ := (H t).gS_zero hx θ
  eq t x hx θ j := (H t).gS_eq hx θ j

end Family

end Separatrix.Laplace
