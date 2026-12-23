module

public import Separatrix.Laplace.Lemma113

/-!
# Hypothesis H1 and the inner equation in the variables `x`, `γ` (Section 11.1)

`H1 g` collects what Section 11 takes from the dynamical part of the paper for one profile `g`:
Lemma 11.2 and items 1, 2 of Lemma 8.2, which the paper proves from (E1) and (E2). They enter
here as hypotheses, which are proved in `Dynamics/H1FromE2.lean` and `Dynamics/E2Proof.lean`.
* The sectors `S^u`, `S^s` of (E2) in the `ζ`-plane (`sectorU`, `sectorS`), the strip `𝕋_σ`
  (`strip`) and the disc `|z| < R₀`.
* Functions `φ^u`, `φ^s`, analytic in `(ζ, θ, z)` on `S^b × 𝕋_σ × {|z| < R₀}` and `2π`-periodic
  in `θ`, with the bound (11.3) `|φ^b| ≤ C₀ |z| |ζ|^{-3}` and equation (11.4)
  `(∂_θ + ∂_ζ) φ = ∂_ζ(ζ² φ²/8) + 4 z g(θ)/ζ³` (Lemma 11.2).
* The bound `|𝓙(x, θ; z)| ≤ C₈ e^{-x}` for `𝓙 = φ^u - φ^s` at `ζ = -ix` (item 1 of Lemma 8.2),
  and the limit `χ[zg] = lim_{x → +∞} i e^x 𝓙^{[1]}(x; z)` with `χ` analytic (item 2).
Periodicity, the bounds, the equation and the Fourier coefficient are used only for real `θ` and
are stated only for them; the paper states them on the strip.

`H1.gammaU`, `H1.gammaS`: `γ^b = ζ² φ^b/4` at `ζ = -ix` (formula (11.5)). `gammaOf_eq` turns
(11.4) into the equation `x [(1 - γ) γ_x - i γ_θ] = 2γ - γ² + z g` of (11.6), and
`norm_gammaOf_le` gives `|γ^b| ≤ C₀ |z| / (4 |x|)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Set Filter Topology Metric Separatrix.Borel
open scoped Real Interval

/-! ## Sectors, the strip, profiles -/

/-- The sector `S^u` of (E2) in the `ζ`-plane,
`{Im ζ < -tan β₂ Re ζ - κ, Im ζ < -tan β₀ Re ζ - κ}`. -/
def sectorU (κ β₀ β₂ : ℝ) : Set ℂ :=
  {ζ | ζ.im < -Real.tan β₂ * ζ.re - κ ∧ ζ.im < -Real.tan β₀ * ζ.re - κ}

/-- The sector `S^s = {-ζ̄ : ζ ∈ S^u}`. -/
def sectorS (κ β₀ β₂ : ℝ) : Set ℂ := {ζ | -(starRingEnd ℂ ζ) ∈ sectorU κ β₀ β₂}

/-- The strip `𝕋_σ = {θ : |Im θ| < σ}`. -/
def strip (σ : ℝ) : Set ℂ := {θ | |θ.im| < σ}

/-- A trigonometric polynomial at a complex point, `M(θ) = Σ_{|n| ≤ deg} M_n e^{inθ}`. -/
def _root_.Separatrix.Borel.TrigPoly.evalC (M : TrigPoly) (θ : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg, (M.coeff n : ℂ) * cexp (n * θ * I)

theorem neg_I_mul_mem_sectorU {κ β₀ β₂ x : ℝ} (hx : κ < x) : -(I * x) ∈ sectorU κ β₀ β₂ := by
  have hre : (-(I * (x : ℂ))).re = 0 := by simp
  have him : (-(I * (x : ℂ))).im = -x := by simp
  exact ⟨by rw [hre, him]; linarith, by rw [hre, him]; linarith⟩

theorem neg_I_mul_mem_sectorS {κ β₀ β₂ x : ℝ} (hx : κ < x) : -(I * x) ∈ sectorS κ β₀ β₂ := by
  have h : -(starRingEnd ℂ (-(I * (x : ℂ)))) = -(I * x) := by simp
  change -(starRingEnd ℂ (-(I * (x : ℂ)))) ∈ sectorU κ β₀ β₂
  rw [h]
  exact neg_I_mul_mem_sectorU hx

theorem zero_notMem_sectorU {κ β₀ β₂ : ℝ} (hκ : 0 < κ) : (0 : ℂ) ∉ sectorU κ β₀ β₂ := by
  intro h
  have h1 := h.1
  simp only [zero_im, zero_re, mul_zero] at h1
  linarith

theorem zero_notMem_sectorS {κ β₀ β₂ : ℝ} (hκ : 0 < κ) : (0 : ℂ) ∉ sectorS κ β₀ β₂ := by
  intro h
  have h' : -(starRingEnd ℂ (0 : ℂ)) ∈ sectorU κ β₀ β₂ := h
  rw [map_zero, neg_zero] at h'
  exact zero_notMem_sectorU hκ h'

/-! ## Hypothesis H1 -/

/-- **Hypothesis H1** for the profile `g`: Lemma 11.2 and items 1, 2 of Lemma 8.2. -/
structure H1 (g : ℂ → ℂ) where
  /-- The radius of the disc in `z`. -/
  R₀ : ℝ
  /-- The half-width of the strip in `θ`. -/
  σ : ℝ
  /-- The parameters of the sectors (E2): `κ = κ₆`, the angles `β₀`, `β₂`. -/
  κ : ℝ
  β₀ : ℝ
  β₂ : ℝ
  /-- The constant `C₀` of (11.3). -/
  C₀ : ℝ
  /-- The constant `C₈` and the threshold `x₈` of item 1 of Lemma 8.2. -/
  C₈ : ℝ
  x₈ : ℝ
  hR₀ : 0 < R₀
  hσ : 0 < σ
  hκ : 0 < κ
  hβ₀ : 0 < β₀ ∧ β₀ < π / 4
  hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2
  hx₈ : κ < x₈
  /-- The functions `φ^u`, `φ^s` of Lemma 11.2, of `(ζ, θ, z)`. -/
  φu : ℂ → ℂ → ℂ → ℂ
  φs : ℂ → ℂ → ℂ → ℂ
  /-- The first Stokes constant `χ[zg]` as a function of `z`. -/
  χ : ℂ → ℂ
  analytic_u : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => φu p.1 p.2.1 p.2.2)
    (sectorU κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀)
  analytic_s : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => φs p.1 p.2.1 p.2.2)
    (sectorS κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀)
  periodic_u : ∀ ζ ∈ sectorU κ β₀ β₂, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    φu ζ ((θ + 2 * π : ℝ) : ℂ) z = φu ζ θ z
  periodic_s : ∀ ζ ∈ sectorS κ β₀ β₂, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    φs ζ ((θ + 2 * π : ℝ) : ℂ) z = φs ζ θ z
  /-- The bound (11.3). -/
  bound_u : ∀ ζ ∈ sectorU κ β₀ β₂, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    ‖φu ζ θ z‖ ≤ C₀ * ‖z‖ * ‖ζ‖⁻¹ ^ 3
  bound_s : ∀ ζ ∈ sectorS κ β₀ β₂, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    ‖φs ζ θ z‖ ≤ C₀ * ‖z‖ * ‖ζ‖⁻¹ ^ 3
  /-- Equation (11.4). -/
  eq_u : ∀ ζ ∈ sectorU κ β₀ β₂, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    deriv (fun θ' => φu ζ θ' z) θ + deriv (fun ζ' => φu ζ' θ z) ζ
      = deriv (fun ζ' => ζ' ^ 2 * φu ζ' θ z ^ 2 / 8) ζ + 4 * z * g θ / ζ ^ 3
  eq_s : ∀ ζ ∈ sectorS κ β₀ β₂, ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    deriv (fun θ' => φs ζ θ' z) θ + deriv (fun ζ' => φs ζ' θ z) ζ
      = deriv (fun ζ' => ζ' ^ 2 * φs ζ' θ z ^ 2 / 8) ζ + 4 * z * g θ / ζ ^ 3
  /-- Item 1 of Lemma 8.2: `|𝓙(x, θ; z)| ≤ C₈ e^{-x}`, `𝓙 = φ^u - φ^s` at `ζ = -ix`. -/
  stokes_bound : ∀ x : ℝ, x₈ ≤ x → ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) R₀,
    ‖φu (-(I * x)) θ z - φs (-(I * x)) θ z‖ ≤ C₈ * Real.exp (-x)
  /-- Item 2 of Lemma 8.2: `χ` is analytic, and `χ[zg] = lim i e^x 𝓙^{[1]}(x; z)`. -/
  χ_diff : DifferentiableOn ℂ χ (ball (0 : ℂ) R₀)
  stokes_limit : ∀ z ∈ ball (0 : ℂ) R₀, Tendsto (fun x : ℝ => I * Real.exp x
      * ((2 * π : ℂ)⁻¹ * mode 1 (fun θ : ℝ => φu (-(I * x)) θ z - φs (-(I * x)) θ z)))
      atTop (𝓝 (χ z))

/-! ## The variables `x`, `γ` -/

/-- `γ = ζ² φ/4` at `ζ = -ix`, for real `θ`. -/
def gammaOf (φ : ℂ → ℂ → ℂ → ℂ) (x : ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  (-(I * x)) ^ 2 / 4 * φ (-(I * x)) θ z

theorem neg_I_mul_sq (x : ℂ) : (-(I * x)) ^ 2 = -x ^ 2 := by
  linear_combination x ^ 2 * I_sq

theorem neg_I_mul_cube (x : ℂ) : (-(I * x)) ^ 3 = I * x ^ 3 := by
  have h : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  linear_combination (-x ^ 3) * h

/-- **The change of variables `ζ = -ix`, `γ = ζ² φ/4`** turns equation (11.4) at `ζ = -ix` into
the equation `x [(1 - γ) γ_x - i γ_θ] = 2γ - γ² + z g(θ)` of (11.6). -/
theorem gammaOf_eq {φ : ℂ → ℂ → ℂ → ℂ} {g : ℂ → ℂ} {x z : ℂ} {θ : ℝ} (hx : x ≠ 0)
    (han : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => φ p.1 p.2.1 p.2.2) (-(I * x), (θ : ℂ), z))
    (heq : deriv (fun θ' => φ (-(I * x)) θ' z) θ + deriv (fun ζ' => φ ζ' θ z) (-(I * x))
      = deriv (fun ζ' => ζ' ^ 2 * φ ζ' θ z ^ 2 / 8) (-(I * x))
        + 4 * z * g θ / (-(I * x)) ^ 3) :
    x * ((1 - gammaOf φ x θ z) * deriv (fun y => gammaOf φ y θ z) x
        - I * deriv (fun θ' : ℝ => gammaOf φ x θ' z) θ)
      = 2 * gammaOf φ x θ z - gammaOf φ x θ z ^ 2 + z * g θ := by
  -- the slices of `φ` through `(-ix, θ, z)`
  have hmapζ : AnalyticAt ℂ (fun ζ' : ℂ => (ζ', ((θ : ℂ), z))) (-(I * x)) :=
    analyticAt_id.prod analyticAt_const
  have hmapθ : AnalyticAt ℂ (fun θ' : ℂ => (-(I * x), (θ', z))) (θ : ℂ) :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  have hanζ : AnalyticAt ℂ (fun ζ' => φ ζ' θ z) (-(I * x)) := han.comp_of_eq hmapζ rfl
  have hanθ : AnalyticAt ℂ (fun θ' => φ (-(I * x)) θ' z) (θ : ℂ) := han.comp_of_eq hmapθ rfl
  set A := φ (-(I * x)) θ z with hA
  set Aζ := deriv (fun ζ' => φ ζ' θ z) (-(I * x)) with hAζ
  set Aθ := deriv (fun θ' => φ (-(I * x)) θ' z) (θ : ℂ) with hAθ
  have hζ : HasDerivAt (fun ζ' => φ ζ' θ z) Aζ (-(I * x)) := hanζ.differentiableAt.hasDerivAt
  have hθ : HasDerivAt (fun θ' => φ (-(I * x)) θ' z) Aθ (θ : ℂ) :=
    hanθ.differentiableAt.hasDerivAt
  -- `∂ₓ γ`
  have hlin : HasDerivAt (fun y : ℂ => -(I * y)) (-I) x :=
    (((hasDerivAt_id x).const_mul I).neg).congr_deriv (by ring)
  have h1' := hζ.comp x hlin
  have h1 : HasDerivAt (fun y : ℂ => φ (-(I * y)) θ z) (Aζ * -I) x := h1'
  have h2 : HasDerivAt (fun y : ℂ => (-(I * y)) ^ 2 / 4) (-x / 2) x := by
    refine ((hlin.pow 2).div_const 4).congr_deriv ?_
    norm_num
    linear_combination (x / 2) * I_sq
  have hγx : HasDerivAt (fun y => gammaOf φ y θ z) (-x / 2 * A + (-x ^ 2 / 4) * (Aζ * -I)) x := by
    refine (h2.mul h1).congr_deriv ?_
    rw [neg_I_mul_sq]
  -- `∂_θ γ`
  have h3 : HasDerivAt (fun θ' : ℝ => φ (-(I * x)) θ' z) Aθ θ := hθ.comp_ofReal
  have hγθ : HasDerivAt (fun θ' : ℝ => gammaOf φ x θ' z) (-x ^ 2 / 4 * Aθ) θ := by
    refine (h3.const_mul ((-(I * x)) ^ 2 / 4)).congr_deriv ?_
    rw [neg_I_mul_sq]
  -- the right-hand side of (11.4)
  have hD : HasDerivAt (fun ζ' => ζ' ^ 2 * φ ζ' θ z ^ 2 / 8)
      ((2 * -(I * x) * A ^ 2 + (-(I * x)) ^ 2 * (2 * A * Aζ)) / 8) (-(I * x)) := by
    refine (((hasDerivAt_pow 2 (-(I * x))).mul (hζ.pow 2)).div_const 8).congr_deriv ?_
    norm_num
    ring
  rw [hD.deriv] at heq
  rw [hγx.deriv, hγθ.deriv]
  have hγ : gammaOf φ x θ z = -x ^ 2 / 4 * A := by
    simp only [gammaOf]
    rw [neg_I_mul_sq]
  rw [hγ]
  -- clear the denominator `(-ix)³ = i x³` in (11.4)
  have hx3 : I * x ^ 3 ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero 3 hx)
  rw [neg_I_mul_cube, neg_I_mul_sq] at heq
  have h4 : (Aθ + Aζ - (2 * -(I * x) * A ^ 2 + -x ^ 2 * (2 * A * Aζ)) / 8) * (I * x ^ 3)
      = 4 * z * g θ := by
    rw [← eq_div_iff hx3]
    linear_combination heq
  linear_combination (1 / 4 : ℂ) * h4 + (-x ^ 4 * A ^ 2 / 16) * I_sq

/-- The bound `|γ| ≤ C₀ |z| / (4|x|)` from (11.3). -/
theorem norm_gammaOf_le {φ : ℂ → ℂ → ℂ → ℂ} {C₀ : ℝ} {x z : ℂ} {θ : ℝ} (hx : x ≠ 0)
    (hb : ‖φ (-(I * x)) θ z‖ ≤ C₀ * ‖z‖ * ‖-(I * x)‖⁻¹ ^ 3) :
    ‖gammaOf φ x θ z‖ ≤ C₀ / 4 * ‖z‖ / ‖x‖ := by
  have hnx : ‖-(I * x)‖ = ‖x‖ := by rw [norm_neg, norm_mul, norm_I, one_mul]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hnx] at hb
  rw [gammaOf, norm_mul, norm_div, norm_pow, hnx, RCLike.norm_ofNat]
  calc ‖x‖ ^ 2 / 4 * ‖φ (-(I * x)) θ z‖ ≤ ‖x‖ ^ 2 / 4 * (C₀ * ‖z‖ * ‖x‖⁻¹ ^ 3) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C₀ / 4 * ‖z‖ / ‖x‖ := by field_simp

namespace H1

variable {g : ℂ → ℂ} (H : H1 g)

/-- The domain `{x : -ix ∈ S^u}` of `γ^u` in the `x`-plane. -/
def domU : Set ℂ := {x | -(I * x) ∈ sectorU H.κ H.β₀ H.β₂}

/-- The domain `{x : -ix ∈ S^s}` of `γ^s` in the `x`-plane. -/
def domS : Set ℂ := {x | -(I * x) ∈ sectorS H.κ H.β₀ H.β₂}

/-- `γ^u = ζ² φ^u/4` at `ζ = -ix`. -/
def gammaU : ℂ → ℝ → ℂ → ℂ := gammaOf H.φu

/-- `γ^s = ζ² φ^s/4` at `ζ = -ix`. -/
def gammaS : ℂ → ℝ → ℂ → ℂ := gammaOf H.φs

theorem ne_zero_of_mem_domU {x : ℂ} (hx : x ∈ H.domU) : x ≠ 0 := by
  rintro rfl
  have h : -(I * (0 : ℂ)) ∈ sectorU H.κ H.β₀ H.β₂ := hx
  rw [mul_zero, neg_zero] at h
  exact zero_notMem_sectorU H.hκ h

theorem ne_zero_of_mem_domS {x : ℂ} (hx : x ∈ H.domS) : x ≠ 0 := by
  rintro rfl
  have h : -(I * (0 : ℂ)) ∈ sectorS H.κ H.β₀ H.β₂ := hx
  rw [mul_zero, neg_zero] at h
  exact zero_notMem_sectorS H.hκ h

theorem ofReal_mem_domU {x : ℝ} (hx : H.κ < x) : (x : ℂ) ∈ H.domU := neg_I_mul_mem_sectorU hx

theorem ofReal_mem_domS {x : ℝ} (hx : H.κ < x) : (x : ℂ) ∈ H.domS := neg_I_mul_mem_sectorS hx

theorem strip_ofReal (θ : ℝ) : (θ : ℂ) ∈ strip H.σ := by
  change |(θ : ℂ).im| < H.σ
  rw [ofReal_im, abs_zero]
  exact H.hσ

/-- **Equation (11.6)** for `γ^u`: `x [(1 - γ) γ_x - i γ_θ] = 2γ - γ² + z g`. -/
theorem gammaU_eq {x z : ℂ} (hx : x ∈ H.domU) (θ : ℝ) (hz : z ∈ ball (0 : ℂ) H.R₀) :
    x * ((1 - H.gammaU x θ z) * deriv (fun y => H.gammaU y θ z) x
        - I * deriv (fun θ' : ℝ => H.gammaU x θ' z) θ)
      = 2 * H.gammaU x θ z - H.gammaU x θ z ^ 2 + z * g θ :=
  gammaOf_eq (H.ne_zero_of_mem_domU hx) (H.analytic_u _ ⟨hx, H.strip_ofReal θ, hz⟩)
    (H.eq_u _ hx θ z hz)

/-- **Equation (11.6)** for `γ^s`. -/
theorem gammaS_eq {x z : ℂ} (hx : x ∈ H.domS) (θ : ℝ) (hz : z ∈ ball (0 : ℂ) H.R₀) :
    x * ((1 - H.gammaS x θ z) * deriv (fun y => H.gammaS y θ z) x
        - I * deriv (fun θ' : ℝ => H.gammaS x θ' z) θ)
      = 2 * H.gammaS x θ z - H.gammaS x θ z ^ 2 + z * g θ :=
  gammaOf_eq (H.ne_zero_of_mem_domS hx) (H.analytic_s _ ⟨hx, H.strip_ofReal θ, hz⟩)
    (H.eq_s _ hx θ z hz)

/-- `|γ^u| ≤ C₀ |z| / (4|x|)`. -/
theorem norm_gammaU_le {x z : ℂ} (hx : x ∈ H.domU) (θ : ℝ) (hz : z ∈ ball (0 : ℂ) H.R₀) :
    ‖H.gammaU x θ z‖ ≤ H.C₀ / 4 * ‖z‖ / ‖x‖ :=
  norm_gammaOf_le (H.ne_zero_of_mem_domU hx) (H.bound_u _ hx θ z hz)

/-- `|γ^s| ≤ C₀ |z| / (4|x|)`. -/
theorem norm_gammaS_le {x z : ℂ} (hx : x ∈ H.domS) (θ : ℝ) (hz : z ∈ ball (0 : ℂ) H.R₀) :
    ‖H.gammaS x θ z‖ ≤ H.C₀ / 4 * ‖z‖ / ‖x‖ :=
  norm_gammaOf_le (H.ne_zero_of_mem_domS hx) (H.bound_s _ hx θ z hz)

end H1

end Separatrix.Laplace
