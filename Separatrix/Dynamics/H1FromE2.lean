module

public import Separatrix.Dynamics.InnerLimit
public import Separatrix.Dynamics.EuUnique
public import Separatrix.Laplace.Theorem4

/-!
# Hypothesis H1 from statement (E2)

Hypothesis `H1` (`Separatrix/Laplace/InnerH1.lean`) collects what Section 11
takes from the dynamical part for one profile `g`: Lemma 11.2 and items 1, 2 of Lemma 8.2. Here it
is proved for every real even trigonometric polynomial `g` with zero mean, given (E2) only, with
the first Stokes constant `χ = chiStokes g` of the solution of (E1).

* `conjPhi`: the function `φ^s(ζ, θ; z) = conj φ(-ζ̄, -θ̄; z̄)`; `conjPhi_analytic`,
  `conjPhi_eq_11_4`: the transformation preserves analyticity and equation (11.4) (the end of the
  proof of Lemma 11.2).
* `eventually_deriv_conjT`: the conjugate family `conj T_h(ū, θ̄; z̄)` has the same `∂_u T` (the
  symmetry (8.5), by the uniqueness of `E^u`).
* `Jlim_eq`: `𝓙(x, θ; z) = (φ^u - φ^s)(-ix, θ; z)`; `formula_8_6`: **formula (8.6)**.
* `Jlim_analytic`: `𝓙(x, θ; z)` is analytic in `(θ, z)` (a claim of Lemma 8.2, item 1).
* `exists_H1`: **hypothesis H1 from (E2)**, with `φ^u` the limit (11.2) and `φ^s` its reflection.
* `prop_11_1_chiStokes`: **Proposition 11.1** (formula (11.1), `N = 2`) for the first Stokes
  constant of the solution of (E1), given (E2); `theorem_4_item_2_chiStokes`: formula (1.18) of
  Theorem 4 for it.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-! ## The transformation `φ ↦ conj φ(-ζ̄, -θ̄; z̄)` -/

/-- `φ^s(ζ, θ; z) = conj φ(-ζ̄, -θ̄; z̄)`. -/
def conjPhi (φ : ℂ × ℂ × ℂ → ℂ) (ζ θ z : ℂ) : ℂ := conj (φ (-conj ζ, -conj θ, conj z))

theorem neg_conj_mem_strip {σ : ℝ} {θ : ℂ} (hθ : θ ∈ strip σ) : -conj θ ∈ strip σ := by
  change |(-conj θ).im| < σ
  rw [Complex.neg_im, abs_neg]
  exact conj_mem_strip hθ

theorem isOpen_sectorS (κ β₀ β₂ : ℝ) : IsOpen (sectorS κ β₀ β₂) :=
  (isOpen_sectorU κ β₀ β₂).preimage (by fun_prop : Continuous fun ζ : ℂ => -conj ζ)

/-- `φ^s` is analytic on `S^s × 𝕋_σ × {|z| < R₀}`. -/
theorem conjPhi_analytic {κ β₀ β₂ σ R₀ : ℝ} {φ : ℂ × ℂ × ℂ → ℂ}
    (hφ : ∀ ζ ∈ sectorU κ β₀ β₂, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
      AnalyticAt ℂ φ (ζ, θ, z)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => conjPhi φ p.1 p.2.1 p.2.2)
      (sectorS κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀) := by
  have hΩ : IsOpen (sectorS κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀) :=
    (isOpen_sectorS κ β₀ β₂).prod ((isOpen_strip σ).prod isOpen_ball)
  have hd : ∀ p ∈ sectorS κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀,
      DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => conjPhi φ p.1 p.2.1 p.2.2) p := by
    rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    have h1 : DifferentiableAt ℂ φ (-conj ζ, -conj θ, conj z) :=
      (hφ _ hζ _ (neg_conj_mem_strip hθ) _ (conj_mem_ball hz)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => ((-p.1, -p.2.1, p.2.2) : ℂ × ℂ × ℂ))
        (star ((ζ, θ, z) : ℂ × ℂ × ℂ)) := by fun_prop
    have h3 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => φ (-p.1, -p.2.1, p.2.2))
        (star ((ζ, θ, z) : ℂ × ℂ × ℂ)) :=
      DifferentiableAt.comp (g := φ)
        (f := fun p : ℂ × ℂ × ℂ => ((-p.1, -p.2.1, p.2.2) : ℂ × ℂ × ℂ)) _ h1 h2
    have h4 := h3.star_star
    rw [star_star] at h4
    exact h4
  refine osgood3 hΩ (fun p hp => (hd p hp).continuousAt.continuousWithinAt)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · exact DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => conjPhi φ p.1 p.2.1 p.2.2)
      (f := fun ξ : ℂ => ((ξ, p.2.1, p.2.2) : ℂ × ℂ × ℂ)) p.1 (hd p hp)
      (differentiableAt_id.prodMk (differentiableAt_const _))
  · exact DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => conjPhi φ p.1 p.2.1 p.2.2)
      (f := fun η : ℂ => ((p.1, η, p.2.2) : ℂ × ℂ × ℂ)) p.2.1 (hd p hp)
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  · exact DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => conjPhi φ p.1 p.2.1 p.2.2)
      (f := fun ζ : ℂ => ((p.1, p.2.1, ζ) : ℂ × ℂ × ℂ)) p.2.2 (hd p hp)
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))

/-- The derivative of `w ↦ conj f(-w̄)`: it is `-conj f'(-w̄)`. -/
theorem deriv_conj_neg_conj (f : ℂ → ℂ) (w : ℂ) :
    deriv (fun w' => conj (f (-conj w'))) w = -conj (deriv f (-conj w)) := by
  have h1 := congrFun (deriv_conj_conj (f := fun v => f (-v))) w
  simp only [Function.comp_apply] at h1
  have h2 : deriv (fun v => f (-v)) (conj w) = -deriv f (-conj w) := deriv_comp_neg f (conj w)
  rw [h2, map_neg] at h1
  exact h1

/-- **The transformation `φ ↦ conj φ(-ζ̄, -θ̄; z̄)` preserves equation (11.4)** for a real even
profile (the end of the proof of Lemma 11.2): both sides change sign. -/
theorem conjPhi_eq_11_4 {φ : ℂ × ℂ × ℂ → ℂ} {g : TrigPoly} {ζ θ z : ℂ}
    (h : deriv (fun θ' => φ (-conj ζ, θ', conj z)) (-conj θ)
        + deriv (fun ζ' => φ (ζ', -conj θ, conj z)) (-conj ζ)
      = deriv (fun ζ' => ζ' ^ 2 * φ (ζ', -conj θ, conj z) ^ 2 / 8) (-conj ζ)
        + 4 * conj z * g.evalC (-conj θ) / (-conj ζ) ^ 3) :
    deriv (fun θ' => conjPhi φ ζ θ' z) θ + deriv (fun ζ' => conjPhi φ ζ' θ z) ζ
      = deriv (fun ζ' => ζ' ^ 2 * conjPhi φ ζ' θ z ^ 2 / 8) ζ + 4 * z * g.evalC θ / ζ ^ 3 := by
  have h1 : deriv (fun θ' => conjPhi φ ζ θ' z) θ
      = -conj (deriv (fun θ' => φ (-conj ζ, θ', conj z)) (-conj θ)) :=
    deriv_conj_neg_conj (fun θ' => φ (-conj ζ, θ', conj z)) θ
  have h2 : deriv (fun ζ' => conjPhi φ ζ' θ z) ζ
      = -conj (deriv (fun ζ' => φ (ζ', -conj θ, conj z)) (-conj ζ)) :=
    deriv_conj_neg_conj (fun ζ' => φ (ζ', -conj θ, conj z)) ζ
  have h3 : deriv (fun ζ' => ζ' ^ 2 * conjPhi φ ζ' θ z ^ 2 / 8) ζ
      = -conj (deriv (fun ζ' => ζ' ^ 2 * φ (ζ', -conj θ, conj z) ^ 2 / 8) (-conj ζ)) := by
    rw [← deriv_conj_neg_conj]
    congr 1
    funext w
    unfold conjPhi
    simp only [map_div₀, map_mul, map_pow, map_neg, Complex.conj_conj, map_ofNat]
    ring
  have h4 := congrArg conj h
  have h5 : conj (4 * conj z * g.evalC (-conj θ) / (-conj ζ) ^ 3)
      = -(4 * z * g.evalC θ / ζ ^ 3) := by
    rw [evalC_neg]
    simp only [map_div₀, map_mul, map_pow, map_neg, Complex.conj_conj, map_ofNat, evalC_conj]
    ring
  rw [map_add, map_add, h5] at h4
  rw [h1, h2, h3]
  linear_combination -h4

/-! ## The function `𝓙` through `φ^u`, `φ^s` -/

/-- For small `h` the conjugate family `conj T_h(ū, θ̄; z̄)` has the same `∂_u T` at `u = ia + hζ`
as the solution of (E1) itself. -/
theorem eventually_deriv_conjT {g : TrigPoly} (hg : g.MeanZero)
    {R₀ σ κ₁ C_E h₁ κ β₀ β₂ : ℝ} (Ha : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ fun h => TSol g h)
    {ζ θ z : ℂ} (hζ : ζ ∈ sectorU κ β₀ β₂) (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, deriv (fun u => conjT (TSol g h) u θ z) (I * (aSing : ℂ) + h * ζ)
      = deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * ζ) := by
  have hR₀ : 0 < R₀ := pos_of_mem_ball hz
  obtain ⟨h₂, hh₂, hsm⟩ := exists_small_unique g σ hR₀ Ha.hκ₁ Ha.hCE
  obtain ⟨r, M, hr, -, -, -, -, hev⟩ := Ha.inner_local hζ hθ hz
  have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h < h₂ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh₂)
  filter_upwards [hev, hev2] with h hh hlt2
  obtain ⟨hh0, hlt, hall⟩ := hh
  obtain ⟨-, hu, -⟩ := hall ζ (mem_ball_self hr) θ (mem_ball_self hr) z (mem_ball_self hr)
  obtain ⟨h1, h2, h3, h4⟩ := hsm h hh0 hlt2
  have hT := Ha.sol h hh0 hlt
  exact deriv_unique hg (e1Sol_conjT hT) hT one_pos one_lt_two hh0 h1 h2 Ha.hCE h3 h4
    (mem_ball_zero_iff.mp hz).le hθ (Or.inr hu)

/-- **`𝓙(x, θ; z) = (φ^u - φ^s)(-ix, θ; z)`** for `x > κ`, with `φ^u` the limit of
`h² ψ₀² E^u(ia + hζ)` and `φ^s(ζ, θ; z) = conj φ^u(-ζ̄, -θ̄; z̄)`. -/
theorem Jlim_eq {g : TrigPoly} (hg : g.MeanZero) {R₀ σ κ₁ C_E h₁ κ β₀ β₂ : ℝ}
    (Ha : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ fun h => TSol g h) {x : ℝ} (hx : κ < x)
    {θ z : ℂ} (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) :
    Jlim g x θ z = phiLim (fun h => TSol g h) (-(I * x), θ, z)
      - conjPhi (phiLim fun h => TSol g h) (-(I * x)) θ z := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have hx1 : κ₁ < x := lt_of_le_of_lt Ha.hκ hx
  have hx0 : 0 < x := Ha.hκ₁.trans hx1
  have hh₁ := Ha.hh₁
  have hθ' := neg_conj_mem_strip hθ
  have hz' := conj_mem_ball hz
  have h1 := (Ha.tendsto_phi (neg_I_mul_mem_sectorU hx) hθ hz).2
  have h2 : Tendsto (fun h : ℝ => (h : ℂ) ^ 2
      * deriv (fun u => conjT (TSol g h) u (-conj θ) (conj z)) (I * (aSing : ℂ) + h * -(I * x)))
      (𝓝[>] 0) (𝓝 (-4 / (-(I * (x : ℂ))) ^ 2
        + phiLim (fun h => TSol g h) (-(I * x), -conj θ, conj z))) := by
    refine (Ha.tendsto_phi (neg_I_mul_mem_sectorU hx) hθ' hz').2.congr' ?_
    filter_upwards [eventually_deriv_conjT hg Ha (neg_I_mul_mem_sectorU hx) hθ' hz'] with h hh
    rw [hh]
  have h3 := (Complex.continuous_conj.tendsto _).comp h2
  have hlim := h1.sub h3
  have hz1 : ‖z‖ < R₀ + 1 := by
    rw [mem_ball_zero_iff] at hz
    linarith
  have e1 : -4 / (-(I * (x : ℂ))) ^ 2 + phiLim (fun h => TSol g h) (-(I * x), θ, z)
      - conj (-4 / (-(I * (x : ℂ))) ^ 2
        + phiLim (fun h => TSol g h) (-(I * x), -conj θ, conj z))
      = phiLim (fun h => TSol g h) (-(I * x), θ, z)
        - conjPhi (phiLim fun h => TSol g h) (-(I * x)) θ z := by
    have e2 : -conj (-(I * (x : ℂ))) = -(I * x) := by simp
    have e3 : conj (-4 / (-(I * (x : ℂ))) ^ 2) = -4 / (-(I * (x : ℂ))) ^ 2 := by
      simp only [map_div₀, map_pow, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      ring
    unfold conjPhi
    rw [e2, map_add, e3]
    ring
  rw [e1] at hlim
  refine Tendsto.limUnder_eq (hlim.congr' ?_)
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₁ (aSing / x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  have hxh : x * h < aSing := by
    have h4 := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hx0] at h4
    linarith
  rw [scaled_partU_DS_eq (Ha.sol h hh (hlt.trans_le (min_le_left _ _))) two_pos hh hz1 hx1 hxh hθ,
    map_neg]
  rfl

/-- **Formula (8.6), given (E2)**: with `Φ` the limit (3.11) of `h² ∂_u T^u(ia + hζ, θ; z)`,
`𝓙(x, θ; z) = Φ(-ix, θ; z) - conj Φ(-ix, -θ̄; z̄)` for `x > κ₆`, `|Im θ| < σ`, `|z| < R₀`. -/
theorem formula_8_6 (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {σ : ℝ} (hσ : 0 < σ) {β₀ β₂ : ℝ} (hβ₀ : 0 < β₀ ∧ β₀ < π / 4)
    (hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2) :
    ∃ (κ₆ : ℝ) (Φ : ℂ → ℂ → ℂ → ℂ), 0 < κ₆ ∧
      (∀ ζ ∈ sectorU κ₆ β₀ β₂, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        Tendsto (fun h : ℝ => (h : ℂ) ^ 2
          * deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0) (𝓝 (Φ ζ θ z))) ∧
      ∀ x : ℝ, κ₆ < x → ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        Jlim g x θ z = Φ (-(I * x)) θ z - conj (Φ (-(I * x)) (-conj θ) (conj z)) := by
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  have hκ₁0 : 0 < κ₁ := by linarith
  obtain ⟨κ, hκ, hF⟩ := exists_innerFam hE2 hg hR₀ hκ₁0 hh₁ hCE.le (T := fun h => TSol g h)
    hsol hβ₀ hβ₂
  have Ha := hF κ le_rfl
  refine ⟨κ, fun ζ θ z => -4 / ζ ^ 2 + phiLim (fun h => TSol g h) (ζ, θ, z),
    lt_of_lt_of_le hκ₁0 hκ, fun ζ hζ θ hθ z hz => (Ha.tendsto_phi hζ hθ hz).2, ?_⟩
  intro x hx θ hθ z hz
  have e2 : -conj (-(I * (x : ℂ))) = -(I * x) := by simp
  have e3 : conj (-4 / (-(I * (x : ℂ))) ^ 2) = -4 / (-(I * (x : ℂ))) ^ 2 := by
    simp only [map_div₀, map_pow, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  rw [Jlim_eq hg Ha hx hθ hz]
  unfold conjPhi
  rw [e2, map_add, e3]
  ring

/-- **The claim of Lemma 8.2, item 1**: the function `𝓙(x, ·; ·)` is analytic in `(θ, z)`, given
(E2). -/
theorem Jlim_analytic (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {σ : ℝ} (hσ : 0 < σ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, κ < x →
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Jlim g x p.1 p.2) (strip σ ×ˢ ball (0 : ℂ) R₀) := by
  have hπ := Real.pi_pos
  have hβ₀ : 0 < π / 8 ∧ π / 8 < π / 4 := ⟨by positivity, by linarith⟩
  have hβ₂ : π / 4 < 3 * π / 8 ∧ 3 * π / 8 < π / 2 := ⟨by linarith, by linarith⟩
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  have hκ₁0 : 0 < κ₁ := by linarith
  obtain ⟨κa, hκa, hFa⟩ := exists_innerFam hE2 hg hR₀ hκ₁0 hh₁ hCE.le (T := fun h => TSol g h)
    hsol hβ₀ hβ₂
  have Ha := hFa κa le_rfl
  refine ⟨κa, lt_of_lt_of_le hκ₁0 Ha.hκ, fun x hx => ?_⟩
  rintro ⟨θ, z⟩ ⟨hθ, hz⟩
  have hin : AnalyticAt ℂ (fun p : ℂ × ℂ => ((-(I * (x : ℂ)), p.1, p.2) : ℂ × ℂ × ℂ)) (θ, z) :=
    analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => phiLim (fun h => TSol g h) (-(I * x), p.1, p.2))
      (θ, z) :=
    AnalyticAt.comp (g := phiLim fun h => TSol g h)
      (f := fun p : ℂ × ℂ => ((-(I * (x : ℂ)), p.1, p.2) : ℂ × ℂ × ℂ)) (x := (θ, z))
      (Ha.analyticAt_phi (neg_I_mul_mem_sectorU hx) hθ hz) hin
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      conjPhi (phiLim fun h => TSol g h) (-(I * x)) p.1 p.2) (θ, z) :=
    AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ =>
        conjPhi (phiLim fun h => TSol g h) p.1 p.2.1 p.2.2)
      (f := fun p : ℂ × ℂ => ((-(I * (x : ℂ)), p.1, p.2) : ℂ × ℂ × ℂ)) (x := (θ, z))
      (conjPhi_analytic (fun ζ hζ θ hθ z hz => Ha.analyticAt_phi hζ hθ hz) _
        ⟨neg_I_mul_mem_sectorS hx, hθ, hz⟩) hin
  refine (h1.sub h2).congr ?_
  filter_upwards [((isOpen_strip σ).prod isOpen_ball).mem_nhds
    (⟨hθ, hz⟩ : ((θ, z) : ℂ × ℂ) ∈ strip σ ×ˢ ball (0 : ℂ) R₀)] with p hp
  exact (Jlim_eq hg Ha hx hp.1 hp.2).symm

/-! ## Hypothesis H1 -/

/-- **Hypothesis H1 from (E2)**: for a real even trigonometric polynomial `g` with zero
mean and every `R₀ > 0` the functions `φ^u`, `φ^s` and the first Stokes constant `χ[zg]` of the
solution of (E1) have all the properties collected in `H1`. Here `-4/ζ² + φ^u` is the limit (3.11)
(formula (11.2)) and `φ^s(ζ, θ; z) = conj φ^u(-ζ̄, -θ̄; z̄)`, as in Section 11.1. -/
theorem exists_H1 (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ H : H1 fun θ => g.evalC θ, H.R₀ = R₀ ∧ H.χ = chiStokes g ∧
      (∀ ζ ∈ sectorU H.κ H.β₀ H.β₂, ∀ θ ∈ strip H.σ, ∀ z ∈ ball (0 : ℂ) R₀,
        Tendsto (fun h : ℝ => (h : ℂ) ^ 2
          * deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
          (𝓝 (-4 / ζ ^ 2 + H.φu ζ θ z))) ∧
      ∀ ζ θ z : ℂ, H.φs ζ θ z = conj (H.φu (-conj ζ) (-conj θ) (conj z)) := by
  have hπ := Real.pi_pos
  have hβ₀ : 0 < π / 8 ∧ π / 8 < π / 4 := ⟨by positivity, by linarith⟩
  have hβ₂ : π / 4 < 3 * π / 8 ∧ 3 * π / 8 < π / 2 := ⟨by linarith, by linarith⟩
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  have hκ₁0 : 0 < κ₁ := by linarith
  obtain ⟨κa, hκa, hFa⟩ := exists_innerFam hE2 hg hR₀ hκ₁0 hh₁ hCE.le (T := fun h => TSol g h)
    hsol hβ₀ hβ₂
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = κa := ⟨_, rfl⟩
  have Ha := hFa κ hκ.ge
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₁0 Ha.hκ
  obtain ⟨κ₆, C₈, -, -, hJ⟩ := norm_Jlim_le hE2 hR₀ hg one_pos (ρ := 1 / 4) (ς := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num)
  have hreal : ∀ θ : ℝ, (θ : ℂ) ∈ strip 1 := fun θ => by
    change |((θ : ℂ)).im| < 1
    simp
  have hreal' : ∀ θ : ℝ, -conj (θ : ℂ) ∈ strip 1 := fun θ => neg_conj_mem_strip (hreal θ)
  have hconjz : ∀ z ∈ ball (0 : ℂ) R₀, conj z ∈ ball (0 : ℂ) R₀ := fun z hz => conj_mem_ball hz
  refine ⟨{
    R₀ := R₀
    σ := 1
    κ := κ
    β₀ := π / 8
    β₂ := 3 * π / 8
    C₀ := 4 * C_E / π ^ 3
    C₈ := C₈
    x₈ := max (κ + 1) κ₆
    hR₀ := hR₀
    hσ := one_pos
    hκ := hκ0
    hβ₀ := hβ₀
    hβ₂ := hβ₂
    hx₈ := lt_of_lt_of_le (lt_add_one κ) (le_max_left _ _)
    φu := fun ζ θ z => phiLim (fun h => TSol g h) (ζ, θ, z)
    φs := conjPhi (phiLim fun h => TSol g h)
    χ := chiStokes g
    analytic_u := ?_
    analytic_s := conjPhi_analytic fun ζ hζ θ hθ z hz => Ha.analyticAt_phi hζ hθ hz
    periodic_u := ?_
    periodic_s := ?_
    bound_u := fun ζ hζ θ z hz => Ha.norm_phi_le hζ (hreal θ) hz
    bound_s := ?_
    eq_u := fun ζ hζ θ z hz => Ha.eq_11_4 hζ (hreal θ) hz
    eq_s := fun ζ hζ θ z hz => conjPhi_eq_11_4 (Ha.eq_11_4 hζ (hreal' θ) (hconjz z hz))
    stokes_bound := ?_
    χ_diff := (chiStokes_entire hE2 hg).differentiableOn
    stokes_limit := ?_ }, rfl, rfl, fun ζ hζ θ hθ z hz => (Ha.tendsto_phi hζ hθ hz).2,
    fun ζ θ z => rfl⟩
  · rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    exact Ha.analyticAt_phi hζ hθ hz
  · intro ζ hζ θ z hz
    have h1 := Ha.periodic_phi hζ (hreal θ) hz
    push_cast
    exact h1
  · intro ζ hζ θ z hz
    have h1 : -conj (((θ + 2 * π : ℝ)) : ℂ) ∈ strip 1 := hreal' _
    have h2 := Ha.periodic_phi hζ h1 (hconjz z hz)
    have e : -conj (((θ + 2 * π : ℝ)) : ℂ) + 2 * π = -conj (θ : ℂ) := by
      rw [Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      ring
    rw [e] at h2
    unfold conjPhi
    rw [h2]
  · intro ζ hζ θ z hz
    unfold conjPhi
    rw [Complex.norm_conj]
    have h1 := Ha.norm_phi_le hζ (hreal' θ) (hconjz z hz)
    rwa [Complex.norm_conj, norm_neg, Complex.norm_conj] at h1
  · intro x hx θ z hz
    have h1 : κ < x := by linarith [(le_max_left (κ + 1) κ₆).trans hx]
    rw [← Jlim_eq hg Ha h1 (hreal θ) hz]
    exact hJ x ((le_max_right _ _).trans hx) z hz θ (by
      rw [Complex.ofReal_im, abs_zero]
      norm_num)
  · intro z hz
    refine (chiStokes_spec hE2 hg z).1.congr' ?_
    filter_upwards [eventually_gt_atTop κ] with x hx
    congr 1
    unfold fcoeff mode
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have e : -(I * ((1 : ℤ) : ℂ) * (θ : ℂ)) = -(((1 : ℤ) : ℂ) * (θ : ℂ) * I) := by ring
    simp only
    rw [Jlim_eq hg Ha hx (hreal θ) hz, mul_comm, e]

/-! ## Proposition 11.1 for the first Stokes constant of the solution of (E1) -/

/-- The profile `M + t p`. -/
def _root_.Separatrix.Borel.TrigPoly.line (M p : TrigPoly) (t : ℝ) : TrigPoly where
  coeff n := M.coeff n + t * p.coeff n
  deg := max M.deg p.deg
  coeff_neg n := by rw [M.coeff_neg, p.coeff_neg]
  coeff_eq_zero n hn := by
    have h1 : (M.deg : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) hn
    have h2 : (p.deg : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) hn
    rw [M.coeff_eq_zero n h1, p.coeff_eq_zero n h2, mul_zero, add_zero]

/-- The sum defining `evalC` may be taken over any larger range. -/
theorem evalC_eq_sum_of_le (M : TrigPoly) {N : ℕ} (hN : M.deg ≤ N) (θ : ℂ) :
    M.evalC θ = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (M.coeff n : ℂ) * cexp (n * θ * I) := by
  unfold TrigPoly.evalC
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hn => ?_
  have h1 : (M.deg : ℤ) < |n| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · exact lt_of_lt_of_le (by omega) (neg_le_abs n)
    · exact lt_of_lt_of_le hn (le_abs_self n)
  rw [M.coeff_eq_zero n h1, Complex.ofReal_zero, zero_mul]

theorem evalC_line (M p : TrigPoly) (t : ℝ) (θ : ℂ) :
    (M.line p t).evalC θ = M.evalC θ + t * p.evalC θ := by
  rw [evalC_eq_sum_of_le M (le_max_left M.deg p.deg), evalC_eq_sum_of_le p
    (le_max_right M.deg p.deg), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ((M.coeff n + t * p.coeff n : ℝ) : ℂ) * _ = _
  push_cast
  ring

theorem meanZero_line {M p : TrigPoly} (hM : M.MeanZero) (hp : p.MeanZero) (t : ℝ) :
    (M.line p t).MeanZero := by
  change M.coeff 0 + t * p.coeff 0 = 0
  rw [hM, hp, mul_zero, add_zero]

/-- Hypothesis H1 for all the profiles `M + t p`, given (E2), with `R₀ = 1`, `χ = χ[z(M + tp)]`, and
with the functions `φ^u`, `φ^s` of Lemma 11.2: `φ^u` is the limit (11.2) for the solution of (E1),
and `φ^s(ζ, θ; z) = conj φ^u(-ζ̄, -θ̄; z̄)`. -/
theorem exists_H1_line_lim (hE2 : E2Statement) {M p : TrigPoly} (hM : M.MeanZero)
    (hp : p.MeanZero) :
    ∃ H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ),
      ∀ t : ℝ, (H t).R₀ = 1 ∧ (H t).χ = chiStokes (M.line p t) ∧
        (∀ ζ ∈ sectorU (H t).κ (H t).β₀ (H t).β₂, ∀ θ ∈ strip (H t).σ, ∀ z ∈ ball (0 : ℂ) 1,
          Tendsto (fun h : ℝ => (h : ℂ) ^ 2
            * deriv (fun u => TSol (M.line p t) h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
            (𝓝 (-4 / ζ ^ 2 + (H t).φu ζ θ z))) ∧
        ∀ ζ θ z : ℂ, (H t).φs ζ θ z = conj ((H t).φu (-conj ζ) (-conj θ) (conj z)) := by
  have h1 : ∀ t : ℝ, ∃ H : H1 (fun θ => M.evalC θ + t * p.evalC θ),
      H.R₀ = 1 ∧ H.χ = chiStokes (M.line p t) ∧
        (∀ ζ ∈ sectorU H.κ H.β₀ H.β₂, ∀ θ ∈ strip H.σ, ∀ z ∈ ball (0 : ℂ) 1,
          Tendsto (fun h : ℝ => (h : ℂ) ^ 2
            * deriv (fun u => TSol (M.line p t) h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
            (𝓝 (-4 / ζ ^ 2 + H.φu ζ θ z))) ∧
        ∀ ζ θ z : ℂ, H.φs ζ θ z = conj (H.φu (-conj ζ) (-conj θ) (conj z)) := by
    intro t
    have h4 := exists_H1 hE2 (meanZero_line hM hp t) one_pos
    have e : (fun θ => (M.line p t).evalC θ) = fun θ => M.evalC θ + t * p.evalC θ :=
      funext fun θ => evalC_line M p t θ
    rwa [e] at h4
  exact ⟨fun t => (h1 t).choose, fun t => (h1 t).choose_spec⟩

/-- Hypothesis H1 for all the profiles `M + t p`, given (E2), with `R₀ = 1` and
`χ = χ[z(M + tp)]`. -/
theorem exists_H1_line (hE2 : E2Statement) {M p : TrigPoly} (hM : M.MeanZero) (hp : p.MeanZero) :
    ∃ H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ),
      ∀ t : ℝ, (H t).R₀ = 1 ∧ (H t).χ = chiStokes (M.line p t) := by
  obtain ⟨H, hH⟩ := exists_H1_line_lim hE2 hM hp
  exact ⟨H, fun t => ⟨(hH t).1, (hH t).2.1⟩⟩

open scoped Nat in
/-- The Taylor coefficient computed on a circle is `f^{(j)}(0)/j!`. -/
theorem coeffZ_eq_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r)
    (j : ℕ) : coeffZ r j f = iteratedDeriv j f 0 / (j ! : ℂ) := by
  have h := circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    hr j Set.countable_empty hf.continuous.continuousOn (c := (0 : ℂ)) fun z _ => hf z
  have h2 : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h3 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  unfold coeffZ
  have e : (fun z : ℂ => (z ^ (j + 1))⁻¹ * f z) = fun z => (1 / (z - 0) ^ (j + 1)) • f z := by
    funext z
    rw [sub_zero, one_div, smul_eq_mul]
  rw [e, h, smul_eq_mul]
  field_simp

open scoped Nat in
/-- **Proposition 11.1 for the first Stokes constant of the solution of (E1), given (E2)**
(formula (11.1)): for `M` with zero mean whose frequencies are multiples of some `N ≥ 2` and `p`
with zero mean the map `t ↦ [z^{k+1}] χ[z(M + t p)]` is a polynomial of degree at most `k + 1`
whose coefficient of `t` is `4π Σ_m p̂_m Ê^{[1-m]}_{(k)}(1)`. -/
theorem prop_11_1_chiStokes (hE2 : E2Statement) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.Gap) (hp0 : p.MeanZero) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k + 1 ∧
      (∀ t : ℝ, iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ)
        = P.eval (t : ℂ)) ∧
      P.coeff 1 = 4 * π * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff m : ℂ) * EhatC M k (1 - m) 1 := by
  obtain ⟨H, hH⟩ := exists_H1_line hE2 hM0 hp0
  obtain ⟨P, hdeg, hval, h1⟩ := prop_11_1 H hM0 hM hp0 k
  refine ⟨P, hdeg, fun t => ?_, h1⟩
  rw [← hval t, (hH t).2]
  exact (coeffZ_eq_iteratedDeriv (chiStokes_entire hE2 (meanZero_line hM0 hp0 t)) (H t).rc_pos
    (k + 1)).symm

open scoped Nat in
/-- **Theorem 4, item (2), formula (1.18), for the first Stokes constant of the solution of (E1),
given (E2)**: for `M` with zero mean and period `π` and `p` with odd harmonics the map
`t ↦ [z^{k+1}] χ[z(M + t p)]` is a polynomial of degree at most `k + 1` whose coefficient of `t` is
the coefficient of `μ^k` in the series (1.12) of Definition 1.1. -/
theorem theorem_4_item_2_chiStokes (hE2 : E2Statement) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (hp : p.OddHarmonics) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k + 1 ∧
      (∀ t : ℝ, iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ)
        = P.eval (t : ℂ)) ∧
      P.coeff 1 = 4 * π * (Gterm M p k : ℂ) := by
  obtain ⟨P, hdeg, hval, h1⟩ := prop_11_1_chiStokes hE2 hM0 hM.gap (OddHarmonics.meanZero hp) k
  exact ⟨P, hdeg, hval, by rw [h1, Gterm_eq_EhatC hM hp k]⟩

end Separatrix.Dynamics
