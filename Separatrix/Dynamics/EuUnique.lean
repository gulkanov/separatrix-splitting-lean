module

public import Separatrix.Dynamics.E2Limit

/-!
# Uniqueness of the function `E^u`, the symmetry (8.5), and statement (E2) for one solution

The properties of (E1) (`E1Sol`) determine `∂_u T^u`, that is, the function
`E^u` of (3.6), uniquely. The proof is that of the paper (Section 9, "Comparison with (I)"): by
item 4 of Lemma 5.2 (formula (5.7)) near `Re u = -∞` the function `E^u` is expressed through the
local manifold of Lemma 4.1, which does not depend on the solution, and `D^loc ∪ D^out` is
connected if `ϱ₁ < ϱ₂`.

* `isPreconnected_D`: `D^loc ∪ D^out` is connected for `ϱ₁ < ϱ₂`.
* `E1Sol.mono`: the constants `κ₁`, `C_E` of (E1) may be increased.
* `Eu_unique`: **two solutions with the properties of (E1) have the same `E^u`** (for small `h`).
* `Eu_TSol_conj`: **the symmetry (8.5)**, `conj E^u(ū, θ̄; z̄) = E^u(u, θ; z)`.
* `E2TSol`, `E2Statement_iff`: statement (E2), formulated for all families with the properties of
  (E1), is equivalent to the same statement for the one solution `TSol`. In particular, the
  quantifier over families leaves no hidden freedom.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-! ## The domain -/

theorem convex_Dout (ϱ₂ κ h : ℝ) : Convex ℝ (Dout ϱ₂ κ h) := by
  have h1 : Convex ℝ {w : ℂ | w.im + w.re < aSing - κ * h} :=
    convex_halfSpace_lt (f := fun w : ℂ => w.im + w.re)
      ⟨fun x y => by simp only [Complex.add_im, Complex.add_re]; ring, fun c x => by
        simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, smul_eq_mul]
        ring⟩ _
  have h2 : Convex ℝ {w : ℂ | -w.im + w.re < aSing - κ * h} :=
    convex_halfSpace_lt (f := fun w : ℂ => -w.im + w.re)
      ⟨fun x y => by simp only [Complex.add_im, Complex.add_re]; ring, fun c x => by
        simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, smul_eq_mul]
        ring⟩ _
  have h3 : Dout ϱ₂ κ h = ({w : ℂ | w.im + w.re < aSing - κ * h}
      ∩ {w : ℂ | -w.im + w.re < aSing - κ * h}) ∩ {w : ℂ | -ϱ₂ < w.re} := by
    ext w
    simp only [Dout, Set.mem_ofPred_eq, Set.mem_inter_iff, abs_lt]
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      exact ⟨⟨by linarith, by linarith⟩, h6⟩
    · rintro ⟨⟨h4, h5⟩, h6⟩
      exact ⟨⟨by linarith, by linarith⟩, h6⟩
  rw [h3]
  exact (h1.inter h2).inter (convex_halfSpace_re_gt _)

/-- **`D^loc ∪ D^out` is connected** if `ϱ₁ < ϱ₂` and `κ h < a + ϱ₁`. -/
theorem isPreconnected_D {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) (hκ : κ * h < aSing + ϱ₁) :
    IsPreconnected (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
  have hre : ((-(ϱ₁ + ϱ₂) / 2 : ℝ) : ℂ).re = -(ϱ₁ + ϱ₂) / 2 := Complex.ofReal_re _
  have him : ((-(ϱ₁ + ϱ₂) / 2 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  refine IsPreconnected.union ((-(ϱ₁ + ϱ₂) / 2 : ℝ) : ℂ) ?_ ?_
    (convex_halfSpace_re_lt (-ϱ₁)).isPreconnected (convex_Dout ϱ₂ κ h).isPreconnected
  · change ((-(ϱ₁ + ϱ₂) / 2 : ℝ) : ℂ).re < -ϱ₁
    rw [hre]
    linarith
  · refine ⟨?_, ?_⟩
    · rw [hre, him, abs_zero]
      linarith
    · rw [hre]
      linarith

theorem Dout_anti {ϱ₂ κ κ' h : ℝ} (hκ : κ ≤ κ') (hh : 0 ≤ h) : Dout ϱ₂ κ' h ⊆ Dout ϱ₂ κ h := by
  rintro u ⟨h1, h2⟩
  have h3 : κ * h ≤ κ' * h := mul_le_mul_of_nonneg_right hκ hh
  exact ⟨by linarith, h2⟩

/-- The constants `κ₁`, `C_E` in the properties of (E1) may be increased. -/
theorem E1Sol.mono {g : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h κ C : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T) (hκ : κ₁ ≤ κ) (hC : C_E ≤ C) (hh : 0 ≤ h) :
    E1Sol g R₀ σ ϱ₁ ϱ₂ κ C h T := by
  have hsub : Dloc ϱ₁ ∪ Dout ϱ₂ κ h ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h :=
    union_subset_union_right _ (Dout_anti hκ hh)
  refine ⟨hT.analytic.mono (prod_mono hsub subset_rfl),
    fun u hu => hT.periodic u (hsub hu), fun u hu => hT.hj u (hsub hu),
    fun u hu θ hθ z hz => (hT.bound_loc u hu θ hθ z hz).trans (by gcongr),
    fun u hu θ hθ z hz => (hT.bound_out u (Dout_anti hκ hh hu) θ hθ z hz).trans (by gcongr)⟩

/-- `|P_g(θ)| ≤ Σ_n e^{σ|n|} |g_n|` on the strip `|Im θ| < σ`. -/
theorem norm_primC_le (g : TrigPoly) {σ : ℝ} {θ : ℂ} (hθ : |θ.im| < σ) :
    ‖g.primC θ‖ ≤ gNorm g σ := by
  unfold TrigPoly.primC gNorm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  by_cases hn : n = 0
  · simp only [hn, ite_true, norm_zero]
    exact mul_nonneg (wtS_pos σ 0).le (abs_nonneg _)
  · simp only [hn, ite_false]
    have hn1 : 1 ≤ |(n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast h1
    have hw := norm_cexp_mode_le (k := n) hθ
    have hw' : Real.exp (|(n : ℝ)| * σ) = wtS σ n := by
      unfold wtS
      rw [mul_comm]
    rw [hw'] at hw
    have hdiv : ‖(g.coeff n : ℂ) / (n * I)‖ ≤ |g.coeff n| := by
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_intCast]
      exact div_le_self (abs_nonneg _) hn1
    rw [norm_mul, mul_comm (wtS σ n)]
    exact mul_le_mul hdiv hw (norm_nonneg _) (abs_nonneg _)

/-! ## Uniqueness -/

/-- **The function `E^u` is determined by the properties of (E1)**: two solutions with the same
constants, `0 < ϱ₁ < ϱ₂`, have the same `E^u` on `(D^loc ∪ D^out) × 𝕋_σ`, `|z| ≤ R₀`, provided
`C_E R₀ h ≤ 1/10` and `300 h R₀ G ≤ 1`, `G = Σ_n e^{σ|n|} |g_n|`. -/
theorem Eu_unique {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}
    {T T' : ℂ → ℂ → ℂ → ℂ} (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T)
    (hT' : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T') (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hh : 0 < h)
    (hκh : 0 ≤ κ₁ * h) (hκa : κ₁ * h ≤ aSing) (hCE : 0 ≤ C_E) (hhE : C_E * R₀ * h ≤ 1 / 10)
    (hhG : 300 * (h * R₀ * gNorm g σ) ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ R₀) {θ : ℂ} (hθ : θ ∈ strip σ)
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) : Eu T u θ z = Eu T' u θ z := by
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  -- near `Re u = -∞` both are given by formula (5.7)
  have hloc : ∀ w : ℂ, w.re ≤ -rho1' ϱ₁ (1 / 10) → Eu T w θ z = Eu T' w θ z := by
    intro w hw
    have h57 : ∀ S : ℂ → ℂ → ℂ → ℂ, E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h S → _ := fun S hS =>
      (lemma_5_2_item4 hg hS hϱ₁ hh hCE hhE (r := 1 / 10) (PB := gNorm g σ) (by norm_num)
        (by norm_num) (fun θ hθ => norm_primC_le g hθ) (by linarith) (by linarith) hz hθ hw).2
    have h1 := (h57 T hT).trans (h57 T' hT').symm
    have hwD : w ∈ Dloc ϱ₁ := by
      have h2 : ϱ₁ + 1 ≤ rho1' ϱ₁ (1 / 10) := (le_max_left _ _).trans (le_max_left _ _)
      change w.re < -ϱ₁
      linarith
    have hψ : psi0 w ≠ 0 := div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D (ϱ₂ := ϱ₂) hϱ₁.le hκh (Or.inl hwD))
    exact add_left_cancel (mul_left_cancel₀ hψ h1)
  -- the identity theorem
  have hslice : ∀ S : ℂ → ℂ → ℂ → ℂ, E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h S →
      AnalyticOnNhd ℂ (fun w => Eu S w θ z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) := by
    intro S hS
    have h1 : DifferentiableOn ℂ (fun w => Eu S w θ z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) := by
      have h2 := Eu_holo_joint hS hϱ₁.le hκh hz1
      exact h2.comp (f := fun w : ℂ => ((w, θ) : ℂ × ℂ))
        (Differentiable.differentiableOn (by fun_prop)) fun w hw => ⟨hw, hθ⟩
    exact h1.analyticOnNhd isOpen_D
  have hz₀re : ((-(rho1' ϱ₁ (1 / 10) + 1) : ℝ) : ℂ).re = -(rho1' ϱ₁ (1 / 10) + 1) :=
    Complex.ofReal_re _
  have hz₀ : ((-(rho1' ϱ₁ (1 / 10) + 1) : ℝ) : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have h2 : ϱ₁ + 1 ≤ rho1' ϱ₁ (1 / 10) := (le_max_left _ _).trans (le_max_left _ _)
    left
    change ((-(rho1' ϱ₁ (1 / 10) + 1) : ℝ) : ℂ).re < -ϱ₁
    rw [hz₀re]
    linarith
  have hev : (fun w => Eu T w θ z) =ᶠ[𝓝 ((-(rho1' ϱ₁ (1 / 10) + 1) : ℝ) : ℂ)]
      fun w => Eu T' w θ z := by
    have ho : IsOpen {w : ℂ | w.re < -rho1' ϱ₁ (1 / 10)} :=
      isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [ho.mem_nhds (by
      change ((-(rho1' ϱ₁ (1 / 10) + 1) : ℝ) : ℂ).re < -rho1' ϱ₁ (1 / 10)
      rw [hz₀re]
      linarith)] with w hw
    exact hloc w (le_of_lt hw)
  exact (hslice T hT).eqOn_of_preconnected_of_eventuallyEq (hslice T' hT')
    (isPreconnected_D hϱ (by linarith)) hz₀ hev hu

/-- `∂_u T` is determined by the properties of (E1), under the conditions of `Eu_unique`. -/
theorem deriv_unique {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ}
    {T T' : ℂ → ℂ → ℂ → ℂ} (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T)
    (hT' : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T') (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hh : 0 < h)
    (hκh : 0 ≤ κ₁ * h) (hκa : κ₁ * h ≤ aSing) (hCE : 0 ≤ C_E) (hhE : C_E * R₀ * h ≤ 1 / 10)
    (hhG : 300 * (h * R₀ * gNorm g σ) ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ R₀) {θ : ℂ} (hθ : θ ∈ strip σ)
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) :
    deriv (fun u' => T u' θ z) u = deriv (fun u' => T' u' θ z) u := by
  have h1 := Eu_unique hg hT hT' hϱ₁ hϱ hh hκh hκa hCE hhE hhG hz hθ hu
  have hψ : psi0 u ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero two_ne_zero
    (cosh_ne_zero_of_D (ϱ₂ := ϱ₂) hϱ₁.le hκh hu))
  unfold Eu at h1
  exact (div_left_inj₀ hψ).mp (sub_left_inj.mp h1)

/-- For given constants the smallness conditions of `Eu_unique` hold for all small `h`. -/
theorem exists_small_unique (g : TrigPoly) (σ : ℝ) {R₀ κ C : ℝ} (hR₀ : 0 < R₀) (hκ : 0 < κ)
    (hC : 0 ≤ C) :
    ∃ h₂ : ℝ, 0 < h₂ ∧ ∀ h : ℝ, 0 < h → h < h₂ → 0 ≤ κ * h ∧ κ * h ≤ aSing ∧
      C * R₀ * h ≤ 1 / 10 ∧ 300 * (h * R₀ * gNorm g σ) ≤ 1 := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have hG : 0 ≤ gNorm g σ := gNorm_nonneg g σ
  refine ⟨min (aSing / κ) (min (1 / (10 * (C * R₀ + 1))) (1 / (300 * (R₀ * gNorm g σ + 1)))),
    by positivity, fun h hh hlt => ⟨by positivity, ?_, ?_, ?_⟩⟩
  · have h1 := (hlt.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ hκ] at h1
    linarith
  · have h1 := (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  · have h1 := (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ (by positivity)] at h1
    linarith

/-! ## The symmetry (8.5) -/

/-- **Formula (8.5)** for the solution of (E1): `conj E^u(ū, θ̄; z̄) = E^u(u, θ; z)`. -/
theorem Eu_TSol_conj {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero) {σ ϱ₁ ϱ₂ : ℝ}
    (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ κ₁ h₁ : ℝ, 1 ≤ κ₁ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ θ ∈ strip σ, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h,
        conj (Eu (TSol g h) (conj u) (conj θ) (conj z)) = Eu (TSol g h) u θ z := by
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  obtain ⟨h₂, hh₂, hsm⟩ := exists_small_unique g σ (κ := κ₁) (C := C_E) hR₀ (by linarith) hCE.le
  refine ⟨κ₁, min h₁ h₂, hκ₁, lt_min hh₁ hh₂, fun h hh hlt z hz θ hθ u hu => ?_⟩
  have hT := hsol h hh (hlt.trans_le (min_le_left _ _))
  obtain ⟨h1, h2, h3, h4⟩ := hsm h hh (hlt.trans_le (min_le_right _ _))
  rw [← Eu_conjT]
  exact Eu_unique hg (e1Sol_conjT hT) hT hϱ₁ hϱ hh h1 h2 hCE.le h3 h4 hz hθ hu

/-! ## Statement (E2) for one solution -/

/-- Statement (E2) for the solution `TSol` constructed in Appendix A: for `|z| < R₀`, `θ ∈ 𝕋_σ` and
`ζ` in the sector `S^u` the limit of `h² ∂_u TSol(ia + hζ, θ; z)` exists. -/
def E2TSol : Prop :=
  ∀ (R₀ : ℝ) (g : TrigPoly) (σ : ℝ), 0 < R₀ → g.MeanZero → 0 < σ →
    ∀ β₀ β₂ : ℝ, 0 < β₀ → β₀ < π / 4 → π / 4 < β₂ → β₂ < π / 2 →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ₆ β₀ β₂,
        ∃ L : ℂ, Tendsto
          (fun h : ℝ => (h : ℂ) ^ 2 * deriv (fun u => TSol g h u θ z) (I * aSing + h * ζ))
          (𝓝[>] 0) (𝓝 L)

/-- In the sector `S^u`: `Im ζ + Re ζ < -κ`. -/
theorem sectorU_sum_lt {κ β₀ β₂ : ℝ} (hβ₀ : 0 < β₀) (hβ₀' : β₀ < π / 4) (hβ₂ : π / 4 < β₂)
    (hβ₂' : β₂ < π / 2) {ζ : ℂ} (hζ : ζ ∈ sectorU κ β₀ β₂) : ζ.im + ζ.re < -κ := by
  have hπ := Real.pi_pos
  have h2 : 1 ≤ Real.tan β₂ := by
    rw [← Real.tan_pi_div_four]
    exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hβ₂' hβ₂).le
  have h0 : Real.tan β₀ ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hβ₀').le
  obtain ⟨h3, h4⟩ := hζ
  rcases le_or_gt 0 ζ.re with hre | hre
  · have h5 : 1 * ζ.re ≤ Real.tan β₂ * ζ.re := mul_le_mul_of_nonneg_right h2 hre
    linarith
  · have h5 : 1 * ζ.re ≤ Real.tan β₀ * ζ.re := mul_le_mul_of_nonpos_right h0 hre.le
    linarith

/-- For `Im ζ + Re ζ < -κ` the point `ia + hζ` lies in `D^out` for all small `h`. -/
theorem eventually_innPt_mem_Dout {κ ϱ₂ : ℝ} (hϱ₂ : 0 < ϱ₂) {ζ : ℂ}
    (hζ : ζ.im + ζ.re < -κ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, I * (aSing : ℂ) + h * ζ ∈ Dout ϱ₂ κ h := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min aSing ϱ₂ / (‖ζ‖ + 1) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  rw [lt_div_iff₀ (by positivity)] at hlt
  have hs : h * ‖ζ‖ < min aSing ϱ₂ := by linarith
  have hre : (I * (aSing : ℂ) + h * ζ).re = h * ζ.re := by simp
  have him : (I * (aSing : ℂ) + h * ζ).im = aSing + h * ζ.im := by simp
  have h2 : -(h * ‖ζ‖) ≤ h * ζ.im := by
    have h3 : -‖ζ‖ ≤ ζ.im := (abs_le.mp (Complex.abs_im_le_norm ζ)).1
    have := mul_le_mul_of_nonneg_left h3 hh.le
    linarith
  have h4 : -(h * ‖ζ‖) ≤ h * ζ.re := by
    have h3 : -‖ζ‖ ≤ ζ.re := (abs_le.mp (Complex.abs_re_le_norm ζ)).1
    have := mul_le_mul_of_nonneg_left h3 hh.le
    linarith
  refine ⟨?_, ?_⟩
  · rw [hre, him, abs_of_nonneg (by linarith [min_le_left aSing ϱ₂])]
    have h6 : h * (ζ.im + ζ.re) < h * -κ := mul_lt_mul_of_pos_left hζ hh
    linarith
  · rw [hre]
    linarith [min_le_right aSing ϱ₂]

/-- **Statement (E2) for all families is equivalent to (E2) for the solution `TSol`.** -/
theorem E2Statement_iff : E2Statement ↔ E2TSol := by
  constructor
  · intro hE2 R₀ g σ hR₀ hg hσ β₀ β₂ h1 h2 h3 h4
    obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, -, -, hsol⟩ :=
      E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨κ₆, hκ₆, hlim⟩ := hE2 R₀ g σ 1 2 κ₁ C_E h₁ (fun h => TSol g h) hR₀ hg one_pos
      one_lt_two (by linarith) hh₁ hsol β₀ β₂ h1 h2 h3 h4
    exact ⟨κ₆, by linarith, hlim⟩
  · intro hE2 R₀ g σ ϱ₁ ϱ₂ κ₁ C_E h₁ T hR₀ hg hϱ₁ hϱ hκ₁ hh₁ hT β₀ β₂ h1 h2 h3 h4
    rcases le_or_gt σ 0 with hσ | hσ
    · refine ⟨κ₁, le_rfl, fun z _ θ hθ => ?_⟩
      have h5 : |θ.im| < σ := hθ
      linarith [abs_nonneg θ.im]
    obtain ⟨κ₆, hκ₆, hlim⟩ := hE2 R₀ g σ hR₀ hg hσ β₀ β₂ h1 h2 h3 h4
    obtain ⟨κ₁', h₁', C_E', hκ₁', hh₁', hCE', -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
    obtain ⟨κ, hκ⟩ : ∃ x, x = max κ₁ κ₁' := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ x, x = max C_E C_E' := ⟨_, rfl⟩
    have hκ0 : 0 < κ := lt_of_lt_of_le hκ₁ (hκ ▸ le_max_left _ _)
    have hC0 : 0 ≤ C := hCE'.le.trans (hC ▸ le_max_right _ _)
    obtain ⟨h₂, hh₂, hsm⟩ := exists_small_unique g σ (κ := κ) (C := C) hR₀ hκ0 hC0
    refine ⟨max κ₆ κ, (hκ ▸ le_max_left _ _ : κ₁ ≤ κ).trans (le_max_right _ _),
      fun z hz θ hθ ζ hζ => ?_⟩
    have hζ₆ : ζ ∈ sectorU κ₆ β₀ β₂ :=
      ⟨by linarith [hζ.1, le_max_left κ₆ κ], by linarith [hζ.2, le_max_left κ₆ κ]⟩
    have hsum : ζ.im + ζ.re < -κ := by
      linarith [sectorU_sum_lt h1 h2 h3 h4 hζ, le_max_right κ₆ κ]
    obtain ⟨L, hL⟩ := hlim z hz θ hθ ζ hζ₆
    refine ⟨L, hL.congr' ?_⟩
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (min h₁ h₁') h₂ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hev, self_mem_nhdsWithin,
      eventually_innPt_mem_Dout (hϱ₁.trans hϱ) hsum] with h hlt hh hu
    have hh : 0 < h := hh
    have hlA := hlt.trans_le (min_le_left _ _)
    obtain ⟨h5, h6, h7, h8⟩ := hsm h hh (hlt.trans_le (min_le_right _ _))
    have hT1 := (hT h hh (hlA.trans_le (min_le_left _ _))).mono (κ := κ) (C := C)
      (hκ ▸ le_max_left _ _) (hC ▸ le_max_left _ _) hh.le
    have hT2 := (hsol h hh (hlA.trans_le (min_le_right _ _))).mono (κ := κ) (C := C)
      (hκ ▸ le_max_right _ _) (hC ▸ le_max_right _ _) hh.le
    rw [deriv_unique hg hT2 hT1 hϱ₁ hϱ hh h5 h6 hC0 h7 h8 (mem_ball_zero_iff.mp hz).le hθ
      (Or.inr hu)]

end Separatrix.Dynamics
