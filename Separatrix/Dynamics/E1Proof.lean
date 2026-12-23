module

public import Separatrix.Dynamics.AppendixAUnif

/-!
# Proposition (E1) (Proposition 3.1): the direct proof of Section A.7

The function `T(u, θ, z) = 4 tanh u + Σ_k T₁,k(u; z) e^{ikθ}` (`TSol`), built
from the solution of Lemma A.5 for all `z` at once (`AppendixAUnif.lean`), has all the properties
of `E1Sol`:

* `hj`: it solves (3.5) (`HJ_of_modes` with the bounds of `E1_uniform`, independent of `z`);
* `periodic`: `T_periodic`;
* `bound_loc`, `bound_out`: the estimates (3.9), from `E^u = Σ_k W_k e^{ikθ}/ψ₀²`,
  `|Σ_k W_k e^{ikθ}| ≤ m · 2 C_P h |z| ‖g‖_σ` and `E1_of_weight_bound`;
* `analytic`: `T` is bounded and holomorphic in each of `u`, `θ`, `z` separately (termwise, with
  the summable bound independent of `z`), hence analytic by Osgood's lemma
  (`E1_analytic_of_bounded`).

`E1_solution` states this for given constants; `E1_holds` proves `E1Statement` with `σ = ϱ₁ = 1`,
`κ₁ = max(1, K₀ (R₀ + 1) ‖g‖₁)`, `h₁ = 1/κ₁`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Laplace

/-- `∂_u T = ψ₀² + Σ_k W_k e^{ikθ}`, so `E^u = Σ_k W_k e^{ikθ}/ψ₀²`. -/
theorem TSol_hasDerivAt_u {g : Separatrix.Borel.TrigPoly} {h σ : ℝ} {U : Set ℂ} (hU : IsOpen U)
    {z : ℂ} {b : ℤ → ℝ} (hb : Summable fun k => b k * Real.exp (|(k : ℝ)| * σ))
    (hT : ∀ k, ∀ u ∈ U, HasDerivAt (T1Sol g h z k) (WSol g h z k u) u)
    (hmode : ∀ k, ∀ u ∈ U, WSol g h z k u + I * k / h * T1Sol g h z k u
      = z * g.coeff k * psi0 u ^ 2 / 2
        - (∑' l, WSol g h z l u * WSol g h z (k - l) u) / (2 * psi0 u ^ 2))
    (hTb : ∀ k, ∀ u ∈ U, ‖T1Sol g h z k u‖ ≤ b k) (hWb : ∀ k, ∀ u ∈ U, ‖WSol g h z k u‖ ≤ b k)
    {u θ : ℂ} (hu : u ∈ U) (hθ : |θ.im| < σ) (hc : Complex.cosh u ≠ 0) :
    HasDerivAt (fun u' => TSol g h u' θ z)
      (psi0 u ^ 2 + ∑' k, WSol g h z k u * cexp (k * θ * I)) u ∧
      HasDerivAt (fun θ' => TSol g h u θ' z)
        (∑' k, T1Sol g h z k u * (k * I * cexp (k * θ * I))) θ := by
  obtain ⟨hdu, hdθ, -⟩ := fourier_mode_assembly hU hb hT hmode hTb hWb hu hθ
  refine ⟨(hasDerivAt_T0 hc).add hdu, ?_⟩
  have := (hasDerivAt_const θ (4 * Complex.tanh u)).add hdθ
  rw [zero_add] at this
  exact this

/-- **(E1) for given constants**: there are `K₀, C_P, C₄`, depending only on `ϱ₁, ϱ₂, g`, such
that for `h > 0`, `κ ≥ 1`, `κh ≤ 1`, `σ > 0`, `R₀ > 0` and `κ ≥ K₀ (R₀ + 1) ‖g‖_σ` the function
`TSol g h` has the properties `E1Sol` with
`C_E = (2 + 1/sinh ϱ₁ + C₄) · 2 C_P ‖g‖_σ + 1`. -/
theorem E1_solution {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (g : Separatrix.Borel.TrigPoly)
    (hg : g.MeanZero) :
    ∃ K₀ CP C₄ : ℝ, 0 ≤ K₀ ∧ 0 ≤ CP ∧ 0 ≤ C₄ ∧ ∀ κ h σ R₀ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 →
      0 < σ → 0 < R₀ → K₀ * (R₀ + 1) * gNorm g σ ≤ κ →
      E1Sol g R₀ σ ϱ₁ ϱ₂ κ ((2 + 1 / Real.sinh ϱ₁ + C₄) * (2 * CP * gNorm g σ) + 1) h
        (TSol g h) := by
  obtain ⟨K₀, CP, hK₀, hCP, hU⟩ := E1_uniform hϱ1 hϱ g hg
  obtain ⟨C₄, hC₄, hE1⟩ := E1_of_weight_bound hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  refine ⟨K₀, CP, C₄, hK₀, hCP, hC₄, ?_⟩
  intro κ h σ R₀ hh hκ hκh1 hσ hR₀ hsmall
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hGs := gNorm_nonneg g σ
  obtain ⟨b, hb, hz, hholo⟩ := hU κ h σ (R₀ + 1) hh hκ hκh1 hσ (by linarith) hsmall
  have hcD : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Complex.cosh v ≠ 0 :=
    fun v hv => cosh_ne_zero_of_D hϱ1.le hκh.le hv
  -- the derivatives in `u` and `θ`
  have hder : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      HasDerivAt (fun u' => TSol g h u' θ z)
        (psi0 u ^ 2 + ∑' k, WSol g h z k u * cexp (k * θ * I)) u ∧
      HasDerivAt (fun θ' => TSol g h u θ' z)
        (∑' k, T1Sol g h z k u * (k * I * cexp (k * θ * I))) θ := by
    intro u hu θ hθ z hzb
    obtain ⟨hT, hmode, hTb, hWb, -⟩ := hz z hzb
    exact TSol_hasDerivAt_u isOpen_D hb hT hmode hTb hWb hu hθ (hcD u hu)
  -- `E^u = Σ_k W_k e^{ikθ}/ψ₀²` and the estimate of the numerator
  have hEu : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖Eu (TSol g h) u θ z‖ = ‖(∑' k, WSol g h z k u * cexp (k * θ * I)) / psi0 u ^ 2‖ ∧
      ‖∑' k, WSol g h z k u * cexp (k * θ * I)‖
        ≤ mWeight u * (2 * (CP * h * ‖z‖ * gNorm g σ)) := by
    intro u hu θ hθ z hzR
    have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hψ : psi0 u ≠ 0 := by
      rw [psi0]
      exact div_ne_zero two_ne_zero (hcD u hu)
    refine ⟨?_, (hz z hzb).2.2.2.2 u hu θ hθ⟩
    unfold Eu
    rw [(hder u hu θ hθ z hzb).1.deriv, add_div, div_self (pow_ne_zero 2 hψ)]
    congr 1
    ring
  -- the bound of `T`
  have hTbd : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
      ‖TSol g h u θ z‖ ≤ 4 * (C₃ / (κ * h)) + ∑' k, b k * Real.exp (|(k : ℝ)| * σ) := by
    intro u hu θ hθ z hzb
    obtain ⟨-, -, hTb, -, -⟩ := hz z hzb
    have h1 : ‖∑' k, T1Sol g h z k u * cexp (k * θ * I)‖
        ≤ ∑' k, b k * Real.exp (|(k : ℝ)| * σ) := by
      refine tsum_of_norm_bounded hb.hasSum fun k => ?_
      rw [norm_mul]
      exact mul_le_mul (hTb k u hu) (norm_cexp_mode_le hθ) (norm_nonneg _)
        ((norm_nonneg _).trans (hTb k u hu))
    have h2 := hm3 κ h hκh hκh1 u hu
    have h3 : ‖4 * Complex.tanh u‖ ≤ 4 * (C₃ / (κ * h)) := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    exact (norm_add_le _ _).trans (add_le_add h3 h1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- analyticity: Osgood's lemma
    refine E1_analytic_of_bounded hTbd
      (fun u hu θ hθ z hzb => (hder u hu θ hθ z hzb).1.differentiableAt)
      (fun u hu θ hθ z hzb => (hder u hu θ hθ z hzb).2.differentiableAt) ?_
    intro u hu θ hθ z hzb
    have hd : DifferentiableOn ℂ (fun z' => TSol g h u θ z') (ball (0 : ℂ) (R₀ + 1)) := by
      unfold TSol
      refine (differentiableOn_const _).add ?_
      refine differentiableOn_tsum_of_summable_norm hb
        (fun k => (hholo k u hu).mul_const _) isOpen_ball fun k z' hz' => ?_
      obtain ⟨-, -, hTb, -, -⟩ := hz z' hz'
      rw [norm_mul]
      exact mul_le_mul (hTb k u hu) (norm_cexp_mode_le hθ) (norm_nonneg _)
        ((norm_nonneg _).trans (hTb k u hu))
    exact hd.differentiableAt (isOpen_ball.mem_nhds hzb)
  · intro u _ θ _ z _
    exact T_periodic (T1Sol g h z) u θ z
  · intro u hu θ hθ z hzb
    obtain ⟨hT, hmode, hTb, hWb, -⟩ := hz z hzb
    exact HJ_of_modes (U := Dloc ϱ₁ ∪ Dout ϱ₂ κ h) isOpen_D hb hT hmode hTb hWb hcD hu hθ
  · intro u hu θ hθ z hzR
    have huD : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := Or.inl hu
    obtain ⟨he, hw⟩ := hEu u huD θ hθ z hzR
    have hloc := (hE1 κ h hκh.le _ u _ (by positivity) hw).1 hu
    rw [he]
    have hs : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ1
    calc _ ≤ (2 + 1 / Real.sinh ϱ₁) * (2 * (CP * h * ‖z‖ * gNorm g σ)) := hloc
      _ ≤ ((2 + 1 / Real.sinh ϱ₁ + C₄) * (2 * CP * gNorm g σ) + 1) * ‖z‖ * h := by
        have h1 : 0 ≤ ‖z‖ * h := by positivity
        have h2 : 0 ≤ C₄ * (2 * CP * gNorm g σ) * (‖z‖ * h) := by positivity
        nlinarith
  · intro u hu θ hθ z hzR
    have huD : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := Or.inr hu
    obtain ⟨he, hw⟩ := hEu u huD θ hθ z hzR
    have hout := (hE1 κ h hκh.le _ u _ (by positivity) hw).2 hu
    rw [he]
    have hs : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ1
    refine hout.trans ?_
    have hX : C₄ * (2 * (CP * h * ‖z‖ * gNorm g σ))
        ≤ ((2 + 1 / Real.sinh ϱ₁ + C₄) * (2 * CP * gNorm g σ) + 1) * ‖z‖ * h := by
      have h1 : 0 ≤ ‖z‖ * h := by positivity
      have h2 : 0 ≤ (2 + 1 / Real.sinh ϱ₁) * (2 * CP * gNorm g σ) * (‖z‖ * h) := by positivity
      nlinarith
    gcongr

/-- **Proposition (E1) holds** (`E1Statement`, Proposition 3.1 of the paper, by the direct proof
of Section A.7): with `σ = ϱ₁ = 1`, for every `ϱ₂ > 1` the constants
`κ₁ = max(1, K₀ (R₀ + 1) ‖g‖₁)`, `h₁ = 1/κ₁` and `C_E` of `E1_solution` work, and the solution is
`TSol g h`. -/
theorem E1_holds : E1Statement := by
  intro R₀ hR₀ g hg
  refine ⟨1, 1, one_pos, one_pos, fun ϱ₂ hϱ => ?_⟩
  obtain ⟨K₀, CP, C₄, hK₀, hCP, hC₄, hsol⟩ := E1_solution one_pos hϱ g hg
  have hGs := gNorm_nonneg g 1
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hκ₁ : 0 < max 1 (K₀ * (R₀ + 1) * gNorm g 1) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max 1 (K₀ * (R₀ + 1) * gNorm g 1), 1 / max 1 (K₀ * (R₀ + 1) * gNorm g 1),
    (2 + 1 / Real.sinh 1 + C₄) * (2 * CP * gNorm g 1) + 1, hκ₁, by positivity, by positivity,
    fun h hh hh₁ => ⟨TSol g h, hsol _ h 1 R₀ hh (le_max_left _ _) ?_ one_pos hR₀
      (le_max_right _ _)⟩⟩
  rw [lt_div_iff₀ hκ₁] at hh₁
  linarith

end Separatrix.Dynamics
