module

public import Separatrix.Dynamics.ProfileC
public import Separatrix.Dynamics.Prop86TSol
public import Separatrix.Dynamics.Lemma91Cor

/-!
# The solutions for the profiles `zM + rp`

Auxiliary results for Lemma 9.2, items 2 and 3.

* `cfam`: the Fourier coefficients `z M̂_k + r p̂_k`.
* `ZRFacts`: the properties of the solutions `TC (cfam M p z r) h` for `|z| < R₀ + 1`, `|r| < 1`
  and fixed `h`: holomorphy in each variable, boundedness, the Hamilton–Jacobi equation with the
  profile `zM + rp`, the bound of `∂_u T` on `D^loc`; `exists_zrFacts`: they hold for small `h`.
* `ZRFacts.analytic_ur`, `ZRFacts.analytic_zr`: analyticity in `(u, θ, r)` and, on the section
  `u = 0`, in `(θ, z, r)`.
* `Tr_transport`: **the linear equation for `T_r = ∂_r T|_{r = 0}`**,
  `(1 + E^u) ∂_u T_r + h^{-1} ∂_θ T_r = p(θ) ψ₀²/2`, `E^u` the function of (3.6) for the background
  `zM`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The Fourier coefficients `z M̂_k + r p̂_k` of the profile `zM + rp`. -/
def cfam (M p : TrigPoly) (z r : ℂ) (k : ℤ) : ℂ := z * M.coeff k + r * p.coeff k

theorem cfam_zero (M p : TrigPoly) (z : ℂ) : cfam M p z 0 = prof M z := by
  funext k
  unfold cfam prof
  rw [zero_mul, add_zero]

/-- The majorant `(R₀ + 1) |M̂_k| + |p̂_k|` of the coefficients for `|z| ≤ R₀ + 1`, `|r| ≤ 1`. -/
def sfam (M p : TrigPoly) (R₀ : ℝ) (k : ℤ) : ℝ := (R₀ + 1) * |M.coeff k| + |p.coeff k|

theorem norm_cfam_le (M p : TrigPoly) {R₀ : ℝ} {z r : ℂ} (hz : ‖z‖ ≤ R₀ + 1) (hr : ‖r‖ ≤ 1)
    (k : ℤ) : ‖cfam M p z r k‖ ≤ sfam M p R₀ k := by
  unfold cfam sfam
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right hz (abs_nonneg (M.coeff k))
  have h2 := mul_le_mul_of_nonneg_right hr (abs_nonneg (p.coeff k))
  linarith

theorem summable_wtS_coeff (g : TrigPoly) (σ : ℝ) : Summable fun k => wtS σ k * |g.coeff k| := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
  intro k hk
  rw [coeff_support g k hk]
  simp

theorem summable_sfam (M p : TrigPoly) (R₀ σ : ℝ) :
    Summable fun k => wtS σ k * sfam M p R₀ k := by
  refine (((summable_wtS_coeff M σ).mul_left (R₀ + 1)).add (summable_wtS_coeff p σ)).congr
    fun k => ?_
  unfold sfam
  ring

theorem summable_coeff_cexp (g : TrigPoly) (θ : ℂ) :
    Summable fun k : ℤ => (g.coeff k : ℂ) * cexp (k * θ * I) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
  intro k hk
  rw [coeff_support g k hk]
  simp

/-- `Σ_k (z M̂_k + r p̂_k) e^{ikθ} = z M(θ) + r p(θ)`. -/
theorem tsum_cfam (M p : TrigPoly) (z r θ : ℂ) :
    ∑' k, cfam M p z r k * cexp (k * θ * I) = z * M.evalC θ + r * p.evalC θ := by
  rw [evalC_eq_tsum, evalC_eq_tsum, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_coeff_cexp M θ).mul_left z).tsum_add ((summable_coeff_cexp p θ).mul_left r)]
  refine tsum_congr fun k => ?_
  unfold cfam
  ring

/-- **The properties of the solutions for the profiles `zM + rp`**, `|z| < R₀ + 1`, `|r| < 1`, for
one `h`. -/
structure ZRFacts (M p : TrigPoly) (R₀ σ ϱ₁ ϱ₂ κ₁ Cw h : ℝ) : Prop where
  du : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h,
    ∀ θ ∈ strip σ, DifferentiableAt ℂ (fun u' => TC (cfam M p z r) h u' θ) u
  dθ : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h,
    ∀ θ ∈ strip σ, DifferentiableAt ℂ (fun θ' => TC (cfam M p z r) h u θ') θ
  dz : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h,
    ∀ θ ∈ strip σ, DifferentiableAt ℂ (fun z' => TC (cfam M p z' r) h u θ) z
  dr : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h,
    ∀ θ ∈ strip σ, DifferentiableAt ℂ (fun r' => TC (cfam M p z r') h u θ) r
  bdd : ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1,
    ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ‖TC (cfam M p z r) h u θ‖ ≤ B
  hj : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h,
    ∀ θ ∈ strip σ, 1 / (h : ℂ) * deriv (fun θ' => TC (cfam M p z r) h u θ') θ
      + deriv (fun u' => TC (cfam M p z r) h u' θ) u ^ 2 / (2 * psi0 u ^ 2)
      - (1 + (z * M.evalC θ + r * p.evalC θ)) * psi0 u ^ 2 / 2 = 0
  loc : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ u ∈ Dloc ϱ₁, ∀ θ ∈ strip σ,
    ‖deriv (fun u' => TC (cfam M p z r) h u' θ) u‖ ≤ Cw * ‖psi0 u‖ ^ 2

/-- **The properties `ZRFacts` hold for small `h`**, with constants `κ₁`, `C_w` that do not depend
on `h`; moreover `κ₁ h ≤ 1/2`. -/
theorem exists_zrFacts {M p : TrigPoly} (hM : M.MeanZero) (hp : p.MeanZero) {R₀ σ ϱ₁ ϱ₂ : ℝ}
    (hR₀ : 0 < R₀) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ κ₁ h₁ Cw : ℝ, 1 ≤ κ₁ ∧ 0 < h₁ ∧ 0 ≤ Cw ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      κ₁ * h ≤ 1 / 2 ∧ ZRFacts M p R₀ σ ϱ₁ ϱ₂ κ₁ Cw h := by
  obtain ⟨K₀, CP, hK₀, hCP, hU⟩ := profileC_uniform hϱ₁ hϱ
  obtain ⟨C₄, hC₄, hE1⟩ := E1_of_weight_bound hϱ₁ hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ₁ hϱ
  have hs0 : ∀ k, 0 ≤ sfam M p R₀ k := fun k => by unfold sfam; positivity
  have hsum := summable_sfam M p R₀ σ
  have hN0 : 0 ≤ nrmS σ (sfam M p R₀) := nrmS_nonneg hs0
  have hsh : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ₁
  obtain ⟨κ₁, hκ₁⟩ : ∃ x, x = max 1 (K₀ * nrmS σ (sfam M p R₀)) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ₁ := hκ₁ ▸ le_max_left _ _
  have hκK : K₀ * nrmS σ (sfam M p R₀) ≤ κ₁ := hκ₁ ▸ le_max_right _ _
  have hκ0 : 0 < κ₁ := by linarith
  refine ⟨κ₁, 1 / (2 * κ₁),
    1 + (2 + 1 / Real.sinh ϱ₁) * (2 * (CP * 1 * nrmS σ (sfam M p R₀))), hκ1, by positivity,
    by positivity, fun h hh hlt => ?_⟩
  have hκh2 : κ₁ * h ≤ 1 / 2 := by
    have h1 := hlt.le
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hκh : 0 < κ₁ * h := mul_pos hκ0 hh
  have hh1 : h ≤ 1 := by
    have h1 : 1 * h ≤ κ₁ * h := mul_le_mul_of_nonneg_right hκ1 hh.le
    linarith
  refine ⟨hκh2, ?_⟩
  obtain ⟨b, hb, hone, hholo⟩ := hU κ₁ h σ hh hκ1 (by linarith) hσ (sfam M p R₀) hs0 hsum hκK
  have hcD : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, Complex.cosh v ≠ 0 :=
    fun v hv => cosh_ne_zero_of_D hϱ₁.le hκh.le hv
  have hc0 : ∀ z r : ℂ, cfam M p z r 0 = 0 := by
    intro z r
    have h1 : M.coeff 0 = 0 := hM
    have h2 : p.coeff 0 = 0 := hp
    unfold cfam
    rw [h1, h2]
    simp
  have hzle : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ‖z‖ ≤ R₀ + 1 := fun z hz =>
    (mem_ball_zero_iff.mp hz).le
  have hrle : ∀ r ∈ ball (0 : ℂ) 1, ‖r‖ ≤ 1 := fun r hr => (mem_ball_zero_iff.mp hr).le
  have hcs : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1, ∀ k,
      ‖cfam M p z r k‖ ≤ sfam M p R₀ k := fun z hz r hr k =>
    norm_cfam_le M p (hzle z hz) (hrle r hr) k
  have hprops : ∀ z ∈ ball (0 : ℂ) (R₀ + 1), ∀ r ∈ ball (0 : ℂ) 1,
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, _ := fun z hz r hr u hu θ hθ => by
    obtain ⟨hT, hmode, hTb, hWb, -⟩ := hone (cfam M p z r) (hc0 z r) (hcs z hz r hr)
    exact TC_props isOpen_D hb hT hmode hTb hWb hcD (hcs z hz r hr) hsum hu hθ
  have hTCd : ∀ (Z : Set ℂ), IsOpen Z → ∀ c : ℂ → ℤ → ℂ, (∀ ζ ∈ Z, c ζ 0 = 0) →
      (∀ ζ ∈ Z, ∀ k, ‖c ζ k‖ ≤ sfam M p R₀ k) → (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ,
        DifferentiableOn ℂ (fun ζ => TC (c ζ) h u θ) Z := by
    intro Z hZ c hc hcs' hcd u hu θ hθ
    unfold TC
    refine (differentiableOn_const _).add ?_
    refine differentiableOn_tsum_of_summable_norm hb
      (fun k => (hholo Z hZ c hc hcs' hcd k u hu).mul_const _) hZ fun k ζ hζ => ?_
    obtain ⟨-, -, hTb, -, -⟩ := hone (c ζ) (hc ζ hζ) (hcs' ζ hζ)
    rw [norm_mul]
    exact mul_le_mul (hTb k u hu) (norm_cexp_mode_le hθ) (norm_nonneg _)
      ((norm_nonneg _).trans (hTb k u hu))
  refine ⟨fun z hz r hr u hu θ hθ => (hprops z hz r hr u hu θ hθ).1.differentiableAt,
    fun z hz r hr u hu θ hθ => (hprops z hz r hr u hu θ hθ).2.1.differentiableAt,
    fun z hz r hr u hu θ hθ => ?_, fun z hz r hr u hu θ hθ => ?_, ?_,
    fun z hz r hr u hu θ hθ => ?_, fun z hz r hr u hu θ hθ => ?_⟩
  · refine (hTCd (ball 0 (R₀ + 1)) isOpen_ball (fun ζ => cfam M p ζ r) (fun ζ _ => hc0 ζ r)
      (fun ζ hζ => hcs ζ hζ r hr) (fun k => ?_) u hu θ hθ).differentiableAt
      (isOpen_ball.mem_nhds hz)
    unfold cfam
    exact (differentiableOn_id.mul_const _).add_const _
  · refine (hTCd (ball 0 1) isOpen_ball (fun ζ => cfam M p z ζ) (fun ζ _ => hc0 z ζ)
      (fun ζ hζ => hcs z hz ζ hζ) (fun k => ?_) u hu θ hθ).differentiableAt
      (isOpen_ball.mem_nhds hr)
    unfold cfam
    exact (differentiableOn_id.mul_const _).const_add _
  · refine ⟨4 * (C₃ / (κ₁ * h)) + ∑' k, b k * Real.exp (|(k : ℝ)| * σ), ?_⟩
    intro z hz r hr u hu θ hθ
    obtain ⟨-, -, hTb, -, -⟩ := hone (cfam M p z r) (hc0 z r) (hcs z hz r hr)
    have h1 : ‖∑' k, T1C (cfam M p z r) h k u * cexp (k * θ * I)‖
        ≤ ∑' k, b k * Real.exp (|(k : ℝ)| * σ) := by
      refine tsum_of_norm_bounded hb.hasSum fun k => ?_
      rw [norm_mul]
      exact mul_le_mul (hTb k u hu) (norm_cexp_mode_le hθ) (norm_nonneg _)
        ((norm_nonneg _).trans (hTb k u hu))
    have h2 := hm3 κ₁ h hκh (by linarith) u hu
    have h3 : ‖4 * Complex.tanh u‖ ≤ 4 * (C₃ / (κ₁ * h)) := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    exact (norm_add_le _ _).trans (add_le_add h3 h1)
  · obtain ⟨h1, h2, h3⟩ := hprops z hz r hr u hu θ hθ
    rw [h1.deriv, h2.deriv, ← tsum_cfam]
    exact h3
  · have huD : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := Or.inl hu
    obtain ⟨-, -, -, -, hw⟩ := hone (cfam M p z r) (hc0 z r) (hcs z hz r hr)
    have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero (hcD u huD)
    have hψn : 0 < ‖psi0 u‖ ^ 2 := by positivity
    rw [(hprops z hz r hr u huD θ hθ).1.deriv]
    have h1 := (hE1 κ₁ h hκh.le _ u _ (by positivity) (hw u huD θ hθ)).1 hu
    rw [norm_div, norm_pow, div_le_iff₀ hψn] at h1
    have h2 : 2 * (CP * h * nrmS σ (sfam M p R₀)) ≤ 2 * (CP * 1 * nrmS σ (sfam M p R₀)) := by
      gcongr
    calc ‖psi0 u ^ 2 + ∑' k, WC (cfam M p z r) h k u * cexp (k * θ * I)‖
        ≤ ‖psi0 u‖ ^ 2 + (2 + 1 / Real.sinh ϱ₁) * (2 * (CP * h * nrmS σ (sfam M p R₀)))
            * ‖psi0 u‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_pow]
          linarith
      _ ≤ ‖psi0 u‖ ^ 2 + (2 + 1 / Real.sinh ϱ₁) * (2 * (CP * 1 * nrmS σ (sfam M p R₀)))
            * ‖psi0 u‖ ^ 2 := by gcongr
      _ = _ := by ring

namespace ZRFacts

variable {M p : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ Cw h : ℝ}

/-- For fixed `z` the solution is analytic in `(u, θ, r)`. -/
theorem analytic_ur (H : ZRFacts M p R₀ σ ϱ₁ ϱ₂ κ₁ Cw h) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R₀ + 1)) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => TC (cfam M p z q.2.2) h q.1 q.2.1)
      ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) 1) := by
  obtain ⟨B, hB⟩ := H.bdd
  exact osgood3_of_bounded (isOpen_D.prod ((isOpen_strip σ).prod isOpen_ball)) (M := B)
    (fun q hq => hB z hz q.2.2 hq.2.2 q.1 hq.1 q.2.1 hq.2.1)
    (fun q hq => H.du z hz q.2.2 hq.2.2 q.1 hq.1 q.2.1 hq.2.1)
    (fun q hq => H.dθ z hz q.2.2 hq.2.2 q.1 hq.1 q.2.1 hq.2.1)
    (fun q hq => H.dr z hz q.2.2 hq.2.2 q.1 hq.1 q.2.1 hq.2.1)

/-- On a section `u = const` the solution is analytic in `(θ, z, r)`. -/
theorem analytic_zr (H : ZRFacts M p R₀ σ ϱ₁ ϱ₂ κ₁ Cw h) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => TC (cfam M p q.2.1 q.2.2) h u q.1)
      (strip σ ×ˢ ball (0 : ℂ) (R₀ + 1) ×ˢ ball (0 : ℂ) 1) := by
  obtain ⟨B, hB⟩ := H.bdd
  exact osgood3_of_bounded ((isOpen_strip σ).prod (isOpen_ball.prod isOpen_ball)) (M := B)
    (fun q hq => hB q.2.1 hq.2.1 q.2.2 hq.2.2 u hu q.1 hq.1)
    (fun q hq => H.dθ q.2.1 hq.2.1 q.2.2 hq.2.2 u hu q.1 hq.1)
    (fun q hq => H.dz q.2.1 hq.2.1 q.2.2 hq.2.2 u hu q.1 hq.1)
    (fun q hq => H.dr q.2.1 hq.2.1 q.2.2 hq.2.2 u hu q.1 hq.1)

end ZRFacts

/-- The solution for the profile `zM + rp` as a function of `(u, θ, r)`, for fixed `z`. -/
def Fzr (M p : TrigPoly) (h : ℝ) (z : ℂ) (q : ℂ × ℂ × ℂ) : ℂ :=
  TC (cfam M p z q.2.2) h q.1 q.2.1

/-- `T_r = ∂_r T`, the derivative in the amplitude of the weak part `p`. -/
def Tr (M p : TrigPoly) (h : ℝ) (z : ℂ) : ℂ × ℂ × ℂ → ℂ := dirD (0, 0, 1) (Fzr M p h z)

/-- `Fzr` at `r = 0` is the solution of (E1) for the background `zM`. -/
theorem Fzr_zero (M p : TrigPoly) (h : ℝ) (z u θ : ℂ) :
    Fzr M p h z (u, θ, 0) = TSol M h u θ z := by
  change TC (cfam M p z 0) h u θ = TSol M h u θ z
  rw [cfam_zero, TSol_eq_TC]

/-- **The linear equation for `T_r`** at `r = 0`: `(1 + E^u) ∂_u T_r + h^{-1} ∂_θ T_r = p ψ₀²/2`,
with `E^u` the function (3.6) for the background `zM`, and `|∂_u T_r| ≤ 2 C_w |ψ₀|²` for
`Re u < -ϱ₁`. -/
theorem Tr_transport {M p : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ Cw h : ℝ}
    (H : ZRFacts M p R₀ σ ϱ₁ ϱ₂ κ₁ Cw h) (hϱ₁ : 0 ≤ ϱ₁) (hκh : 0 ≤ κ₁ * h) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R₀ + 1)) {u θ : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h)
    (hθ : θ ∈ strip σ) :
    (1 + Eu (TSol M h) u θ z) * dirD (1, 0, 0) (Tr M p h z) (u, θ, 0)
        + (1 / h : ℂ) * dirD (0, 1, 0) (Tr M p h z) (u, θ, 0) = p.evalC θ * psi0 u ^ 2 / 2 ∧
      (u ∈ Dloc ϱ₁ → ‖dirD (1, 0, 0) (Tr M p h z) (u, θ, 0)‖ ≤ 2 * Cw * ‖psi0 u‖ ^ 2) := by
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero (cosh_ne_zero_of_D hϱ₁ hκh hu)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hS : ∀ r ∈ ball (0 : ℂ) 1, AnalyticAt ℂ (Fzr M p h z) (u, θ, r) := fun r hr =>
    H.analytic_ur hz (u, θ, r) ⟨hu, hθ, hr⟩
  -- the partial derivatives as functions of `r`
  have hU : ∀ r ∈ ball (0 : ℂ) 1,
      deriv (fun u' => TC (cfam M p z r) h u' θ) u = dirD (1, 0, 0) (Fzr M p h z) (u, θ, r) :=
    fun r hr => (hasDerivAt_dirU (hS r hr).differentiableAt).deriv
  have hTh : ∀ r ∈ ball (0 : ℂ) 1,
      deriv (fun θ' => TC (cfam M p z r) h u θ') θ = dirD (0, 1, 0) (Fzr M p h z) (u, θ, r) :=
    fun r hr => (hasDerivAt_dirTh (hS r hr).differentiableAt).deriv
  have hBr := hasDerivAt_dirZ (analyticAt_dirD (hS 0 h0) (1, 0, 0)).differentiableAt
  have hAr := hasDerivAt_dirZ (analyticAt_dirD (hS 0 h0) (0, 1, 0)).differentiableAt
  rw [dirD_comm (hS 0 h0)] at hBr hAr
  change HasDerivAt _ (dirD (1, 0, 0) (Tr M p h z) (u, θ, 0)) 0 at hBr
  change HasDerivAt _ (dirD (0, 1, 0) (Tr M p h z) (u, θ, 0)) 0 at hAr
  -- `∂_u T = ψ₀² (1 + E^u)` at `r = 0`
  have hB0 : dirD (1, 0, 0) (Fzr M p h z) (u, θ, 0)
      = psi0 u ^ 2 * (1 + Eu (TSol M h) u θ z) := by
    have h1 : deriv (fun u' => TSol M h u' θ z) u = dirD (1, 0, 0) (Fzr M p h z) (u, θ, 0) := by
      rw [← hU 0 h0, cfam_zero]
      rfl
    unfold Eu
    rw [h1]
    field_simp
    ring
  constructor
  · have hd : HasDerivAt (fun r => (1 / h : ℂ) * dirD (0, 1, 0) (Fzr M p h z) (u, θ, r)
        + dirD (1, 0, 0) (Fzr M p h z) (u, θ, r) ^ 2 / (2 * psi0 u ^ 2)
        - (1 + (z * M.evalC θ + r * p.evalC θ)) * psi0 u ^ 2 / 2)
        ((1 / h : ℂ) * dirD (0, 1, 0) (Tr M p h z) (u, θ, 0)
          + ((2 : ℕ) : ℂ) * dirD (1, 0, 0) (Fzr M p h z) (u, θ, 0) ^ (2 - 1)
            * dirD (1, 0, 0) (Tr M p h z) (u, θ, 0) / (2 * psi0 u ^ 2)
          - (1 * p.evalC θ) * psi0 u ^ 2 / 2) 0 :=
      ((hAr.const_mul _).add ((hBr.pow 2).div_const _)).sub
        ((((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).const_add 1).mul_const _).div_const
          _)
    have hz' : (fun r => (1 / h : ℂ) * dirD (0, 1, 0) (Fzr M p h z) (u, θ, r)
        + dirD (1, 0, 0) (Fzr M p h z) (u, θ, r) ^ 2 / (2 * psi0 u ^ 2)
        - (1 + (z * M.evalC θ + r * p.evalC θ)) * psi0 u ^ 2 / 2) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds h0] with r hr
      have h1 := H.hj z hz r hr u hu θ hθ
      rw [hU r hr, hTh r hr] at h1
      exact h1
    have h2 := hd.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hz')
    rw [hB0] at h2
    have h3 : ((2 : ℕ) : ℂ) * (psi0 u ^ 2 * (1 + Eu (TSol M h) u θ z)) ^ (2 - 1)
        * dirD (1, 0, 0) (Tr M p h z) (u, θ, 0) / (2 * psi0 u ^ 2)
        = (1 + Eu (TSol M h) u θ z) * dirD (1, 0, 0) (Tr M p h z) (u, θ, 0) := by
      push_cast
      field_simp
    rw [h3] at h2
    linear_combination h2
  · intro hul
    -- Cauchy's inequality in `r` on the circle `|r| = 1/2`
    have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    have hdB : DifferentiableOn ℂ (fun r => dirD (1, 0, 0) (Fzr M p h z) (u, θ, r))
        (ball 0 1) := fun r hr =>
      (hasDerivAt_dirZ (analyticAt_dirD (hS r hr)
        (1, 0, 0)).differentiableAt).differentiableAt.differentiableWithinAt
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ))
      (R := 1 / 2) (C := Cw * ‖psi0 u‖ ^ 2) (by norm_num) (hdB.diffContOnCl_ball hsub)
      (fun r hr => by
        have hr' : r ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hr)
        rw [← hU r hr']
        exact H.loc z hz r hr' u hul θ hθ)
    rw [hBr.deriv] at h1
    refine h1.trans (le_of_eq ?_)
    ring

end Separatrix.Dynamics
