module

public import Separatrix.Dynamics.Periodic
public import Separatrix.Dynamics.Dimensionless
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lemma 6.1: the energy identity, the Hamilton–Jacobi equation (6.4), the transport equation (6.5)

In abstract form: the solution `(q, p)` of equation (A),
`q' = p`, `p' = K sin q`, along which the coefficient `K(t) = K(α + ωt)` has the derivative
`K'(t) = (ω·∂_α K)(α + ωt)`, is given; the first variation formulas (6.3) enter as hypotheses
where it is used.

* `energy_hasDerivAt`: **the energy along the solution**, `ℋ = p²/2 + K(cos q - 1)`, has the
  derivative `ℋ' = K'(cos q - 1)` (proof of Lemma 6.1, item 3).
* `energy_eq_integral`: if `ℋ → 0` as `t → -∞` and `K'(cos q - 1)` is integrable on `(-∞, 0]`,
  then `ℋ(0) = ∫_{-∞}^0 K'(cos q - 1) dt`.
* `hj_of_energy`: **equation (6.4)**: if `∂_u T = ψ₀ p(0)`, `ω·∂_α T = ∫_{-∞}^0 K'(1 - cos q) dt`
  (item 2) and `cos q(0) = 1 - ψ₀²/2` (the endpoint `q(0) = q⁰(u)`, formula (3.2)), then
  `ω·∂_α T + (∂_u T)²/(2ψ₀²) - K(0) ψ₀²/2 = 0`.
* `transport_of_hj`: **the transport equation (6.5)**: if `T^u`, `T^s` satisfy (6.4) with
  `∂_u T^{u,s} = ψ₀ p^{u,s}`, then `𝒟 = T^u - T^s` satisfies
  `(1 + E) ∂_u 𝒟 + ω·∂_α 𝒟 = 0` with `1 + E = (p^u + p^s)/(2ψ₀)`.
* `first_variation`: **the first variation formula (6.6)** (item 2; it gives (6.3)) in
  abstract form: differentiation under the integral sign on `(-∞, 0]` and integration by parts
  of the term `(p ∂q)'` (`hasDerivAt_p_mul_dq`).
* `actS_eq_actU_neg`: for even `V` and the stable trajectory `φ_s(t) = 2π - φ_u(-t)`,
  `Ã^s(α) = Ã^u(-α)` (proof of item 5; `fderiv_even_neg`: the derivative of an even function
  is odd).
* `grad_D_eq`: **item 5**: if `T(α) = T^u(0, α)` has the gradient `Ã^u(α)`, then
  `𝒟(0, α) = T(α) + T(-α)` has the gradient `Ã^u(α) - Ã^s(α)`.
* `splitDet_eq_hessian`: **formula (6.7)**: the splitting determinant (2.5) equals
  `det ∂²_α 𝒟(0, 0)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory

/-- **The energy along a solution of equation (A)**: if `q' = p`, `p' = K sin q` and `K' = k` at
`t`, then `ℋ = p²/2 + K(cos q - 1)` has the derivative `k(cos q - 1)` at `t`. -/
theorem energy_hasDerivAt {q p K : ℝ → ℂ} {k : ℂ} {t : ℝ} (hq : HasDerivAt q (p t) t)
    (hp : HasDerivAt p (K t * Complex.sin (q t)) t) (hK : HasDerivAt K k t) :
    HasDerivAt (fun s => p s ^ 2 / 2 + K s * (Complex.cos (q s) - 1))
      (k * (Complex.cos (q t) - 1)) t := by
  have hcos : HasDerivAt (fun s => Complex.cos (q s)) (-Complex.sin (q t) * p t) t :=
    (Complex.hasDerivAt_cos (q t)).comp t hq
  have h1 : HasDerivAt (fun s => p s ^ 2 / 2) (p t * (K t * Complex.sin (q t))) t := by
    have := (hp.pow 2).div_const 2
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  have h2 : HasDerivAt (fun s => K s * (Complex.cos (q s) - 1))
      (k * (Complex.cos (q t) - 1) + K t * (-Complex.sin (q t) * p t)) t := by
    have := hK.mul (hcos.sub_const 1)
    convert this using 1
  convert h1.add h2 using 1
  ring

/-- **The energy identity**: if `ℋ → 0` as `t → -∞` and `K'(cos q - 1)` is integrable on
`(-∞, 0]`, then `ℋ(0) = ∫_{-∞}^0 K'(cos q - 1) dt` (proof of Lemma 6.1, item 3). -/
theorem energy_eq_integral {q p K k : ℝ → ℂ}
    (hq : ∀ t ≤ 0, HasDerivAt q (p t) t)
    (hp : ∀ t ≤ 0, HasDerivAt p (K t * Complex.sin (q t)) t)
    (hK : ∀ t ≤ 0, HasDerivAt K (k t) t)
    (hint : IntegrableOn (fun t => k t * (Complex.cos (q t) - 1)) (Iic 0))
    (hlim : Tendsto (fun t => p t ^ 2 / 2 + K t * (Complex.cos (q t) - 1)) atBot (𝓝 0)) :
    p 0 ^ 2 / 2 + K 0 * (Complex.cos (q 0) - 1)
      = ∫ t in Iic (0 : ℝ), k t * (Complex.cos (q t) - 1) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t ht => energy_hasDerivAt (hq t ht) (hp t ht) (hK t ht)) hint hlim
  rw [h, sub_zero]

/-- **Equation (6.4)** (Lemma 6.1, item 3): let `p(0) = p^u`, `∂_u T = ψ₀ p^u`,
`ω·∂_α T = ∫_{-∞}^0 K'(1 - cos q) dt` (item 2) and `cos q(0) = 1 - ψ₀²/2` (the endpoint
`q(0) = q⁰(u)`). If the energy identity holds, then
`ω·∂_α T + (∂_u T)²/(2ψ₀²) - K(0) ψ₀²/2 = 0`. -/
theorem hj_of_energy {pu ψ dU dω K0 I c0 : ℂ} (hψ : ψ ≠ 0) (hdU : dU = ψ * pu)
    (hdω : dω = -I) (hc0 : c0 = 1 - ψ ^ 2 / 2)
    (henergy : pu ^ 2 / 2 + K0 * (c0 - 1) = I) :
    dω + dU ^ 2 / (2 * ψ ^ 2) - K0 * ψ ^ 2 / 2 = 0 := by
  rw [hdω, hdU, ← henergy, hc0]
  field_simp
  ring

/-- **The transport equation (6.5)** (Lemma 6.1, item 4): if `T^u` and `T^s` satisfy (6.4) at a
point, `ω·∂_α T^{u,s} + (∂_u T^{u,s})²/(2ψ₀²) - K ψ₀²/2 = 0`, with `∂_u T^{u,s} = ψ₀ p^{u,s}`, then
`𝒟 = T^u - T^s` satisfies `(1 + E) ∂_u 𝒟 + ω·∂_α 𝒟 = 0` with `1 + E = (p^u + p^s)/(2ψ₀)`. -/
theorem transport_of_hj {ψ pu ps dUu dUs dωu dωs K : ℂ} (hψ : ψ ≠ 0)
    (hu : dωu + dUu ^ 2 / (2 * ψ ^ 2) - K * ψ ^ 2 / 2 = 0)
    (hs : dωs + dUs ^ 2 / (2 * ψ ^ 2) - K * ψ ^ 2 / 2 = 0)
    (hdu : dUu = ψ * pu) (hds : dUs = ψ * ps) :
    (pu + ps) / (2 * ψ) * (dUu - dUs) + (dωu - dωs) = 0 := by
  have e1 : dUu ^ 2 / (2 * ψ ^ 2) = pu ^ 2 / 2 := by
    rw [hdu]
    field_simp
  have e2 : dUs ^ 2 / (2 * ψ ^ 2) = ps ^ 2 / 2 := by
    rw [hds]
    field_simp
  have e3 : (pu + ps) / (2 * ψ) * (dUu - dUs) = (pu ^ 2 - ps ^ 2) / 2 := by
    rw [hdu, hds]
    field_simp
    ring
  rw [e1] at hu
  rw [e2] at hs
  rw [e3]
  linear_combination hu - hs

/-! ## The first variation formulas (6.6) and (6.3) -/

/-- **The pointwise identity behind (6.6)**: along a solution, `q' = p`, `p' = K sin q`, with the
derivatives `∂q`, `∂p` in a parameter satisfying `(∂q)' = ∂p`, the function `p ∂q` has the
derivative `p ∂p + K sin q ∂q`, which is the derivative in the parameter of the integrand
`p²/2 + K(1 - cos q)` minus `∂K (1 - cos q)`. -/
theorem hasDerivAt_p_mul_dq {q p K dq dp : ℝ → ℂ} {t : ℝ}
    (hp : HasDerivAt p (K t * Complex.sin (q t)) t) (hdq : HasDerivAt dq (dp t) t) :
    HasDerivAt (fun s => p s * dq s)
      (p t * dp t + K t * Complex.sin (q t) * dq t) t := by
  convert hp.mul hdq using 1
  ring

/-- **The first variation formula (6.6)** (Lemma 6.1, item 2), in abstract form: let the
integrands `F(ζ, t)` on `(-∞, 0]` depend differentiably on a complex parameter `ζ` near `ζ₀`,
with derivatives dominated by an integrable function, and let the derivative at `ζ₀` be
`J'(t) + G(t)`, where `J = p ∂q` tends to `0` at `-∞` and `G = ∂K (1 - cos q)` is integrable.
Then `∂_ζ ∫_{-∞}^0 F(ζ, t) dt = J(0) + ∫_{-∞}^0 G(t) dt` (the boundary term `[p ∂q]_{t=0}`).
When the endpoint does not move (`∂q(0) = 0`), this gives the formulas (6.3). -/
theorem first_variation {F F' : ℂ → ℝ → ℂ} {J J' G : ℝ → ℂ} {bound : ℝ → ℝ} {ζ₀ : ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hFm : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable (F ζ) (volume.restrict (Iic 0)))
    (hFi : IntegrableOn (F ζ₀) (Iic 0))
    (hF'm : AEStronglyMeasurable (F' ζ₀) (volume.restrict (Iic 0)))
    (hbound : ∀ t ≤ 0, ∀ ζ ∈ Metric.ball ζ₀ ε, ‖F' ζ t‖ ≤ bound t)
    (hbi : IntegrableOn bound (Iic 0))
    (hderiv : ∀ t ≤ 0, ∀ ζ ∈ Metric.ball ζ₀ ε, HasDerivAt (fun ζ => F ζ t) (F' ζ t) ζ)
    (hsplit : ∀ t ≤ 0, F' ζ₀ t = J' t + G t)
    (hJ : ∀ t ≤ 0, HasDerivAt J (J' t) t) (hJ'i : IntegrableOn J' (Iic 0))
    (hJlim : Tendsto J atBot (𝓝 0)) (hGi : IntegrableOn G (Iic 0)) :
    HasDerivAt (fun ζ => ∫ t in Iic (0 : ℝ), F ζ t) (J 0 + ∫ t in Iic (0 : ℝ), G t) ζ₀ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iic 0))
    (Metric.ball_mem_nhds ζ₀ hε) hFm hFi hF'm
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht ζ hζ =>
      hbound t ht ζ hζ)) hbi
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht ζ hζ =>
      hderiv t ht ζ hζ))
  have hval : ∫ t in Iic (0 : ℝ), F' ζ₀ t = J 0 + ∫ t in Iic (0 : ℝ), G t := by
    have e : ∫ t in Iic (0 : ℝ), F' ζ₀ t = ∫ t in Iic (0 : ℝ), (J' t + G t) :=
      setIntegral_congr_fun measurableSet_Iic fun t ht => hsplit t ht
    rw [e, integral_add hJ'i hGi, integral_Iic_of_hasDerivAt_of_tendsto' (fun t ht => hJ t ht)
      hJ'i hJlim, sub_zero]
  rw [← hval]
  exact h.2

/-! ## Lemma 6.1, item 5: the stable actions through the unstable ones -/

/-- The derivative of `f(-x)`: `(f ∘ (-·))'(x) = -f'(-x)`. -/
theorem fderiv_comp_neg_prod {f : ℝ × ℝ → ℝ} (x : ℝ × ℝ) :
    fderiv ℝ (fun y => f (-y)) x = -fderiv ℝ f (-x) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := x) (-1 : ℝ)
  simpa only [neg_smul, one_smul] using h

/-- The derivative of an even function is odd: `V'(-x) v = -V'(x) v`. -/
theorem fderiv_even_neg {V : ℝ × ℝ → ℝ} (hV : ∀ x, V (-x) = V x) (x v : ℝ × ℝ) :
    fderiv ℝ V (-x) v = -fderiv ℝ V x v := by
  have h := fderiv_comp_neg_prod (f := V) x
  have hfun : (fun y => V (-y)) = V := funext hV
  rw [hfun] at h
  rw [h]
  simp

/-- **The stable actions through the unstable ones** (proof of Lemma 6.1, item 5): if `V` is
even and the stable trajectory with phases `α` is `φ_s(t) = 2π - φ_u(-t)`, where `φ_u` is the
unstable trajectory with phases `-α` (the reversibility of Section 5.3), then
`Ã^s(α) = Ã^u(-α)`. -/
theorem actS_eq_actU_neg {V : ℝ × ℝ → ℝ} (hV : ∀ x, V (-x) = V x) (ω α : ℝ × ℝ)
    (φu : ℝ → ℝ) :
    actS V ω α (fun t => 2 * Real.pi - φu (-t)) = actU V ω (-α) φu := by
  have key : ∀ v : ℝ × ℝ, -∫ t in Ioi (0 : ℝ), fderiv ℝ V (α + t • ω) v
      * (1 - Real.cos (2 * Real.pi - φu (-t)))
      = ∫ t in Iic (0 : ℝ), fderiv ℝ V (-α + t • ω) v * (1 - Real.cos (φu t)) := by
    intro v
    have h3 := integral_comp_neg_Ioi (0 : ℝ)
      (fun s : ℝ => fderiv ℝ V (α - s • ω) v * (1 - Real.cos (φu s)))
    simp only [neg_zero, neg_smul, sub_neg_eq_add] at h3
    simp only [Real.cos_two_pi_sub]
    rw [h3, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
    change -(fderiv ℝ V (α - s • ω) v * (1 - Real.cos (φu s)))
      = fderiv ℝ V (-α + s • ω) v * (1 - Real.cos (φu s))
    have h2 : α - s • ω = -(-α + s • ω) := by abel
    rw [h2, fderiv_even_neg hV]
    ring
  simp only [actS, actU]
  rw [key, key]

/-! ## Lemma 6.1, item 5, and formula (6.7) -/

/-- The gradient `(∂_{α₁} f, ∂_{α₂} f)` of a function of two angles. -/
def grad2 (f : ℝ × ℝ → ℝ) (α : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ f α ((1 : ℝ), (0 : ℝ)), fderiv ℝ f α ((0 : ℝ), (1 : ℝ)))

/-- **Lemma 6.1, item 5**: let `T(α) = T^u(0, α)` have the gradient `Ã^u(α)` (item 2), let `V` be
even and the stable trajectories be the reflections `φ_s(α, t) = 2π - φ_u(-α, -t)` of the unstable
ones. Then `𝒟(0, α) = T(α) + T(-α)` has the gradient `Ã^u(α) - Ã^s(α)`. -/
theorem grad_D_eq {V : ℝ × ℝ → ℝ} (hV : ∀ x, V (-x) = V x) {ω : ℝ × ℝ}
    {φu φs : ℝ × ℝ → ℝ → ℝ} (hφs : ∀ α t, φs α t = 2 * Real.pi - φu (-α) (-t))
    {T : ℝ × ℝ → ℝ} (hTd : ∀ α, DifferentiableAt ℝ T α)
    (hT : ∀ α, grad2 T α = actU V ω α (φu α)) (α : ℝ × ℝ) :
    grad2 (fun β => T β + T (-β)) α = actU V ω α (φu α) - actS V ω α (φs α) := by
  have hneg : DifferentiableAt ℝ (fun β => T (-β)) α :=
    (hTd (-α)).comp α differentiableAt_id.neg
  have hfd : fderiv ℝ (fun β => T β + T (-β)) α = fderiv ℝ T α - fderiv ℝ T (-α) := by
    rw [fderiv_fun_add (hTd α) hneg, fderiv_comp_neg_prod, sub_eq_add_neg]
  have hs : actS V ω α (φs α) = actU V ω (-α) (φu (-α)) := by
    have h := actS_eq_actU_neg hV ω α (φu (-α))
    have e : φs α = fun t => 2 * Real.pi - φu (-α) (-t) := funext (hφs α)
    rw [e]
    exact h
  rw [hs, ← hT α, ← hT (-α)]
  ext <;> simp [grad2, hfd]

/-- **Formula (6.7)**: under the assumptions of `grad_D_eq`, the splitting determinant (2.5) is the
Hessian determinant of `𝒟(0, ·)` at `α = 0`: `F = det ∂²_α 𝒟(0, 0)`. -/
theorem splitDet_eq_hessian {V : ℝ × ℝ → ℝ} (hV : ∀ x, V (-x) = V x) {ω : ℝ × ℝ}
    {φu φs : ℝ × ℝ → ℝ → ℝ} (hφs : ∀ α t, φs α t = 2 * Real.pi - φu (-α) (-t))
    {T : ℝ × ℝ → ℝ} (hTd : ∀ α, DifferentiableAt ℝ T α)
    (hT : ∀ α, grad2 T α = actU V ω α (φu α)) :
    splitDet V ω φu φs = LinearMap.det
      ((fderiv ℝ (grad2 (fun β => T β + T (-β))) 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
  have h : grad2 (fun β => T β + T (-β)) = fun α => actU V ω α (φu α) - actS V ω α (φs α) :=
    funext (grad_D_eq hV hφs hTd hT)
  rw [h, splitDet]

end Separatrix.Dynamics
