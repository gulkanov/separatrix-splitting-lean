module

public import Separatrix.Dynamics.SeparatrixC
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The invariance of the graph of a solution of the Hamilton–Jacobi equation (3.5)

The paper, proof of Lemma 5.2, item 4: "The functions
`q(t) = q⁰(U(t))` and `p(t) = ψ₀(U)(1 + E^u)` form a solution of equation (A) with `ε = 0`, since
the graph of the gradient of a solution of (HJ) is invariant", where `U' = 1 + E^u(U, θ + t/h)`
(formula (3.7)).

* `partU`, `partTh`: the partial derivatives `∂_u T`, `∂_θ T` of a function `T : ℂ × ℂ → ℂ`;
  `hasDerivAt_slice_fst`, `hasDerivAt_slice_snd`: they are the derivatives of the slices
  `u ↦ T(u, θ)`, `θ ↦ T(u, θ)` (this connects them with `Eu` and `HJ` of `Periodic.lean`).
* `hasDerivAt_fderiv_comp`, `hasDerivAt_fderiv_compC`: the derivative of `y ↦ DT(y) v` along a
  real or complex curve.
* `hj_deriv_u`: **equation (3.5) differentiated in `u`**.
* `graph_motion`: **the invariance of the graph**: let `T` be analytic on an open set `Ω` and
  solve `(1/h) ∂_θT + (∂_uT)²/(2ψ₀²) - (1 + m(θ)) ψ₀²/2 = 0` there, and let the label move by
  `U' = ∂_uT/ψ₀²` (that is `U' = 1 + E`), `θ = θ₀ + t/h`. Then `q = q⁰(U)`,
  `p = ∂_uT/ψ₀ = ψ₀(1 + E)` satisfy `q' = p` and `p' = (1 + m(θ)) sin q`. The proof uses the
  symmetry of the second derivative of the analytic `T`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- `∂_u T(u, θ)` for `T : ℂ × ℂ → ℂ`. -/
def partU (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := fderiv ℂ G x ((1 : ℂ), (0 : ℂ))

/-- `∂_θ T(u, θ)` for `T : ℂ × ℂ → ℂ`. -/
def partTh (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := fderiv ℂ G x ((0 : ℂ), (1 : ℂ))

/-- `∂_u T` is the derivative of the slice `u ↦ T(u, θ)`. -/
theorem hasDerivAt_slice_fst {G : ℂ × ℂ → ℂ} {u θ : ℂ} (hG : DifferentiableAt ℂ G (u, θ)) :
    HasDerivAt (fun u' => G (u', θ)) (partU G (u, θ)) u := by
  have h1 : HasDerivAt (fun u' : ℂ => ((u', θ) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u θ)
  exact hG.hasFDerivAt.comp_hasDerivAt u h1

/-- `∂_θ T` is the derivative of the slice `θ ↦ T(u, θ)`. -/
theorem hasDerivAt_slice_snd {G : ℂ × ℂ → ℂ} {u θ : ℂ} (hG : DifferentiableAt ℂ G (u, θ)) :
    HasDerivAt (fun θ' => G (u, θ')) (partTh G (u, θ)) θ := by
  have h1 : HasDerivAt (fun θ' : ℂ => ((u, θ') : ℂ × ℂ)) ((0 : ℂ), (1 : ℂ)) θ :=
    (hasDerivAt_const θ u).prodMk (hasDerivAt_id θ)
  exact hG.hasFDerivAt.comp_hasDerivAt θ h1

/-- The derivative of `y ↦ DT(y) v` along a real curve. -/
theorem hasDerivAt_fderiv_comp {G : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hG : AnalyticOnNhd ℂ G Ω)
    {γ : ℝ → ℂ × ℂ} {γ' : ℂ × ℂ} {t : ℝ} (hx : γ t ∈ Ω) (hγ : HasDerivAt γ γ' t)
    (v : ℂ × ℂ) :
    HasDerivAt (fun s => fderiv ℂ G (γ s) v) (fderiv ℂ (fderiv ℂ G) (γ t) γ' v) t := by
  have hDGx : HasFDerivAt (fderiv ℂ G) (fderiv ℂ (fderiv ℂ G) (γ t)) (γ t) :=
    (hG.fderiv _ hx).differentiableAt.hasFDerivAt
  have h1 := (((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp (γ t) hDGx).restrictScalars
    ℝ).comp_hasDerivAt t hγ
  simpa [Function.comp_def] using h1

/-- The derivative of `y ↦ DT(y) v` along a complex curve. -/
theorem hasDerivAt_fderiv_compC {G : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hG : AnalyticOnNhd ℂ G Ω)
    {γ : ℂ → ℂ × ℂ} {γ' : ℂ × ℂ} {u : ℂ} (hx : γ u ∈ Ω) (hγ : HasDerivAt γ γ' u)
    (v : ℂ × ℂ) :
    HasDerivAt (fun s => fderiv ℂ G (γ s) v) (fderiv ℂ (fderiv ℂ G) (γ u) γ' v) u := by
  have hDGx : HasFDerivAt (fderiv ℂ G) (fderiv ℂ (fderiv ℂ G) (γ u)) (γ u) :=
    (hG.fderiv _ hx).differentiableAt.hasFDerivAt
  have h1 := ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp (γ u) hDGx).comp_hasDerivAt u hγ
  simpa [Function.comp_def] using h1

/-- **Equation (3.5) differentiated in `u`**: at a point `(u, θ)` of the open set where (3.5)
holds, `(1/h) ∂_u∂_θT + ∂_uT ∂_u²T/ψ₀² - (∂_uT)² ψ₀'/ψ₀³ - (1 + m(θ)) ψ₀ ψ₀' = 0`, with
`ψ₀' = sin q⁰`. -/
theorem hj_deriv_u {G : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hG : AnalyticOnNhd ℂ G Ω)
    {h : ℝ} {m : ℂ → ℂ}
    (hHJ : ∀ x ∈ Ω, 1 / (h : ℂ) * partTh G x + partU G x ^ 2 / (2 * psi0 x.1 ^ 2)
      - (1 + m x.2) * psi0 x.1 ^ 2 / 2 = 0)
    {u θ : ℂ} (hx : (u, θ) ∈ Ω) (hcosh : Complex.cosh u ≠ 0) :
    1 / (h : ℂ) * fderiv ℂ (fderiv ℂ G) (u, θ) ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ))
      + partU G (u, θ) * fderiv ℂ (fderiv ℂ G) (u, θ) ((1 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ))
        / psi0 u ^ 2
      - partU G (u, θ) ^ 2 * sinq0 u / psi0 u ^ 3 - (1 + m θ) * psi0 u * sinq0 u = 0 := by
  have hP0 : psi0 u ≠ 0 := div_ne_zero two_ne_zero hcosh
  have hslice : HasDerivAt (fun u' : ℂ => ((u', θ) : ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u θ)
  have hGu : HasDerivAt (fun u' => partU G (u', θ))
      (fderiv ℂ (fderiv ℂ G) (u, θ) ((1 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ))) u :=
    hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', θ) : ℂ × ℂ)) hG hx hslice _
  have hGt : HasDerivAt (fun u' => partTh G (u', θ))
      (fderiv ℂ (fderiv ℂ G) (u, θ) ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ))) u :=
    hasDerivAt_fderiv_compC (γ := fun u' : ℂ => ((u', θ) : ℂ × ℂ)) hG hx hslice _
  have hPd : HasDerivAt psi0 (sinq0 u) u := hasDerivAt_psi0 hcosh
  have h2P : (2 : ℂ) * psi0 u ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hP0)
  have hF : HasDerivAt (fun u' => 1 / (h : ℂ) * partTh G (u', θ)
      + partU G (u', θ) ^ 2 / (2 * psi0 u' ^ 2) - (1 + m θ) * psi0 u' ^ 2 / 2)
      (1 / (h : ℂ) * fderiv ℂ (fderiv ℂ G) (u, θ) ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ))
        + partU G (u, θ) * fderiv ℂ (fderiv ℂ G) (u, θ) ((1 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ))
          / psi0 u ^ 2
        - partU G (u, θ) ^ 2 * sinq0 u / psi0 u ^ 3 - (1 + m θ) * psi0 u * sinq0 u) u := by
    have h1 := hGt.const_mul (1 / (h : ℂ))
    have h2 := (hGu.pow 2).div ((hPd.pow 2).const_mul 2) h2P
    have h3 := ((hPd.pow 2).const_mul (1 + m θ)).div_const 2
    convert (h1.add h2).sub h3 using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hev : (fun u' => 1 / (h : ℂ) * partTh G (u', θ)
      + partU G (u', θ) ^ 2 / (2 * psi0 u' ^ 2) - (1 + m θ) * psi0 u' ^ 2 / 2)
      =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    have hmem : {u' : ℂ | ((u', θ) : ℂ × ℂ) ∈ Ω} ∈ 𝓝 u :=
      (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx
    filter_upwards [hmem] with u' hu'
    exact hHJ (u', θ) hu'
  exact hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hev)

/-- The algebra of the last step: `p = ∂_uT/ψ₀` has the derivative `(1 + m) ψ₀'` if
`(∂_uT)' = U' ∂_u²T + (1/h) ∂_u∂_θT`, `U' = ∂_uT/ψ₀²` and (3.5) differentiated in `u` holds. -/
theorem graph_motion_aux {pU ψ : ℝ → ℂ} {t : ℝ} {a A B P S M hi : ℂ}
    (hpU : HasDerivAt pU (a / P ^ 2 * A + hi * B) t) (hψ : HasDerivAt ψ (S * (a / P ^ 2)) t)
    (hpUt : pU t = a) (hψt : ψ t = P) (hP : P ≠ 0)
    (hz : hi * B + a * A / P ^ 2 - a ^ 2 * S / P ^ 3 - (1 + M) * P * S = 0) :
    HasDerivAt (fun s => pU s / ψ s) ((1 + M) * S) t := by
  have h := hpU.div hψ (by rw [hψt]; exact hP)
  rw [hpUt, hψt] at h
  have hB : hi * B = -(a * A / P ^ 2) + a ^ 2 * S / P ^ 3 + (1 + M) * P * S := by
    linear_combination hz
  convert h using 1
  rw [hB]
  field_simp
  ring

/-- **The graph of the gradient of a solution of the Hamilton–Jacobi equation (3.5) is
invariant.** Let `T` be analytic on an open set `Ω ⊆ ℂ²` and satisfy
`(1/h) ∂_θT + (∂_uT)²/(2ψ₀²) - (1 + m(θ)) ψ₀²/2 = 0` on `Ω`. Let the label `U` move by
`U' = ∂_uT(U, θ₀ + t/h)/ψ₀(U)²` (that is `U' = 1 + E`, formula (3.7)) at a time `t` where
`(U, θ₀ + t/h) ∈ Ω` and `Re U < 0`. Then `q = q⁰(U)` and `p = ∂_uT/ψ₀ = ψ₀ (1 + E)` satisfy
`q' = p` and `p' = (1 + m(θ₀ + t/h)) sin q` at `t`. -/
theorem graph_motion {G : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hG : AnalyticOnNhd ℂ G Ω) {h : ℝ} {m : ℂ → ℂ}
    (hHJ : ∀ x ∈ Ω, 1 / (h : ℂ) * partTh G x + partU G x ^ 2 / (2 * psi0 x.1 ^ 2)
      - (1 + m x.2) * psi0 x.1 ^ 2 / 2 = 0)
    {U : ℝ → ℂ} {θ₀ : ℂ} {t : ℝ} (hx : (U t, θ₀ + (t : ℂ) / h) ∈ Ω) (hre : (U t).re < 0)
    (hU : HasDerivAt U (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2) t) :
    HasDerivAt (fun s => q0C (U s)) (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t)) t ∧
      HasDerivAt (fun s : ℝ => partU G (U s, θ₀ + (s : ℂ) / h) / psi0 (U s))
        ((1 + m (θ₀ + (t : ℂ) / h)) * Complex.sin (q0C (U t))) t := by
  have hcosh : Complex.cosh (U t) ≠ 0 := cosh_ne_zero_of_re_ne hre.ne
  have hP0 : psi0 (U t) ≠ 0 := div_ne_zero two_ne_zero hcosh
  have hsymm := ((hG _ hx).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega ((0 : ℂ), (1 : ℂ))
    ((1 : ℂ), (0 : ℂ))
  have hΘ : HasDerivAt (fun s : ℝ => θ₀ + (s : ℂ) / h) (1 / (h : ℂ)) t := by
    have := ((hasDerivAt_id t).ofReal_comp.div_const (h : ℂ)).const_add θ₀
    simpa using this
  have hγ := hU.prodMk hΘ
  have hGuT := hasDerivAt_fderiv_comp hG hx hγ ((1 : ℂ), (0 : ℂ))
  have hlin : fderiv ℂ (fderiv ℂ G) (U t, θ₀ + (t : ℂ) / h)
      (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2, 1 / (h : ℂ)) ((1 : ℂ), (0 : ℂ))
      = partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2
          * fderiv ℂ (fderiv ℂ G) (U t, θ₀ + (t : ℂ) / h) ((1 : ℂ), (0 : ℂ)) ((1 : ℂ), (0 : ℂ))
        + 1 / (h : ℂ)
          * fderiv ℂ (fderiv ℂ G) (U t, θ₀ + (t : ℂ) / h) ((1 : ℂ), (0 : ℂ))
            ((0 : ℂ), (1 : ℂ)) := by
    have e : ((partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2, 1 / (h : ℂ)) : ℂ × ℂ)
        = (partU G (U t, θ₀ + (t : ℂ) / h) / psi0 (U t) ^ 2) • ((1 : ℂ), (0 : ℂ))
          + (1 / (h : ℂ)) • ((0 : ℂ), (1 : ℂ)) := by
      simp
    rw [e, map_add, map_smul, map_smul]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsymm]
  have hpU : HasDerivAt (fun s : ℝ => partU G (U s, θ₀ + (s : ℂ) / h)) _ t := hGuT
  rw [hlin] at hpU
  have hzero := hj_deriv_u hΩ hG hHJ hx hcosh
  constructor
  · have hq := (hasDerivAt_q0C hre).comp t hU
    refine hq.congr_deriv ?_
    field_simp
  · rw [sin_q0C hre]
    exact graph_motion_aux hpU (hasDerivAt_psi0 hcosh |>.comp t hU) rfl rfl hP0 hzero

end Separatrix.Dynamics
