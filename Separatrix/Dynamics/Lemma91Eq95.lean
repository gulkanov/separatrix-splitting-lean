module

public import Separatrix.Dynamics.Lemma91PDE

/-!
# Lemma 9.1: equation (9.4) for the stable branch and equation (9.5)

In the paper (formula (9.1)) `𝒫^u(u, α) = ∫_{-∞}^0 φ(α + ωt)(1 - cos q^u_B)`,
`𝒫^s(u, α) = -∫_0^∞ φ(α + ωt)(1 - cos q^s_B)` and `R_φ = 𝒫^u - 𝒫^s`. By reversibility (5.10) the
stable half-trajectory with the label `u` and the phase `θ` is `q^s_B(t) = 2π - q⁰(U(-t; -u, -θ))`,
`t ≥ 0`, and the stable field is `E^s(u, θ) = E^u(-u, -θ)`. Here, for the solution `TSol` of (E1)
and any family `W` of background label trajectories (analytic in `(u, θ, z)`):

* `cosq0_neg`, `reflUX`: `cos q⁰` is even; the reflection `(u, x, θ) ↦ (-u, x, -θ)`.
* `Pu_fun`, `Ps_fun`: the functions `𝒫^u`, `𝒫^s` of (9.1) (`1 - cos(2π - q) = 1 - cos q`).
* `lemma_9_1_eq_9_4_stable_of_W`: **equation (9.4) for `b = s`**:
  `[(1 + E^s) ∂_u + ν ∂_x + h^{-1} ∂_θ] 𝒫^s = φ (1 - cos q⁰)`; `𝒫^s(u, x, θ) = -𝒫'(-u, x, -θ)` with
  `𝒫'` the unstable function for `(j, -ℓ)` and `-ν`.
* `lemma_9_1_eq_9_5_of_W`: **equation (9.5)**:
  `[(1 + E) ∂_u + ν ∂_x + h^{-1} ∂_θ] R_φ = S`, `E = (E^u + E^s)/2`,
  `S = -½ (E^u - E^s) ∂_u (𝒫^u + 𝒫^s)`.
* `lemma_9_1_eq_9_5_TSol`: (9.4) for both branches and (9.5) for the background trajectories of
  `TSol` themselves.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

theorem cosq0_neg (u : ℂ) : cosq0 (-u) = cosq0 u := by
  unfold cosq0 psi0
  rw [Complex.cosh_neg]

/-- The reflection `(u, x, θ) ↦ (-u, x, -θ)`. -/
def reflUX : (ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) :=
  (-(ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ))).prod
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).prod
      (-((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))))

theorem reflUX_apply (q : ℂ × ℂ × ℂ) : reflUX q = (-q.1, q.2.1, -q.2.2) := rfl

/-- `𝒫^u(u, x, θ) = ∫_{-∞}^0 e^{i(j(x + νt) + ℓ(θ + t/h))} (1 - cos q⁰(W(u, θ, z)(t))) dt`. -/
def Pu_fun (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z : ℂ) (q : ℂ × ℂ × ℂ) : ℂ :=
  ∫ t in Iic (0 : ℝ), cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
    * (1 - cosq0 (W (q.1, q.2.2, z) t))

/-- `𝒫^s(u, x, θ) = -∫_0^∞ e^{i(j(x + νt) + ℓ(θ + t/h))} (1 - cos q⁰(W(-u, -θ, z)(-t))) dt`
(formula (9.1) with `q^s_B(t) = 2π - q⁰(W(-u, -θ, z)(-t))`). -/
def Ps_fun (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z : ℂ) (q : ℂ × ℂ × ℂ) : ℂ :=
  -∫ t in Ioi (0 : ℝ), cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
    * (1 - cosq0 (W (-q.1, -q.2.2, z) (-t)))

/-- `𝒫^s(u, x, θ) = -𝒫'(-u, x, -θ)`, `𝒫'` the unstable function for `(j, -ℓ)` and `-ν`. -/
theorem Ps_fun_eq (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z : ℂ) :
    Ps_fun W j ℓ ν h z = fun q => -Pu_fun W j (-ℓ) (-ν) h z (reflUX q) := by
  funext q
  unfold Ps_fun Pu_fun
  rw [reflUX_apply]
  congr 1
  have hsub := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ =>
    cexp (I * (j * (q.2.1 + ν * t) + ℓ * (q.2.2 + t / h)))
      * (1 - cosq0 (W (-q.1, -q.2.2, z) (-t))))
  rw [neg_zero] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  dsimp only
  rw [neg_neg]
  congr 2
  push_cast
  ring

/-- **Equation (9.4) for the stable branch**: there are `κ_*`, `h₃ > 0` such that for `κ ≥ κ_*`,
`0 < h < h₃` and every family `W(u, θ, z)` of background label trajectories with the properties
of `label_traj_gen_TSol`, analytic in `(u, θ, z)`, the function `𝒫^s` of (9.1) is analytic on
`𝒰° × 𝕋_σ × 𝕋_σ` and
`[(1 + E^s(u, θ)) ∂_u + ν ∂_x + h^{-1} ∂_θ] 𝒫^s = e^{i(jx + ℓθ)} (1 - cos q⁰(u))`,
`E^s(u, θ) = E^u(-u, -θ)` (`|z| < R₀`, complex `|ν| ≤ ν₁`). -/
theorem lemma_9_1_eq_9_4_stable_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
          W (u₀, θ, z) 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
            (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) →
        (∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t)
          (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀))) →
        ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          AnalyticOnNhd ℂ (Ps_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) ∧
          ∀ u ∈ UsetO κ h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ)
              ((1 + Eu (TSol g h) (-u) (-θ) z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
              = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS, h₃, hh₃, heq⟩ := lemma_9_1_eq_9_4_of_W hR₀ hg hσ hϱ₁ htS j (-ℓ) hν₁
  refine ⟨max κS 1, h₃, hh₃, ?_⟩
  intro κ hκ h hh hlt W hW hWan z hz ν hν
  have hκh : 0 < κ * h := mul_pos (by linarith [(le_max_right κS 1).trans hκ]) hh
  have hν' : ‖-ν‖ ≤ ν₁ := by rwa [norm_neg]
  have hPa : AnalyticOnNhd ℂ (Pu_fun W j (-ℓ) (-ν) h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) :=
    lemma_9_1_P_analytic_of_W hϱ₁ htS0 j (-ℓ) hν₁ hκh hW hWan hz hν'
  have hmem : ∀ q ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ),
      reflUX q ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ) := by
    intro q hq
    rw [reflUX_apply]
    refine ⟨neg_mem_UsetO hq.1, hq.2.1, ?_⟩
    change |(-q.2.2).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hq.2.2
  rw [Ps_fun_eq]
  refine ⟨fun q hq => ?_, fun u hu x hx θ hθ => ?_⟩
  · have h' := (hPa _ (hmem q hq)).comp (reflUX.analyticAt q)
    exact h'.neg
  · have hq : ((u, x, θ) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ) := ⟨hu, hx, hθ⟩
    have hd : HasFDerivAt (fun q => -Pu_fun W j (-ℓ) (-ν) h z (reflUX q))
        (-((fderiv ℂ (Pu_fun W j (-ℓ) (-ν) h z) (reflUX (u, x, θ))).comp reflUX)) (u, x, θ) :=
      ((hPa _ (hmem _ hq)).differentiableAt.hasFDerivAt.comp ((u, x, θ) : ℂ × ℂ × ℂ)
        reflUX.hasFDerivAt).neg
    rw [hd.fderiv]
    have hθ' : -θ ∈ strip σ := by
      change |(-θ).im| < σ
      rw [Complex.neg_im, abs_neg]
      exact hθ
    have h1 := heq κ ((le_max_left _ _).trans hκ) h hh hlt W hW hWan z hz (-ν) hν' (-u)
      (neg_mem_UsetO hu) x hx (-θ) hθ'
    have hv : reflUX ((1 + Eu (TSol g h) (-u) (-θ) z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
        = -((1 + Eu (TSol g h) (-u) (-θ) z, -ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ) := by
      rw [reflUX_apply]
      simp
    have hr : reflUX ((u, x, θ) : ℂ × ℂ × ℂ) = ((-u, x, -θ) : ℂ × ℂ × ℂ) := reflUX_apply _
    change -(fderiv ℂ (Pu_fun W j (-ℓ) (-ν) h z) (reflUX (u, x, θ)))
        (reflUX ((1 + Eu (TSol g h) (-u) (-θ) z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)) = _
    rw [hv, map_neg, neg_neg, hr]
    have h1' : fderiv ℂ (Pu_fun W j (-ℓ) (-ν) h z) ((-u, x, -θ) : ℂ × ℂ × ℂ)
        ((1 + Eu (TSol g h) (-u) (-θ) z, -ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
        = cexp (I * (j * x + ((-ℓ : ℤ) : ℂ) * (-θ))) * (1 - cosq0 (-u)) := h1
    rw [h1', cosq0_neg]
    congr 2
    push_cast
    ring

/-- **Equation (9.5)**: under the conditions of `lemma_9_1_eq_9_4_stable_of_W`, the first
variation `R_φ = 𝒫^u - 𝒫^s` satisfies `[(1 + E) ∂_u + ν ∂_x + h^{-1} ∂_θ] R_φ = S` on
`𝒰° × 𝕋_σ × 𝕋_σ`, `E = (E^u + E^s)/2`, `S = -½ (E^u - E^s) ∂_u (𝒫^u + 𝒫^s)`,
`E^s(u, θ) = E^u(-u, -θ)` (subtraction of the two equations (9.4)). -/
theorem lemma_9_1_eq_9_5_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
          W (u₀, θ, z) 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
            (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) →
        (∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t)
          (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀))) →
        ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          ∀ u ∈ UsetO κ h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            fderiv ℂ (fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q) (u, x, θ)
              ((1 + (Eu (TSol g h) u θ z + Eu (TSol g h) (-u) (-θ) z) / 2, ν, (1 / h : ℂ)) :
                ℂ × ℂ × ℂ)
              = -(1 / 2) * (Eu (TSol g h) u θ z - Eu (TSol g h) (-u) (-θ) z)
                * (fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))
                  + fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS₁, h₁, hh₁, hequ⟩ := lemma_9_1_eq_9_4_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κS₂, h₂, hh₂, heqs⟩ := lemma_9_1_eq_9_4_stable_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  refine ⟨max (max κS₁ κS₂) 1, min h₁ h₂, lt_min hh₁ hh₂, ?_⟩
  intro κ hκ h hh hlt W hW hWan z hz ν hν u hu x hx θ hθ
  have hκ1 : κS₁ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ2 : κS₂ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκh : 0 < κ * h := mul_pos (by linarith [(le_max_right (max κS₁ κS₂) 1).trans hκ]) hh
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hq : ((u, x, θ) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ) := ⟨hu, hx, hθ⟩
  have hPu : AnalyticOnNhd ℂ (Pu_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) :=
    lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW hWan hz hν
  obtain ⟨hPs, hs⟩ := heqs κ hκ2 h hh hlt₂ W hW hWan z hz ν hν
  have hu1 := hequ κ hκ1 h hh hlt₁ W hW hWan z hz ν hν u hu x hx θ hθ
  have hs1 := hs u hu x hx θ hθ
  have hdu : DifferentiableAt ℂ (Pu_fun W j ℓ ν h z) (u, x, θ) := (hPu _ hq).differentiableAt
  have hds : DifferentiableAt ℂ (Ps_fun W j ℓ ν h z) (u, x, θ) := (hPs _ hq).differentiableAt
  rw [fderiv_fun_sub hdu hds, sub_apply]
  set Eu' := Eu (TSol g h) u θ z with hEu'
  set Es' := Eu (TSol g h) (-u) (-θ) z with hEs'
  have hvu : ((1 + (Eu' + Es') / 2, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
      = ((1 + Eu', ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
        + (-((Eu' - Es') / 2)) • (((1 : ℂ), (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ) := by
    ext
    · simp
      ring
    · simp
    · simp
  have hvs : ((1 + (Eu' + Es') / 2, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
      = ((1 + Es', ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
        + ((Eu' - Es') / 2) • (((1 : ℂ), (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ) := by
    ext
    · simp
      ring
    · simp
    · simp
  have e1 : fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ)
      ((1 + (Eu' + Es') / 2, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
      = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u)
        + (-((Eu' - Es') / 2)) * fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ)
          (((1 : ℂ), (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ) := by
    rw [hvu, map_add, map_smul, smul_eq_mul]
    congr 1
  have e2 : fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ)
      ((1 + (Eu' + Es') / 2, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
      = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u)
        + ((Eu' - Es') / 2) * fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ)
          (((1 : ℂ), (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ) := by
    rw [hvs, map_add, map_smul, smul_eq_mul]
    congr 1
  rw [e1, e2]
  ring

/-- **Equations (9.4) and (9.5) for the solution `TSol` of (E1)**: there are `κ_*`, `h₃ > 0` such
that for `κ ≥ κ_*`, `0 < h < h₃` the background label trajectories `W(u, θ, z)` (with the
properties of `label_traj_gen_TSol`, which determine them) give, for `|z| < R₀` and complex
`|ν| ≤ ν₁`, functions `𝒫^u`, `𝒫^s` of (9.1), analytic on `𝒰° × 𝕋_σ × 𝕋_σ`, with
`[(1 + E^b) ∂_u + ν ∂_x + h^{-1} ∂_θ] 𝒫^b = φ (1 - cos q⁰)`, `b = u, s`, and
`[(1 + E) ∂_u + ν ∂_x + h^{-1} ∂_θ] R_φ = -½ (E^u - E^s) ∂_u (𝒫^u + 𝒫^s)`. -/
theorem lemma_9_1_eq_9_5_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
          W (u₀, θ, z) 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
            (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
        ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          AnalyticOnNhd ℂ (Pu_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) ∧
          AnalyticOnNhd ℂ (Ps_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) ∧
          ∀ u ∈ UsetO κ h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ)
              ((1 + Eu (TSol g h) u θ z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
              = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u) ∧
            fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ)
              ((1 + Eu (TSol g h) (-u) (-θ) z, ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
              = cexp (I * (j * x + ℓ * θ)) * (1 - cosq0 u) ∧
            fderiv ℂ (fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q) (u, x, θ)
              ((1 + (Eu (TSol g h) u θ z + Eu (TSol g h) (-u) (-θ) z) / 2, ν, (1 / h : ℂ)) :
                ℂ × ℂ × ℂ)
              = -(1 / 2) * (Eu (TSol g h) u θ z - Eu (TSol g h) (-u) (-θ) z)
                * (fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))
                  + fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))) := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS₀, h₀, hh₀, han⟩ := label_traj_analytic_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₁, h₁, hh₁, hequ⟩ := lemma_9_1_eq_9_4_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κS₂, h₂, hh₂, heqs⟩ := lemma_9_1_eq_9_4_stable_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κS₃, h₃, hh₃, heq5⟩ := lemma_9_1_eq_9_5_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  refine ⟨max (max κS₀ κS₁) (max (max κS₂ κS₃) 1), min (min h₀ h₁) (min h₂ h₃),
    lt_min (lt_min hh₀ hh₁) (lt_min hh₂ hh₃), fun κ hκ h hh hlt => ?_⟩
  have hκ0 : κS₀ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ1 : κS₁ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκ2 : κS₂ ≤ κ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hκ
  have hκ3 : κS₃ ≤ κ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hκ
  have hκ4 : 1 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hlt₀ : h < h₀ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₁ : h < h₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₃ : h < h₃ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  obtain ⟨W, hW, hWan⟩ := han κ hκ0 h hh hlt₀
  refine ⟨W, hW, fun z hz ν hν => ?_⟩
  obtain ⟨hPs, hs⟩ := heqs κ hκ2 h hh hlt₂ W hW hWan z hz ν hν
  exact ⟨lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW hWan hz hν, hPs,
    fun u hu x hx θ hθ => ⟨hequ κ hκ1 h hh hlt₁ W hW hWan z hz ν hν u hu x hx θ hθ,
      hs u hu x hx θ hθ, heq5 κ hκ3 h hh hlt₃ W hW hWan z hz ν hν u hu x hx θ hθ⟩⟩

end Separatrix.Dynamics
