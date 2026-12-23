module

public import Separatrix.Dynamics.Lemma91Eq95
public import Separatrix.Dynamics.Section9

/-!
# Lemma 9.1, Step 2: estimate (9.6) of `S` from Lemma 8.1(4)

In equation (9.5) the right-hand side is
`S = -½ (E^u - E^s) ∂_u (𝒫^u + 𝒫^s)`. By Step 1, `|∂_u 𝒫^b| ≤ C/δ(u)²` on `𝒰^{1/16}_{2κ}`, and by
Lemma 8.1(4) with `N = 2` the difference `E^u - E^s` is exponentially small; together they give
estimate (9.6), `|S| ≤ C h^{-2} e^{-2δ/h}`. Here, for the solution `TSol` of (E1) and any family `W`
of background label trajectories analytic in `(u, θ, z)`:

* `fderiv_e1_eq_deriv`: the derivative of a function of `(u, x, θ)` in the direction `(1, 0, 0)` is
  the derivative of its slice in `u`.
* `lemma_9_1_step1_deriv_of_W`: **`|∂_u 𝒫^u|, |∂_u 𝒫^s| ≤ C/δ(u)²` on `𝒰^{1/16}_{2κ}`** for the
  functions `𝒫^u`, `𝒫^s` of (9.1) (Step 1: the bound `C/δ` and Cauchy's inequality).
* `lemma_9_1_eq_9_6_of_W`: **estimate (9.6)**: if `|E^u - E^s| ≤ C₇ (δ²/h²) e^{2(κ₀ + 1)} e^{-2δ/h}`
  at `(u, θ)` (the form of Lemma 8.1(4) used in Step 2), then
  `|S| ≤ C₇ C e^{2(κ₀ + 1)} h^{-2} e^{-2δ/h}`. Lemma 8.1(4) for `TSol` on the segment `u = iy`
  is `lemma_8_1_item4_TSol`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- The derivative of a function of `(u, x, θ)` in the direction `(1, 0, 0)` is the derivative of
its slice in `u`. -/
theorem fderiv_e1_eq_deriv {P : ℂ × ℂ × ℂ → ℂ} {q : ℂ × ℂ × ℂ} (hP : DifferentiableAt ℂ P q) :
    fderiv ℂ P q ((1 : ℂ), (0 : ℂ), (0 : ℂ)) = deriv (fun u => P (u, q.2.1, q.2.2)) q.1 := by
  have hc : HasDerivAt (fun u : ℂ => ((u, q.2.1, q.2.2) : ℂ × ℂ × ℂ))
      ((1 : ℂ), (0 : ℂ), (0 : ℂ)) q.1 :=
    (hasDerivAt_id q.1).prodMk ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))
  have h := HasFDerivAt.comp_hasDerivAt_of_eq q.1 hP.hasFDerivAt hc rfl
  exact h.deriv.symm

/-- `𝒰^{1/16}_{2κ} ⊆ 𝒰°` (`κh > 0`). -/
theorem Uset16_subset_UsetO {κ h : ℝ} (hκh : 0 < κ * h) {u : ℂ}
    (hu : u ∈ Uset (1 / 16) (2 * κ) h) : u ∈ UsetO κ h := by
  have hu' : 2 * κ * h ≤ dltU u ∧ |u.re| ≤ 1 / 16 * dltU u := hu
  have hδ : 0 < dltU u := by linarith
  exact ⟨by linarith, by linarith⟩

/-- **Step 1 for the functions of (9.1)**: there are `κ_*`, `h₃ > 0` and `C ≥ 0` such that for
`κ ≥ κ_*`, `0 < h < h₃` and every family `W` of background label trajectories (properties of
`label_traj_gen_TSol`, analytic in `(u, θ, z)`), `|z| < R₀`, complex `|ν| ≤ ν₁`,
`|∂_u 𝒫^u|, |∂_u 𝒫^s| ≤ C/δ(u)²` on `𝒰^{1/16}_{2κ} × 𝕋_σ × 𝕋_σ`. -/
theorem lemma_9_1_step1_deriv_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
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
          ∀ u ∈ Uset (1 / 16) (2 * κ) h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            ‖fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))‖
              ≤ C / dltU u ^ 2 ∧
            ‖fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))‖
              ≤ C / dltU u ^ 2 := by
  have htS0 : 0 ≤ tS := by linarith
  obtain ⟨κS₁, h₁, C₁, hh₁, hall⟩ := lemma_9_1_step1_all_TSol hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κS₂, h₂, C₂, hh₂, hall'⟩ := lemma_9_1_step1_all_TSol hR₀ hg hσ hϱ₁ htS j (-ℓ) hν₁
  obtain ⟨κS₃, h₃, hh₃, heqs⟩ := lemma_9_1_eq_9_4_stable_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨Cm, hCm⟩ : ∃ x : ℝ, x = max (max C₁ C₂) 0 := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := hCm ▸ le_max_right _ _
  refine ⟨max (max κS₁ κS₂) (max κS₃ 1), min h₁ (min h₂ h₃), 1024 / 31 * Cm,
    lt_min hh₁ (lt_min hh₂ hh₃), by positivity, ?_⟩
  intro κ hκ h hh hlt W hW hWan z hz ν hν u hu x hx θ hθ
  have hκ1 : κS₁ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ2 : κS₂ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκ3 : κS₃ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ4 : 1 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₃ : h < h₃ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hzR : ‖z‖ ≤ R₀ := hz.le
  have hν' : ‖-ν‖ ≤ ν₁ := by rwa [norm_neg]
  have hxi : |x.im| ≤ σ := hx.le
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have hU3 : ∀ w ∈ UsetO κ h, ((w, x, θ) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ) :=
    fun w hw => ⟨hw, hx, hθ⟩
  have hslice : ∀ {F : ℂ × ℂ × ℂ → ℂ},
      AnalyticOnNhd ℂ F (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) →
      DifferentiableOn ℂ (fun w => F (w, x, θ)) (UsetO κ h) := by
    intro F hF w hw
    have hlin : AnalyticAt ℂ (fun w : ℂ => ((w, x, θ) : ℂ × ℂ × ℂ)) w :=
      analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
    exact (AnalyticAt.comp (g := F) (f := fun w : ℂ => ((w, x, θ) : ℂ × ℂ × ℂ)) (x := w)
      (hF _ (hU3 w hw)) hlin).differentiableAt.differentiableWithinAt
  have huO := Uset16_subset_UsetO hκh hu
  -- the unstable function
  have hPu : AnalyticOnNhd ℂ (Pu_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) :=
    lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW hWan hz hν
  have hbu : ∀ w ∈ UsetO κ h, ‖Pu_fun W j ℓ ν h z (w, x, θ)‖ ≤ Cm / dltU w := by
    intro w hw
    have hwU := UsetO_subset κ h hw
    obtain ⟨h0, hd, -, hre, htb⟩ := hW w hwU θ hθ z hzR
    have hδ0 : 0 ≤ dltU w := hκh.le.trans hwU.1
    have hδ : 0 < dltU w := lt_of_lt_of_le hκh hwU.1
    have h1 := hall κ hκ1 h hh hlt₁ w hwU θ hθ z hzR (W (w, θ, z)) h0 hd
      (fun t ht => ((htb t ht).trans (min_le_left _ _)).trans (by linarith [abs_nonneg t]))
      (fun t ht => by linarith [hre t ht]) x ν hxi hν
    refine h1.trans (div_le_div_of_nonneg_right ?_ hδ.le)
    rw [hCm]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hdu := norm_deriv_le_on_UsetO hκh hCm0 (hslice hPu) hbu hu
  -- the stable function
  obtain ⟨hPs, -⟩ := heqs κ hκ3 h hh hlt₃ W hW hWan z hz ν hν
  have hbs : ∀ w ∈ UsetO κ h, ‖Ps_fun W j ℓ ν h z (w, x, θ)‖ ≤ Cm / dltU w := by
    intro w hw
    have hwU := neg_mem_Uset (UsetO_subset κ h hw)
    obtain ⟨h0, hd, -, hre, htb⟩ := hW (-w) hwU (-θ) hθ' z hzR
    have hδ0 : 0 ≤ dltU (-w) := hκh.le.trans hwU.1
    have hδ : 0 < dltU w := lt_of_lt_of_le hκh (UsetO_subset κ h hw).1
    have h1 := hall' κ hκ2 h hh hlt₂ (-w) hwU (-θ) hθ' z hzR (W (-w, -θ, z)) h0 hd
      (fun t ht => ((htb t ht).trans (min_le_left _ _)).trans (by linarith [abs_nonneg t]))
      (fun t ht => by linarith [hre t ht]) x (-ν) hxi hν'
    rw [dltU_neg] at h1
    rw [Ps_fun_eq, norm_neg, reflUX_apply]
    refine h1.trans (div_le_div_of_nonneg_right ?_ hδ.le)
    rw [hCm]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hds := norm_deriv_le_on_UsetO hκh hCm0 (hslice hPs) hbs hu
  have hq : ((u, x, θ) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ) := hU3 u huO
  rw [fderiv_e1_eq_deriv (hPu _ hq).differentiableAt,
    fderiv_e1_eq_deriv (hPs _ hq).differentiableAt]
  exact ⟨hdu, hds⟩

/-- **Estimate (9.6)**: under the conditions of `lemma_9_1_step1_deriv_of_W`, at a point
`(u, x, θ)`, `u ∈ 𝒰^{1/16}_{2κ}`, where `|E^u - E^s| ≤ C₇ (δ²/h²) e^{2(κ₀ + 1)} e^{-2δ/h}`
(`E^s(u, θ) = E^u(-u, -θ)`; this bound is an assumption here; for `g` of period `π` it holds on
the segment `u = iy`, `|Im θ| < ρ₂/2`, by Lemma 8.1(4) with `N = 2`, `lemma_8_1_item4_TSol`), the
right-hand side
`S = -½ (E^u - E^s) ∂_u (𝒫^u + 𝒫^s)` of (9.5) satisfies
`|S| ≤ C₇ C e^{2(κ₀ + 1)} h^{-2} e^{-2δ/h}`. -/
theorem lemma_9_1_eq_9_6_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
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
          ∀ u ∈ Uset (1 / 16) (2 * κ) h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ, ∀ C₇ κ₀ : ℝ,
            ‖Eu (TSol g h) u θ z - Eu (TSol g h) (-u) (-θ) z‖
              ≤ C₇ * (dltU u ^ 2 / h ^ 2) * Real.exp (2 * (κ₀ + 1))
                * Real.exp (-(2 * dltU u / h)) →
            ‖-(1 / 2) * (Eu (TSol g h) u θ z - Eu (TSol g h) (-u) (-θ) z)
                * (fderiv ℂ (Pu_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ))
                  + fderiv ℂ (Ps_fun W j ℓ ν h z) (u, x, θ) ((1 : ℂ), (0 : ℂ), (0 : ℂ)))‖
              ≤ C₇ * C * Real.exp (2 * (κ₀ + 1)) * (1 / h ^ 2)
                * Real.exp (-(2 * dltU u / h)) := by
  obtain ⟨κS, h₃, C, hh₃, hC, hd⟩ := lemma_9_1_step1_deriv_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  refine ⟨max κS 1, h₃, C, hh₃, hC, ?_⟩
  intro κ hκ h hh hlt W hW hWan z hz ν hν u hu x hx θ hθ C₇ κ₀ hE
  have hκh : 0 < κ * h := mul_pos (by linarith [(le_max_right κS 1).trans hκ]) hh
  have hu' : 2 * κ * h ≤ dltU u ∧ |u.re| ≤ 1 / 16 * dltU u := hu
  have hδ : 0 < dltU u := by linarith
  obtain ⟨hdu, hds⟩ := hd κ ((le_max_left _ _).trans hκ) h hh hlt W hW hWan z hz ν hν u hu x hx
    θ hθ
  exact lemma_9_1_step2 hδ hh rfl hE hdu hds

end Separatrix.Dynamics
