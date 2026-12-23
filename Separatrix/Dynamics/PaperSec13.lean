module

public import Separatrix.Dynamics.Main
public import Separatrix.Dynamics.PaperRemark103

/-!
# Sections 1.3 and 13.1: first order and the series in the amplitude of the strong term

* `Main.first_order_asymptotics`: if `ε' = ε'(η) → 0` as `η → 0+`, then the splitting is given by
  first-order perturbation theory,
  `Δ = [-(32π|ω̄₂|/g³) A_f p̂_f,1 + o(1)] ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)]`, `ε = η^c` (Section 1.3).
* `c2F`: the coefficient `[τ²] F` of the determinant `F = det ∂²_α 𝒟(0, 0)` as a function of the
  complex amplitude `z` of the background.
* `c2F_uniform`: `[τ²] F/L_h → -8 A_f G_{M, p_f}(z)` uniformly on the discs `|z| ≤ R₀`.
* `Main.remark_13_1`: **Remark 13.1**,
  `lim_{h → 0} [τ² z^j] F/L_h = -8 A_f [μ^j] G_{M, p_f}` for every `j`. The paper only sketches the
  argument.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The entries of the Hessian are analytic in `(z, τ)` -/

/-- The entries `D₁₁`, `D₁₂`, `D₂₂` are jointly analytic in the amplitudes `(z, τ)` for `|z| < R₀`,
`|τ| < e`, with `e` independent of `h` and `ν`. -/
theorem entries_zt_joint {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ e h₁ : ℝ, 0 < e ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Two.D11 M f h p.1 ν p.2) (ball 0 R₀ ×ˢ ball 0 e) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Two.D12 M f h p.1 ν p.2) (ball 0 R₀ ×ˢ ball 0 e) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Two.D22 M f h p.1 ν p.2) (ball 0 R₀ ×ˢ ball 0 e) := by
  obtain ⟨e, h₁, C, he, hh₁, hC, hreal⟩ := Two.exists_gen_real (M := M) (b := Two.bf f 1)
    (R₀ := R₀) hM (fun k => by unfold Two.bf; positivity) (Two.summable_bf f 1 1) hR₀
  refine ⟨e, h₁, he, hh₁, fun h hh hlt ν => ?_⟩
  obtain ⟨S, S', -, hnS', hone, hpar⟩ := hreal h hh hlt ν
  have hbd : ∀ z ∈ ball (0 : ℂ) R₀, ∀ τ ∈ ball (0 : ℂ) e,
      Two.ProfBd M R₀ (Two.bf f 1) e (Two.cMf M f z τ) := fun z hz τ hτ k => by
    refine (Two.norm_cMf_le M f (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp hτ).le k).trans
      (le_of_eq ?_)
    unfold Two.bf
    ring
  have hsol := fun z hz τ hτ => hone _ (hbd z hz τ hτ)
  -- the families in `z` and in `τ`
  have hZ := fun τ (hτ : τ ∈ ball (0 : ℂ) e) => Two.gen_entries (c := fun z => Two.cMf M f z τ) hnS'
    isOpen_ball (fun z hz => ⟨(hsol z hz τ hτ).1, (hsol z hz τ hτ).2.1⟩)
    (fun k u hu => (hpar _ isOpen_ball (fun z => Two.cMf M f z τ) (fun z hz => hbd z hz τ hτ)
      (fun k => by
        unfold Two.cMf
        split_ifs
        · exact (differentiableOn_id.mul_const _).add_const _
        · exact differentiableOn_const _) k u hu).2)
  have hT := fun z (hz : z ∈ ball (0 : ℂ) R₀) => Two.gen_entries (c := fun τ => Two.cMf M f z τ)
    hnS' isOpen_ball (fun τ hτ => ⟨(hsol z hz τ hτ).1, (hsol z hz τ hτ).2.1⟩)
    (fun k u hu => (hpar _ isOpen_ball (fun τ => Two.cMf M f z τ) (fun τ hτ => hbd z hz τ hτ)
      (fun k => (differentiableOn_id.mul_const _).const_add _) k u hu).2)
  have hU : IsOpen (ball (0 : ℂ) R₀ ×ˢ ball (0 : ℂ) e) := isOpen_ball.prod isOpen_ball
  refine ⟨?_, ?_, ?_⟩
  · exact osgood2_of_bounded (f := fun p : ℂ × ℂ => Two.D11 M f h p.1 ν p.2) hU
      (fun p hp => ((hZ p.2 hp.2).2.2.2 p.1 hp.1).1)
      (fun p hp => (hZ p.2 hp.2).1.differentiableAt (isOpen_ball.mem_nhds hp.1))
      (fun p hp => (hT p.1 hp.1).1.differentiableAt (isOpen_ball.mem_nhds hp.2))
  · exact osgood2_of_bounded (f := fun p : ℂ × ℂ => Two.D12 M f h p.1 ν p.2) hU
      (fun p hp => ((hZ p.2 hp.2).2.2.2 p.1 hp.1).2.1)
      (fun p hp => (hZ p.2 hp.2).2.1.differentiableAt (isOpen_ball.mem_nhds hp.1))
      (fun p hp => (hT p.1 hp.1).2.1.differentiableAt (isOpen_ball.mem_nhds hp.2))
  · exact osgood2_of_bounded (f := fun p : ℂ × ℂ => Two.D22 M f h p.1 ν p.2) hU
      (fun p hp => ((hZ p.2 hp.2).2.2.2 p.1 hp.1).2.2)
      (fun p hp => (hZ p.2 hp.2).2.2.1.differentiableAt (isOpen_ball.mem_nhds hp.1))
      (fun p hp => (hT p.1 hp.1).2.2.1.differentiableAt (isOpen_ball.mem_nhds hp.2))

/-! ## The coefficient of `τ²` -/

/-- **`[τ²] F`** for `F(τ) = D₁₁D₂₂ - D₁₂² = det ∂²_α 𝒟(0, 0)`, the background `zM` and the weak
perturbation `τf`. -/
def c2F (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (z : ℂ) : ℂ :=
  iteratedDeriv 2 (fun τ => Two.D11 M f h z ν τ * Two.D22 M f h z ν τ - Two.D12 M f h z ν τ ^ 2) 0
    / 2

/-- For small `h` the determinant of Definition 6.3 is `D₁₁D₂₂ - D₁₂²` near `τ = 0`, so `c2F` is the
coefficient of `τ²` of `det ∂²_α 𝒟(0, 0)`. -/
theorem c2F_eq {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → c2F M f h ν z
      = iteratedDeriv 2 (fun τ =>
        (hessM (Two.Dsym (Two.TF (Two.cMf M f z τ) (ν, 1 / h)) 0) 0).det) 0 / 2 := by
  obtain ⟨h₁, hh₁, hsm⟩ := Two.exists_small_sol hM f (R₀ := R₀) hR₀
  refine ⟨h₁, hh₁, fun h hh hlt ν z hz => ?_⟩
  unfold c2F
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hh] with τ hτ
  obtain ⟨B, B', hIs⟩ := (hsm h hh hlt ν z τ hz (mem_closedBall_zero_iff.mp hτ)).sol
  exact (Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
    (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))).symm

/-- `z ↦ [τ²] F` is analytic for `|z| < R₀` and small `h`. -/
theorem c2F_analytic {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      DifferentiableOn ℂ (c2F M f h ν) (ball 0 R₀) := by
  obtain ⟨e, h₁, he, hh₁, hent⟩ := entries_zt_joint hM f hR₀
  refine ⟨h₁, hh₁, fun h hh hlt ν => ?_⟩
  obtain ⟨a11, a12, a22⟩ := hent h hh hlt ν
  obtain ⟨F, hF⟩ : ∃ F : ℂ × ℂ → ℂ, F = fun p =>
      Two.D11 M f h p.1 ν p.2 * Two.D22 M f h p.1 ν p.2 - Two.D12 M f h p.1 ν p.2 ^ 2 := ⟨_, rfl⟩
  have hFa : AnalyticOnNhd ℂ F (ball 0 R₀ ×ˢ ball 0 e) := by
    rw [hF]
    exact fun p hp => ((a11 p hp).mul (a22 p hp)).sub ((a12 p hp).pow 2)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) e := mem_ball_self he
  have key : ∀ z ∈ ball (0 : ℂ) R₀, c2F M f h ν z
      = dir2 (0, 1) (dir2 (0, 1) F) (z, 0) / 2 := by
    intro z hz
    unfold c2F
    rw [iteratedDeriv_two_eq]
    congr 1
    have h1 : (fun τ => Two.D11 M f h z ν τ * Two.D22 M f h z ν τ - Two.D12 M f h z ν τ ^ 2)
        = fun τ => F (z, τ) := by rw [hF]
    have h2 : deriv (fun τ => F (z, τ)) =ᶠ[𝓝 0] fun τ => dir2 (0, 1) F (z, τ) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with τ hτ
      exact (hasDerivAt_dir2_snd (hFa (z, τ) ⟨hz, hτ⟩).differentiableAt).deriv
    rw [h1, h2.deriv_eq]
    exact (hasDerivAt_dir2_snd (analyticAt_dir2 (hFa (z, 0) ⟨hz, h0⟩)
      (0, 1)).differentiableAt).deriv
  intro z hz
  have h3 : AnalyticAt ℂ (fun z => dir2 (0, 1) (dir2 (0, 1) F) (z, 0) / 2) z :=
    (AnalyticAt.comp (g := dir2 (0, 1) (dir2 (0, 1) F)) (f := fun z : ℂ => ((z, 0) : ℂ × ℂ))
      (x := z) (analyticAt_dir2 (analyticAt_dir2 (hFa (z, 0) ⟨hz, h0⟩) (0, 1)) (0, 1))
      (analyticAt_id.prod analyticAt_const)).div_const
  refine (h3.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact key w hw

/-- **`[τ²] F/L_h → -8 A_f G(z)` uniformly on the discs `|z| ≤ R₀`** and in `|ν| ≤ ν₀ h`
(formula (10.7) for complex `z`). -/
theorem c2F_uniform {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {G : ℂ → ℂ}
    (hconv : ∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (Gh92 M f.pf) G (𝓝[>] 0) (ball 0 R))
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖c2F M f h ν z - (-8 * f.Af * G z) * Lh h‖ ≤ ε * Lh h := by
  obtain ⟨φ, hφ, hφs⟩ := exists_surj_disc hR₀.le
  have key := tau2_coeff (c₂ := fun h t ν => c2F M f h ν (φ t))
    (dB := fun h t ν => Two.D22 M f h (φ t) ν 0)
    (K11 := fun h t ν => iteratedDeriv 2 (Two.D11 M f h (φ t) ν) 0 / 2)
    (E11 := fun h t ν => deriv (Two.D11 M (Two.evenPart f) h (φ t) ν) 0)
    (E12 := fun h t ν => deriv (Two.D12 M (Two.evenPart f) h (φ t) ν) 0)
    (E22 := fun h t ν => deriv (Two.D22 M (Two.evenPart f) h (φ t) ν) 0)
    (O11 := fun h t ν => deriv (Two.D11 M f h (φ t) ν) 0
      - deriv (Two.D11 M (Two.evenPart f) h (φ t) ν) 0)
    (O12 := fun h t ν => deriv (Two.D12 M f h (φ t) ν) 0
      - deriv (Two.D12 M (Two.evenPart f) h (φ t) ν) 0)
    (O22 := fun h t ν => deriv (Two.D22 M f h (φ t) ν) 0
      - deriv (Two.D22 M (Two.evenPart f) h (φ t) ν) 0)
    (A := f.Af) (G := fun t => G (φ t)) (P := 2)
    (fun _ ν₁ _ hν₁ => by
      obtain ⟨C, h₁, hh₁, H⟩ := Two.section_10_inputs hM0 (periodN_two hM) f hR₀ hν₁
      refine ⟨C, h₁, hh₁, fun h hh hlt t _ ν hν => ?_⟩
      obtain ⟨hc11, hc12, hc22, -, z11, z12, hdB, -, hK, b11, b12, b22, e11, e12, e22, hdetE⟩ :=
        H h hh hlt (φ t) (hφ t) ν hν
      obtain ⟨-, -, hF2⟩ := det_coeffs (pow_pos hh 2) hc11.differentiableOn hc12.differentiableOn
        hc22.differentiableOn z11 z12
      refine ⟨?_, b11, b12, b22, e11, e12, e22, hdetE, hdB, hK⟩
      unfold c2F
      rw [hF2]
      ring)
    (fun _ ν₁ _ hν₁ ε₁ hε₁ => by
      obtain ⟨h₁, hh₁, H⟩ := Two.formula_10_4_complex hM0 hM f hconv hR₀ hν₁ hε₁
      exact ⟨h₁, hh₁, fun h hh hlt t _ ν hν => H h hh hlt (φ t) (hφ t) ν hν⟩)
  obtain ⟨h₀, hh₀, hmain⟩ := key 1 ν₀ one_pos hν₀ ε hε
  refine ⟨h₀, hh₀, fun h hh hlt z hz ν hν => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hφs z hz
  exact hmain h hh hlt t ht ν hν

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real Nat

/-- **Remark 13.1**: for `M` with zero mean and period `π`, every even `f` and every `j`,
`lim_{h → 0} [τ² z^j] F/L_h = -8 A_f [μ^j] G_{M, p_f}`, where `F(h, z, ν, τ)` is the determinant
`det ∂²_α 𝒟(0, 0)`, `ν = ν₁ h` with a fixed `ν₁` (as in the problem, `ν₁ = ω̄₁ω̄₂/g²`), and
`[μ^j] G_{M, p_f} = 4π Σ_k p̂_k Ê^{[1-k]}_{(j)}(1)` is the coefficient of the series (1.12). -/
theorem remark_13_1 {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) (ν₁ : ℝ)
    (j : ℕ) :
    Tendsto (fun h : ℝ => iteratedDeriv j (c2F M f h (ν₁ * h)) 0 / (j ! : ℂ) / (Lh h : ℂ)) (𝓝[>] 0)
      (𝓝 (-8 * f.Af * (4 * π * (Gterm M f.pf j : ℂ)))) := by
  have hp := Two.pf_oddHarmonics f
  obtain ⟨G, hG, hconv, htay⟩ := lemma_9_2_item3_TSol E2_holds hM0 hM hp
  obtain ⟨P, -, hP, hP1⟩ := theorem_4_item_2_chiStokes E2_holds hM0 hM hp j
  have hGj : iteratedDeriv j G 0 / (j ! : ℂ) = 4 * π * (Gterm M f.pf j : ℂ) := by
    rw [htay j P hP, hP1]
  obtain ⟨h₁, hh₁, han⟩ := c2F_analytic hM0 f (R₀ := 2) two_pos.le
  -- the family extended by zero to the values of `h` that are not small
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℂ → ℂ, Φ = fun h z =>
      if 0 < h ∧ h < h₁ then c2F M f h (ν₁ * h) z / (Lh h : ℂ) else 0 := ⟨_, rfl⟩
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hΦd : ∀ h, DiffContOnCl ℂ (Φ h) (ball 0 1) := by
    intro h
    rw [hΦ]
    by_cases hc : 0 < h ∧ h < h₁
    · simp only [hc, and_self, ite_true]
      exact ((han h hc.1 hc.2 _).div_const _).diffContOnCl_ball hsub
    · simp only [hc, ite_false]
      exact diffContOnCl_const
  have hf : DiffContOnCl ℂ (fun z => -8 * f.Af * G z) (ball 0 1) :=
    (hG.const_mul (-8 * (f.Af : ℂ))).diffContOnCl
  have hun : TendstoUniformlyOn Φ (fun z => -8 * f.Af * G z) (𝓝[>] 0) (sphere 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨h₀, hh₀, H⟩ := c2F_uniform hM0 hM f hconv (R₀ := 1) (ν₀ := |ν₁| + 1) (ε := ε / 2)
      one_pos (by positivity) (by positivity)
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₀ h₁ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh z hz
    have hh : 0 < h := hh
    obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
    have hL := Lh_pos hh
    have hLc : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have h2 := H h hh l1 z (mem_sphere_zero_iff_norm.mp hz).le (ν₁ * h) (by
      rw [abs_mul, abs_of_pos hh]
      nlinarith [abs_nonneg ν₁])
    rw [hΦ]
    simp only [hh, l2, and_self, ite_true]
    rw [dist_comm, dist_eq_norm]
    have e : c2F M f h (ν₁ * h) z / (Lh h : ℂ) - -8 * f.Af * G z
        = (c2F M f h (ν₁ * h) z - (-8 * f.Af * G z) * Lh h) / (Lh h : ℂ) := by
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_lt_iff₀ hL]
    nlinarith
  have h3 := (taylor_coeff_tendsto one_pos hΦd hf hun j).div_const (j ! : ℂ)
  have e3 : iteratedDeriv j (fun z => -8 * f.Af * G z) 0 / (j ! : ℂ)
      = -8 * f.Af * (4 * π * (Gterm M f.pf j : ℂ)) := by
    rw [iteratedDeriv_const_mul_field, mul_div_assoc, hGj]
  rw [e3] at h3
  refine h3.congr' ?_
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < h₁ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh₁)
  filter_upwards [hev, self_mem_nhdsWithin] with h l2 hh
  have hh : 0 < h := hh
  have e4 : Φ h = fun z => (Lh h : ℂ)⁻¹ * c2F M f h (ν₁ * h) z := by
    rw [hΦ]
    funext z
    simp only [hh, l2, and_self, ite_true]
    rw [div_eq_inv_mul]
  rw [e4, iteratedDeriv_const_mul_field]
  ring

/-- **First-order perturbation theory** (Sections 1.3 and 13.1): in the setting of Theorem 1, if
the amplitude of the strong term `ε' = ε'(η)` tends to zero as `η → 0+`, then
`Δ(η^c, ε'(η), η) = [-(32π|ω̄₂|/g³) A_f p̂_f,1 + o(1)] η^{2c - 1/2} exp[-π|ω̄₂|/(2g√η)]`, `c > 4`.
The coefficient does not depend on `m`. -/
theorem first_order_asymptotics (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 4 < c) {e : ℝ → ℝ}
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
      (∀ α, IsWuTraj J g (Vpert (η ^ c) (e η) (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        (Iu α)) →
      (∀ α, IsWsTraj J g (Vpert (η ^ c) (e η) (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)
        (Is α)) →
      |splitDet (Vpert (η ^ c) (e η) (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
          - -(32 * π * |ω₂| / g ^ 3) * f.Af * f.pf.coeff 1
            * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
        ≤ δ * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η)))) := by
  obtain ⟨-, -, -, hS⟩ := theorem_1 f m hm J g ω₁ ω₂ c 1 hJ hg hω₂ hc one_pos
  obtain ⟨⟨G, hG, hreal⟩, hG0, -⟩ := prop_1_2_i f hm
  -- the coefficient is continuous in the amplitude
  have hcont : Continuous fun μ : ℝ => Gfun (dilate2 m) f.pf μ := by
    have h1 : (fun μ : ℝ => Gfun (dilate2 m) f.pf μ) = fun μ : ℝ => (G μ).re := by
      funext μ
      rw [← hreal μ, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp (hG.continuous.comp Complex.continuous_ofReal)
  have hlim : Tendsto (fun η => -(8 * |ω₂| / g ^ 3) * f.Af
      * Gfun (dilate2 m) f.pf (e η / (J * g ^ 2))) (𝓝[>] 0)
      (𝓝 (-(32 * π * |ω₂| / g ^ 3) * f.Af * f.pf.coeff 1)) := by
    have h1 : Tendsto (fun η => e η / (J * g ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have := he.div_const (J * g ^ 2)
      rwa [zero_div] at this
    have h2 := (hcont.tendsto 0).comp h1
    rw [hG0] at h2
    have h3 := h2.const_mul (-(8 * |ω₂| / g ^ 3) * f.Af)
    have h4 : -(8 * |ω₂| / g ^ 3) * f.Af * (4 * π * f.pf.coeff 1)
        = -(32 * π * |ω₂| / g ^ 3) * f.Af * f.pf.coeff 1 := by ring
    rw [h4] at h3
    exact h3
  have h5 : ∀ᶠ η in 𝓝[>] (0 : ℝ), e η ∈ Icc (-1 : ℝ) 1 :=
    he.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hS (δ / 2) (by positivity), h5, (Metric.tendsto_nhds.mp hlim) (δ / 2)
    (by positivity), self_mem_nhdsWithin] with η h6 h7 h8 hη φu Iu φs Is hu hs
  have h9 := (h6 (e η) h7 φu Iu φs Is hu hs).2
  have hη0 : 0 < η := hη
  obtain ⟨X, hX⟩ : ∃ X, X = η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))) :=
    ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at h9 ⊢
  rw [Real.dist_eq] at h8
  obtain ⟨a, ha⟩ : ∃ a, a = -(8 * |ω₂| / g ^ 3) * f.Af
      * Gfun (dilate2 m) f.pf (e η / (J * g ^ 2)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -(32 * π * |ω₂| / g ^ 3) * f.Af * f.pf.coeff 1 := ⟨_, rfl⟩
  rw [← ha] at h8 h9
  rw [← hb] at h8 ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = splitDet (Vpert (η ^ c) (e η) (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
    φu φs := ⟨_, rfl⟩
  rw [← hD] at h9 ⊢
  have e1 : D - b * X = (D - a * X) + (a - b) * X := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hX0]
  nlinarith

end Separatrix.Main
