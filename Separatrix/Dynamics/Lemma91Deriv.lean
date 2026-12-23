module

public import Separatrix.Dynamics.LabelHoloTSol
public import Separatrix.Dynamics.CauchyU
public import Separatrix.Dynamics.LocalAnalytic

/-!
# Lemma 9.1, Step 1, completed: `𝒫^u` is holomorphic in the label, `|∂_u 𝒫^u| ≤ C/δ²`

Step 1 of the proof of Lemma 9.1 ends with "by Cauchy's inequality,
`|∂_u 𝒫^b| ≤ C/δ(u)²` on `𝒰^{1/16}_{2κ}`". For the solution `TSol` of (E1) and the background
label trajectories `U(·; u)` this needs the holomorphy of
`𝒫^u(u, α) = ∫_{-∞}^0 φ(α + ωt) (1 - cos q⁰(U(t; u))) dt` in `u`, which follows from the
holomorphy of `U(t; u)` in `u` (`label_traj_holo_TSol`) by differentiation under the integral
sign with a majorant uniform on `𝒰°` (`differentiableOn_integral_of_bound`).

* `norm_deriv_le_on_UsetO`: Cauchy's inequality `|f'| ≤ (1024/31) C/δ²` on `𝒰^{1/16}_{2κ}` for `f`
  holomorphic only on the interior `𝒰°` of `𝒰^{1/8}_κ` (the discs of radius `δ/32` lie in `𝒰°`).
* `differentiableAt_cosq0`: `cos q⁰ = 1 - ψ₀²/2` is holomorphic where `cosh u ≠ 0`.
* `step1_integrand_le`: the pointwise majorant of Step 1 (`A/(δ - t)²` on `(-t_*, 0]`,
  `B e^{1.55 (t + t_*)}` for `t ≤ -t_*`).
* `integrableOn_step1_majorant`: the majorant is integrable on `(-∞, 0]`.
* `lemma_9_1_step1_holo_TSol`: **Step 1 in full for the unstable branch**: `𝒫^u(·, α)` is
  holomorphic on `𝒰°`, `|𝒫^u| ≤ C/δ` on `𝒰^{1/8}_κ` and `|∂_u 𝒫^u| ≤ (1024/31) C/δ²` on
  `𝒰^{1/16}_{2κ}`, with `C` independent of `h`, `u`, `α`, `ν`, `z`.
* `neg_mem_UsetO`, `lemma_9_1_step1_holo_stable_TSol`: the same for the stable branch `𝒫^s`, by
  reversibility (`𝒫^s(u) = 𝒫^u(-u)` for `(j, -ℓ)`, `-θ`, `-ν`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- **Cauchy's inequality on `𝒰^γ_κ` with holomorphy on the interior**: if `f` is holomorphic on
`𝒰° = {κh < δ, |Re u| < δ/8}` and `|f| ≤ C/δ` there, then `|f'(u)| ≤ (1024/31) C/δ(u)²` for
`u ∈ 𝒰^{1/16}_{2κ}`: the closed disc of radius `δ(u)/32` lies in `𝒰°`. -/
theorem norm_deriv_le_on_UsetO {f : ℂ → ℂ} {κ h C : ℝ} (hκh : 0 < κ * h) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f (UsetO κ h))
    (hb : ∀ w ∈ UsetO κ h, ‖f w‖ ≤ C / dltU w) {u : ℂ}
    (hu : u ∈ Uset (1 / 16) (2 * κ) h) :
    ‖deriv f u‖ ≤ 1024 / 31 * C / dltU u ^ 2 := by
  have hu' : 2 * κ * h ≤ dltU u ∧ |u.re| ≤ 1 / 16 * dltU u := hu
  have hδ : 0 < dltU u := by linarith
  have hsub := disc_subset_Uset hκh.le hu
  have hρ : 0 < dltU u / 32 := by positivity
  have hcl : closedBall u (dltU u / 32) ⊆ UsetO κ h := by
    intro w hw
    obtain ⟨-, hd⟩ := hsub w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre : |w.re| ≤ |u.re| + dltU u / 32 := by
      have h1 := Complex.abs_re_le_norm (w - u)
      rw [Complex.sub_re] at h1
      have h2 := abs_sub_abs_le_abs_sub w.re u.re
      linarith
    exact ⟨by linarith, by linarith⟩
  have hbound : ∀ z ∈ closedBall u (dltU u / 32), ‖f z‖ ≤ 32 / 31 * C / dltU u := by
    intro z hz
    obtain ⟨-, hz2⟩ := hsub z hz
    have h1 := hb z (hcl hz)
    have hz0 : 0 < dltU z := lt_of_lt_of_le (by positivity) hz2
    calc ‖f z‖ ≤ C / dltU z := h1
      _ ≤ C / (31 / 32 * dltU u) := div_le_div_of_nonneg_left hC (by positivity) hz2
      _ = 32 / 31 * C / dltU u := by field_simp
  have h := norm_deriv_le_of_closedBall hρ hf hcl hbound
  calc ‖deriv f u‖ ≤ 32 / 31 * C / dltU u / (dltU u / 32) := h
    _ = 1024 / 31 * C / dltU u ^ 2 := by field_simp; ring

/-- `cos q⁰ = 1 - ψ₀²/2` is holomorphic at the points where `cosh u ≠ 0`. -/
theorem differentiableAt_cosq0 {w : ℂ} (hw : Complex.cosh w ≠ 0) :
    DifferentiableAt ℂ cosq0 w := by
  unfold cosq0
  exact (differentiableAt_const 1).sub
    (((hasDerivAt_psi0 hw).differentiableAt.pow 2).div_const 2)

/-- **The pointwise majorant of Step 1**: along a label trajectory with
`|ψ₀(U(t))| ≤ 8(a + t_*)/(δ + |t|)` on `[-t_*, 0]` and `Re U(t) ≤ -ϱ₁ - 1 + 0.9 (t + t_*)` for
`t ≤ -t_*`, the integrand `φ(α + ωt)(1 - cos q⁰(U(t)))` is bounded by `B e^{1.55 (t + t_*)}`
for `t ≤ -t_*` and by `A/(δ - t)²` on `(-t_*, 0]`, `B = (25/2) Φ`, `A = Φ (8(a + t_*))²/2`,
`Φ = e^{(|j| + |ℓ|)σ + t_*/4}`. -/
theorem step1_integrand_le (j ℓ : ℤ) {σ ν₁ h tS ϱ₁ δ Φ : ℝ} {x ν θ : ℂ} {U : ℝ → ℂ}
    (hx : |x.im| ≤ σ) (hθσ : |θ.im| ≤ σ) (hν : ‖ν‖ ≤ ν₁) (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4)
    (hϱ₁ : 0 < ϱ₁) (hΦ : Φ = Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4))
    (hψ : ∀ t ∈ Icc (-tS) 0, ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (δ + |t|))
    (hre : ∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) (hδ0 : 0 < δ) {t : ℝ}
    (ht0 : t ≤ 0) :
    ‖cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (U t))‖
      ≤ if t ≤ -tS then 25 / 2 * Φ * Real.exp (31 / 20 * (t + tS))
        else Φ * (8 * (aSing + tS)) ^ 2 / 2 / (δ - t) ^ 2 := by
  have hΦ0 : 0 < Φ := by rw [hΦ]; exact Real.exp_pos _
  have hφ := norm_mode_line_le j ℓ (h := h) (t := t) hx hθσ hν hν₁
  have hcos : ‖1 - cosq0 (U t)‖ = ‖psi0 (U t)‖ ^ 2 / 2 := by
    unfold cosq0
    rw [show (1 : ℂ) - (1 - psi0 (U t) ^ 2 / 2) = psi0 (U t) ^ 2 / 2 by ring, norm_div,
      norm_pow, Complex.norm_ofNat]
  rw [norm_mul, hcos]
  rcases le_or_gt t (-tS) with h1 | h1
  · simp only [h1, ↓reduceIte]
    have hreU := hre t h1
    have hreU' : (U t).re ≤ -1 := by nlinarith
    have hp := norm_psi0_le_of_re_le hreU'
    have hp2 : ‖psi0 (U t)‖ ^ 2 / 2 ≤ 25 / 2 * Real.exp (2 * (U t).re) := by
      have h0 : 0 ≤ ‖psi0 (U t)‖ := norm_nonneg _
      have : ‖psi0 (U t)‖ ^ 2 ≤ (5 * Real.exp (U t).re) ^ 2 := pow_le_pow_left₀ h0 hp 2
      rw [mul_pow, ← Real.exp_natCast_mul] at this
      push_cast at this
      linarith
    have hexp1 : Real.exp (2 * (U t).re) ≤ Real.exp (9 / 5 * (t + tS)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have habs : |t| = -t := abs_of_nonpos ht0
    have hφ' : Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + |t| / 4)
        = Φ * Real.exp (-(1 / 4) * (t + tS)) := by
      rw [hΦ, ← Real.exp_add, habs]
      congr 1
      ring
    calc ‖cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))‖ * (‖psi0 (U t)‖ ^ 2 / 2)
        ≤ (Φ * Real.exp (-(1 / 4) * (t + tS))) * (25 / 2 * Real.exp (9 / 5 * (t + tS))) := by
          rw [← hφ']
          exact mul_le_mul hφ (hp2.trans (by gcongr)) (by positivity) (by positivity)
      _ = 25 / 2 * Φ * Real.exp (31 / 20 * (t + tS)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          ring_nf
  · simp only [not_le.mpr h1, ↓reduceIte]
    have hψt := hψ t ⟨h1.le, ht0⟩
    have habs : |t| = -t := abs_of_nonpos ht0
    rw [habs] at hψt
    have hdt : 0 < δ - t := by linarith
    have hψ2 : ‖psi0 (U t)‖ ^ 2 / 2 ≤ (8 * (aSing + tS)) ^ 2 / (2 * (δ - t) ^ 2) := by
      have h0 : 0 ≤ ‖psi0 (U t)‖ := norm_nonneg _
      have hle : ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (δ - t) := by
        rw [show δ + -t = δ - t by ring] at hψt
        exact hψt
      have := pow_le_pow_left₀ h0 hle 2
      rw [div_pow] at this
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have hφ2 : Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + |t| / 4) ≤ Φ := by
      rw [hΦ, habs]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ‖cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))‖ * (‖psi0 (U t)‖ ^ 2 / 2)
        ≤ Φ * ((8 * (aSing + tS)) ^ 2 / (2 * (δ - t) ^ 2)) :=
          mul_le_mul (hφ.trans hφ2) hψ2 (by positivity) hΦ0.le
      _ = Φ * (8 * (aSing + tS)) ^ 2 / 2 / (δ - t) ^ 2 := by
          field_simp

/-- The majorant of Step 1 is integrable on `(-∞, 0]` (for `δ > 0`, `t_* ≥ 0`). -/
theorem integrableOn_step1_majorant {A B tS δ : ℝ} (hδ : 0 < δ) (htS : 0 ≤ tS) :
    IntegrableOn (fun t : ℝ => if t ≤ -tS then B * Real.exp (31 / 20 * (t + tS))
      else A / (δ - t) ^ 2) (Iic 0) := by
  have hG1 : IntegrableOn (fun t : ℝ => if t ≤ -tS then B * Real.exp (31 / 20 * (t + tS))
      else A / (δ - t) ^ 2) (Iic (-tS)) := by
    have h : IntegrableOn (fun t : ℝ => B * Real.exp (31 / 20 * tS) * Real.exp (31 / 20 * t))
        (Iic (-tS)) :=
      (integrableOn_exp_mul_Iic (a := 31 / 20) (by norm_num) (-tS)).const_mul _
    refine h.congr_fun (fun t ht => ?_) measurableSet_Iic
    have ht' : t ≤ -tS := ht
    simp only [ht', ↓reduceIte]
    rw [mul_add, Real.exp_add]
    ring
  have hcont : ContinuousOn (fun t : ℝ => A / (δ - t) ^ 2) (Icc (-tS) 0) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro t ht
    have : 0 < δ - t := by linarith [ht.2]
    positivity
  have hG2 : IntegrableOn (fun t : ℝ => if t ≤ -tS then B * Real.exp (31 / 20 * (t + tS))
      else A / (δ - t) ^ 2) (Ioc (-tS) 0) := by
    refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht => ?_) measurableSet_Ioc
    simp only [not_le.mpr ht.1, ↓reduceIte]
  have hunion : Iic (-tS) ∪ Ioc (-tS) 0 = Iic (0 : ℝ) := Iic_union_Ioc_eq_Iic (by linarith)
  rw [← hunion]
  exact hG1.union hG2

/-- **Lemma 9.1, Step 1, in full, for the unstable branch** (the solution `TSol` of (E1)): there
are `κ_*`, `h₃ > 0` and `C ≥ 0` such that for `κ ≥ κ_*`, `0 < h < h₃`, `θ ∈ 𝕋_σ`, `|z| ≤ R₀` the
background label trajectories `U(·; u)`, `u ∈ 𝒰^{1/8}_κ`, give a function
`𝒫^u(u, α) = ∫_{-∞}^0 φ(α + ωt)(1 - cos q⁰(U(t; u))) dt` (`φ = e^{i(jα₁ + ℓα₂)}`, `|Im x| ≤ σ`,
`|ν| ≤ ν₁`) that is holomorphic in `u` on the interior `𝒰°`, with `|𝒫^u| ≤ C/δ(u)` on
`𝒰^{1/8}_κ` and `|∂_u 𝒫^u| ≤ (1024/31) C/δ(u)²` on `𝒰^{1/16}_{2κ}`. -/
theorem lemma_9_1_step1_holo_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Uf : ℂ → ℝ → ℂ, (∀ u₀ ∈ Uset (1 / 8) κ h, Uf u₀ 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt (Uf u₀) (1 + Eu (TSol g h) (Uf u₀ t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖Uf u₀ t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) ∧
          ∀ t ≤ -tS, (Uf u₀ t).re ≤ -ϱ₁ - 1) ∧
        ∀ x ν : ℂ, |x.im| ≤ σ → ‖ν‖ ≤ ν₁ →
          DifferentiableOn ℂ (fun u => ∫ t in Iic (0 : ℝ),
            cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf u t)))
            (UsetO κ h) ∧
          (∀ u ∈ Uset (1 / 8) κ h, ‖∫ t in Iic (0 : ℝ),
            cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf u t))‖
              ≤ C / dltU u) ∧
          ∀ u ∈ Uset (1 / 16) (2 * κ) h, ‖deriv (fun u => ∫ t in Iic (0 : ℝ),
            cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf u t))) u‖
              ≤ 1024 / 31 * C / dltU u ^ 2 := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  obtain ⟨κS₁, h₁, hh₁, hholo⟩ := label_traj_holo_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κS₂, h₂, C, hh₂, hall⟩ := lemma_9_1_step1_all_TSol hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κ₁, h₄, C_E, hκ₁1, hh₄, -, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ htS1
  obtain ⟨Φ, hΦ⟩ : ∃ x : ℝ, x = Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4) := ⟨_, rfl⟩
  refine ⟨max (max κS₁ κS₂) (max (2 * κ₁) 1), min (min h₁ h₂) h₄, max C 0,
    lt_min (lt_min hh₁ hh₂) hh₄, le_max_right _ _, ?_⟩
  intro κ hκ h hh hlt θ hθ z hz
  have hκ1 : κS₁ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ2 : κS₂ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκ3 : 2 * κ₁ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ4 : 1 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hlt₁ : h < h₁ := (lt_of_lt_of_le hlt (min_le_left _ _)).trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := (lt_of_lt_of_le hlt (min_le_left _ _)).trans_le (min_le_right _ _)
  have hlt₄ : h < h₄ := lt_of_lt_of_le hlt (min_le_right _ _)
  have hT := hsol h hh hlt₄
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκ₁h : 0 ≤ κ₁ * h := mul_nonneg (by linarith) hh.le
  obtain ⟨Uf, hUf, hUh⟩ := hholo κ hκ1 h hh hlt₁ θ hθ z hz
  -- the trajectories avoid the zeros of `cosh`
  have hcosh : ∀ u ∈ Uset (1 / 8) κ h, ∀ t ≤ 0, Complex.cosh (Uf u t) ≠ 0 := by
    intro u hu t ht
    refine cosh_ne_zero_of_D (ϱ₂ := 2 * tS + 1) hϱ₁.le hκ₁h ?_
    rcases le_or_gt (-tS) t with h1 | h1
    · have hκ₁δ : κ₁ * h ≤ dltU u / 2 := by
        have := hu.1
        nlinarith
      have htb := ((hUf u hu).2.2.2.2 t ⟨h1, ht⟩).trans (min_le_left _ _)
      have htb' : ‖Uf u t - u - t‖ ≤ (dltU u + |t|) / 8 := by
        have : 0 ≤ dltU u + |t| := by linarith [abs_nonneg t, hu.1]
        linarith
      have := lemma_5_1_step1 (ξ := Uf u t - u - t) hu hκh hκ₁δ ht h1 htb'
      rw [show u + (t : ℂ) + (Uf u t - u - t) = Uf u t by ring] at this
      exact Or.inr this
    · have := (hUf u hu).2.2.2.1 t h1.le
      left
      change (Uf u t).re < -ϱ₁
      nlinarith
  have hprops : ∀ u₀ ∈ Uset (1 / 8) κ h, Uf u₀ 0 = u₀ ∧
      (∀ t ≤ 0, HasDerivAt (Uf u₀) (1 + Eu (TSol g h) (Uf u₀ t) (θ + t / h) z) t) ∧
      (∀ t ∈ Icc (-tS) 0, ‖Uf u₀ t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) ∧
      ∀ t ≤ -tS, (Uf u₀ t).re ≤ -ϱ₁ - 1 := by
    intro u₀ hu₀
    obtain ⟨h0, hd, -, hre, htb⟩ := hUf u₀ hu₀
    refine ⟨h0, hd, fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := (htb t ht).trans (min_le_left _ _)
      have : 0 ≤ dltU u₀ + |t| := by linarith [abs_nonneg t, hu₀.1]
      linarith
    · have := hre t ht
      nlinarith
  refine ⟨Uf, hprops, fun x ν hx hν => ?_⟩
  -- the bound `C/δ`
  have hbound : ∀ u ∈ Uset (1 / 8) κ h, ‖∫ t in Iic (0 : ℝ),
      cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf u t))‖
        ≤ max C 0 / dltU u := by
    intro u hu
    obtain ⟨h0, hd, htb, hre⟩ := hprops u hu
    have h1 := hall κ hκ2 h hh hlt₂ u hu θ hθ z hz (Uf u) h0 hd htb hre x ν hx hν
    have hδ : 0 < dltU u := lt_of_lt_of_le hκh hu.1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hδ.le)
  -- the holomorphy: differentiation under the integral sign
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
      if t ≤ -tS then 25 / 2 * Φ * Real.exp (31 / 20 * (t + tS))
      else Φ * (8 * (aSing + tS)) ^ 2 / 2 / (κ * h - t) ^ 2 := ⟨_, rfl⟩
  have hGi : Integrable G (volume.restrict (Iic 0)) := by
    rw [hG]
    exact integrableOn_step1_majorant hκh htS0
  have hdiff : DifferentiableOn ℂ (fun u => ∫ t in Iic (0 : ℝ),
      cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf u t))) (UsetO κ h) := by
    refine differentiableOn_integral_of_bound (isOpen_UsetO κ h) (fun u hu => ?_) hGi ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Iic
      have hu' := UsetO_subset κ h hu
      have hc := hcosh u hu' t ht
      have h1 : ContinuousAt (Uf u) t := ((hUf u hu').2.1 t ht).continuousAt
      have h2 : ContinuousAt (fun t => cosq0 (Uf u t)) t :=
        (differentiableAt_cosq0 hc).continuousAt.comp h1
      have h3 : ContinuousAt (fun t : ℝ => cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))) t := by
        fun_prop
      exact (h3.mul (continuousAt_const.sub h2)).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht u hu => ?_)
      have ht0 : t ≤ 0 := ht
      have hu' := UsetO_subset κ h hu
      have hδ : 0 < dltU u := lt_of_lt_of_le hκh hu'.1
      have h1 := step1_integrand_le j ℓ (h := h) hx hθ.le hν hν₁ hϱ₁ hΦ (hUf u hu').2.2.1
        (hUf u hu').2.2.2.1 hδ ht0
      refine h1.trans ?_
      rw [hG]
      rcases le_or_gt t (-tS) with h2 | h2
      · simp only [h2, ↓reduceIte, le_refl]
      · simp only [not_le.mpr h2, ↓reduceIte]
        have hΦ0 : 0 < Φ := by rw [hΦ]; exact Real.exp_pos _
        have hkt : 0 < κ * h - t := by linarith
        have hle : (κ * h - t) ^ 2 ≤ (dltU u - t) ^ 2 := by
          have : κ * h - t ≤ dltU u - t := by linarith [hu'.1]
          exact pow_le_pow_left₀ hkt.le this 2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : t ≤ 0 := ht
      intro u hu
      have hu' := UsetO_subset κ h hu
      have hc := hcosh u hu' t ht0
      have h1 : DifferentiableAt ℂ (fun u => Uf u t) u :=
        (hUh t ht0).differentiableAt ((isOpen_UsetO κ h).mem_nhds hu)
      have h2 : DifferentiableAt ℂ (cosq0 ∘ fun u => Uf u t) u :=
        (differentiableAt_cosq0 hc).comp u h1
      exact ((differentiableAt_const _).mul ((differentiableAt_const 1).sub h2)
        ).differentiableWithinAt
  refine ⟨hdiff, hbound, fun u hu => ?_⟩
  exact norm_deriv_le_on_UsetO hκh (le_max_right _ _) hdiff
    (fun w hw => hbound w (UsetO_subset κ h hw)) hu

theorem neg_mem_UsetO {κ h : ℝ} {u : ℂ} (hu : u ∈ UsetO κ h) : -u ∈ UsetO κ h := by
  refine ⟨?_, ?_⟩
  · rw [dltU_neg]
    exact hu.1
  · rw [dltU_neg, Complex.neg_re, abs_neg]
    exact hu.2

/-- **Lemma 9.1, Step 1, in full, for the stable branch**: by reversibility (5.10) the stable
half-trajectory with label `u` and phase `θ` is `q^s(t) = 2π - q⁰(U^m(-t; u))`, `t ≥ 0`, where
`U^m(·; u)` is the unstable label trajectory with `U^m(0) = -u` and phase `-θ`. The function
`𝒫^s(u, α) = ∫_0^∞ φ(α + ωt)(1 - cos q^s(t)) dt` equals `𝒫^u(-u)` for `(j, -ℓ)`, `-θ`, `-ν`
(the substitution `t ↦ -t`), hence it is holomorphic on `𝒰°`, `|𝒫^s| ≤ C/δ` on `𝒰^{1/8}_κ` and
`|∂_u 𝒫^s| ≤ (1024/31) C/δ²` on `𝒰^{1/16}_{2κ}`. -/
theorem lemma_9_1_step1_holo_stable_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly}
    (hg : g.MeanZero) {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ)
    {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∃ Um : ℂ → ℝ → ℂ, (∀ u₀ ∈ Uset (1 / 8) κ h, Um u₀ 0 = -u₀ ∧
          (∀ t ≤ 0, HasDerivAt (Um u₀) (1 + Eu (TSol g h) (Um u₀ t) (-θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖Um u₀ t - -u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) ∧
          ∀ t ≤ -tS, (Um u₀ t).re ≤ -ϱ₁ - 1) ∧
        ∀ x ν : ℂ, |x.im| ≤ σ → ‖ν‖ ≤ ν₁ →
          DifferentiableOn ℂ (fun u => ∫ t in Ioi (0 : ℝ),
            cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Um u (-t))))
            (UsetO κ h) ∧
          (∀ u ∈ Uset (1 / 8) κ h, ‖∫ t in Ioi (0 : ℝ),
            cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Um u (-t)))‖
              ≤ C / dltU u) ∧
          ∀ u ∈ Uset (1 / 16) (2 * κ) h, ‖deriv (fun u => ∫ t in Ioi (0 : ℝ),
            cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Um u (-t)))) u‖
              ≤ 1024 / 31 * C / dltU u ^ 2 := by
  obtain ⟨κS, h₃, C, hh₃, hC, hst⟩ := lemma_9_1_step1_holo_TSol hR₀ hg hσ hϱ₁ htS j (-ℓ) hν₁
  refine ⟨κS, h₃, C, hh₃, hC, fun κ hκ h hh hlt θ hθ z hz => ?_⟩
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨Uf, hprops, hmain⟩ := hst κ hκ h hh hlt (-θ) hθ' z hz
  refine ⟨fun u => Uf (-u), fun u₀ hu₀ => ?_, fun x ν hx hν => ?_⟩
  · obtain ⟨h0, hd, htb, hre⟩ := hprops (-u₀) (neg_mem_Uset hu₀)
    refine ⟨h0, hd, fun t ht => ?_, hre⟩
    have := htb t ht
    rwa [dltU_neg] at this
  obtain ⟨hd, hb, hder⟩ := hmain x (-ν) hx (by rwa [norm_neg])
  -- the substitution `t ↦ -t`
  have hident : ∀ u : ℂ, ∫ t in Ioi (0 : ℝ),
      cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf (-u) (-t)))
      = ∫ t in Iic (0 : ℝ), cexp (I * (j * (x + -ν * t) + ((-ℓ : ℤ) : ℂ) * (-θ + t / h)))
          * (1 - cosq0 (Uf (-u) t)) := by
    intro u
    have hsub := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ =>
      cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf (-u) (-t))))
    rw [neg_zero] at hsub
    rw [← hsub]
    congr 1
    funext s
    simp only [Complex.ofReal_neg, neg_neg]
    congr 2
    push_cast
    ring
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun w => ∫ t in Iic (0 : ℝ),
      cexp (I * (j * (x + -ν * t) + ((-ℓ : ℤ) : ℂ) * (-θ + t / h))) * (1 - cosq0 (Uf w t)) :=
    ⟨_, rfl⟩
  rw [← hP] at hd hder
  have hfun : (fun u => ∫ t in Ioi (0 : ℝ),
      cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Uf (-u) (-t))))
      = fun u => P (-u) := by
    funext u
    rw [hident u, hP]
  refine ⟨?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hfun]
    exact hd.comp (differentiableOn_neg _) fun u hu => neg_mem_UsetO hu
  · rw [hident u]
    have := hb (-u) (neg_mem_Uset hu)
    rwa [dltU_neg] at this
  · rw [hfun, deriv_comp_neg, norm_neg]
    have := hder (-u) (neg_mem_Uset hu)
    rwa [dltU_neg] at this

end Separatrix.Dynamics
