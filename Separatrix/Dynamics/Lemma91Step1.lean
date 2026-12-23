module

public import Separatrix.Dynamics.LabelUnique
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemma 9.1, Step 1: the bound `|𝒫^u(u, α)| ≤ C/δ(u)`

The paper, proof of Lemma 9.1, Step 1: for `u ∈ 𝒰^{1/8}_κ` and `α ∈ 𝕋²_σ`,
`𝒫^u(u, α) = ∫_{-∞}^0 φ(α + ωt)(1 - cos q^u_B(t)) dt` with `φ(α) = e^{i(jx + ℓθ)}` and the
background half-trajectory `q^u_B = q⁰(U)` with `U(0) = u`. On `[-t_*, 0]`, by Lemma 5.1,
`|1 - cos q⁰(U)| = |ψ₀(U)|²/2 ≤ C/d(t)²` and `|φ| ≤ C`; for `t ≤ -t_*` the solution decays,
while `|φ| ≤ C e^{|t|/4}` (complex `ν`, `|j| ν₁ ≤ 1/4`). Therefore `|𝒫^u| ≤ C/δ(u)`. Here this
bound is proved for the solution of (E1).

* `norm_psi0_le_of_re_le`: `|ψ₀(u)| ≤ 5 e^{Re u}` for `Re u ≤ -1`.
* `label_traj_gen_TSol`: the background label trajectory with `U(0) = u₀` for every
  `u₀ ∈ 𝒰^{1/8}_κ`, on `(-∞, 0]`: Lemma 5.1 on `[-t_*, 0]`, then in `D^loc`; with
  `|ψ₀(U)| ≤ 8(a + t_*)/d(t)` on `[-t_*, 0]` and `Re U(t) ≤ -ϱ₁ - 1 + 0.9 (t + t_*)` beyond.
* `norm_mode_line_le`: `|e^{i(j(x + νt) + ℓ(θ + t/h))}| ≤ e^{(|j| + |ℓ|)σ + |t|/4}`.
* `lemma_9_1_step1_TSol`: **`|𝒫^u(u₀, α)| ≤ C/δ(u₀)`** with `C` independent of `h`, `u₀`, `α`,
  `ν`, `z`.
* `dltU_neg`, `neg_mem_Uset`, `lemma_9_1_step1_stable_TSol`: the same for the stable branch `𝒫^s`,
  by reversibility (5.10).
* `label_traj_gen_unique_TSol`, `lemma_9_1_step1_all_TSol`: the background label trajectory with
  `U(0) = u₀` is unique (tube of Lemma 5.1 on `[-t_*, 0]`, `Re U ≤ -ϱ₁ - 1` beyond), so the bound
  holds for the background half-trajectory itself.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace

/-- `|ψ₀(u)| ≤ 5 e^{Re u}` for `Re u ≤ -1`. -/
theorem norm_psi0_le_of_re_le {u : ℂ} (hu : u.re ≤ -1) : ‖psi0 u‖ ≤ 5 * Real.exp u.re := by
  have hE := Real.exp_pos u.re
  have hEn := Real.exp_pos (-u.re)
  -- `e^{2 Re u} ≤ 1/5`
  have h2 : Real.exp (2 * u.re) ≤ 1 / 5 := by
    have h5 : 5 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h3 : Real.exp (2 * u.re) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at h3
    calc Real.exp (2 * u.re) ≤ (Real.exp 2)⁻¹ := h3
      _ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
  have h4 : Real.exp u.re = Real.exp (2 * u.re) * Real.exp (-u.re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : Real.exp u.re ≤ 1 / 5 * Real.exp (-u.re) := by
    rw [h4]
    exact mul_le_mul_of_nonneg_right h2 hEn.le
  -- `|cosh u| ≥ (e^{-Re u} - e^{Re u})/2 ≥ (2/5) e^{-Re u}`
  have hS : ‖cexp (-u)‖ ≤ ‖cexp u + cexp (-u)‖ + ‖cexp u‖ := by
    have h := norm_sub_le (cexp u + cexp (-u)) (cexp u)
    rwa [add_sub_cancel_left] at h
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hS
  have hcn : ‖Complex.cosh u‖ = ‖cexp u + cexp (-u)‖ / 2 := by
    rw [show Complex.cosh u = (cexp u + cexp (-u)) / 2 from rfl, norm_div, Complex.norm_ofNat]
  have hc : 2 / 5 * Real.exp (-u.re) ≤ ‖Complex.cosh u‖ := by
    rw [hcn]
    linarith
  have hc0 : 0 < ‖Complex.cosh u‖ := lt_of_lt_of_le (by positivity) hc
  unfold psi0
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ hc0]
  have hmul : Real.exp u.re * Real.exp (-u.re) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- **The background label trajectory with `U(0) = u₀`** for the solution of (E1), for every
`u₀ ∈ 𝒰^{1/8}_κ` with `κ ≥ κ_S`: on `(-∞, 0]`, `U' = 1 + E^u(U, θ + t/h)`,
`|ψ₀(U(t))| ≤ 8(a + t_*)/d(t)` on `[-t_*, 0]` (Lemma 5.1(4)) and
`Re U(t) ≤ -ϱ₁ - 1 + 0.9 (t + t_*)` for `t ≤ -t_*`. -/
theorem label_traj_gen_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ U : ℝ → ℂ, U 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖psi0 (U t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
          (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
          ∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20) := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha2 : aSing ≤ 2 := by
    unfold aSing
    linarith [Real.pi_le_four]
  obtain ⟨κ₁', κS, h₂, C₁, hh₂, hC₁, hlab⟩ := lemma_5_1_label_TSol hR₀ hg hσ hϱ₁ htS1 htS0
  obtain ⟨κ₁, h₁, C_E, -, hh₁, hCE, hCEh, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ (lt_add_one ϱ₁)
  refine ⟨κS, min h₂ h₁, lt_min hh₂ hh₁, ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ θ hθ z hz
  have hlt₂ : h < h₂ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨U₁, hU₁0, -, hU₁⟩ := hlab κ hκ h hh hlt₂ u₀ hu₀ θ hθ z hz
  have hmemS : -tS ∈ Icc (-tS) 0 := ⟨le_rfl, by linarith⟩
  have hδa : dltU u₀ ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u₀.im]
  have hδ0 : 0 ≤ dltU u₀ := by
    have h1 := hu₀.2
    have h2 := abs_nonneg u₀.re
    linarith
  -- `Re U₁(-t_*) ≤ -ϱ₁ - 1`
  have hx₁ : (U₁ (-tS)).re ≤ -ϱ₁ - 1 := by
    obtain ⟨-, -, h1, h2, -, -, -⟩ := hU₁ (-tS) hmemS
    have h3 : ‖U₁ (-tS) - u₀ - ((-tS : ℝ) : ℂ)‖ ≤ 1 / 10 :=
      (h1.trans (h2.trans (min_le_right _ _))).trans (by norm_num)
    have h4 := Complex.abs_re_le_norm (U₁ (-tS) - u₀ - ((-tS : ℝ) : ℂ))
    have h5 : (U₁ (-tS) - u₀ - ((-tS : ℝ) : ℂ)).re = (U₁ (-tS)).re - u₀.re + tS := by simp
    rw [h5] at h4
    have h6 := (abs_le.mp (h4.trans h3)).2
    have h7 : u₀.re ≤ 1 / 8 * dltU u₀ := (le_abs_self _).trans hu₀.2
    linarith
  -- the continuation into `D^loc` for `t ≤ -t_*`
  have hT := hsol h hh hlt₁
  have hhE : C_E * R₀ * h ≤ 1 / 10 :=
    le_trans (mul_le_mul_of_nonneg_left hlt₁.le (by positivity)) hCEh
  obtain ⟨V, hV0, hVc, hVd, hVre, hEc⟩ :=
    backward_label_E1 hT hϱ₁ hCE.le hh hhE hz hθ (-tS) hx₁
  -- the glued trajectory
  set U : ℝ → ℂ := fun t => if t ≤ -tS then V t else U₁ t with hUdef
  have hUle : ∀ t ≤ -tS, U t = V t := fun t ht => by simp [hUdef, ht]
  have hUgt : ∀ t, -tS < t → U t = U₁ t := fun t ht => by simp [hUdef, not_le.mpr ht]
  have hUa : U (-tS) = U₁ (-tS) := by rw [hUle _ le_rfl, hV0]
  have hUIcc : ∀ t ∈ Icc (-tS) 0, U t = U₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · rw [← h', hUa]
    · exact hUgt t h'
  have hU0 : U 0 = u₀ := by rw [hUgt 0 (by linarith), hU₁0]
  have hd : ∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t := by
    intro t ht
    rcases lt_trichotomy t (-tS) with h' | h' | h'
    · have heq : U =ᶠ[𝓝 t] V := by
        filter_upwards [Iio_mem_nhds h'] with y hy
        exact hUle y (le_of_lt hy)
      rw [hUle t h'.le]
      exact (hVd t h').congr_of_eventuallyEq heq
    · subst h'
      have hglue := hasDerivAt_glue (U₁ := U₁) (U₂ := V)
        (g := fun t => 1 + Eu (TSol g h) (U t) (θ + t / h) z) (a := -tS) ?_ ?_ hVc ?_
        (by rw [hV0])
      · exact hglue
      · have := (hU₁ (-tS) hmemS).1
        rw [hUa]
        exact this
      · intro t ht'
        have := hVd t ht'
        rw [hUle t ht'.le]
        exact this
      · have hc : ContinuousWithinAt (fun t : ℝ => 1 + Eu (TSol g h) (V t) (θ + t / h) z)
            (Iic (-tS)) (-tS) := continuousWithinAt_const.add hEc
        refine (hc.congr (fun t ht => ?_) ?_).mono Iio_subset_Iic_self
        · rw [hUle t ht]
        · rw [hUle _ le_rfl]
    · have heq : U =ᶠ[𝓝 t] U₁ := by
        filter_upwards [Ioi_mem_nhds h'] with y hy
        exact hUgt y hy
      rw [hUgt t h']
      exact ((hU₁ t ⟨h'.le, ht⟩).1).congr_of_eventuallyEq heq
  refine ⟨U, hU0, hd, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hUIcc t ht]
    obtain ⟨-, -, -, -, -, -, h4a, h4b⟩ := hU₁ t ht
    have hd0 : 0 ≤ dltU u₀ + |t| := add_nonneg hδ0 (abs_nonneg t)
    rcases le_or_gt (dltU u₀ + |t|) 1 with hle | hgt
    · exact (h4a hle).1.trans (div_le_div_of_nonneg_right (by linarith) hd0)
    · exact (h4b hgt).1
  · rw [hUle t ht]
    have h1 := hVre t ht
    linarith
  · rw [hUIcc t ht]
    obtain ⟨-, -, h1, h2, -, -, -⟩ := hU₁ t ht
    exact h1.trans h2

/-- `|e^{i(j(x + νt) + ℓ(θ + t/h))}| ≤ e^{(|j| + |ℓ|)σ + |t|/4}` for `|Im x|, |Im θ| ≤ σ`,
`|ν| ≤ ν₁`, `|j| ν₁ ≤ 1/4` and real `t`, `h`. -/
theorem norm_mode_line_le (j ℓ : ℤ) {x ν θ : ℂ} {σ ν₁ h t : ℝ} (hx : |x.im| ≤ σ)
    (hθ : |θ.im| ≤ σ) (hν : ‖ν‖ ≤ ν₁) (hj : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ‖cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))‖
      ≤ Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + |t| / 4) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (I * ((j : ℂ) * (x + ν * (t : ℂ)) + (ℓ : ℂ) * (θ + (t : ℂ) / (h : ℂ)))).re
      = -((j : ℝ) * x.im + (j : ℝ) * ν.im * t + (ℓ : ℝ) * θ.im) := by
    simp [Complex.mul_im, Complex.mul_re, Complex.div_ofReal_im]
    ring
  rw [hre]
  have hνi : |ν.im| ≤ ν₁ := (Complex.abs_im_le_norm ν).trans hν
  have h1 : -((j : ℝ) * x.im) ≤ |(j : ℝ)| * σ := by
    have := neg_abs_le ((j : ℝ) * x.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (j : ℝ), abs_nonneg x.im]
  have h2 : -((j : ℝ) * ν.im * t) ≤ |t| / 4 := by
    have := neg_abs_le ((j : ℝ) * ν.im * t)
    rw [abs_mul, abs_mul] at this
    have h3 : |(j : ℝ)| * |ν.im| ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hνi (abs_nonneg _)).trans hj
    nlinarith [abs_nonneg t, abs_nonneg (j : ℝ), abs_nonneg ν.im]
  have h3 : -((ℓ : ℝ) * θ.im) ≤ |(ℓ : ℝ)| * σ := by
    have := neg_abs_le ((ℓ : ℝ) * θ.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (ℓ : ℝ), abs_nonneg θ.im]
  nlinarith

/-- **Lemma 9.1, Step 1** for the solution of (E1): for `κ ≥ κ_S`, small `h`, `u₀ ∈ 𝒰^{1/8}_κ`,
`θ ∈ 𝕋_σ`, `|z| ≤ R₀`, the background label trajectory `U` with `U(0) = u₀` exists on `(-∞, 0]`,
and for `φ(α) = e^{i(jx + ℓθ)}` with `|Im x| ≤ σ`, complex `|ν| ≤ ν₁`, `|j| ν₁ ≤ 1/4`,
`|𝒫^u(u₀, α)| = |∫_{-∞}^0 φ(α + ωt)(1 - cos q⁰(U(t))) dt| ≤ C/δ(u₀)`
(`1 - cos q⁰ = ψ₀²/2`), with `C` independent of `h`, `u₀`, `α`, `ν`, `z`. -/
theorem lemma_9_1_step1_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ U : ℝ → ℂ, U 0 = u₀ ∧
          (∀ t ≤ 0, HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) ∧
          (∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) ∧
          (∀ t ≤ -tS, (U t).re ≤ -ϱ₁ - 1) ∧
          ∀ x ν : ℂ, |x.im| ≤ σ → ‖ν‖ ≤ ν₁ →
            ‖∫ t in Iic (0 : ℝ), cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))
                * (1 - cosq0 (U t))‖ ≤ C / dltU u₀ := by
  obtain ⟨κS, h₃, hh₃, htr⟩ := label_traj_gen_TSol hR₀ hg hσ hϱ₁ htS
  have htS0 : 0 ≤ tS := by linarith
  have ha1 : 1 ≤ aSing := one_le_aSing
  set Φ : ℝ := Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4) with hΦ
  have hΦ0 : 0 < Φ := Real.exp_pos _
  set K₁ : ℝ := 8 * (aSing + tS) with hK₁
  set A : ℝ := Φ * K₁ ^ 2 / 2 with hA
  set B : ℝ := 25 / 2 * Φ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max κS 1, h₃, A + 20 * aSing * B / 31, hh₃, fun κ hκ h hh hlt u₀ hu₀ θ hθ z hz => ?_⟩
  obtain ⟨U, hU0, hd, hψ, hre, htube⟩ :=
    htr κ ((le_max_left _ _).trans hκ) h hh hlt u₀ hu₀ θ hθ z hz
  have hδ0' : 0 < dltU u₀ :=
    lt_of_lt_of_le (mul_pos (by linarith [(le_max_right κS 1).trans hκ]) hh) hu₀.1
  refine ⟨U, hU0, hd, fun t ht => (htube t ht).trans ((min_le_left _ _).trans
    (by linarith [abs_nonneg t])), fun t ht => ?_, fun x ν hx hν => ?_⟩
  · have := hre t ht
    have : 9 / 10 * (t + tS) ≤ 0 := by nlinarith
    linarith
  set δ : ℝ := dltU u₀ with hδ
  have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hu₀.1
  have hδa : δ ≤ aSing := by
    rw [hδ]
    unfold dltU
    linarith [abs_nonneg u₀.im]
  have hθσ : |θ.im| ≤ σ := hθ.le
  -- the majorant
  set G : ℝ → ℝ := fun t => if t ≤ -tS then B * Real.exp (31 / 20 * (t + tS))
    else A / (δ - t) ^ 2 with hG
  have hbound : ∀ t ∈ Iic (0 : ℝ), ‖cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))
      * (1 - cosq0 (U t))‖ ≤ G t := by
    intro t ht
    have ht0 : t ≤ 0 := ht
    have hφ := norm_mode_line_le j ℓ (h := h) (t := t) hx hθσ hν hν₁
    have hcos : ‖1 - cosq0 (U t)‖ = ‖psi0 (U t)‖ ^ 2 / 2 := by
      unfold cosq0
      rw [show (1 : ℂ) - (1 - psi0 (U t) ^ 2 / 2) = psi0 (U t) ^ 2 / 2 by ring, norm_div,
        norm_pow, Complex.norm_ofNat]
    rw [norm_mul, hcos]
    rcases le_or_gt t (-tS) with h1 | h1
    · simp only [hG, h1, ↓reduceIte]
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
        _ = B * Real.exp (31 / 20 * (t + tS)) := by
            rw [hB, mul_mul_mul_comm, ← Real.exp_add]
            ring_nf
    · simp only [hG, not_le.mpr h1, ↓reduceIte]
      have hψt := hψ t ⟨h1.le, ht0⟩
      have habs : |t| = -t := abs_of_nonpos ht0
      rw [habs] at hψt
      have hdt : 0 < δ - t := by linarith
      have hψ2 : ‖psi0 (U t)‖ ^ 2 / 2 ≤ K₁ ^ 2 / (2 * (δ - t) ^ 2) := by
        have h0 : 0 ≤ ‖psi0 (U t)‖ := norm_nonneg _
        have hle : ‖psi0 (U t)‖ ≤ K₁ / (δ - t) := by
          rw [hδ, show dltU u₀ + -t = dltU u₀ - t by ring] at hψt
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
          ≤ Φ * (K₁ ^ 2 / (2 * (δ - t) ^ 2)) :=
            mul_le_mul (hφ.trans hφ2) hψ2 (by positivity) hΦ0.le
        _ = A / (δ - t) ^ 2 := by
            rw [hA]
            field_simp
  -- the integral of the majorant
  have hG1 : IntegrableOn G (Iic (-tS)) := by
    have h : IntegrableOn (fun t : ℝ => B * Real.exp (31 / 20 * tS) * Real.exp (31 / 20 * t))
        (Iic (-tS)) :=
      (integrableOn_exp_mul_Iic (a := 31 / 20) (by norm_num) (-tS)).const_mul _
    refine h.congr_fun (fun t ht => ?_) measurableSet_Iic
    have ht' : t ≤ -tS := ht
    simp only [hG, ht', ↓reduceIte]
    rw [mul_add, Real.exp_add]
    ring
  have hcont : ContinuousOn (fun t : ℝ => A / (δ - t) ^ 2) (Icc (-tS) 0) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro t ht
    have : 0 < δ - t := by linarith [ht.2]
    positivity
  have hG2 : IntegrableOn G (Ioc (-tS) 0) := by
    refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht => ?_) measurableSet_Ioc
    simp only [hG, not_le.mpr ht.1, ↓reduceIte]
  have hunion : Iic (-tS) ∪ Ioc (-tS) 0 = Iic (0 : ℝ) := Iic_union_Ioc_eq_Iic (by linarith)
  have hGi : IntegrableOn G (Iic 0) := by
    rw [← hunion]
    exact hG1.union hG2
  have hint : ∫ t in Iic (0 : ℝ), G t = (∫ t in Iic (-tS), G t) + ∫ t in Ioc (-tS) 0, G t := by
    rw [← hunion]
    exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hG1 hG2
  have hval1 : ∫ t in Iic (-tS), G t = 20 * B / 31 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun t => B * Real.exp (31 / 20 * tS)
      * Real.exp (31 / 20 * t)) (fun t ht => by
        have ht' : t ≤ -tS := ht
        simp only [hG, ht', ↓reduceIte]
        rw [mul_add, Real.exp_add]
        ring)]
    rw [integral_const_mul, integral_exp_mul_Iic (by norm_num)]
    rw [show B * Real.exp (31 / 20 * tS) * (Real.exp (31 / 20 * -tS) / (31 / 20))
        = B * (Real.exp (31 / 20 * tS) * Real.exp (31 / 20 * -tS)) * (20 / 31) by ring,
      ← Real.exp_add, show 31 / 20 * tS + 31 / 20 * -tS = 0 by ring, Real.exp_zero]
    ring
  have hval2 : ∫ t in Ioc (-tS) 0, G t ≤ A / δ := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => A / (δ - t) ^ 2)
      (fun t ht => by simp only [hG, not_le.mpr ht.1, ↓reduceIte])]
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ t ∈ uIcc (-tS) 0, HasDerivAt (fun t : ℝ => A / (δ - t))
        (A / (δ - t) ^ 2) t := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have hne : δ - t ≠ 0 := by linarith [ht.2]
      have h1 := (hasDerivAt_const t A).div ((hasDerivAt_id' t).const_sub δ) hne
      refine h1.congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc (by linarith))]
    have : 0 ≤ A / (δ - -tS) := by
      have : 0 < δ - -tS := by linarith
      positivity
    simp only [sub_zero]
    linarith
  calc ‖∫ t in Iic (0 : ℝ), cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (U t))‖
      ≤ ∫ t in Iic (0 : ℝ), G t :=
        norm_integral_le_of_norm_le hGi
          ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hbound))
    _ = (∫ t in Iic (-tS), G t) + ∫ t in Ioc (-tS) 0, G t := hint
    _ ≤ 20 * B / 31 + A / δ := by rw [hval1]; linarith
    _ ≤ (A + 20 * aSing * B / 31) / δ := by
        rw [add_div]
        have h1 : 20 * B / 31 ≤ 20 * aSing * B / 31 / δ := by
          rw [le_div_iff₀ hδ0]
          nlinarith
        linarith

theorem dltU_neg (u : ℂ) : dltU (-u) = dltU u := by
  unfold dltU
  rw [Complex.neg_im, abs_neg]

/-- The set `𝒰^γ_κ` is symmetric: `-u ∈ 𝒰^γ_κ` for `u ∈ 𝒰^γ_κ`. -/
theorem neg_mem_Uset {γ κ h : ℝ} {u : ℂ} (hu : u ∈ Uset γ κ h) : -u ∈ Uset γ κ h := by
  refine ⟨?_, ?_⟩
  · rw [dltU_neg]
    exact hu.1
  · rw [dltU_neg, Complex.neg_re, abs_neg]
    exact hu.2

/-- **Lemma 9.1, Step 1, the stable branch**: by reversibility (5.10) the stable half-trajectory
with label `u₀` and phase `θ` is `q^s(t) = 2π - q⁰(U^m(-t))`, `t ≥ 0`, where `U^m` is the
unstable label trajectory with `U^m(0) = -u₀` and phase `-θ`; then
`|𝒫^s(u₀, α)| = |∫_0^∞ φ(α + ωt)(1 - cos q^s(t)) dt| ≤ C/δ(u₀)` (the substitution `t ↦ -t` and
Step 1 for the unstable branch with `(j, -ℓ)`, `-θ`, `-ν`). -/
theorem lemma_9_1_step1_stable_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ Um : ℝ → ℂ, Um 0 = -u₀ ∧
          (∀ t ≤ 0, HasDerivAt Um (1 + Eu (TSol g h) (Um t) (-θ + t / h) z) t) ∧
          ∀ x ν : ℂ, |x.im| ≤ σ → ‖ν‖ ≤ ν₁ →
            ‖∫ t in Ioi (0 : ℝ), cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))
                * (1 - cosq0 (Um (-t)))‖ ≤ C / dltU u₀ := by
  obtain ⟨κS, h₃, C, hh₃, hst⟩ := lemma_9_1_step1_TSol hR₀ hg hσ hϱ₁ htS j (-ℓ) hν₁
  refine ⟨κS, h₃, C, hh₃, fun κ hκ h hh hlt u₀ hu₀ θ hθ z hz => ?_⟩
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  obtain ⟨Um, hUm0, hd, -, -, hb⟩ := hst κ hκ h hh hlt (-u₀) (neg_mem_Uset hu₀) (-θ) hθ' z hz
  refine ⟨Um, hUm0, hd, fun x ν hx hν => ?_⟩
  have h1 := hb x (-ν) hx (by rwa [norm_neg])
  rw [dltU_neg] at h1
  have hsub := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ =>
    cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (Um (-t))))
  rw [neg_zero] at hsub
  rw [← hsub]
  convert h1 using 3
  funext s
  simp only [Complex.ofReal_neg, neg_neg]
  congr 2
  push_cast
  ring

/-- **Uniqueness of the background label trajectory with `U(0) = u₀`** for `u₀ ∈ 𝒰^{1/8}_κ`:
two solutions of `U' = 1 + E^u(U, θ + t/h)` on `t ≤ 0` with `U(0) = V(0) = u₀`, which stay in the
tube `|U(t) - u₀ - t| ≤ d(t)/8` on `[-t_*, 0]` (Lemma 5.1) and in `Re U ≤ -ϱ₁ - 1` for `t ≤ -t_*`,
coincide. -/
theorem label_traj_gen_unique_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ U V : ℝ → ℂ, U 0 = u₀ → V 0 = u₀ →
      (∀ t : ℝ, t ≤ 0 → HasDerivAt U (1 + Eu (TSol g h) (U t) (θ + t / h) z) t) →
      (∀ t : ℝ, t ≤ 0 → HasDerivAt V (1 + Eu (TSol g h) (V t) (θ + t / h) z) t) →
      (∀ t ∈ Icc (-tS) 0, ‖U t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) →
      (∀ t ∈ Icc (-tS) 0, ‖V t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) →
      (∀ t : ℝ, t ≤ -tS → (U t).re ≤ -ϱ₁ - 1) → (∀ t : ℝ, t ≤ -tS → (V t).re ≤ -ϱ₁ - 1) →
      ∀ t : ℝ, t ≤ 0 → U t = V t := by
  have htS0 : 0 ≤ tS := by linarith
  have htS1 : ϱ₁ < 2 * tS + 1 := by linarith
  obtain ⟨κ₁', κS, h₂, C₁, hh₂, hC₁, hlab⟩ := lemma_5_1_label_TSol hR₀ hg hσ hϱ₁ htS1 htS0
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ (lt_add_one ϱ₁)
  refine ⟨κS, min h₂ h₁, lt_min hh₂ hh₁, ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ θ hθ z hz U V hU0 hV0 hUd hVd hUt hVt hUr hVr
  have hlt₂ : h < h₂ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : h < h₁ := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨W, -, huniq, -⟩ := hlab κ hκ h hh hlt₂ u₀ hu₀ θ hθ z hz
  have hIcc : ∀ t ∈ Icc (-tS) 0, U t = V t := by
    intro t ht
    rw [huniq U hU0 (fun s hs => hUd s hs.2) hUt t ht,
      huniq V hV0 (fun s hs => hVd s hs.2) hVt t ht]
  intro t ht
  rcases le_or_gt (-tS) t with h1 | h1
  · exact hIcc t ⟨h1, ht⟩
  have hT := hsol h hh hlt₁
  have hstrip : ∀ s : ℝ, θ + (s : ℂ) / h ∈ strip σ := by
    intro s
    have him : (θ + (s : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    change |(θ + (s : ℂ) / h).im| < σ
    rw [him]
    exact hθ
  set S : Set ℂ := {u : ℂ | u.re ≤ -ϱ₁ - 1} with hS
  have hlip : ∀ s ∈ Ioc t (-tS), LipschitzOnWith (Real.toNNReal (2 * (C_E * R₀ * h)))
      (fun u => 1 + Eu (TSol g h) u (θ + s / h) z) S := by
    intro s _ x hx y hy
    have hL := Eu_lipschitz_tail hT hϱ₁ (by positivity) hCE.le hh.le (hstrip s) hz hx hy
    simpa [edist_add_left] using hL
  have hUc : ContinuousOn U (Icc t (-tS)) := fun s hs =>
    (hUd s (hs.2.trans (by linarith))).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc t (-tS)) := fun s hs =>
    (hVd s (hs.2.trans (by linarith))).continuousAt.continuousWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_left
    (v := fun s u => 1 + Eu (TSol g h) u (θ + s / h) z) (s := fun _ => S) hlip hUc
    (fun s hs => (hUd s (hs.2.trans (by linarith))).hasDerivWithinAt)
    (fun s hs => hUr s hs.2) hVc
    (fun s hs => (hVd s (hs.2.trans (by linarith))).hasDerivWithinAt)
    (fun s hs => hVr s hs.2) (hIcc (-tS) ⟨le_rfl, by linarith⟩)
  exact heq ⟨le_rfl, h1.le⟩

/-- **Lemma 9.1, Step 1, for the background half-trajectory**: the bound
`|𝒫^u(u₀, α)| ≤ C/δ(u₀)` holds for every label trajectory `V` with `V(0) = u₀` that stays in the
tube of Lemma 5.1 on `[-t_*, 0]` and in `Re V ≤ -ϱ₁ - 1` beyond: by uniqueness it is the
background one. -/
theorem lemma_9_1_step1_all_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ V : ℝ → ℂ, V 0 = u₀ →
      (∀ t : ℝ, t ≤ 0 → HasDerivAt V (1 + Eu (TSol g h) (V t) (θ + t / h) z) t) →
      (∀ t ∈ Icc (-tS) 0, ‖V t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8) →
      (∀ t : ℝ, t ≤ -tS → (V t).re ≤ -ϱ₁ - 1) →
      ∀ x ν : ℂ, |x.im| ≤ σ → ‖ν‖ ≤ ν₁ →
        ‖∫ t in Iic (0 : ℝ), cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))
            * (1 - cosq0 (V t))‖ ≤ C / dltU u₀ := by
  obtain ⟨κS₁, h₁, C, hh₁, hst⟩ := lemma_9_1_step1_TSol hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κS₂, h₂, hh₂, huniq⟩ := label_traj_gen_unique_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨max κS₁ κS₂, min h₁ h₂, C, lt_min hh₁ hh₂, ?_⟩
  intro κ hκ h hh hlt u₀ hu₀ θ hθ z hz V hV0 hVd hVt hVr x ν hx hν
  obtain ⟨U, hU0, hUd, hUt, hUr, hb⟩ := hst κ ((le_max_left _ _).trans hκ) h hh
    (lt_of_lt_of_le hlt (min_le_left _ _)) u₀ hu₀ θ hθ z hz
  have hUV := huniq κ ((le_max_right _ _).trans hκ) h hh (lt_of_lt_of_le hlt (min_le_right _ _))
    u₀ hu₀ θ hθ z hz U V hU0 hV0 hUd hVd hUt hVt hUr hVr
  have e : ∫ t in Iic (0 : ℝ), cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h))) * (1 - cosq0 (V t))
      = ∫ t in Iic (0 : ℝ), cexp (I * (j * (x + ν * t) + ℓ * (θ + t / h)))
          * (1 - cosq0 (U t)) :=
    setIntegral_congr_fun measurableSet_Iic fun t ht => by rw [hUV t ht]
  rw [e]
  exact hb x ν hx hν

end Separatrix.Dynamics
