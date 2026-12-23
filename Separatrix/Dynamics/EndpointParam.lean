module

public import Separatrix.Dynamics.Endpoint

/-!
# Lemma 5.3, item 2: the dependence of the endpoint on the parameters `(α, z, ε)`

The paper, proof of Lemma 5.3, item 2: the endpoint
`(q_end, p_end)(u₀, α)` is "analytic in `(u₀, α, z, ε)`". `solution56_holomorphic` gives the
holomorphy in the starting value; here the holomorphy in a complex parameter `ζ` on which `ϖ`
and `V` depend holomorphically (`ζ` is one of `α₁`, `α₂`, `z`, `ε_i`, or any holomorphic curve in
the space of these arguments: `ϖ(t) = h z P_g(θ + t/h)` and `V(α + ωt)` are entire in them). As in
Lemma 5.2(2), analyticity in several variables is formalized as holomorphy in each of them.

* `norm_F56_sub_param_le`: the right-hand side of (5.6) depends Lipschitz-continuously on
  `(ϖ, V)` on the ball of radius `R`.
* `solution56_holomorphic_param`: **the solution of (5.6) and `p = v + ϖ sin q` are holomorphic
  in a parameter `ζ`** on which `ϖ`, `V` and the starting value depend holomorphically (with
  `ϖ`, `V` continuous in `ζ` uniformly in `t`), if the solutions stay in the ball of radius
  `R - ρ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric

/-- The right-hand side of (5.6) depends Lipschitz-continuously on `(ϖ, V)`: on the ball of
radius `R`, with `|ϖ|, |ϖ'| ≤ ϖ₀`,
`|F₅₆(ϖ, V) - F₅₆(ϖ', V')| ≤ e^R ((1 + R + 2ϖ₀e^R)|ϖ - ϖ'| + |V - V'|)`. -/
theorem norm_F56_sub_param_le {ϖ ϖ' V V' : ℝ → ℂ} {ϖ₀ R : ℝ} (t : ℝ) (hϖ : ‖ϖ t‖ ≤ ϖ₀)
    (hϖ' : ‖ϖ' t‖ ≤ ϖ₀) {y : ℂ × ℂ} (hy : ‖y‖ ≤ R) :
    ‖F56 ϖ V t y - F56 ϖ' V' t y‖
      ≤ Real.exp R * ((1 + R + 2 * ϖ₀ * Real.exp R) * ‖ϖ t - ϖ' t‖ + ‖V t - V' t‖) := by
  have hq : ‖y.1‖ ≤ R := (norm_fst_le y).trans hy
  have hv : ‖y.2‖ ≤ R := (norm_snd_le y).trans hy
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans hϖ
  set S := Real.exp R with hS
  have hS0 : 0 < S := Real.exp_pos R
  have hs : ‖Complex.sin y.1‖ ≤ S := (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr hq)
  have hc : ‖Complex.cos y.1‖ ≤ S := (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr hq)
  set dϖ := ‖ϖ t - ϖ' t‖ with hdϖ
  set dV := ‖V t - V' t‖ with hdV
  have hdϖ0 : 0 ≤ dϖ := norm_nonneg _
  have hdV0 : 0 ≤ dV := norm_nonneg _
  -- the first component
  have h1 : ‖(y.2 + ϖ t * Complex.sin y.1) - (y.2 + ϖ' t * Complex.sin y.1)‖ ≤ S * dϖ := by
    have e : (y.2 + ϖ t * Complex.sin y.1) - (y.2 + ϖ' t * Complex.sin y.1)
        = (ϖ t - ϖ' t) * Complex.sin y.1 := by ring
    rw [e, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hs hdϖ0
  -- the second component
  have e2 : ((1 + V t) * Complex.sin y.1
        - ϖ t * Complex.cos y.1 * (y.2 + ϖ t * Complex.sin y.1))
      - ((1 + V' t) * Complex.sin y.1
        - ϖ' t * Complex.cos y.1 * (y.2 + ϖ' t * Complex.sin y.1))
      = (V t - V' t) * Complex.sin y.1 - Complex.cos y.1 * ((ϖ t - ϖ' t) * y.2
        + (ϖ t - ϖ' t) * (ϖ t + ϖ' t) * Complex.sin y.1) := by ring
  have hsum : ‖ϖ t + ϖ' t‖ ≤ 2 * ϖ₀ := (norm_add_le _ _).trans (by linarith)
  have hA : ‖(ϖ t - ϖ' t) * y.2 + (ϖ t - ϖ' t) * (ϖ t + ϖ' t) * Complex.sin y.1‖
      ≤ dϖ * R + dϖ * (2 * ϖ₀) * S := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hv hdϖ0
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum hdϖ0) hs (norm_nonneg _)
        (mul_nonneg hdϖ0 (by linarith))
  have h2 : ‖((1 + V t) * Complex.sin y.1
        - ϖ t * Complex.cos y.1 * (y.2 + ϖ t * Complex.sin y.1))
      - ((1 + V' t) * Complex.sin y.1
        - ϖ' t * Complex.cos y.1 * (y.2 + ϖ' t * Complex.sin y.1))‖
      ≤ dV * S + S * (dϖ * R + dϖ * (2 * ϖ₀) * S) := by
    rw [e2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hs hdV0
    · rw [norm_mul]
      exact mul_le_mul hc hA (norm_nonneg _) hS0.le
  have hRS : 0 ≤ R + 2 * ϖ₀ * S := add_nonneg hR (mul_nonneg (mul_nonneg zero_le_two hϖ0) hS0.le)
  have hSd : 0 ≤ S * dϖ := mul_nonneg hS0.le hdϖ0
  have hext : 0 ≤ S * ((R + 2 * ϖ₀ * S) * dϖ + dV) :=
    mul_nonneg hS0.le (add_nonneg (mul_nonneg hRS hdϖ0) hdV0)
  rw [norm_prod_le_iff]
  constructor
  · change ‖(y.2 + ϖ t * Complex.sin y.1) - (y.2 + ϖ' t * Complex.sin y.1)‖
      ≤ S * ((1 + R + 2 * ϖ₀ * S) * dϖ + dV)
    refine h1.trans ?_
    nlinarith [hext]
  · change ‖((1 + V t) * Complex.sin y.1
        - ϖ t * Complex.cos y.1 * (y.2 + ϖ t * Complex.sin y.1))
      - ((1 + V' t) * Complex.sin y.1
        - ϖ' t * Complex.cos y.1 * (y.2 + ϖ' t * Complex.sin y.1))‖
      ≤ S * ((1 + R + 2 * ϖ₀ * S) * dϖ + dV)
    refine h2.trans ?_
    nlinarith [hSd]

/-- **The solution of system (5.6) depends holomorphically on a parameter** `ζ` on which `ϖ`,
`V` and the starting value depend holomorphically: let `ϖ(ζ, ·)`, `V(ζ, ·)` be continuous and
bounded by `ϖ₀`, `v₀`, holomorphic in `ζ ∈ U` for every `t`, and continuous in `ζ` uniformly in
`t ∈ [a, b]`; let `y(ζ, ·)` solve (5.6) with these `ϖ`, `V` on `(a, b)`, be continuous on
`[a, b]`, start at `y₀(ζ)` holomorphic in `ζ`, and stay in the ball of radius `R - ρ`. Then
`y(ζ, t)` and `p = v + ϖ(ζ, t) sin q` are holomorphic in `ζ` on `U` for every `t ∈ [a, b]`. -/
theorem solution56_holomorphic_param {ϖ V : ℂ → ℝ → ℂ} {ϖ₀ v₀ R ρ a b : ℝ} {U : Set ℂ}
    {y : ℂ → ℝ → ℂ × ℂ} {y₀ : ℂ → ℂ × ℂ} (hab : a ≤ b) (hU : IsOpen U) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hϖ0 : 0 ≤ ϖ₀) (hv0 : 0 ≤ v₀)
    (hϖc : ∀ ζ ∈ U, Continuous (ϖ ζ)) (hVc : ∀ ζ ∈ U, Continuous (V ζ))
    (hϖ : ∀ ζ ∈ U, ∀ t, ‖ϖ ζ t‖ ≤ ϖ₀) (hV : ∀ ζ ∈ U, ∀ t, ‖V ζ t‖ ≤ v₀)
    (hϖd : ∀ t, DifferentiableOn ℂ (fun ζ => ϖ ζ t) U)
    (hVd : ∀ t, DifferentiableOn ℂ (fun ζ => V ζ t) U)
    (hϖu : ∀ ζ₀ ∈ U, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀,
      ∀ t ∈ Icc a b, ‖ϖ ζ t - ϖ ζ₀ t‖ ≤ ε ∧ ‖V ζ t - V ζ₀ t‖ ≤ ε)
    (hy₀ : DifferentiableOn ℂ y₀ U) (hya : ∀ ζ ∈ U, y ζ a = y₀ ζ)
    (hyc : ∀ ζ ∈ U, ContinuousOn (y ζ) (Icc a b))
    (hyd : ∀ ζ ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (y ζ) (F56 (ϖ ζ) (V ζ) t (y ζ t)) t)
    (hyR : ∀ ζ ∈ U, ∀ t ∈ Icc a b, ‖y ζ t‖ ≤ R - ρ) :
    ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun ζ => y ζ t) U ∧
      DifferentiableOn ℂ (fun ζ => (y ζ t).2 + ϖ ζ t * Complex.sin (y ζ t).1) U := by
  have hS : 0 < Real.exp R := Real.exp_pos R
  have hL0 : 0 ≤ L56 ϖ₀ v₀ R := by
    unfold L56
    have := mul_nonneg hϖ0 hS.le
    have h2 := mul_nonneg this (add_nonneg hR this)
    have h3 := mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 + ϖ₀ * Real.exp R)
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + v₀) hS.le
    linarith
  -- the joint holomorphy of the right-hand side in `(ζ, y)`
  have hFh : ∀ t ∈ Icc a b, DifferentiableOn ℂ
      (fun p : ℂ × (ℂ × ℂ) => F56 (ϖ p.1) (V p.1) t p.2) (U ×ˢ ball 0 R) := by
    intro t _
    have hw : DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => ϖ p.1 t) (U ×ˢ ball 0 R) :=
      (hϖd t).comp differentiableOn_fst fun p hp => hp.1
    have hv : DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => V p.1 t) (U ×ˢ ball 0 R) :=
      (hVd t).comp differentiableOn_fst fun p hp => hp.1
    have hs : DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => Complex.sin p.2.1) (U ×ˢ ball 0 R) :=
      (Complex.differentiable_sin.comp (differentiable_fst.comp differentiable_snd))
        |>.differentiableOn
    have hc : DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => Complex.cos p.2.1) (U ×ˢ ball 0 R) :=
      (Complex.differentiable_cos.comp (differentiable_fst.comp differentiable_snd))
        |>.differentiableOn
    have h2 : DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => p.2.2) (U ×ˢ ball 0 R) :=
      (differentiable_snd.comp differentiable_snd).differentiableOn
    have h3 : DifferentiableOn ℂ (fun p : ℂ × (ℂ × ℂ) => p.2.2 + ϖ p.1 t * Complex.sin p.2.1)
        (U ×ˢ ball 0 R) := h2.add (hw.mul hs)
    unfold F56
    exact h3.prodMk (((differentiableOn_const 1).add hv).mul hs |>.sub ((hw.mul hc).mul h3))
  -- the uniform continuity in `ζ`
  have hFu : ∀ ζ₀ ∈ U, ∀ ε > 0, ∀ᶠ ζ in 𝓝 ζ₀, ∀ t ∈ Icc a b, ∀ w ∈ ball (0 : ℂ × ℂ) R,
      ‖F56 (ϖ ζ) (V ζ) t w - F56 (ϖ ζ₀) (V ζ₀) t w‖ ≤ ε := by
    intro ζ₀ hζ₀ ε hε
    set C := Real.exp R * (2 + R + 2 * ϖ₀ * Real.exp R) with hC
    have hC0 : 0 < C := mul_pos hS (by positivity)
    have hUev : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ U := hU.mem_nhds hζ₀
    filter_upwards [hUev, hϖu ζ₀ hζ₀ (ε / C) (div_pos hε hC0)] with ζ hζ hclose t ht w hw
    obtain ⟨h1, h2⟩ := hclose t ht
    have hw' : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    have hb := norm_F56_sub_param_le (V := V ζ) (V' := V ζ₀) t (hϖ ζ hζ t) (hϖ ζ₀ hζ₀ t) hw'
    have hk : 0 ≤ 1 + R + 2 * ϖ₀ * Real.exp R := by positivity
    calc _ ≤ Real.exp R * ((1 + R + 2 * ϖ₀ * Real.exp R) * ‖ϖ ζ t - ϖ ζ₀ t‖
          + ‖V ζ t - V ζ₀ t‖) := hb
      _ ≤ Real.exp R * ((1 + R + 2 * ϖ₀ * Real.exp R) * (ε / C) + ε / C) := by
          apply mul_le_mul_of_nonneg_left _ hS.le
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hk) h2
      _ = C * (ε / C) := by rw [hC]; ring
      _ = ε := mul_div_cancel₀ ε hC0.ne'
  have key := ode_holomorphic_param (F := fun ζ t w => F56 (ϖ ζ) (V ζ) t w) (x := y) (x₀ := y₀)
    (D := ball 0 R) (U := U) (L := L56 ϖ₀ v₀ R) (M := M56 ϖ₀ v₀ R) (ρ := ρ / 2) hab hU
    isOpen_ball (by positivity) hL0 hy₀ hya hyc hyd
    (fun ζ hζ t ht w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have h1 := hyR ζ hζ t ht
      have h2 := norm_le_insert' w (y ζ t)
      linarith)
    (fun ζ hζ => by
      have hcont : Continuous fun p : ℝ × (ℂ × ℂ) => F56 (ϖ ζ) (V ζ) p.1 p.2 := by
        have h1 := hϖc ζ hζ
        have h2 := hVc ζ hζ
        unfold F56
        fun_prop
      exact hcont.continuousOn)
    (fun ζ hζ t _ w hw z hz => norm_F56_sub_le (hϖ ζ hζ) (hV ζ hζ) t
      (mem_ball_zero_iff.mp hw).le (mem_ball_zero_iff.mp hz).le)
    (fun ζ hζ t _ w hw => norm_F56_le (hϖ ζ hζ) (hV ζ hζ) t (mem_ball_zero_iff.mp hw).le)
    hFh hFu
  intro t ht
  have h := key t ht
  refine ⟨h, ?_⟩
  have h1 : DifferentiableOn ℂ (fun ζ => (y ζ t).2) U := differentiable_snd.comp_differentiableOn h
  have h2 : DifferentiableOn ℂ (fun ζ => (y ζ t).1) U := differentiable_fst.comp_differentiableOn h
  exact h1.add ((hϖd t).mul (Complex.differentiable_sin.comp_differentiableOn h2))

end Separatrix.Dynamics
