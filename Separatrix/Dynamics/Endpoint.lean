module

public import Separatrix.Dynamics.LabelHolo
public import Separatrix.Dynamics.LocalManifold

/-!
# Lemma 5.3, item 2: the solution of (5.6) depends holomorphically on its starting value

The paper, proof of Lemma 5.3, item 2: "Denote
`(q_end, p_end)(u₀, α) = (q, v + ϖ sin q)(0)`. These functions are analytic in `(u₀, α, z, ε)`."
Here the dependence on the starting value: if the starting value of solutions of system (5.6)
is holomorphic in a parameter and the solutions stay in a ball, their values at every time, and
`p = v + ϖ sin q`, are holomorphic in the parameter. With `backward_label_holomorphic` (the label
`U_B(-t_*; u₀)`), the holomorphy of `q⁰` and Lemma 5.2(2) (`Γ` in `q_*`) this gives the
holomorphy of `q_end`, `p_end` in `u₀`, the hypothesis of `lemma_5_3_item2_local`; the dependence
on `(α, z, ε)` goes the same way through `ode_holomorphic_param`.

* `F56`: the right-hand side of system (5.6) on `ℂ × ℂ`: `q' = v + ϖ sin q`,
  `v' = (1 + V) sin q - ϖ cos q (v + ϖ sin q)`.
* `norm_F56_le`, `norm_F56_sub_le`: on the ball `‖(q, v)‖ = max(|q|, |v|) ≤ R`, with `|ϖ| ≤ ϖ₀`,
  `|V| ≤ v₀`: the bound `M₅₆` and the Lipschitz constant `L₅₆`.
* `solution56_holomorphic`: **the solution of (5.6) and `p = v + ϖ sin q` are holomorphic in the
  parameter of the starting value**, if the solutions stay in the ball of radius `R - ρ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric

/-- The right-hand side of system (5.6) on `ℂ × ℂ` (the coordinates `(q, v)`). -/
def F56 (ϖ V : ℝ → ℂ) (t : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (y.2 + ϖ t * Complex.sin y.1,
    (1 + V t) * Complex.sin y.1 - ϖ t * Complex.cos y.1 * (y.2 + ϖ t * Complex.sin y.1))

/-- The bound of the right-hand side of (5.6) on the ball of radius `R`. -/
def M56 (ϖ₀ v₀ R : ℝ) : ℝ :=
  R + ϖ₀ * Real.exp R + ((1 + v₀) * Real.exp R + ϖ₀ * Real.exp R * (R + ϖ₀ * Real.exp R))

/-- The Lipschitz constant of the right-hand side of (5.6) on the ball of radius `R`. -/
def L56 (ϖ₀ v₀ R : ℝ) : ℝ :=
  1 + ϖ₀ * Real.exp R + ((1 + v₀) * Real.exp R + ϖ₀ * Real.exp R * (R + ϖ₀ * Real.exp R)
    + ϖ₀ * Real.exp R * (1 + ϖ₀ * Real.exp R))

theorem norm_F56_le {ϖ V : ℝ → ℂ} {ϖ₀ v₀ R : ℝ} (hϖ : ∀ t, ‖ϖ t‖ ≤ ϖ₀) (hV : ∀ t, ‖V t‖ ≤ v₀)
    (t : ℝ) {y : ℂ × ℂ} (hy : ‖y‖ ≤ R) : ‖F56 ϖ V t y‖ ≤ M56 ϖ₀ v₀ R := by
  have hq : ‖y.1‖ ≤ R := (norm_fst_le y).trans hy
  have hv : ‖y.2‖ ≤ R := (norm_snd_le y).trans hy
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ t)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV t)
  have hS : 0 < Real.exp R := Real.exp_pos R
  have hs : ‖Complex.sin y.1‖ ≤ Real.exp R :=
    (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr hq)
  have hc : ‖Complex.cos y.1‖ ≤ Real.exp R :=
    (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr hq)
  have hRS : 0 ≤ R + ϖ₀ * Real.exp R := by
    have := mul_nonneg hϖ0 hS.le
    linarith
  have hA : ‖y.2 + ϖ t * Complex.sin y.1‖ ≤ R + ϖ₀ * Real.exp R := by
    calc _ ≤ ‖y.2‖ + ‖ϖ t * Complex.sin y.1‖ := norm_add_le _ _
      _ = ‖y.2‖ + ‖ϖ t‖ * ‖Complex.sin y.1‖ := by rw [norm_mul]
      _ ≤ R + ϖ₀ * Real.exp R := add_le_add hv (mul_le_mul (hϖ t) hs (norm_nonneg _) hϖ0)
  have h1 : ‖1 + V t‖ ≤ 1 + v₀ :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith [hV t])
  have hB : ‖(1 + V t) * Complex.sin y.1
      - ϖ t * Complex.cos y.1 * (y.2 + ϖ t * Complex.sin y.1)‖
      ≤ (1 + v₀) * Real.exp R + ϖ₀ * Real.exp R * (R + ϖ₀ * Real.exp R) := by
    calc _ ≤ ‖(1 + V t) * Complex.sin y.1‖
          + ‖ϖ t * Complex.cos y.1 * (y.2 + ϖ t * Complex.sin y.1)‖ := norm_sub_le _ _
      _ = ‖1 + V t‖ * ‖Complex.sin y.1‖
          + ‖ϖ t‖ * ‖Complex.cos y.1‖ * ‖y.2 + ϖ t * Complex.sin y.1‖ := by
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ (1 + v₀) * Real.exp R + ϖ₀ * Real.exp R * (R + ϖ₀ * Real.exp R) :=
          add_le_add (mul_le_mul h1 hs (norm_nonneg _) (by linarith))
            (mul_le_mul (mul_le_mul (hϖ t) hc (norm_nonneg _) hϖ0) hA (norm_nonneg _)
              (by positivity))
  have hB0 : 0 ≤ (1 + v₀) * Real.exp R + ϖ₀ * Real.exp R * (R + ϖ₀ * Real.exp R) :=
    add_nonneg (mul_nonneg (by linarith) hS.le) (mul_nonneg (mul_nonneg hϖ0 hS.le) hRS)
  rw [norm_prod_le_iff]
  constructor
  · refine hA.trans ?_
    unfold M56
    linarith
  · refine hB.trans ?_
    unfold M56
    linarith

theorem norm_F56_sub_le {ϖ V : ℝ → ℂ} {ϖ₀ v₀ R : ℝ} (hϖ : ∀ t, ‖ϖ t‖ ≤ ϖ₀)
    (hV : ∀ t, ‖V t‖ ≤ v₀) (t : ℝ) {y z : ℂ × ℂ} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖F56 ϖ V t y - F56 ϖ V t z‖ ≤ L56 ϖ₀ v₀ R * ‖y - z‖ := by
  have hq : ‖y.1‖ ≤ R := (norm_fst_le y).trans hy
  have hv : ‖y.2‖ ≤ R := (norm_snd_le y).trans hy
  have hq' : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ t)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV t)
  set S := Real.exp R with hSdef
  have hS : 0 < S := Real.exp_pos R
  set d := ‖y - z‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdq : ‖y.1 - z.1‖ ≤ d := by
    have := norm_fst_le (y - z)
    rwa [Prod.fst_sub] at this
  have hdv : ‖y.2 - z.2‖ ≤ d := by
    have := norm_snd_le (y - z)
    rwa [Prod.snd_sub] at this
  have hsin : ‖Complex.sin y.1 - Complex.sin z.1‖ ≤ S * d :=
    (norm_sin_sub_sin_le hq hq').trans (mul_le_mul_of_nonneg_left hdq hS.le)
  have hcos : ‖Complex.cos y.1 - Complex.cos z.1‖ ≤ S * d :=
    (norm_cos_sub_cos_le hq hq').trans (mul_le_mul_of_nonneg_left hdq hS.le)
  have hs : ‖Complex.sin y.1‖ ≤ S := (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr hq)
  have hcz : ‖Complex.cos z.1‖ ≤ S := (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr hq')
  have hRS : 0 ≤ R + ϖ₀ * S := by
    have := mul_nonneg hϖ0 hS.le
    linarith
  have hA : ‖y.2 + ϖ t * Complex.sin y.1‖ ≤ R + ϖ₀ * S := by
    calc _ ≤ ‖y.2‖ + ‖ϖ t * Complex.sin y.1‖ := norm_add_le _ _
      _ = ‖y.2‖ + ‖ϖ t‖ * ‖Complex.sin y.1‖ := by rw [norm_mul]
      _ ≤ R + ϖ₀ * S := add_le_add hv (mul_le_mul (hϖ t) hs (norm_nonneg _) hϖ0)
  -- the first component
  have hΔ1 : ‖(y.2 - z.2) + ϖ t * (Complex.sin y.1 - Complex.sin z.1)‖ ≤ (1 + ϖ₀ * S) * d := by
    calc _ ≤ ‖y.2 - z.2‖ + ‖ϖ t * (Complex.sin y.1 - Complex.sin z.1)‖ := norm_add_le _ _
      _ = ‖y.2 - z.2‖ + ‖ϖ t‖ * ‖Complex.sin y.1 - Complex.sin z.1‖ := by rw [norm_mul]
      _ ≤ d + ϖ₀ * (S * d) := add_le_add hdv (mul_le_mul (hϖ t) hsin (norm_nonneg _) hϖ0)
      _ = (1 + ϖ₀ * S) * d := by ring
  -- the second component
  have h1 : ‖1 + V t‖ ≤ 1 + v₀ :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith [hV t])
  have hX : ‖(1 + V t) * (Complex.sin y.1 - Complex.sin z.1)‖ ≤ (1 + v₀) * (S * d) := by
    rw [norm_mul]
    exact mul_le_mul h1 hsin (norm_nonneg _) (by linarith)
  have hY : ‖(Complex.cos y.1 - Complex.cos z.1) * (y.2 + ϖ t * Complex.sin y.1)‖
      ≤ S * d * (R + ϖ₀ * S) := by
    rw [norm_mul]
    exact mul_le_mul hcos hA (norm_nonneg _) (by positivity)
  have hZ : ‖Complex.cos z.1 * ((y.2 - z.2) + ϖ t * (Complex.sin y.1 - Complex.sin z.1))‖
      ≤ S * ((1 + ϖ₀ * S) * d) := by
    rw [norm_mul]
    exact mul_le_mul hcz hΔ1 (norm_nonneg _) hS.le
  have hYZ : ‖(Complex.cos y.1 - Complex.cos z.1) * (y.2 + ϖ t * Complex.sin y.1)
      + Complex.cos z.1 * ((y.2 - z.2) + ϖ t * (Complex.sin y.1 - Complex.sin z.1))‖
      ≤ S * d * (R + ϖ₀ * S) + S * ((1 + ϖ₀ * S) * d) :=
    (norm_add_le _ _).trans (add_le_add hY hZ)
  have hΔ2 : ‖(1 + V t) * (Complex.sin y.1 - Complex.sin z.1)
      - ϖ t * ((Complex.cos y.1 - Complex.cos z.1) * (y.2 + ϖ t * Complex.sin y.1)
        + Complex.cos z.1 * ((y.2 - z.2) + ϖ t * (Complex.sin y.1 - Complex.sin z.1)))‖
      ≤ ((1 + v₀) * S + ϖ₀ * S * (R + ϖ₀ * S) + ϖ₀ * S * (1 + ϖ₀ * S)) * d := by
    calc _ ≤ ‖(1 + V t) * (Complex.sin y.1 - Complex.sin z.1)‖
          + ‖ϖ t * ((Complex.cos y.1 - Complex.cos z.1) * (y.2 + ϖ t * Complex.sin y.1)
            + Complex.cos z.1 * ((y.2 - z.2)
              + ϖ t * (Complex.sin y.1 - Complex.sin z.1)))‖ := norm_sub_le _ _
      _ ≤ (1 + v₀) * (S * d) + ϖ₀ * (S * d * (R + ϖ₀ * S) + S * ((1 + ϖ₀ * S) * d)) := by
          rw [norm_mul (ϖ t)]
          exact add_le_add hX (mul_le_mul (hϖ t) hYZ (norm_nonneg _) hϖ0)
      _ = ((1 + v₀) * S + ϖ₀ * S * (R + ϖ₀ * S) + ϖ₀ * S * (1 + ϖ₀ * S)) * d := by ring
  have hc1 : 0 ≤ (1 + v₀) * S + ϖ₀ * S * (R + ϖ₀ * S) + ϖ₀ * S * (1 + ϖ₀ * S) := by
    have := mul_nonneg hϖ0 hS.le
    have h2 := mul_nonneg this hRS
    have h3 := mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 + ϖ₀ * S)
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + v₀) hS.le
    linarith
  have hc2 : 0 ≤ 1 + ϖ₀ * S := by
    have := mul_nonneg hϖ0 hS.le
    linarith
  rw [norm_prod_le_iff]
  constructor
  · have e : (F56 ϖ V t y - F56 ϖ V t z).1
        = (y.2 - z.2) + ϖ t * (Complex.sin y.1 - Complex.sin z.1) := by
      simp only [F56, Prod.fst_sub]
      ring
    rw [e]
    refine hΔ1.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    unfold L56
    rw [← hSdef]
    linarith
  · have e : (F56 ϖ V t y - F56 ϖ V t z).2
        = (1 + V t) * (Complex.sin y.1 - Complex.sin z.1)
          - ϖ t * ((Complex.cos y.1 - Complex.cos z.1) * (y.2 + ϖ t * Complex.sin y.1)
            + Complex.cos z.1 * ((y.2 - z.2) + ϖ t * (Complex.sin y.1 - Complex.sin z.1))) := by
      simp only [F56, Prod.snd_sub]
      ring
    rw [e]
    refine hΔ2.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    unfold L56
    rw [← hSdef]
    linarith

/-- **The solution of system (5.6) depends holomorphically on the parameter of its starting
value**: let `y(ζ, ·) = (q, v)(ζ, ·)` solve (5.6) on `(a, b)`, be continuous on `[a, b]`, start at
`y₀(ζ)` holomorphic in `ζ ∈ U`, and stay in the ball `max(|q|, |v|) ≤ R - ρ`, with `ϖ`, `V`
continuous and bounded. Then `y(ζ, t)` and `p = v + ϖ(t) sin q` at every `t ∈ [a, b]` are
holomorphic in `ζ` on `U`. -/
theorem solution56_holomorphic {ϖ V : ℝ → ℂ} {ϖ₀ v₀ R ρ a b : ℝ} {U : Set ℂ}
    {y : ℂ → ℝ → ℂ × ℂ} {y₀ : ℂ → ℂ × ℂ} (hab : a ≤ b) (hU : IsOpen U) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hϖc : Continuous ϖ) (hVc : Continuous V) (hϖ : ∀ t, ‖ϖ t‖ ≤ ϖ₀)
    (hV : ∀ t, ‖V t‖ ≤ v₀) (hy₀ : DifferentiableOn ℂ y₀ U) (hya : ∀ ζ ∈ U, y ζ a = y₀ ζ)
    (hyc : ∀ ζ ∈ U, ContinuousOn (y ζ) (Icc a b))
    (hyd : ∀ ζ ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (y ζ) (F56 ϖ V t (y ζ t)) t)
    (hyR : ∀ ζ ∈ U, ∀ t ∈ Icc a b, ‖y ζ t‖ ≤ R - ρ) :
    ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun ζ => y ζ t) U ∧
      DifferentiableOn ℂ (fun ζ => (y ζ t).2 + ϖ t * Complex.sin (y ζ t).1) U := by
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans (hϖ 0)
  have hv0 : 0 ≤ v₀ := (norm_nonneg _).trans (hV 0)
  have hS : 0 < Real.exp R := Real.exp_pos R
  have hL0 : 0 ≤ L56 ϖ₀ v₀ R := by
    unfold L56
    have := mul_nonneg hϖ0 hS.le
    have h2 := mul_nonneg this (add_nonneg hR this)
    have h3 := mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 + ϖ₀ * Real.exp R)
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + v₀) hS.le
    linarith
  have hcont : Continuous fun p : ℝ × (ℂ × ℂ) => F56 ϖ V p.1 p.2 := by
    unfold F56
    fun_prop
  have hdiff : ∀ t, Differentiable ℂ (F56 ϖ V t) := by
    intro t
    have h1 : Differentiable ℂ fun y : ℂ × ℂ => Complex.sin y.1 :=
      Complex.differentiable_sin.comp differentiable_fst
    have h2 : Differentiable ℂ fun y : ℂ × ℂ => Complex.cos y.1 :=
      Complex.differentiable_cos.comp differentiable_fst
    have h3 : Differentiable ℂ fun y : ℂ × ℂ => y.2 + ϖ t * Complex.sin y.1 :=
      differentiable_snd.add (h1.const_mul _)
    unfold F56
    exact h3.prodMk ((h1.const_mul (1 + V t)).sub ((h2.const_mul (ϖ t)).mul h3))
  have key := ode_holomorphic_initial (F := F56 ϖ V) (x := y) (x₀ := y₀) (D := ball 0 R)
    (U := U) (L := L56 ϖ₀ v₀ R) (M := M56 ϖ₀ v₀ R) (ρ := ρ / 2) hab hU isOpen_ball
    (by positivity) hL0 hy₀ hya hyc hyd
    (fun ζ hζ t ht w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have h1 := hyR ζ hζ t ht
      have h2 := norm_le_insert' w (y ζ t)
      linarith)
    hcont.continuousOn
    (fun t _ w hw z hz => norm_F56_sub_le hϖ hV t (mem_ball_zero_iff.mp hw).le
      (mem_ball_zero_iff.mp hz).le)
    (fun t _ w hw => norm_F56_le hϖ hV t (mem_ball_zero_iff.mp hw).le)
    (fun t _ => (hdiff t).differentiableOn)
  intro t ht
  have h := key t ht
  refine ⟨h, ?_⟩
  have h1 : DifferentiableOn ℂ (fun ζ => (y ζ t).2) U := differentiable_snd.comp_differentiableOn h
  have h2 : DifferentiableOn ℂ (fun ζ => (y ζ t).1) U := differentiable_fst.comp_differentiableOn h
  exact h1.add ((Complex.differentiable_sin.comp_differentiableOn h2).const_mul _)

end Separatrix.Dynamics
