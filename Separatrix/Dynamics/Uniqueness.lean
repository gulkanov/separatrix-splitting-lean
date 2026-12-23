module

public import Separatrix.Dynamics.Geometry
public import Separatrix.Dynamics.Endpoint

/-!
# Uniqueness of the trajectories

Two uniqueness statements that the paper uses without comment.

* `pendulum_field_lip`, `pendulum_unique`, `pendulum_unique_left`: **the solution of equation
  (A)** `q' = p`, `p' = K(t) sin q` **through a given point is unique** among the solutions
  bounded by `R`, forwards and backwards in time (Lemma 6.4, step 2: "By the uniqueness of the
  solution of the Cauchy problem for equation (A)").
* `stable_label_unique`: **the stable label trajectory is the reflection of the unstable one**:
  a solution of `W' = 1 + E^s(W, -θ + t/h)` on `[0, T]` with `W(0) = -U^u(0)` coincides with
  `-U^u(-t)` (by `stable_label_of_reversibility` the latter solves the same equation), if `E^s`
  is Lipschitz in the label on a set containing both trajectories (the identification of the
  stable trajectory in the proof of Lemma 10.1).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Filter Topology Metric
open scoped NNReal

/-- The right-hand side `(q, p) ↦ (p, K(t) sin q)` of equation (A) is Lipschitz on the ball of
radius `R` (the norm `max(|q|, |p|)`) with the constant `max(1, κ e^R)`, `|K| ≤ κ`. -/
theorem pendulum_field_lip {K : ℝ → ℂ} {R κ : ℝ} (hκ : ∀ t, ‖K t‖ ≤ κ) (t : ℝ) :
    LipschitzOnWith ⟨max 1 (κ * Real.exp R), le_max_of_le_left zero_le_one⟩
      (fun y : ℂ × ℂ => (y.2, K t * Complex.sin y.1)) (closedBall 0 R) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ t)
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  rw [mem_closedBall_zero_iff] at hy hz
  rw [dist_eq_norm, dist_eq_norm]
  have hy1 : ‖y.1‖ ≤ R := (norm_fst_le y).trans hy
  have hz1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have hs := norm_sin_sub_sin_le hy1 hz1
  have hd1 : ‖y.1 - z.1‖ ≤ ‖y - z‖ := by
    have := norm_fst_le (y - z)
    rwa [Prod.fst_sub] at this
  have hd2 : ‖y.2 - z.2‖ ≤ ‖y - z‖ := by
    have := norm_snd_le (y - z)
    rwa [Prod.snd_sub] at this
  have hnn := norm_nonneg (y - z)
  rw [norm_prod_le_iff]
  constructor
  · change ‖y.2 - z.2‖ ≤ max 1 (κ * Real.exp R) * ‖y - z‖
    have h1 : ‖y - z‖ ≤ max 1 (κ * Real.exp R) * ‖y - z‖ :=
      le_mul_of_one_le_left hnn (le_max_left _ _)
    linarith
  · change ‖K t * Complex.sin y.1 - K t * Complex.sin z.1‖
      ≤ max 1 (κ * Real.exp R) * ‖y - z‖
    rw [← mul_sub, norm_mul]
    calc ‖K t‖ * ‖Complex.sin y.1 - Complex.sin z.1‖
        ≤ κ * (Real.exp R * ‖y.1 - z.1‖) := mul_le_mul (hκ t) hs (norm_nonneg _) hκ0
      _ ≤ κ * Real.exp R * ‖y - z‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hd1 (mul_nonneg hκ0 (Real.exp_pos R).le)
      _ ≤ max 1 (κ * Real.exp R) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

/-- **Uniqueness for equation (A)**: two solutions of `q' = p`, `p' = K(t) sin q` on `[a, b]`
(as curves in `ℂ × ℂ`), bounded by `R`, with the same value at `a`, coincide. -/
theorem pendulum_unique {y₁ y₂ : ℝ → ℂ × ℂ} {K : ℝ → ℂ} {a b R κ : ℝ} (hκ : ∀ t, ‖K t‖ ≤ κ)
    (h₁c : ContinuousOn y₁ (Icc a b)) (h₂c : ContinuousOn y₂ (Icc a b))
    (h₁d : ∀ t ∈ Ico a b,
      HasDerivWithinAt y₁ ((y₁ t).2, K t * Complex.sin (y₁ t).1) (Ici t) t)
    (h₂d : ∀ t ∈ Ico a b,
      HasDerivWithinAt y₂ ((y₂ t).2, K t * Complex.sin (y₂ t).1) (Ici t) t)
    (h₁R : ∀ t ∈ Ico a b, ‖y₁ t‖ ≤ R) (h₂R : ∀ t ∈ Ico a b, ‖y₂ t‖ ≤ R) (ha : y₁ a = y₂ a) :
    EqOn y₁ y₂ (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun t y => (y.2, K t * Complex.sin y.1))
    (s := fun _ => closedBall 0 R) (fun t _ => pendulum_field_lip hκ t) h₁c h₁d
    (fun t ht => mem_closedBall_zero_iff.mpr (h₁R t ht)) h₂c h₂d
    (fun t ht => mem_closedBall_zero_iff.mpr (h₂R t ht)) ha

/-- **Uniqueness for equation (A) backwards**: the same with the value given at the right end
`b`. -/
theorem pendulum_unique_left {y₁ y₂ : ℝ → ℂ × ℂ} {K : ℝ → ℂ} {a b R κ : ℝ}
    (hκ : ∀ t, ‖K t‖ ≤ κ)
    (h₁c : ContinuousOn y₁ (Icc a b)) (h₂c : ContinuousOn y₂ (Icc a b))
    (h₁d : ∀ t ∈ Ioc a b,
      HasDerivWithinAt y₁ ((y₁ t).2, K t * Complex.sin (y₁ t).1) (Iic t) t)
    (h₂d : ∀ t ∈ Ioc a b,
      HasDerivWithinAt y₂ ((y₂ t).2, K t * Complex.sin (y₂ t).1) (Iic t) t)
    (h₁R : ∀ t ∈ Ioc a b, ‖y₁ t‖ ≤ R) (h₂R : ∀ t ∈ Ioc a b, ‖y₂ t‖ ≤ R) (hb : y₁ b = y₂ b) :
    EqOn y₁ y₂ (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_left (v := fun t y => (y.2, K t * Complex.sin y.1))
    (s := fun _ => closedBall 0 R) (fun t _ => pendulum_field_lip hκ t) h₁c h₁d
    (fun t ht => mem_closedBall_zero_iff.mpr (h₁R t ht)) h₂c h₂d
    (fun t ht => mem_closedBall_zero_iff.mpr (h₂R t ht)) hb

/-- **The stable label trajectory is the reflection of the unstable one** (the identification in
the proof of Lemma 10.1): let `-U^u(-t)` and `W` both solve `w' = 1 + E^s(w, -θ + t/h)` on
`[0, T]` (for `-U^u(-t)` this is `stable_label_of_reversibility`), stay in a set `S` where
`E^s(·, φ)` is `K`-Lipschitz, and `W(0) = -U^u(0)`. Then `W(t) = -U^u(-t)` on `[0, T]`. -/
theorem stable_label_unique {Uu W : ℝ → ℂ} {Es : ℂ → ℂ → ℂ} {θ : ℂ} {h T : ℝ} {K : ℝ≥0}
    {S : Set ℂ}
    (hlip : ∀ t ∈ Ico 0 T, LipschitzOnWith K (fun u => 1 + Es u (-θ + ((t / h : ℝ) : ℂ))) S)
    (hV : ∀ t, 0 ≤ t → HasDerivAt (fun t : ℝ => -Uu (-t))
      (1 + Es (-Uu (-t)) (-θ + ((t / h : ℝ) : ℂ))) t)
    (hW : ∀ t ∈ Icc 0 T, HasDerivAt W (1 + Es (W t) (-θ + ((t / h : ℝ) : ℂ))) t)
    (hVS : ∀ t ∈ Ico 0 T, -Uu (-t) ∈ S) (hWS : ∀ t ∈ Ico 0 T, W t ∈ S) (h0 : W 0 = -Uu 0) :
    ∀ t ∈ Icc 0 T, W t = -Uu (-t) := by
  have hWc : ContinuousOn W (Icc 0 T) := fun t ht => (hW t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn (fun t : ℝ => -Uu (-t)) (Icc 0 T) := fun t ht =>
    (hV t ht.1).continuousAt.continuousWithinAt
  have h := ODE_solution_unique_of_mem_Icc_right
    (v := fun t u => 1 + Es u (-θ + ((t / h : ℝ) : ℂ))) (s := fun _ => S) hlip hWc
    (fun t ht => (hW t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hWS hVc
    (fun t ht => (hV t ht.1).hasDerivWithinAt) hVS (by simp [h0])
  exact fun t ht => h ht

end Separatrix.Dynamics
