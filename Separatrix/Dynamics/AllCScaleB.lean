module

public import Separatrix.Dynamics.CylProp21
public import Separatrix.Dynamics.AllCScaleA

/-!
# S10b. The splitting for all small `ε` in the original variables if `f̄₀ = 0`

* `splitAt_uniform_g`: if `f̄₀ = 0`, the formula of Remark 1.3 holds for all small `ε`, uniformly in
  the frequency `g' ∈ [g/2, 2g]` of the pendulum. This is `prop_2_1_slow` with the parameters (2.1).
* `s10_coeff_close`: the coefficient `(8ω̄₂/g³) A_f G(ε'/(Jg²))` is continuous in `g`, uniformly in
  `|ε'| ≤ K`.
* `continuous_Gfun_pf`: `G_{M,p_f}` is continuous on the real axis.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The case `f̄₀ = 0`, uniformly in the frequency `g'` of the pendulum**, `g/2 ≤ g' ≤ 2g`: for
small `η` the formula of Remark 1.3 holds for all `|ε'| ≤ K` and all real `ε` with
`e^{-π/(8h)} ≤ |ε|/(Jg'²) ≤ ρ`, `h = g√η/ω̄₂`. -/
theorem splitAt_uniform_g {f : TrigPoly2} (hf0 : f.f0 = 0) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ g' ∈ Icc (g / 2) (2 * g),
      ∀ ε : ℝ, Real.exp (-(π / (8 * (g * √η / ω₂)))) ≤ |ε| / (J * g' ^ 2) →
        |ε| / (J * g' ^ 2) ≤ ρ →
          SplitAt J g' (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
            (-(8 * ω₂ / g' ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g' ^ 2))
              * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g' * √η)))))
            (δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g' * √η))))) := by
  obtain ⟨h₀, ρ, hh₀, hρ, hmain⟩ := Cyl.prop_2_1_slow (dilate2_meanZero hm)
    (dilate2_periodPi m) f hf0 (R₀ := 4 * K / (J * g ^ 2)) (ν₀ := 4 * |ω₁| * ω₂ / g ^ 2 + 1)
    (ε := δ * g ^ 3 / (8 * ω₂)) (by positivity) (by positivity) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ (by positivity : 0 < h₀ / 2)]
    with η hη ε' hε' g' hg' ε h1 h2
  obtain ⟨hη0, hh0, hlt, -⟩ := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have hg0 : 0 < g' := lt_of_lt_of_le (by positivity) hg'.1
  have hJg : 0 < J * g' ^ 2 := by positivity
  have hsq : g ^ 2 / 4 ≤ g' ^ 2 := by
    calc g ^ 2 / 4 = (g / 2) ^ 2 := by ring
      _ ≤ g' ^ 2 := by
          gcongr
          exact hg'.1
  have hh' : 0 < g' * √η / ω₂ := by positivity
  have hh2 : g' * √η / ω₂ ≤ 2 * (g * √η / ω₂) := by
    rw [← mul_div_assoc, ← mul_assoc]
    gcongr
    exact hg'.2
  have eτ : |ε / (J * g' ^ 2)| = |ε| / (J * g' ^ 2) := by rw [abs_div, abs_of_pos hJg]
  -- the parameters are in the ranges of `prop_2_1_slow`
  have hμ : ε' / (J * g' ^ 2) ∈ Icc (-(4 * K / (J * g ^ 2))) (4 * K / (J * g ^ 2)) := by
    have hJ2 : 0 < J * g ^ 2 := by positivity
    have h3 : |ε'| ≤ K := abs_le.mpr hε'
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hJg, div_le_div_iff₀ hJg hJ2]
    calc |ε'| * (J * g ^ 2) ≤ K * (J * g ^ 2) := by gcongr
      _ ≤ K * (J * (4 * g' ^ 2)) := by
          gcongr
          linarith
      _ = 4 * K * (J * g' ^ 2) := by ring
  have hν : |ω₁ * √η / g'| ≤ (4 * |ω₁| * ω₂ / g ^ 2 + 1) * (g' * √η / ω₂) := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hg0]
    have e : (4 * |ω₁| * ω₂ / g ^ 2 + 1) * (g' * √η / ω₂)
        = |ω₁| * √η / g' * (4 * g' ^ 2 / g ^ 2) + g' * √η / ω₂ := by
      field_simp
    rw [e]
    have h3 : 1 ≤ 4 * g' ^ 2 / g ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : 0 ≤ |ω₁| * √η / g' := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    rw [mul_one] at h5
    linarith
  have hexp : Real.exp (-(aSing / (2 * (g' * √η / ω₂)))) ≤ |ε / (J * g' ^ 2)| := by
    rw [eτ]
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h1
    have e : π / (8 * (g * √η / ω₂)) = aSing / (2 * (2 * (g * √η / ω₂))) := by
      rw [aSing]
      field_simp
      norm_num
    rw [e]
    have h3 : 0 < aSing := by
      rw [aSing]
      positivity
    gcongr
  have h0dim := hmain (g' * √η / ω₂) hh' (by linarith) (ε' / (J * g' ^ 2)) hμ
    (ω₁ * √η / g') hν (ε / (J * g' ^ 2)) hexp (by rw [eτ]; exact h2)
  rw [V21_dilate2] at h0dim
  have h3 := splitAt_of_dimless hJ hg0
    (Vpert_scale (ε := ε) (ε' := ε') hJ hg0 (trigR2 f) (trigR m))
    (omegaH_scale (ω₁ := ω₁) hg0 hη0 hω₂.ne') (Two.Vpert_neg f m ε ε') h0dim
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g' * √η))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hL : (J * g') ^ 2 * (ε / (J * g' ^ 2) * (ε / (J * g' ^ 2)) * Lh (g' * √η / ω₂))
      = ω₂ / g' ^ 3 * X := by
    rw [Lh_original hJ hg0 hω₂ hη0 ε ε, hX, sq]
  rw [← hX]
  have e1 : (J * g') ^ 2 * (-8 * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g' ^ 2))
        * (ε / (J * g' ^ 2)) ^ 2 * Lh (g' * √η / ω₂))
      = -(8 * ω₂ / g' ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g' ^ 2)) * X := by
    calc _ = -8 * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g' ^ 2)) * ((J * g') ^ 2
          * (ε / (J * g' ^ 2) * (ε / (J * g' ^ 2)) * Lh (g' * √η / ω₂))) := by ring
      _ = _ := by
          rw [hL]
          ring
  have e2 : (J * g') ^ 2 * (δ * g ^ 3 / (8 * ω₂) * (ε / (J * g' ^ 2)) ^ 2 * Lh (g' * √η / ω₂))
      ≤ δ * X := by
    have h4 : g ^ 3 ≤ 8 * g' ^ 3 := by
      calc g ^ 3 ≤ (2 * g') ^ 3 := by
            gcongr
            linarith [hg'.1]
        _ = 8 * g' ^ 3 := by ring
    calc _ = δ * g ^ 3 / (8 * ω₂) * ((J * g') ^ 2
          * (ε / (J * g' ^ 2) * (ε / (J * g' ^ 2)) * Lh (g' * √η / ω₂))) := by ring
      _ = δ * X * (g ^ 3 / (8 * g' ^ 3)) := by
          rw [hL]
          field_simp
      _ ≤ δ * X * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact h4
      _ = δ * X := mul_one _
  rw [e1] at h3
  exact h3.mono (by rw [sub_self, abs_zero, zero_add]; exact e2)

/-- **The continuity of the coefficient in `g`**, uniform in `|ε'| ≤ K`: with `g'² = g² + s`,
`(ω̄₂/g'³) G(ε'/(Jg'²)) → (ω̄₂/g³) G(ε'/(Jg²))` as `s → 0`. -/
theorem s10_coeff_close {G : ℝ → ℝ} (hG : Continuous G) {J g : ℝ} (hJ : 0 < J) (hg : 0 < g)
    (B K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ, |s| < ρ → ∀ ε' ∈ Icc (-K) K,
      |B / √(g ^ 2 + s) ^ 3 * G (ε' / (J * √(g ^ 2 + s) ^ 2)) - B / g ^ 3 * G (ε' / (J * g ^ 2))|
        < δ := by
  have hg2 : √(g ^ 2 + 0) = g := by rw [add_zero, Real.sqrt_sq hg.le]
  have h1 : ∀ y ∈ Icc (-K) K, ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), y),
      |B / √(g ^ 2 + z.1) ^ 3 * G (z.2 / (J * √(g ^ 2 + z.1) ^ 2))
        - B / g ^ 3 * G (z.2 / (J * g ^ 2))| < δ := by
    intro y _
    have hsq : ContinuousAt (fun z : ℝ × ℝ => √(g ^ 2 + z.1)) ((0 : ℝ), y) := by fun_prop
    have hne : √(g ^ 2 + ((0 : ℝ), y).1) ≠ 0 := by
      change √(g ^ 2 + 0) ≠ 0
      rw [hg2]
      exact hg.ne'
    have h2 : ContinuousAt (fun z : ℝ × ℝ => B / √(g ^ 2 + z.1) ^ 3) ((0 : ℝ), y) :=
      continuousAt_const.div (hsq.pow 3) (pow_ne_zero 3 hne)
    have h3 : ContinuousAt (fun z : ℝ × ℝ => z.2 / (J * √(g ^ 2 + z.1) ^ 2)) ((0 : ℝ), y) :=
      continuousAt_snd.div (continuousAt_const.mul (hsq.pow 2))
        (mul_ne_zero hJ.ne' (pow_ne_zero 2 hne))
    have h4 : ContinuousAt (fun z : ℝ × ℝ => |B / √(g ^ 2 + z.1) ^ 3
        * G (z.2 / (J * √(g ^ 2 + z.1) ^ 2)) - B / g ^ 3 * G (z.2 / (J * g ^ 2))|)
        ((0 : ℝ), y) := by
      refine ((h2.mul (hG.continuousAt.comp h3)).sub (continuousAt_const.mul
        (hG.continuousAt.comp ?_))).abs
      exact (continuous_snd.div_const _).continuousAt
    refine h4.eventually_lt continuousAt_const ?_
    simp only [hg2, sub_self, abs_zero]
    exact hδ
  have h5 := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun s ε' => |B / √(g ^ 2 + s) ^ 3 * G (ε' / (J * √(g ^ 2 + s) ^ 2))
      - B / g ^ 3 * G (ε' / (J * g ^ 2))| < δ) h1
  obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff.mp h5
  refine ⟨ρ, hρ, fun s hs => h6 ?_⟩
  rwa [Real.dist_eq, sub_zero]

/-- The function `G_{M,p_f}` is continuous on the real axis. -/
theorem continuous_Gfun_pf (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) :
    Continuous (Gfun (dilate2 m) f.pf) := by
  obtain ⟨⟨G, hG, hreal⟩, -⟩ := Main.prop_1_2_i f hm
  have e : Gfun (dilate2 m) f.pf = fun μ : ℝ => (G μ).re := by
    funext μ
    rw [← hreal μ, Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp (hG.continuous.comp Complex.continuous_ofReal)

end Separatrix.Dynamics
