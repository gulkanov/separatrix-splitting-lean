module

public import Separatrix.Dynamics.LocalAnalytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Osgood's lemma in three complex variables

The joint analyticity required by `E1Sol`. Mathlib proves that a holomorphic function
of one complex variable is analytic, but has no several-variable version (neither Osgood's lemma
nor Hartogs' theorem). We prove Osgood's lemma for complex-valued functions: a function continuous
on an open set of `ℂ × ℂ × ℂ` and holomorphic in each variable separately is analytic there
(`osgood3`).

1. Cauchy coefficients `a_n = (2πi)⁻¹ ∮_{|ζ-c|=r} (ζ-c)^{-n-1} f(ζ) dζ`.
   * `hasSum_cauchyCoeff`: **`f(c + x) = Σ_n x^n a_n`** for `|x| < r` if `f` is holomorphic on
     the closed disc.
   * `norm_cauchyCoeff_le`: **`|a_n| ≤ M/r^n`** if `|f| ≤ M` on the circle.
   * `continuousOn_cauchyCoeff(_open)`, `differentiableOn_cauchyCoeff`: **the coefficients of
     `z ↦ F(z, p)` are continuous in a parameter `p`, and holomorphic in `p ∈ ℂ`**, when `F` is
     continuous on `{|ζ - c| = r} × S` (and holomorphic in `p` for `ζ` on the circle).
2. `osgood3_expansion`: expanding in the three variables one after another gives
   **`f(a + x, b + y, c + w) = Σ C_{nml} x^n y^m w^l`** for `|x|, |y|, |w| < r`, with
   `|C_{nml}| ≤ M/r^{n+m+l}` and absolute convergence. The coefficients of each expansion are
   holomorphic in the remaining variables by step 1; this is where joint continuity is used.
3. `osgoodSeries`: the formal multilinear series `Σ_N Σ_{n+m+l=N} C_{nml} x^n y^m w^l` on
   `ℂ × ℂ × ℂ`, built from the monomials `mono3` (norm `≤ 1`); `hasSum_degSet` regroups an
   absolutely convergent triple series by total degree.
4. `osgood3_analyticAt`, `osgood3`: the series has positive radius and sums to `f`, so `f` is
   analytic.
5. `continuousOn_of_separately`, `osgood3_of_bounded`: a *bounded* function holomorphic in each
   variable separately is continuous (by Schwarz's lemma, `norm_sub_le_of_bounded`), hence
   analytic.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex Filter Topology MeasureTheory Metric
open scoped Real

/-- The `n`-th Cauchy coefficient on the circle `|ζ - c| = r`. -/
def cauchyCoeff (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - c)⁻¹ ^ n • (z - c)⁻¹ • f z

theorem cauchyPowerSeries_apply_eq (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℕ) (x : ℂ) :
    (cauchyPowerSeries f c r n fun _ => x) = x ^ n • cauchyCoeff f c r n := by
  simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
    cauchyCoeff]

/-- **The Cauchy expansion**: `f(c + x) = Σ_n x^n a_n` for `|x| < r`. -/
theorem hasSum_cauchyCoeff {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) {x : ℂ} (hx : ‖x‖ < r) :
    HasSum (fun n => x ^ n • cauchyCoeff f c r n) (f (c + x)) := by
  lift r to NNReal using hr.le
  have h := hf.hasFPowerSeriesOnBall (NNReal.coe_pos.mp hr)
  have hmem : x ∈ Metric.eball (0 : ℂ) (r : ENNReal) := by
    rw [mem_eball_zero_iff, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hx
  have h2 := h.hasSum hmem
  simp only [cauchyPowerSeries_apply_eq] at h2
  exact h2

/-- **Cauchy's estimate**: `|a_n| ≤ M/r^n` if `|f| ≤ M` on the circle. -/
theorem norm_cauchyCoeff_le {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) (n : ℕ) : ‖cauchyCoeff f c r n‖ ≤ M / r ^ n := by
  unfold cauchyCoeff
  have hM0 : 0 ≤ M := by
    have hz : c + r ∈ sphere c r := by simp [abs_of_pos hr]
    exact (norm_nonneg _).trans (hM _ hz)
  have h1 : ∀ z ∈ sphere c r, ‖(z - c)⁻¹ ^ n • (z - c)⁻¹ • f z‖ ≤ (r ^ n)⁻¹ * r⁻¹ * M := by
    intro z hz
    have hzc : ‖z - c‖ = r := by rw [← dist_eq_norm]; exact hz
    rw [norm_smul, norm_smul, norm_pow, norm_inv, hzc, inv_pow]
    have := hM z hz
    have h2 : 0 ≤ (r ^ n)⁻¹ * r⁻¹ := by positivity
    calc (r ^ n)⁻¹ * (r⁻¹ * ‖f z‖) = ((r ^ n)⁻¹ * r⁻¹) * ‖f z‖ := by ring
      _ ≤ ((r ^ n)⁻¹ * r⁻¹) * M := mul_le_mul_of_nonneg_left this h2
  have h3 := circleIntegral.norm_integral_le_of_norm_le_const hr.le h1
  rw [norm_smul, norm_inv]
  have h4 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    ring
  rw [h4]
  calc (2 * π)⁻¹ * ‖∮ z in C(c, r), (z - c)⁻¹ ^ n • (z - c)⁻¹ • f z‖
      ≤ (2 * π)⁻¹ * (2 * π * r * ((r ^ n)⁻¹ * r⁻¹ * M)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M / r ^ n := by
        field_simp

/-- The Cauchy coefficient as an integral over `θ ∈ (0, 2π]`. -/
theorem cauchyCoeff_eq_integral (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℕ) :
    cauchyCoeff f c r n = (2 * π * I : ℂ)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
      (circleMap 0 r θ * I) * ((circleMap 0 r θ)⁻¹ ^ n * ((circleMap 0 r θ)⁻¹
        * f (circleMap c r θ))) := by
  unfold cauchyCoeff circleIntegral
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [deriv_circleMap, circleMap_sub_center, smul_eq_mul]

theorem circleMap_zero_ne {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  intro h
  have := (circleMap_eq_center_iff).mp h
  linarith

theorem norm_circle_integrand_le {r M : ℝ} (hr : 0 < r) (n : ℕ) (θ : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ M) :
    ‖(circleMap 0 r θ * I) * ((circleMap 0 r θ)⁻¹ ^ n * ((circleMap 0 r θ)⁻¹ * w))‖
      ≤ (r ^ n)⁻¹ * M := by
  have h1 : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, h1, Complex.norm_I, inv_pow]
  have h2 : r * 1 * ((r ^ n)⁻¹ * (r⁻¹ * ‖w‖)) = (r ^ n)⁻¹ * ‖w‖ := by
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem continuous_circle_integrand {r : ℝ} (hr : 0 < r) (n : ℕ) {g : ℝ → ℂ}
    (hg : Continuous g) :
    Continuous fun θ => (circleMap 0 r θ * I) * ((circleMap 0 r θ)⁻¹ ^ n
      * ((circleMap 0 r θ)⁻¹ * g θ)) := by
  have hc := continuous_circleMap 0 r
  have hi : Continuous fun θ => (circleMap 0 r θ)⁻¹ :=
    hc.inv₀ fun θ => circleMap_zero_ne hr θ
  exact (hc.mul continuous_const).mul ((hi.pow n).mul (hi.mul hg))

/-- **The Cauchy coefficients depend continuously on a parameter**: if `F` is continuous on
`{|ζ - c| = r} × S` and bounded there, then `p ↦ a_n(F(·, p))` is continuous on `S`. -/
theorem continuousOn_cauchyCoeff {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {F : ℂ × P → ℂ} {c : ℂ}
    {r : ℝ} (hr : 0 < r) {S : Set P} {M : ℝ} (hF : ContinuousOn F (sphere c r ×ˢ S))
    (hM : ∀ z ∈ sphere c r, ∀ p ∈ S, ‖F (z, p)‖ ≤ M) (n : ℕ) :
    ContinuousOn (fun p => cauchyCoeff (fun z => F (z, p)) c r n) S := by
  simp only [cauchyCoeff_eq_integral]
  apply ContinuousOn.mul continuousOn_const
  have hmem : ∀ θ, circleMap c r θ ∈ sphere c r := fun θ => circleMap_mem_sphere c hr.le θ
  apply continuousOn_of_dominated (bound := fun _ => (r ^ n)⁻¹ * M)
  · intro p hp
    have hg : Continuous fun θ => F (circleMap c r θ, p) :=
      hF.comp_continuous ((continuous_circleMap c r).prodMk continuous_const)
        fun θ => ⟨hmem θ, hp⟩
    exact (continuous_circle_integrand hr n hg).aestronglyMeasurable
  · intro p hp
    exact ae_of_all _ fun θ => norm_circle_integrand_le hr n θ (hM _ (hmem θ) p hp)
  · exact integrable_const _
  · refine ae_of_all _ fun θ => ?_
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hmem θ, hp⟩

/-- **The Cauchy coefficients are holomorphic in a complex parameter**: if `F` is continuous on
`{|ζ - c| = r} × V` (`V` open) and holomorphic in `p ∈ V` for every `ζ` on the circle, then
`p ↦ a_n(F(·, p))` is holomorphic on `V`. -/
theorem differentiableOn_cauchyCoeff {F : ℂ × ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) {V : Set ℂ}
    (hV : IsOpen V) (hF : ContinuousOn F (sphere c r ×ˢ V))
    (hFd : ∀ z ∈ sphere c r, DifferentiableOn ℂ (fun p => F (z, p)) V) (n : ℕ) :
    DifferentiableOn ℂ (fun p => cauchyCoeff (fun z => F (z, p)) c r n) V := by
  intro p₀ hp₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV p₀ hp₀
  have hsub : closedBall p₀ (ε / 2) ⊆ V := (closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (sphere c r ×ˢ closedBall p₀ (ε / 2)) :=
    (isCompact_sphere c r).prod (isCompact_closedBall p₀ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono (prod_mono subset_rfl hsub))
  have hmem : ∀ θ, circleMap c r θ ∈ sphere c r := fun θ => circleMap_mem_sphere c hr.le θ
  have hU : IsOpen (ball p₀ (ε / 2)) := isOpen_ball
  have hb : ball p₀ (ε / 2) ⊆ V := ball_subset_closedBall.trans hsub
  have hint : DifferentiableOn ℂ (fun p => ∫ θ in Ioc (0 : ℝ) (2 * π),
      (circleMap 0 r θ * I) * ((circleMap 0 r θ)⁻¹ ^ n * ((circleMap 0 r θ)⁻¹
        * F (circleMap c r θ, p)))) (ball p₀ (ε / 2)) := by
    apply differentiableOn_integral_of_bound hU (g := fun _ => (r ^ n)⁻¹ * M)
      (μ := volume.restrict (Ioc 0 (2 * π)))
    · intro p hp
      have hg : Continuous fun θ => F (circleMap c r θ, p) :=
        (hF.mono (prod_mono subset_rfl hb)).comp_continuous
          ((continuous_circleMap c r).prodMk continuous_const) fun θ => ⟨hmem θ, hp⟩
      exact (continuous_circle_integrand hr n hg).aestronglyMeasurable
    · exact integrable_const _
    · refine ae_of_all _ fun θ p hp => norm_circle_integrand_le hr n θ ?_
      exact hM (circleMap c r θ, p) ⟨hmem θ, ball_subset_closedBall hp⟩
    · refine ae_of_all _ fun θ => ?_
      apply DifferentiableOn.mul (differentiableOn_const _)
      apply DifferentiableOn.mul (differentiableOn_const _)
      apply DifferentiableOn.mul (differentiableOn_const _)
      exact (hFd _ (hmem θ)).mono hb
  have hd := (hint p₀ (mem_ball_self (by linarith))).differentiableAt
    (hU.mem_nhds (mem_ball_self (by linarith)))
  simp only [cauchyCoeff_eq_integral]
  exact (hd.const_mul _).differentiableWithinAt

/-- Local version of `continuousOn_cauchyCoeff`: no global bound is needed when the parameter set
is open in a proper space. -/
theorem continuousOn_cauchyCoeff_open {P : Type*} [MetricSpace P] [ProperSpace P]
    {F : ℂ × P → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) {S : Set P} (hS : IsOpen S)
    (hF : ContinuousOn F (sphere c r ×ˢ S)) (n : ℕ) :
    ContinuousOn (fun p => cauchyCoeff (fun z => F (z, p)) c r n) S := by
  intro p₀ hp₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p₀ hp₀
  have hsub : closedBall p₀ (ε / 2) ⊆ S := (closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (sphere c r ×ˢ closedBall p₀ (ε / 2)) :=
    (isCompact_sphere c r).prod (isCompact_closedBall p₀ _)
  have hF' := hF.mono (prod_mono subset_rfl hsub)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'
  have h := continuousOn_cauchyCoeff hr hF' (fun z hz p hp => hM (z, p) ⟨hz, hp⟩) n
  exact (h.continuousAt (closedBall_mem_nhds p₀ (by linarith))).continuousWithinAt

/-! ## The iterated Cauchy expansion in three variables -/

/-- First Cauchy coefficients (in the first variable). -/
def oA (f : ℂ × ℂ × ℂ → ℂ) (a : ℂ) (r : ℝ) (n : ℕ) (η ζ : ℂ) : ℂ :=
  cauchyCoeff (fun ξ => f (ξ, η, ζ)) a r n

/-- Second Cauchy coefficients (in the second variable). -/
def oB (f : ℂ × ℂ × ℂ → ℂ) (a b : ℂ) (r : ℝ) (n m : ℕ) (ζ : ℂ) : ℂ :=
  cauchyCoeff (fun η => oA f a r n η ζ) b r m

/-- The coefficients of the triple power series. -/
def oC (f : ℂ × ℂ × ℂ → ℂ) (a b c : ℂ) (r : ℝ) (i : ℕ × ℕ × ℕ) : ℂ :=
  cauchyCoeff (fun ζ => oB f a b r i.1 i.2.1 ζ) c r i.2.2

theorem add_mem_ball_self {b y : ℂ} {R : ℝ} (hy : ‖y‖ < R) : b + y ∈ ball b R := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact hy

/-- **The triple Cauchy expansion.** Let `f` be continuous on the open polydisc of radius `R`
about `(a, b, c)` and holomorphic in each variable separately there, and `|f| ≤ M` on the closed
polydisc of radius `r < R`. Then `f(a + x, b + y, c + w) = Σ C_{nml} x^n y^m w^l` for
`|x|, |y|, |w| < r`, with `|C_{nml}| ≤ M / r^{n+m+l}`, the series converging absolutely. -/
theorem osgood3_expansion {f : ℂ × ℂ × ℂ → ℂ} {a b c : ℂ} {R r M : ℝ} (hr : 0 < r)
    (hrR : r < R) (hf : ContinuousOn f (ball a R ×ˢ ball b R ×ˢ ball c R))
    (h1 : ∀ η ∈ ball b R, ∀ ζ ∈ ball c R, DifferentiableOn ℂ (fun ξ => f (ξ, η, ζ)) (ball a R))
    (h2 : ∀ ξ ∈ ball a R, ∀ ζ ∈ ball c R, DifferentiableOn ℂ (fun η => f (ξ, η, ζ)) (ball b R))
    (h3 : ∀ ξ ∈ ball a R, ∀ η ∈ ball b R, DifferentiableOn ℂ (fun ζ => f (ξ, η, ζ)) (ball c R))
    (hM : ∀ ξ ∈ closedBall a r, ∀ η ∈ closedBall b r, ∀ ζ ∈ closedBall c r,
      ‖f (ξ, η, ζ)‖ ≤ M) :
    (∀ i, ‖oC f a b c r i‖ ≤ M / r ^ (i.1 + i.2.1 + i.2.2)) ∧
      ∀ x y w : ℂ, ‖x‖ < r → ‖y‖ < r → ‖w‖ < r →
        HasSum (fun i : ℕ × ℕ × ℕ => oC f a b c r i * (x ^ i.1 * y ^ i.2.1 * w ^ i.2.2))
          (f (a + x, b + y, c + w)) := by
  have hsph : ∀ {z : ℂ}, sphere z r ⊆ ball z R := fun {z} => sphere_subset_ball hrR
  have hcl : ∀ {z : ℂ}, closedBall z r ⊆ ball z R := fun {z} => closedBall_subset_ball hrR
  have hA_bd : ∀ n, ∀ η ∈ closedBall b r, ∀ ζ ∈ closedBall c r, ‖oA f a r n η ζ‖ ≤ M / r ^ n :=
    fun n η hη ζ hζ => norm_cauchyCoeff_le hr
      (fun ξ hξ => hM ξ (sphere_subset_closedBall hξ) η hη ζ hζ) n
  have hA_cont : ∀ n, ContinuousOn (fun q : ℂ × ℂ => oA f a r n q.1 q.2)
      (ball b R ×ˢ ball c R) :=
    fun n => continuousOn_cauchyCoeff_open hr (isOpen_ball.prod isOpen_ball)
      (hf.mono (prod_mono hsph subset_rfl)) n
  have hA2 : ∀ n, ∀ ζ ∈ ball c R, DifferentiableOn ℂ (fun η => oA f a r n η ζ) (ball b R) :=
    fun n ζ hζ => differentiableOn_cauchyCoeff (F := fun q : ℂ × ℂ => f (q.1, q.2, ζ)) hr
      isOpen_ball
      (hf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun q hq => ⟨hsph hq.1, hq.2, hζ⟩)
      (fun ξ hξ => h2 ξ (hsph hξ) ζ hζ) n
  have hA3 : ∀ n, ∀ η ∈ ball b R, DifferentiableOn ℂ (fun ζ => oA f a r n η ζ) (ball c R) :=
    fun n η hη => differentiableOn_cauchyCoeff (F := fun q : ℂ × ℂ => f (q.1, η, q.2)) hr
      isOpen_ball
      (hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun q hq => ⟨hsph hq.1, hη, hq.2⟩)
      (fun ξ hξ => h3 ξ (hsph hξ) η hη) n
  have hB_bd : ∀ n m, ∀ ζ ∈ closedBall c r, ‖oB f a b r n m ζ‖ ≤ M / r ^ n / r ^ m :=
    fun n m ζ hζ => norm_cauchyCoeff_le hr
      (fun η hη => hA_bd n η (sphere_subset_closedBall hη) ζ hζ) m
  have hB3 : ∀ n m, DifferentiableOn ℂ (fun ζ => oB f a b r n m ζ) (ball c R) :=
    fun n m => differentiableOn_cauchyCoeff (F := fun q : ℂ × ℂ => oA f a r n q.1 q.2) hr
      isOpen_ball ((hA_cont n).mono (prod_mono hsph subset_rfl))
      (fun η hη => hA3 n η (hsph hη)) m
  have hC_bd : ∀ i, ‖oC f a b c r i‖ ≤ M / r ^ (i.1 + i.2.1 + i.2.2) := by
    intro i
    have h := norm_cauchyCoeff_le hr
      (fun ζ hζ => hB_bd i.1 i.2.1 ζ (sphere_subset_closedBall hζ)) i.2.2
    rw [pow_add, pow_add, ← div_div, ← div_div]
    exact h
  refine ⟨hC_bd, fun x y w hx hy hw => ?_⟩
  have hby : b + y ∈ ball b R := add_mem_ball_self (hy.trans hrR)
  have hcw : c + w ∈ ball c R := add_mem_ball_self (hw.trans hrR)
  have hgx := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hx)
  have hgy := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hy)
  have hgw := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hw)
  have hsum : Summable fun i : ℕ × ℕ × ℕ =>
      oC f a b c r i * (x ^ i.1 * y ^ i.2.1 * w ^ i.2.2) := by
    refine Summable.of_norm_bounded (g := fun i : ℕ × ℕ × ℕ =>
      M * ((‖x‖ / r) ^ i.1 * ((‖y‖ / r) ^ i.2.1 * (‖w‖ / r) ^ i.2.2))) ?_ fun i => ?_
    · exact (hgx.mul_of_nonneg (hgy.mul_of_nonneg hgw (fun _ => by positivity)
        (fun _ => by positivity)) (fun _ => by positivity) (fun _ => by positivity)).mul_left M
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      calc ‖oC f a b c r i‖ * (‖x‖ ^ i.1 * ‖y‖ ^ i.2.1 * ‖w‖ ^ i.2.2)
          ≤ M / r ^ (i.1 + i.2.1 + i.2.2) * (‖x‖ ^ i.1 * ‖y‖ ^ i.2.1 * ‖w‖ ^ i.2.2) :=
            mul_le_mul_of_nonneg_right (hC_bd i) (by positivity)
        _ = M * ((‖x‖ / r) ^ i.1 * ((‖y‖ / r) ^ i.2.1 * (‖w‖ / r) ^ i.2.2)) := by
            rw [div_pow, div_pow, div_pow, pow_add, pow_add]
            field_simp
  have hfib : ∀ n, HasSum (fun q : ℕ × ℕ => oC f a b c r (n, q) * (x ^ n * y ^ q.1 * w ^ q.2))
      (x ^ n * oA f a r n (b + y) (c + w)) := by
    intro n
    have hs := (hsum.prod_factor n).hasSum
    have hfib2 : ∀ m, HasSum (fun l => oC f a b c r (n, m, l) * (x ^ n * y ^ m * w ^ l))
        (x ^ n * y ^ m * oB f a b r n m (c + w)) := by
      intro m
      have e3 := hasSum_cauchyCoeff hr ((hB3 n m).mono hcl) hw
      convert e3.mul_left (x ^ n * y ^ m) using 1
      funext l
      simp only [oC, smul_eq_mul]
      ring
    have h3' := hs.prod_fiberwise hfib2
    have e2 := hasSum_cauchyCoeff hr ((hA2 n (c + w) hcw).mono hcl) hy
    have e2' : HasSum (fun m => x ^ n * y ^ m * oB f a b r n m (c + w))
        (x ^ n * oA f a r n (b + y) (c + w)) := by
      convert e2.mul_left (x ^ n) using 1
      funext m
      simp only [oB, smul_eq_mul]
      ring
    rw [h3'.unique e2'] at hs
    exact hs
  have hs := hsum.hasSum
  have h4 := hs.prod_fiberwise hfib
  have e1 := hasSum_cauchyCoeff hr ((h1 (b + y) hby (c + w) hcw).mono hcl) hx
  have e1' : HasSum (fun n => x ^ n * oA f a r n (b + y) (c + w)) (f (a + x, b + y, c + w)) := by
    convert e1 using 1
    funext n
    simp only [oA, smul_eq_mul]
  rw [h4.unique e1'] at hs
  exact hs

/-! ## The power series on `ℂ × ℂ × ℂ` -/

/-- The coordinate functional used in slot `i` of the monomial `x^n y^m w^l`. -/
def selCoord (n m i : ℕ) : ℂ × ℂ × ℂ →L[ℂ] ℂ :=
  if i < n then ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  else if i < n + m then
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  else (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))

theorem selCoord_apply (n m i : ℕ) (v : ℂ × ℂ × ℂ) :
    selCoord n m i v = if i < n then v.1 else if i < n + m then v.2.1 else v.2.2 := by
  unfold selCoord
  split_ifs <;> rfl

theorem norm_selCoord_le (n m i : ℕ) : ‖selCoord n m i‖ ≤ 1 := by
  have h1 := ContinuousLinearMap.norm_fst_le ℂ ℂ (ℂ × ℂ)
  have h2 := ContinuousLinearMap.norm_snd_le ℂ ℂ (ℂ × ℂ)
  have h3 := ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
  have h4 := ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
  unfold selCoord
  split_ifs
  · exact h1
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    nlinarith [norm_nonneg (ContinuousLinearMap.fst ℂ ℂ ℂ),
      norm_nonneg (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    nlinarith [norm_nonneg (ContinuousLinearMap.snd ℂ ℂ ℂ),
      norm_nonneg (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))]

/-- The monomial `(x, y, w) ↦ x^n y^m w^l` (`l = N - n - m`) as a multilinear map of degree `N`. -/
def mono3 (N n m : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin N => ℂ × ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ N ℂ).compContinuousLinearMap fun i => selCoord n m i

theorem mono3_apply (n m l : ℕ) (v : ℂ × ℂ × ℂ) :
    mono3 (n + m + l) n m (fun _ => v) = v.1 ^ n * v.2.1 ^ m * v.2.2 ^ l := by
  simp only [mono3, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, selCoord_apply]
  set g : ℕ → ℂ := fun i => if i < n then v.1 else if i < n + m then v.2.1 else v.2.2 with hg
  rw [Fin.prod_univ_eq_prod_range g, Finset.prod_range_add, Finset.prod_range_add]
  have e1 : ∏ i ∈ Finset.range n, g i = v.1 ^ n := by
    rw [Finset.prod_congr rfl fun i hi => (show g i = v.1 by
      have := Finset.mem_range.mp hi
      simp only [hg, this, ite_true]), Finset.prod_const, Finset.card_range]
  have e2 : ∏ i ∈ Finset.range m, g (n + i) = v.2.1 ^ m := by
    rw [Finset.prod_congr rfl fun i hi => (show g (n + i) = v.2.1 by
      have := Finset.mem_range.mp hi
      have h1 : ¬ n + i < n := by omega
      have h2 : n + i < n + m := by omega
      simp only [hg, h1, h2, ite_true, ite_false]), Finset.prod_const, Finset.card_range]
  have e3 : ∏ i ∈ Finset.range l, g (n + m + i) = v.2.2 ^ l := by
    rw [Finset.prod_congr rfl fun i _ => (show g (n + m + i) = v.2.2 by
      have h1 : ¬ n + m + i < n := by omega
      have h2 : ¬ n + m + i < n + m := by omega
      simp only [hg, h1, h2, ite_false]), Finset.prod_const, Finset.card_range]
  rw [e1, e2, e3]

theorem mono3_apply' {N n m l : ℕ} (h : n + m + l = N) (v : ℂ × ℂ × ℂ) :
    mono3 N n m (fun _ => v) = v.1 ^ n * v.2.1 ^ m * v.2.2 ^ l := by
  subst h
  exact mono3_apply n m l v

theorem norm_mono3_le (N n m : ℕ) : ‖mono3 N n m‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => norm_selCoord_le n m i

/-- The multi-indices of total degree `N`. -/
def degSet (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
    fun i => i.1 + i.2.1 + i.2.2 = N

theorem mem_degSet {N : ℕ} {i : ℕ × ℕ × ℕ} : i ∈ degSet N ↔ i.1 + i.2.1 + i.2.2 = N := by
  simp only [degSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

/-- Regrouping an absolutely convergent triple series by total degree. -/
theorem hasSum_degSet {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    [RegularSpace α] {G : ℕ × ℕ × ℕ → α} {s : α} (hG : HasSum G s) :
    HasSum (fun N => ∑ i ∈ degSet N, G i) s := by
  have h1 := ((Equiv.sigmaFiberEquiv fun i : ℕ × ℕ × ℕ => i.1 + i.2.1 + i.2.2).hasSum_iff).mpr hG
  refine h1.sigma fun N => ?_
  have h2 := (degSet N).hasSum G
  exact ((Equiv.subtypeEquivRight (p := fun i : ℕ × ℕ × ℕ => i.1 + i.2.1 + i.2.2 = N)
    (q := fun i => i ∈ (degSet N : Set (ℕ × ℕ × ℕ)))
    fun i => by rw [Finset.mem_coe, mem_degSet]).hasSum_iff).mpr h2

/-- The formal power series `Σ_N Σ_{n+m+l=N} C_{nml} x^n y^m w^l` on `ℂ × ℂ × ℂ`. -/
def osgoodSeries (C : ℕ × ℕ × ℕ → ℂ) : FormalMultilinearSeries ℂ (ℂ × ℂ × ℂ) ℂ := fun N =>
  ∑ i ∈ degSet N, C i • mono3 N i.1 i.2.1

theorem osgoodSeries_apply (C : ℕ × ℕ × ℕ → ℂ) (N : ℕ) (v : ℂ × ℂ × ℂ) :
    (osgoodSeries C N fun _ => v) =
      ∑ i ∈ degSet N, C i * (v.1 ^ i.1 * v.2.1 ^ i.2.1 * v.2.2 ^ i.2.2) := by
  simp only [osgoodSeries, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mono3_apply' (mem_degSet.mp hi)]

theorem norm_osgoodSeries_le (C : ℕ × ℕ × ℕ → ℂ) (N : ℕ) :
    ‖osgoodSeries C N‖ ≤ ∑ i ∈ degSet N, ‖C i‖ := by
  unfold osgoodSeries
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  calc ‖C i‖ * ‖mono3 N i.1 i.2.1‖ ≤ ‖C i‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_mono3_le _ _ _) (norm_nonneg _)
    _ = ‖C i‖ := mul_one _

/-! ## Osgood's lemma -/

/-- **Osgood's lemma, local form.** A function continuous on a ball of `ℂ × ℂ × ℂ` and
holomorphic in each variable separately there is analytic at the center. -/
theorem osgood3_analyticAt {f : ℂ × ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (ball p₀ R))
    (h1 : ∀ p ∈ ball p₀ R, DifferentiableAt ℂ (fun ξ => f (ξ, p.2.1, p.2.2)) p.1)
    (h2 : ∀ p ∈ ball p₀ R, DifferentiableAt ℂ (fun η => f (p.1, η, p.2.2)) p.2.1)
    (h3 : ∀ p ∈ ball p₀ R, DifferentiableAt ℂ (fun ζ => f (p.1, p.2.1, ζ)) p.2.2) :
    AnalyticAt ℂ f p₀ := by
  obtain ⟨a, b, c⟩ := p₀
  have hball : ball ((a, b, c) : ℂ × ℂ × ℂ) R = ball a R ×ˢ ball b R ×ˢ ball c R := by
    rw [ball_prod_same, ball_prod_same]
  rw [hball] at hf h1 h2 h3
  have hr : 0 < R / 2 := by positivity
  have hrR : R / 2 < R := by linarith
  have hsub : closedBall a (R / 2) ×ˢ closedBall b (R / 2) ×ˢ closedBall c (R / 2) ⊆
      ball a R ×ˢ ball b R ×ˢ ball c R :=
    prod_mono (closedBall_subset_ball hrR)
      (prod_mono (closedBall_subset_ball hrR) (closedBall_subset_ball hrR))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall a _).prod ((isCompact_closedBall b _).prod
    (isCompact_closedBall c _))).exists_bound_of_continuousOn (hf.mono hsub)
  obtain ⟨hCbd, hC⟩ := osgood3_expansion hr hrR hf
    (fun η hη ζ hζ ξ hξ => (h1 (ξ, η, ζ) ⟨hξ, hη, hζ⟩).differentiableWithinAt)
    (fun ξ hξ ζ hζ η hη => (h2 (ξ, η, ζ) ⟨hξ, hη, hζ⟩).differentiableWithinAt)
    (fun ξ hξ η hη ζ hζ => (h3 (ξ, η, ζ) ⟨hξ, hη, hζ⟩).differentiableWithinAt)
    (fun ξ hξ η hη ζ hζ => hM (ξ, η, ζ) ⟨hξ, hη, hζ⟩)
  have hρ : (0 : ℝ) < R / 4 := by positivity
  refine ⟨osgoodSeries (oC f a b c (R / 2)), ENNReal.ofReal (R / 4), ?_⟩
  refine
    { r_le := ?_
      r_pos := ENNReal.ofReal_pos.mpr hρ
      hasSum := ?_ }
  · have hsumh : Summable fun i : ℕ × ℕ × ℕ =>
        M * ((1 / 2 : ℝ) ^ i.1 * ((1 / 2 : ℝ) ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2)) := by
      have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      exact (hg.mul_of_nonneg (hg.mul_of_nonneg hg (fun _ => by positivity)
        (fun _ => by positivity)) (fun _ => by positivity) (fun _ => by positivity)).mul_left M
    have hreg := (hasSum_degSet hsumh.hasSum).summable
    have hle : ∀ N, ‖osgoodSeries (oC f a b c (R / 2)) N‖ * ((R / 4).toNNReal : ℝ) ^ N ≤
        ∑ i ∈ degSet N,
          M * ((1 / 2 : ℝ) ^ i.1 * ((1 / 2 : ℝ) ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2)) := by
      intro N
      rw [Real.coe_toNNReal _ hρ.le]
      calc ‖osgoodSeries (oC f a b c (R / 2)) N‖ * (R / 4) ^ N
          ≤ (∑ i ∈ degSet N, ‖oC f a b c (R / 2) i‖) * (R / 4) ^ N :=
            mul_le_mul_of_nonneg_right (norm_osgoodSeries_le _ N) (by positivity)
        _ = ∑ i ∈ degSet N, ‖oC f a b c (R / 2) i‖ * (R / 4) ^ N := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun i hi => ?_
      have hN := mem_degSet.mp hi
      have h4 : R / 4 = R / 2 * (1 / 2) := by ring
      calc ‖oC f a b c (R / 2) i‖ * (R / 4) ^ N
          ≤ M / (R / 2) ^ (i.1 + i.2.1 + i.2.2) * (R / 4) ^ N :=
            mul_le_mul_of_nonneg_right (hCbd i) (by positivity)
        _ = M * ((1 / 2 : ℝ) ^ i.1 * ((1 / 2 : ℝ) ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2)) := by
            rw [← hN, h4, mul_pow]
            simp only [pow_add]
            field_simp
    exact (osgoodSeries (oC f a b c (R / 2))).le_radius_of_summable
      (Summable.of_nonneg_of_le (fun N => by positivity) hle hreg)
  · intro v hv
    rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] at hv
    have hx : ‖v.1‖ < R / 2 := by linarith [norm_fst_le v]
    have hy : ‖v.2.1‖ < R / 2 := by linarith [norm_fst_le v.2, norm_snd_le v]
    have hw : ‖v.2.2‖ < R / 2 := by linarith [norm_snd_le v.2, norm_snd_le v]
    have hS := hasSum_degSet (hC v.1 v.2.1 v.2.2 hx hy hw)
    simp only [osgoodSeries_apply]
    exact hS

/-- **Osgood's lemma.** A function continuous on an open set of `ℂ × ℂ × ℂ` and holomorphic in
each variable separately is analytic there. -/
theorem osgood3 {f : ℂ × ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ × ℂ)} (hU : IsOpen U)
    (hf : ContinuousOn f U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun ξ => f (ξ, p.2.1, p.2.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun η => f (p.1, η, p.2.2)) p.2.1)
    (h3 : ∀ p ∈ U, DifferentiableAt ℂ (fun ζ => f (p.1, p.2.1, ζ)) p.2.2) :
    AnalyticOnNhd ℂ f U := by
  intro p hp
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU p hp
  exact osgood3_analyticAt hR (hf.mono hball) (fun q hq => h1 q (hball hq))
    (fun q hq => h2 q (hball hq)) (fun q hq => h3 q (hball hq))

/-! ## Continuity from separate holomorphy and boundedness -/

/-- A function holomorphic on a disc of radius `R` and bounded by `M` there satisfies
`|f(z) - f(c)| ≤ (2M/R) |z - c|` (Schwarz's lemma). -/
theorem norm_sub_le_of_bounded {f : ℂ → ℂ} {c z : ℂ} {R M : ℝ}
    (hd : DifferentiableOn ℂ f (ball c R)) (hM : ∀ w ∈ ball c R, ‖f w‖ ≤ M)
    (hz : z ∈ ball c R) : ‖f z - f c‖ ≤ 2 * M / R * ‖z - c‖ := by
  have hc : c ∈ ball c R := mem_ball_self (pos_of_mem_ball hz)
  have hmaps : MapsTo f (ball c R) (closedBall (f c) (2 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc ‖f w - f c‖ ≤ ‖f w‖ + ‖f c‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM w hw) (hM c hc)
      _ = 2 * M := by ring
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- **A bounded function on an open set of `ℂ × ℂ × ℂ`, holomorphic in each variable separately,
is continuous there.** -/
theorem continuousOn_of_separately {f : ℂ × ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ × ℂ)} (hU : IsOpen U)
    {M : ℝ} (hM : ∀ p ∈ U, ‖f p‖ ≤ M)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun ξ => f (ξ, p.2.1, p.2.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun η => f (p.1, η, p.2.2)) p.2.1)
    (h3 : ∀ p ∈ U, DifferentiableAt ℂ (fun ζ => f (p.1, p.2.1, ζ)) p.2.2) :
    ContinuousOn f U := by
  intro p₀ hp₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p₀ hp₀)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  obtain ⟨a, b, c⟩ := p₀
  have hr : 0 < R / 2 := by positivity
  have hmem : ∀ ξ η ζ : ℂ, dist ξ a < R / 2 → dist η b < R / 2 → dist ζ c < R / 2 →
      ((ξ, η, ζ) : ℂ × ℂ × ℂ) ∈ U := by
    intro ξ η ζ hξ hη hζ
    apply hball
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  refine (continuousAt_of_locally_lipschitz hr (3 * (2 * M / (R / 2))) fun p hp => ?_)
    |>.continuousWithinAt
  obtain ⟨x, y, w⟩ := p
  have hd : dist x a ≤ dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c) ∧
      dist y b ≤ dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c) ∧
      dist w c ≤ dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c) := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hxa : dist x a < R / 2 := lt_of_le_of_lt hd.1 hp
  have hyb : dist y b < R / 2 := lt_of_le_of_lt hd.2.1 hp
  have hwc : dist w c < R / 2 := lt_of_le_of_lt hd.2.2 hp
  have haa : dist a a < R / 2 := by rw [dist_self]; exact hr
  have hbb : dist b b < R / 2 := by rw [dist_self]; exact hr
  have e1 := norm_sub_le_of_bounded (f := fun ξ => f (ξ, y, w)) (c := a) (z := x) (R := R / 2)
    (fun ξ hξ => (h1 _ (hmem ξ y w hξ hyb hwc)).differentiableWithinAt)
    (fun ξ hξ => hM _ (hmem ξ y w hξ hyb hwc)) hxa
  have e2 := norm_sub_le_of_bounded (f := fun η => f (a, η, w)) (c := b) (z := y) (R := R / 2)
    (fun η hη => (h2 _ (hmem a η w haa hη hwc)).differentiableWithinAt)
    (fun η hη => hM _ (hmem a η w haa hη hwc)) hyb
  have e3 := norm_sub_le_of_bounded (f := fun ζ => f (a, b, ζ)) (c := c) (z := w) (R := R / 2)
    (fun ζ hζ => (h3 _ (hmem a b ζ haa hbb hζ)).differentiableWithinAt)
    (fun ζ hζ => hM _ (hmem a b ζ haa hbb hζ)) hwc
  rw [← dist_eq_norm, ← dist_eq_norm] at e1 e2 e3
  have hL : 0 ≤ 2 * M / (R / 2) := by positivity
  have hsplit : f (x, y, w) - f (a, b, c) = (f (x, y, w) - f (a, y, w))
      + (f (a, y, w) - f (a, b, w)) + (f (a, b, w) - f (a, b, c)) := by ring
  rw [dist_eq_norm, hsplit]
  calc ‖(f (x, y, w) - f (a, y, w)) + (f (a, y, w) - f (a, b, w)) + (f (a, b, w) - f (a, b, c))‖
      ≤ ‖f (x, y, w) - f (a, y, w)‖ + ‖f (a, y, w) - f (a, b, w)‖
        + ‖f (a, b, w) - f (a, b, c)‖ := norm_add₃_le
    _ ≤ 2 * M / (R / 2) * dist x a + 2 * M / (R / 2) * dist y b
        + 2 * M / (R / 2) * dist w c := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
        exact add_le_add (add_le_add e1 e2) e3
    _ ≤ 2 * M / (R / 2) * dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c)
        + 2 * M / (R / 2) * dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c)
        + 2 * M / (R / 2) * dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c) := by
        gcongr
        · exact hd.1
        · exact hd.2.1
        · exact hd.2.2
    _ = 3 * (2 * M / (R / 2)) * dist ((x, y, w) : ℂ × ℂ × ℂ) (a, b, c) := by ring

/-- **Osgood's lemma for bounded functions**: a bounded function on an open set of `ℂ × ℂ × ℂ`,
holomorphic in each variable separately, is analytic there. -/
theorem osgood3_of_bounded {f : ℂ × ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ × ℂ)} (hU : IsOpen U)
    {M : ℝ} (hM : ∀ p ∈ U, ‖f p‖ ≤ M)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun ξ => f (ξ, p.2.1, p.2.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun η => f (p.1, η, p.2.2)) p.2.1)
    (h3 : ∀ p ∈ U, DifferentiableAt ℂ (fun ζ => f (p.1, p.2.1, ζ)) p.2.2) :
    AnalyticOnNhd ℂ f U :=
  osgood3 hU (continuousOn_of_separately hU hM h1 h2 h3) h1 h2 h3

end Separatrix.Dynamics
