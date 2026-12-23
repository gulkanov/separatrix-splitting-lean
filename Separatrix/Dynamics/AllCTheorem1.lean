module

public import Separatrix.Dynamics.AllCScaleB
public import Separatrix.Dynamics.SharpnessHalf
public import Separatrix.Dynamics.SharpRange

/-!
# S10. The original variables: the asymptotics of the splitting for every `c > 0`

Let `f̄₀ = Σ_j f̂_{j,0}` be the mean of `f(0, ·)`. The Hamiltonian (1.1) contains the sum
`Jg² + εf + ε'm = Jg_ε² + ε(f - f̄₀) + ε'm`, `g_ε² = g² + εf̄₀/J`, and the splitting for a
polynomial with `f̄₀ = 0` is known for all small `ε` (`Cyl.prop_2_1_slow`). This gives the splitting
for every `f` with `g_ε` in place of `g` in the exponent.

* `gEff J g f̄₀ ε`: the frequency `g_ε`; `gEff_bounds`, `exponent_gEff`: its properties.
* `Main.remark_1_3_all`: **the splitting for all small `ε`** (`e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ ρ`, with
  the lower bound of Remark 1.3).
* `graphClaim_all`: the manifolds near the section are graphs for every `c > 0`.
* `Main.theorem_1_all : Theorem1AllStatement`: **Theorem 1 for every `c > 0`**.
* `Main.asymptotics_half_all`: **the case `c = 1/2`** for every `f`, `J` and every background.
* `Main.splitClaim_iff_of_le_half`: **for `0 < c ≤ 1/2` formula (1.7) holds if and only if
  `f̄₀ = 0`** (if `A_f G_{M,p_f}` does not vanish identically on the values of `μ` considered).
* `Main.splitting_small_of_lt_half`, `Main.splitting_large_of_lt_half`: for `0 < c < 1/2` the ratio
  of `Δ` to the main term of (1.7) tends to zero if `f̄₀ < 0` and to infinity if `f̄₀ > 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The frequency `g_ε` -/

/-- `g_ε = √(g² + ε f̄₀/J)`: the frequency of the pendulum together with the mean `ε f̄₀` of the
weak perturbation over the fast angle at `α₁ = 0`. The Hamiltonian contains the sum
`Jg² + εf + ε'm`, so the system with `(g, f)` is the system with `(g_ε, f - f̄₀)`. -/
def gEff (J g f₀ ε : ℝ) : ℝ := √(g ^ 2 + ε * f₀ / J)

/-- **The statement for every `c > 0`**: the series (1.12) for `G_{M,p_f}` converges, the manifolds
near the section are graphs, the trajectories exist and are unique, and
`Δ(η^c, ε', η) = [-(8|ω̄₂|/g³) A_f G_{M,p_f}(μ) + o(1)] η^{2c - 1/2} exp[-π|ω̄₂|/(2g_η√η)]`,
`g_η² = g² + η^c f̄₀/J`, uniformly in `|ε'| ≤ K`. -/
def Theorem1AllStatement : Prop :=
  ∀ (f : TrigPoly2) (m : TrigPoly), m.MeanZero → ∀ J g ω₁ ω₂ c K : ℝ, 0 < J → 0 < g → ω₂ ≠ 0 →
    0 < c → 0 < K → (∀ μ : ℝ, GSummable (dilate2 m) f.pf μ) ∧ GraphClaim f m J g ω₁ ω₂ c K ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
        SplitAt J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (η ^ (2 * c - 1 / 2)
              * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 (η ^ c) * √η)))))
          (δ * (η ^ (2 * c - 1 / 2)
            * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 (η ^ c) * √η)))))

/-- For `f̄₀ = 0` the frequency does not change. -/
theorem gEff_zero {J g : ℝ} (hg : 0 < g) (ε : ℝ) : gEff J g 0 ε = g := by
  unfold gEff
  rw [mul_zero, zero_div, add_zero, Real.sqrt_sq hg.le]

/-- For `|ε f̄₀| ≤ Jg²/2`: `g_ε² = g² + εf̄₀/J`, `g/2 ≤ g_ε ≤ 2g`. -/
theorem gEff_bounds {J g f₀ ε : ℝ} (hg : 0 < g) (h : |ε * f₀ / J| ≤ g ^ 2 / 2) :
    gEff J g f₀ ε ^ 2 = g ^ 2 + ε * f₀ / J ∧ g / 2 ≤ gEff J g f₀ ε ∧ gEff J g f₀ ε ≤ 2 * g := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hg2 : 0 < g ^ 2 := by positivity
  refine ⟨Real.sq_sqrt (by linarith), Real.le_sqrt_of_sq_le (by nlinarith), ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- The system with `(g_ε, f - f̄₀)` is the system with `(g, f)`. -/
theorem sum_gEff {J g ε : ℝ} (hJ : 0 < J) (f : TrigPoly2) (m : ℝ → ℝ) (ε' : ℝ)
    (h : gEff J g f.f0 ε ^ 2 = g ^ 2 + ε * f.f0 / J) (β : ℝ × ℝ) :
    J * gEff J g f.f0 ε ^ 2 + Vpert ε ε' (trigR2 f.sub0) m β
      = J * g ^ 2 + Vpert ε ε' (trigR2 f) m β := by
  rw [h, Vpert_sub0 f m ε ε' β]
  field_simp
  ring

/-- **The exponent with `g_ε` in place of `g`**: for `G² = g² + εf̄₀/J`,
`-πw/(2Gs) = -πw/(2gs) + πwf̄₀(ε/s)/(2JgG(G + g))`. -/
theorem exponent_gEff {J g f₀ ε w s G : ℝ} (hJ : 0 < J) (hg : 0 < g) (hs : 0 < s) (hG : 0 < G)
    (h : G ^ 2 = g ^ 2 + ε * f₀ / J) :
    -(π * w / (2 * G * s))
      = -(π * w / (2 * g * s)) + π * w * f₀ * (ε / s) / (2 * J * g * G * (G + g)) := by
  have h1 : ε * f₀ = J * (G ^ 2 - g ^ 2) := by
    rw [h]
    field_simp
    ring
  have h2 : π * w * f₀ * (ε / s) = π * w * (ε * f₀) / s := by ring
  have h3 : G + g ≠ 0 := by positivity
  rw [h2, h1]
  field_simp
  ring

/-- `(η^c)²/√η = η^{2c - 1/2}`. -/
theorem s10_rpow_sq_div_sqrt {η : ℝ} (hη : 0 < η) (c : ℝ) :
    (η ^ c) ^ 2 / √η = η ^ (2 * c - 1 / 2) := by
  rw [Real.rpow_sub hη, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]
  congr 2
  push_cast
  ring

/-! ## The splitting for all small `ε` -/

/-- `e^{-π/(16h)} ≤ 1/4` for small `h = g√η/ω̄₂`. -/
theorem s10_eventually_exp_le_quarter {g ω₂ : ℝ} (hg : 0 < g) (hω₂ : 0 < ω₂) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ 0 < g * √η / ω₂ ∧
      Real.exp (-(π / (16 * (g * √η / ω₂)))) ≤ 1 / 4 := by
  have hpi := Real.pi_pos
  filter_upwards [eventually_params' (ω₁ := 0) hg hω₂ (by positivity : 0 < π / 48)] with η hη
  obtain ⟨hη0, hh0, hlt, -⟩ := hη
  refine ⟨hη0, hh0, ?_⟩
  have h1 : 3 ≤ π / (16 * (g * √η / ω₂)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 := Real.add_one_le_exp (π / (16 * (g * √η / ω₂)))
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

/-- `Main.remark_1_3_all` for `ω̄₂ > 0`. -/
theorem remark_1_3_all_pos (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (16 * (g * √η / ω₂)))) ≤ |ε| / (J * g ^ 2) → |ε| / (J * g ^ 2) ≤ ρ →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * ω₂ / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * gEff J g f.f0 ε * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * gEff J g f.f0 ε * √η))))) := by
  obtain ⟨ρ₀, hρ₀, hU⟩ := splitAt_uniform_g (f0_sub0 f) hm (ω₁ := ω₁) hJ hg hω₂ hK
    (δ := δ / 2) (by positivity)
  obtain ⟨ρ₁, hρ₁, hC⟩ := s10_coeff_close (continuous_Gfun_pf f hm) hJ hg (-(8 * ω₂) * f.Af) K
    (δ := δ / 2) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d, d = |f.f0| + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdf : |f.f0| ≤ d := by rw [hd]; linarith
  refine ⟨min (ρ₀ / 4) (min (1 / (2 * d)) (ρ₁ / (2 * g ^ 2 * d))), by positivity, ?_⟩
  filter_upwards [hU, s10_eventually_exp_le_quarter hg hω₂] with η hη hη' ε' hε' ε h1 h2
  obtain ⟨hη0, hh0, hq⟩ := hη'
  obtain ⟨r1, r23⟩ := le_min_iff.mp h2
  obtain ⟨r2, r3⟩ := le_min_iff.mp r23
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = |ε| / (J * g ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  rw [← ht] at h1 r1 r2 r3
  -- `|ε f̄₀/J| ≤ t g² d`
  have hs : |ε * f.f0 / J| ≤ t * g ^ 2 * d := by
    rw [abs_div, abs_mul, abs_of_pos hJ, ht]
    calc |ε| * |f.f0| / J ≤ |ε| * d / J := by gcongr
      _ = |ε| / (J * g ^ 2) * g ^ 2 * d := by field_simp
  have hs1 : |ε * f.f0 / J| ≤ g ^ 2 / 2 := by
    refine hs.trans ?_
    calc t * g ^ 2 * d ≤ 1 / (2 * d) * g ^ 2 * d := by gcongr
      _ = g ^ 2 / 2 := by field_simp
  have hs2 : |ε * f.f0 / J| < ρ₁ := by
    refine lt_of_le_of_lt hs ?_
    calc t * g ^ 2 * d ≤ ρ₁ / (2 * g ^ 2 * d) * g ^ 2 * d := by gcongr
      _ = ρ₁ / 2 := by field_simp
      _ < ρ₁ := by linarith
  obtain ⟨b1, b2, b3⟩ := gEff_bounds hg hs1
  have h7 := hC _ hs2 ε' hε'
  change |-(8 * ω₂) * f.Af / gEff J g f.f0 ε ^ 3
    * Gfun (dilate2 m) f.pf (ε' / (J * gEff J g f.f0 ε ^ 2))
      - -(8 * ω₂) * f.Af / g ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))| < δ / 2 at h7
  have hUε := hη ε' hε'
  obtain ⟨G, hG⟩ : ∃ G, G = gEff J g f.f0 ε := ⟨_, rfl⟩
  have hsum := sum_gEff hJ f (trigR m) ε' b1
  rw [← hG] at b1 b2 b3 h7 hsum ⊢
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
  -- the range of `ε` for the frequency `g_ε`
  have k1 : t / 4 ≤ |ε| / (J * G ^ 2) := by
    rw [ht, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : G ^ 2 ≤ 4 * g ^ 2 := by
      calc G ^ 2 ≤ (2 * g) ^ 2 := by gcongr
        _ = 4 * g ^ 2 := by ring
    calc |ε| * (J * G ^ 2) ≤ |ε| * (J * (4 * g ^ 2)) := by gcongr
      _ = |ε| * (J * g ^ 2 * 4) := by ring
  have k2 : |ε| / (J * G ^ 2) ≤ 4 * t := by
    rw [ht, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : g ^ 2 ≤ 4 * G ^ 2 := by
      calc g ^ 2 = 4 * (g / 2) ^ 2 := by ring
        _ ≤ 4 * G ^ 2 := by gcongr
    calc |ε| * (J * g ^ 2) ≤ |ε| * (J * (4 * G ^ 2)) := by gcongr
      _ = 4 * |ε| * (J * G ^ 2) := by ring
  have k3 : Real.exp (-(π / (8 * (g * √η / ω₂)))) ≤ |ε| / (J * G ^ 2) := by
    have e : -(π / (8 * (g * √η / ω₂)))
        = -(π / (16 * (g * √η / ω₂))) + -(π / (16 * (g * √η / ω₂))) := by
      field_simp
      norm_num
    rw [e, Real.exp_add]
    calc _ ≤ 1 / 4 * t := mul_le_mul hq h1 (Real.exp_pos _).le (by norm_num)
      _ = t / 4 := by ring
      _ ≤ _ := k1
  have h5 := hUε G ⟨b2, b3⟩ ε k3 (k2.trans (by linarith))
  rw [Af_sub0, pf_sub0] at h5
  refine (h5.of_sum_eq hsum).mono ?_
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * G * √η))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hX, ← sub_mul, abs_mul, abs_of_nonneg hX0]
  have e : -(8 * ω₂ / G ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * G ^ 2))
      - -(8 * ω₂ / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
      = -(8 * ω₂) * f.Af / G ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * G ^ 2))
        - -(8 * ω₂) * f.Af / g ^ 3 * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := by ring
  rw [e]
  have h8 := mul_le_mul_of_nonneg_right h7.le hX0
  linarith

/-! ## The manifolds near the section are graphs -/

/-- The manifold `W^u` near the section is a graph for every `c > 0`, `ω̄₂ > 0`. -/
theorem graphU_all_pos {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ c K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      GraphU J g rSec (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨e₂, h₁, he₂, hh₁, hsm⟩ := Cyl.exists_small_sol_const (dilate2_meanZero hm) f
    (R₀ := K / (J * g ^ 2) + 1) (by positivity)
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ hh₁,
    eventually_rpow_le hc (by positivity : 0 < e₂ * (J * g ^ 2))] with η hη hτ ε' hε'
  obtain ⟨hη0, hh0, hlt, -⟩ := hη
  have hμ := mu_mem hJ hg hε'
  have H := hsm (g * √η / ω₂) hh0 hlt (ω₁ * √η / g) ((ε' / (J * g ^ 2) : ℝ) : ℂ)
    ((η ^ c / (J * g ^ 2) : ℝ) : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ)
    (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ hJg]
      exact hτ)
  exact H.graphU (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _)
    (fun α _ => Two.conj_KMf _ _ _ _ _) (Two.KMf_real m f _ _) hJ hg
    (Vpert_scale hJ hg (trigR2 f) (trigR m)) (omegaH_scale hg hη0 hω₂.ne')

/-- **The manifolds near the section are graphs for every `c > 0`.** -/
theorem graphClaim_all {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ c K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hK : 0 < K) :
    GraphClaim f m J g ω₁ ω₂ c K := by
  have hU : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      GraphU J g rSec (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) := by
    rcases lt_or_gt_of_ne hω₂ with h | h
    · filter_upwards [graphU_all_pos hm (reflTP f) (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) hc
        hK] with η hη ε' hε'
      have h1 := hη ε' hε'
      rw [Vpert_reflTP, omegaH_reflect] at h1
      exact h1.of_reflect
    · exact graphU_all_pos hm f hJ hg h hc hK
  refine ⟨rSec, rSec_pos, ?_⟩
  filter_upwards [hU] with η hη ε' hε'
  exact ⟨hη ε' hε', (hη ε' hε').graphS (Two.Vpert_neg f m _ ε')⟩

/-! ## Tools for the case `c ≤ 1/2` -/

/-- `g_ε → g` as `ε → 0`, for `ε = η^c`. -/
theorem tendsto_gEff_rpow {J g f₀ c : ℝ} (hg : 0 < g) (hc : 0 < c) :
    Tendsto (fun η : ℝ => gEff J g f₀ (η ^ c)) (𝓝[>] 0) (𝓝 g) := by
  have h1 : Tendsto (fun η : ℝ => η ^ c) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
    rw [Real.zero_rpow hc.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Continuous fun ε : ℝ => gEff J g f₀ ε := by
    unfold gEff
    fun_prop
  have h3 := (h2.tendsto 0).comp h1
  have e : gEff J g f₀ 0 = g := by
    unfold gEff
    rw [zero_mul, zero_div, add_zero, Real.sqrt_sq hg.le]
  rwa [e] at h3

/-- For small `η`: `0 < η ≤ 1` and the bounds of `g_ε`, `ε = η^c`. -/
theorem eventually_gEff_bounds {J g : ℝ} (hJ : 0 < J) (hg : 0 < g) (f₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 ∧
      gEff J g f₀ (η ^ c) ^ 2 = g ^ 2 + η ^ c * f₀ / J ∧ g / 2 ≤ gEff J g f₀ (η ^ c) ∧
      gEff J g f₀ (η ^ c) ≤ 2 * g := by
  have hd : 0 < |f₀| + 1 := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (zero_lt_one' ℝ),
    eventually_rpow_le hc (by positivity : 0 < J * g ^ 2 / (2 * (|f₀| + 1)))] with η hη hη1 h1
  have hη0 : 0 < η := hη
  have h2 : 0 < η ^ c := Real.rpow_pos_of_pos hη0 c
  refine ⟨hη0, hη1.2, gEff_bounds hg ?_⟩
  rw [abs_div, abs_mul, abs_of_pos hJ, abs_of_pos h2, div_le_iff₀ hJ]
  calc η ^ c * |f₀| ≤ J * g ^ 2 / (2 * (|f₀| + 1)) * (|f₀| + 1) := by
        gcongr
        linarith
    _ = g ^ 2 / 2 * J := by field_simp

/-- **Two different exponents cannot both be right**: if `k > 1`, `R ≥ k` or `Rk ≤ 1`, and `Δ` is
within `δ` (relative) of `CX` and of `CRX`, then `|C|(k - 1) ≤ δ(k + 1)`. -/
theorem s10_ratio_bound {C X R k δ Δ : ℝ} (hX : 0 < X) (hR : 0 < R) (hk : 1 < k)
    (hRk : k ≤ R ∨ R * k ≤ 1) (h1 : |Δ - C * X| ≤ δ * X) (h2 : |Δ - C * (R * X)| ≤ δ * (R * X)) :
    |C| * (k - 1) ≤ δ * (k + 1) := by
  have h3 : |C| * |1 - R| * X ≤ δ * (1 + R) * X := by
    have e : C * (1 - R) * X = (Δ - C * (R * X)) - (Δ - C * X) := by ring
    calc |C| * |1 - R| * X = |C * (1 - R) * X| := by rw [abs_mul, abs_mul, abs_of_pos hX]
      _ ≤ |Δ - C * (R * X)| + |Δ - C * X| := by rw [e]; exact abs_sub _ _
      _ ≤ δ * (1 + R) * X := by linarith
  have h4 : |C| * |1 - R| ≤ δ * (1 + R) := le_of_mul_le_mul_right h3 hX
  have h5 : (k - 1) * (1 + R) ≤ |1 - R| * (k + 1) := by
    rcases hRk with h | h
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
    · have h6 : R ≤ 1 := by nlinarith
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  have h7 : |C| * (k - 1) * (1 + R) ≤ δ * (k + 1) * (1 + R) := by
    calc |C| * (k - 1) * (1 + R) = |C| * ((k - 1) * (1 + R)) := by ring
      _ ≤ |C| * (|1 - R| * (k + 1)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = |C| * |1 - R| * (k + 1) := by ring
      _ ≤ δ * (1 + R) * (k + 1) := by gcongr
      _ = δ * (k + 1) * (1 + R) := by ring
  exact le_of_mul_le_mul_right h7 (by linarith)

/-- The coefficient of the asymptotic formula is bounded for `|ε'| ≤ K`. -/
theorem s10_coeff_bounded (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) (B J g K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε' ∈ Icc (-K) K,
      |B * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))| ≤ C := by
  have hc : Continuous fun ε' : ℝ => B * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) :=
    continuous_const.mul ((continuous_Gfun_pf f hm).comp (continuous_id.div_const _))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-K) K) hc.continuousOn
  exact ⟨max C 1, by positivity, fun ε' hε' => (hC ε' hε').trans (le_max_left _ _)⟩

/-- `√η ≤ d` for small `η > 0`. -/
theorem s10_eventually_sqrt_le {d : ℝ} (hd : 0 < d) : ∀ᶠ η in 𝓝[>] (0 : ℝ), √η ≤ d := by
  filter_upwards [eventually_rpow_le (by norm_num : (0 : ℝ) < 1 / 2) hd] with η hη
  rwa [Real.sqrt_eq_rpow]

/-- `η^c/√η = η^{c - 1/2}` is large for small `η` if `c < 1/2`. -/
theorem s10_eventually_large {c : ℝ} (hc2 : c < 1 / 2) (N : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), N ≤ η ^ c / √η := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_rpow_le (d := 1 / 2 - c) (K := 1 / (|N| + 1)) (by linarith) (by positivity)]
    with η hη h1
  have hη0 : 0 < η := hη
  have h2 : η ^ c / √η = (η ^ (1 / 2 - c))⁻¹ := by
    rw [← Real.rpow_neg hη0.le, Real.sqrt_eq_rpow, ← Real.rpow_sub hη0]
    congr 1
    ring
  have h3 : 0 < η ^ (1 / 2 - c) := Real.rpow_pos_of_pos hη0 _
  have h4 : |N| + 1 ≤ (η ^ (1 / 2 - c))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) h3, ← one_div]
    exact h1
  rw [h2]
  linarith [le_abs_self N]

/-- The exponent `πwf̄₀q/(2JgG(G + g))` is at least `(πwf̄₀/(12Jg³)) q` for `g/2 ≤ G ≤ 2g`. -/
theorem s10_exponent_lower {J g G w f₀ q : ℝ} (hJ : 0 < J) (hg : 0 < g) (hG : g / 2 ≤ G)
    (hG2 : G ≤ 2 * g) (hw : 0 < w) (hf : 0 ≤ f₀) (hq : 0 ≤ q) :
    π * w * f₀ / (12 * J * g ^ 3) * q ≤ π * w * f₀ * q / (2 * J * g * G * (G + g)) := by
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have h7 : 2 * J * g * G * (G + g) ≤ 12 * J * g ^ 3 := by
    calc 2 * J * g * G * (G + g) ≤ 2 * J * g * (2 * g) * (2 * g + g) := by gcongr
      _ = 12 * J * g ^ 3 := by ring
  calc π * w * f₀ / (12 * J * g ^ 3) * q = π * w * f₀ * q / (12 * J * g ^ 3) := by ring
    _ ≤ π * w * f₀ * q / (2 * J * g * G * (G + g)) := by gcongr

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- The formula with `g_ε` for all `|ε'| ≤ K` and all real `ε` with
`e^{-π/(16h)} ≤ |ε|/(Jg²) ≤ ρ`, `h = g√η/|ω̄₂|`. -/
theorem remark_1_3_all_large (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (16 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) → |ε| / (J * g ^ 2) ≤ ρ →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η))))) := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · obtain ⟨ρ, hρ, h0⟩ := remark_1_3_all_pos (reflTP f) hm (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg
      (by linarith) hK hδ
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [h0] with η hη ε' hε' ε h1 h2
    rw [abs_of_neg h] at h1 ⊢
    have h3 := hη ε' hε' ε h1 h2
    rw [Vpert_reflTP, omegaH_reflect, Af_reflTP, pf_reflTP, f0_reflTP] at h3
    exact h3.of_reflect
  · rw [abs_of_pos h]
    exact remark_1_3_all_pos f hm hJ hg h hK hδ

/-- **The splitting for all small `ε`** (Remark 1.3 without a smallness condition relative to `h`):
for every `δ > 0` there is `ρ > 0` such that for small `η` the formula with `g_ε` holds for all
`|ε'| ≤ K` and all real `ε` with `e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ ρ`, `h = g√η/|ω̄₂|`. The lower bound is
that of Remark 1.3. For `|ε|/(Jg²) ≤ e^{-π/(16h)}` the frequency `g_ε` can be replaced by `g`, and
the formula is `remark_1_3_sharp`. -/
theorem remark_1_3_all (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) → |ε| / (J * g ^ 2) ≤ ρ →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η))))) := by
  have hw : 0 < |ω₂| := abs_pos.mpr hω₂
  have hJg : 0 < J * g ^ 2 := by positivity
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨B, hB, hBb⟩ := s10_coeff_bounded f hm (-(8 * |ω₂| / g ^ 3)) J g K
  obtain ⟨ρ, hρ, hL⟩ := remark_1_3_all_large f hm (ω₁ := ω₁) hJ hg hω₂ hK hδ
  obtain ⟨ρ', hρ', hS⟩ := remark_1_3_sharp f hm (ω₁ := ω₁) hJ hg hω₂ hK
    (by positivity : 0 < δ / 4)
  obtain ⟨b, hb⟩ : ∃ b, b = π * |ω₂| * |f.f0| / g + |f.f0| + 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = min (1 / 2) (δ / (4 * B)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr]; exact min_le_left _ _
  have hr2 : B * r ≤ δ / 4 := by
    calc B * r ≤ B * (δ / (4 * B)) := by
          rw [hr]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _ = δ / 4 := by field_simp
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hL, hS, self_mem_nhdsWithin,
    eventually_exp_le_tau (J := 1 / g ^ 2) (c := 1) (by positivity) hg
      (by positivity : 0 < |ω₂| / 4),
    s10_eventually_sqrt_le (d := min (r / (2 * b)) (ρ' * g / |ω₂|)) (by positivity)]
    with η h1 h2 hη h3 h4 ε' hε' ε h5 h6
  have hη0 : 0 < η := hη
  rcases le_total (Real.exp (-(π / (16 * (g * √η / |ω₂|))))) (|ε| / (J * g ^ 2)) with h | h
  · exact h1 ε' hε' ε h h6
  -- for `|ε|/(Jg²) ≤ e^{-π/(16h)}` the frequency `g_ε` can be replaced by `g`
  obtain ⟨h41, h42⟩ := le_min_iff.mp h4
  have e2 : aSing / (2 * (g * √η / (|ω₂| / 4))) = π / (16 * (g * √η / |ω₂|)) := by
    rw [aSing]
    field_simp
    norm_num
  have e3 : η ^ (1 : ℝ) / (1 / g ^ 2 * g ^ 2) = √η * √η := by
    rw [Real.rpow_one, one_div, inv_mul_cancel₀ hg2.ne', div_one, Real.mul_self_sqrt hη0.le]
  rw [e2, e3] at h3
  have ht : |ε| / (J * g ^ 2) ≤ √η * √η := h.trans h3
  have h7 := h2 ε' hε' ε h5 (by
    calc |ε| / (J * g ^ 2) ≤ √η * √η := ht
      _ ≤ ρ' * g / |ω₂| * √η := by gcongr
      _ = ρ' * (g * √η / |ω₂|) := by ring)
  obtain ⟨s, hs⟩ : ∃ s, s = √η := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.mpr hη0
  rw [← hs] at h7 ht h41 ⊢
  have hε1 : |ε| ≤ s * s * (J * g ^ 2) := by rwa [div_le_iff₀ hJg] at ht
  have hbs : b * s ≤ r / 2 := by
    calc b * s ≤ b * (r / (2 * b)) := by gcongr
      _ = r / 2 := by field_simp
  have hp : 0 ≤ π * |ω₂| * |f.f0| / g := by positivity
  have hf1 : |f.f0| ≤ b := by rw [hb]; linarith
  have hb1 : 1 ≤ b := by rw [hb]; linarith [abs_nonneg f.f0]
  have hs1 : s ≤ 1 / 4 := by nlinarith
  have hs2 : |ε * f.f0 / J| ≤ g ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hJ, div_le_iff₀ hJ]
    calc |ε| * |f.f0| ≤ s * s * (J * g ^ 2) * b := by gcongr
      _ = (b * s) * s * (J * g ^ 2) := by ring
      _ ≤ 1 / 4 * (1 / 4) * (J * g ^ 2) := by gcongr; linarith
      _ ≤ g ^ 2 / 2 * J := by nlinarith
  obtain ⟨b1, b2, b3⟩ := gEff_bounds hg hs2
  obtain ⟨G, hG⟩ : ∃ G, G = gEff J g f.f0 ε := ⟨_, rfl⟩
  rw [← hG] at b1 b2 b3 ⊢
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
  obtain ⟨E, hE⟩ : ∃ E, E = π * |ω₂| * f.f0 * (ε / s) / (2 * J * g * G * (G + g)) := ⟨_, rfl⟩
  have hEb : |E| ≤ r / 2 := by
    rw [hE, abs_div, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < π * |ω₂|),
      abs_of_pos hs0, abs_of_pos (by positivity : 0 < 2 * J * g * G * (G + g))]
    have h8 : J * g ^ 3 ≤ 2 * J * g * G * (G + g) := by
      calc J * g ^ 3 = 2 * J * g * (g / 2) * (0 + g) := by ring
        _ ≤ 2 * J * g * G * (G + g) := by gcongr
    calc π * |ω₂| * |f.f0| * (|ε| / s) / (2 * J * g * G * (G + g))
        ≤ π * |ω₂| * |f.f0| * (s * s * (J * g ^ 2) / s) / (J * g ^ 3) := by gcongr
      _ = π * |ω₂| * |f.f0| / g * s := by field_simp
      _ ≤ b * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs0.le
          rw [hb]
          linarith [abs_nonneg f.f0]
      _ ≤ r / 2 := hbs
  have hR : |Real.exp E - 1| ≤ r :=
    (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
  rw [exponent_gEff (w := |ω₂|) hJ hg hs0 hG0 b1, ← hE, Real.exp_add]
  refine h7.mono ?_
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 / s * Real.exp (-(π * |ω₂| / (2 * g * s))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have e4 : ε ^ 2 / s * (Real.exp (-(π * |ω₂| / (2 * g * s))) * Real.exp E) = Real.exp E * X := by
    rw [hX]
    ring
  obtain ⟨c, hc⟩ : ∃ c, c = -(8 * |ω₂| / g ^ 3) * f.Af
    * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := ⟨_, rfl⟩
  have hcB : |c| ≤ B := hc ▸ hBb ε' hε'
  rw [← hX, e4, ← hc]
  have h9 : |c * X - c * (Real.exp E * X)| ≤ B * r * X := by
    have e5 : c * X - c * (Real.exp E * X) = c * -(Real.exp E - 1) * X := by ring
    rw [e5, abs_mul, abs_mul, abs_neg, abs_of_nonneg hX0]
    gcongr
  have h10 : 1 / 2 ≤ Real.exp E := by linarith [(abs_le.mp hR).1]
  have h11 : B * r * X ≤ δ / 4 * X := mul_le_mul_of_nonneg_right hr2 hX0
  calc |c * X - c * (Real.exp E * X)| + δ / 4 * X ≤ δ / 4 * X + δ / 4 * X := by linarith
    _ = δ * (1 / 2 * X) := by ring
    _ ≤ δ * (Real.exp E * X) := by gcongr

/-- **Theorem 1 for every `c > 0`.** -/
theorem theorem_1_all : Theorem1AllStatement := by
  intro f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK
  obtain ⟨G, -, -, hreal, -⟩ := theorem_4_item_1_TSol E2_holds (dilate2_meanZero hm)
    (dilate2_periodPi m) (Two.pf_oddHarmonics f)
  refine ⟨fun μ => (hreal μ).1, graphClaim_all hm f hJ hg hω₂ hc hK, fun δ hδ => ?_⟩
  have hJg : 0 < J * g ^ 2 := by positivity
  have hw : 0 < |ω₂| := abs_pos.mpr hω₂
  obtain ⟨ρ, hρ, h0⟩ := remark_1_3_all f hm (ω₁ := ω₁) hJ hg hω₂ hK hδ
  filter_upwards [h0, self_mem_nhdsWithin,
    eventually_exp_le_tau (c := c) hJ hg hw,
    eventually_rpow_le hc (by positivity : 0 < ρ * (J * g ^ 2))] with η hη hη' h1 h2 ε' hε'
  have hη0 : 0 < η := hη'
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have e1 : |η ^ c| = η ^ c := abs_of_pos (Real.rpow_pos_of_pos hη0 c)
  have e2 : aSing / (2 * (g * √η / |ω₂|)) = π / (4 * (g * √η / |ω₂|)) := by
    rw [aSing]
    field_simp
    norm_num
  rw [e2] at h1
  have h3 := hη ε' hε' (η ^ c) (by rw [e1]; exact h1) (by rw [e1, div_le_iff₀ hJg]; exact h2)
  rwa [s10_rpow_sq_div_sqrt hη0 c] at h3

/-- **The case `c = 1/2`** for every `f`, every `J > 0` and every background: the right-hand side of
(1.7) is multiplied by `exp[π|ω̄₂|f̄₀/(4Jg³)]`. -/
theorem asymptotics_half_all (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      SplitAt J g (Vpert (η ^ (1 / 2 : ℝ)) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
        (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
          * Real.exp (π * |ω₂| * f.f0 / (4 * J * g ^ 3))
          * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
        (δ * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨C, hC, hCb⟩ := s10_coeff_bounded f hm (-(8 * |ω₂| / g ^ 3)) J g K
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = Real.exp (π * |ω₂| * f.f0 / (4 * J * g ^ 3)) := ⟨_, rfl⟩
  have hR₀0 : 0 < R₀ := by rw [hR₀]; exact Real.exp_pos _
  -- the ratio of the two exponentials tends to `R₀`
  have hlim : Tendsto (fun η : ℝ => Real.exp (π * |ω₂| * f.f0 * 1
      / (2 * J * g * gEff J g f.f0 (η ^ (1 / 2 : ℝ)) * (gEff J g f.f0 (η ^ (1 / 2 : ℝ)) + g))))
      (𝓝[>] 0) (𝓝 R₀) := by
    have h1 := tendsto_gEff_rpow (J := J) (f₀ := f.f0) hg hc
    have h2 : Tendsto (fun η : ℝ => 2 * J * g * gEff J g f.f0 (η ^ (1 / 2 : ℝ))
        * (gEff J g f.f0 (η ^ (1 / 2 : ℝ)) + g)) (𝓝[>] 0) (𝓝 (2 * J * g * g * (g + g))) :=
      (h1.const_mul (2 * J * g)).mul (h1.add_const g)
    have h3 := (tendsto_const_nhds (x := π * |ω₂| * f.f0 * 1)).div h2 (by positivity)
    have e : π * |ω₂| * f.f0 / (4 * J * g ^ 3)
        = π * |ω₂| * f.f0 * 1 / (2 * J * g * g * (g + g)) := by
      field_simp
      ring
    rw [hR₀, e]
    exact (Real.continuous_exp.tendsto _).comp h3
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (δ / (2 * C)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  filter_upwards [(theorem_1_all f m hm J g ω₁ ω₂ (1 / 2) K hJ hg hω₂ hc hK).2.2
      (δ / (2 * (R₀ + 1))) (by positivity), eventually_gEff_bounds hJ hg f.f0 hc,
    Metric.tendsto_nhds.mp hlim r hr0] with η h1 h2 h3 ε' hε'
  obtain ⟨hη0, -, b1, b2, -⟩ := h2
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  obtain ⟨G, hG⟩ : ∃ G, G = gEff J g f.f0 (η ^ (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have h4 := h1 ε' hε'
  rw [← hG] at b1 b2 h3 h4
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
  have e1 : η ^ (1 / 2 : ℝ) / √η = 1 := by
    rw [← Real.sqrt_eq_rpow, div_self hs.ne']
  have e2 := exponent_gEff (w := |ω₂|) hJ hg hs hG0 b1
  rw [e1] at e2
  obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (π * |ω₂| * f.f0 * 1 / (2 * J * g * G * (G + g))) :=
    ⟨_, rfl⟩
  rw [← hR, Real.dist_eq] at h3
  rw [e2, Real.exp_add, ← hR] at h4
  rw [← hR₀]
  refine h4.mono ?_
  obtain ⟨X, hX⟩ : ∃ X, X = η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η))) :=
    ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have e3 : η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * (Real.exp (-(π * |ω₂| / (2 * g * √η))) * R)
      = R * X := by rw [hX]; ring
  rw [e3, ← hX]
  obtain ⟨c, hcd⟩ : ∃ c, c = -(8 * |ω₂| / g ^ 3) * f.Af
    * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := ⟨_, rfl⟩
  have hcb := hCb ε' hε'
  rw [← hcd] at hcb ⊢
  have e4 : c * (R * X) - c * R₀ * X = c * (R - R₀) * X := by ring
  rw [e4, abs_mul, abs_mul, abs_of_pos hX0]
  have h5 : |R - R₀| ≤ δ / (2 * C) := h3.le.trans (hr ▸ min_le_right _ _)
  have h6 : R ≤ R₀ + 1 := by
    have h7 := (abs_lt.mp h3).2
    have h8 : r ≤ 1 := hr ▸ min_le_left _ _
    linarith
  have h9 : |c| * |R - R₀| ≤ δ / 2 := by
    calc |c| * |R - R₀| ≤ C * (δ / (2 * C)) := by gcongr
      _ = δ / 2 := by field_simp
  have h10 : δ / (2 * (R₀ + 1)) * R ≤ δ / 2 := by
    calc δ / (2 * (R₀ + 1)) * R ≤ δ / (2 * (R₀ + 1)) * (R₀ + 1) := by gcongr
      _ = δ / 2 := by field_simp
  calc |c| * |R - R₀| * X + δ / (2 * (R₀ + 1)) * (R * X)
      = (|c| * |R - R₀| + δ / (2 * (R₀ + 1)) * R) * X := by ring
    _ ≤ (δ / 2 + δ / 2) * X := by gcongr
    _ = δ * X := by ring

/-- **For which `f` formula (1.7) holds when `0 < c ≤ 1/2`**: if `A_f ≠ 0` and `G_{M,p_f}` does not
vanish identically on the values of `μ` considered, exactly when `f̄₀ = Σ_j f̂_{j,0} = 0`. -/
theorem splitClaim_iff_of_le_half (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hK : 0 < K) (hA : f.Af ≠ 0)
    (hG : ∃ ε' ∈ Icc (-K) K, Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) ≠ 0) :
    SplitClaim f m J g ω₁ ω₂ c K ↔ f.f0 = 0 := by
  have hall := (theorem_1_all f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK).2.2
  have hw : 0 < |ω₂| := abs_pos.mpr hω₂
  constructor
  swap
  · intro h0 δ hδ
    filter_upwards [hall δ hδ] with η hη ε' hε'
    have h1 := hη ε' hε'
    rw [h0, gEff_zero hg] at h1
    exact h1.2
  · intro hS
    by_contra hf0
    obtain ⟨ε', hε', hGε⟩ := hG
    obtain ⟨C, hC⟩ : ∃ C, C = -(8 * |ω₂| / g ^ 3) * f.Af
      * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := ⟨_, rfl⟩
    have hC0 : 0 < |C| := by
      rw [abs_pos, hC]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hA) hGε
    -- the difference of the exponents is at least `κ`
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = π * |ω₂| * |f.f0| / (12 * J * g ^ 3) := ⟨_, rfl⟩
    have hf00 : 0 < |f.f0| := abs_pos.mpr hf0
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    obtain ⟨k, hk⟩ : ∃ k, k = Real.exp κ := ⟨_, rfl⟩
    have hk1 : 1 < k := by rw [hk]; exact Real.one_lt_exp_iff.mpr hκ0
    obtain ⟨δ, hδd⟩ : ∃ δ, δ = |C| * (k - 1) / (2 * (k + 1)) := ⟨_, rfl⟩
    have hk2 : 0 < k - 1 := by linarith
    have hδ : 0 < δ := by rw [hδd]; positivity
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (((hall δ hδ).and (hS δ hδ)).and
      (eventually_gEff_bounds hJ hg f.f0 hc)).exists
    obtain ⟨hη0, hη1, b1, b2, b3⟩ := h3
    have hs : 0 < √η := Real.sqrt_pos.mpr hη0
    obtain ⟨hex, h4⟩ := h1 ε' hε'
    choose φu Iu hu _ using fun α => (hex α).1
    choose φs Is hs' _ using fun α => (hex α).2
    have h5 := (h4 φu Iu φs Is hu hs').2
    have h6 := (h2 ε' hε' φu Iu φs Is hu hs').2
    obtain ⟨G, hGd⟩ : ∃ G, G = gEff J g f.f0 (η ^ c) := ⟨_, rfl⟩
    rw [← hGd] at b1 b2 b3 h5
    have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
    obtain ⟨E, hE⟩ : ∃ E, E = π * |ω₂| * f.f0 * (η ^ c / √η) / (2 * J * g * G * (G + g)) :=
      ⟨_, rfl⟩
    rw [exponent_gEff (w := |ω₂|) hJ hg hs hG0 b1, ← hE, Real.exp_add, ← hC] at h5
    rw [← hC] at h6
    obtain ⟨X, hX⟩ : ∃ X, X = η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))) :=
      ⟨_, rfl⟩
    have hX0 : 0 < X := by rw [hX]; positivity
    have e3 : η ^ (2 * c - 1 / 2) * (Real.exp (-(π * |ω₂| / (2 * g * √η))) * Real.exp E)
        = Real.exp E * X := by rw [hX]; ring
    rw [e3] at h5
    rw [← hX] at h6
    -- `|E| ≥ κ`
    have hq : 1 ≤ η ^ c / √η := by
      rw [one_le_div hs, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hη0 hη1 hc2
    have hEκ : κ ≤ |E| := by
      rw [hE, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π * |ω₂|),
        abs_of_pos (by positivity : 0 < η ^ c / √η),
        abs_of_pos (by positivity : 0 < 2 * J * g * G * (G + g)), hκ]
      have h7 : 2 * J * g * G * (G + g) ≤ 12 * J * g ^ 3 := by
        calc 2 * J * g * G * (G + g) ≤ 2 * J * g * (2 * g) * (2 * g + g) := by gcongr
          _ = 12 * J * g ^ 3 := by ring
      calc π * |ω₂| * |f.f0| / (12 * J * g ^ 3)
          ≤ π * |ω₂| * |f.f0| / (2 * J * g * G * (G + g)) := by gcongr
        _ = π * |ω₂| * |f.f0| * 1 / (2 * J * g * G * (G + g)) := by rw [mul_one]
        _ ≤ π * |ω₂| * |f.f0| * (η ^ c / √η) / (2 * J * g * G * (G + g)) := by gcongr
    have hRk : k ≤ Real.exp E ∨ Real.exp E * k ≤ 1 := by
      rw [hk]
      rcases le_abs.mp hEκ with h | h
      · exact Or.inl (Real.exp_le_exp.mpr h)
      · refine Or.inr ?_
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by linarith)
    have h8 := s10_ratio_bound hX0 (Real.exp_pos E) hk1 hRk h6 h5
    have h9 : δ * (k + 1) = |C| * (k - 1) / 2 := by
      rw [hδd]
      field_simp
    rw [h9] at h8
    have h10 : 0 < |C| * (k - 1) := by positivity
    linarith

/-- **The case `0 < c < 1/2`, `f̄₀ < 0`**: the splitting is small compared with the main term of
(1.7): `Δ(η^c, ε', η) = o(1) η^{2c - 1/2} exp[-π|ω̄₂|/(2g√η)]`, uniformly in `|ε'| ≤ K`. -/
theorem splitting_small_of_lt_half (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hc2 : c < 1 / 2)
    (hK : 0 < K) (hf0 : f.f0 < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      SplitAt J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) 0
        (δ * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
  have hw : 0 < |ω₂| := abs_pos.mpr hω₂
  obtain ⟨B, hB, hBb⟩ := s10_coeff_bounded f hm (-(8 * |ω₂| / g ^ 3)) J g K
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = π * |ω₂| * -f.f0 / (12 * J * g ^ 3) := ⟨_, rfl⟩
  have hf1 : 0 < -f.f0 := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  filter_upwards [(theorem_1_all f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK).2.2 1 one_pos,
    eventually_gEff_bounds hJ hg f.f0 hc, s10_eventually_large hc2 ((B + 1) / (δ * κ))]
    with η h1 h2 h3 ε' hε'
  obtain ⟨hη0, -, b1, b2, b3⟩ := h2
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have h4 := h1 ε' hε'
  obtain ⟨G, hG⟩ : ∃ G, G = gEff J g f.f0 (η ^ c) := ⟨_, rfl⟩
  rw [← hG] at b1 b2 b3 h4
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
  obtain ⟨x, hx⟩ : ∃ x, x = π * |ω₂| * -f.f0 * (η ^ c / √η) / (2 * J * g * G * (G + g)) :=
    ⟨_, rfl⟩
  have hxl : (B + 1) / δ ≤ x := by
    calc (B + 1) / δ = κ * ((B + 1) / (δ * κ)) := by field_simp
      _ ≤ κ * (η ^ c / √η) := by gcongr
      _ ≤ x := by
          rw [hκ, hx]
          exact s10_exponent_lower hJ hg b2 b3 hw hf1.le (by positivity)
  have e1 : π * |ω₂| * f.f0 * (η ^ c / √η) / (2 * J * g * G * (G + g)) = -x := by rw [hx]; ring
  rw [exponent_gEff (w := |ω₂|) hJ hg hs hG0 b1, e1, Real.exp_add] at h4
  refine h4.mono ?_
  obtain ⟨X, hX⟩ : ∃ X, X = η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have e4 : η ^ (2 * c - 1 / 2) * (Real.exp (-(π * |ω₂| / (2 * g * √η))) * Real.exp (-x))
      = Real.exp (-x) * X := by
    rw [hX]
    ring
  rw [e4, ← hX, sub_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-x) * X)]
  have h5 : Real.exp (-x) * (B + 1) ≤ δ := by
    have hB1 : 0 < B + 1 := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxl
    have h6 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x)]
    calc B + 1 = (B + 1) / δ * δ := by field_simp
      _ ≤ x * δ := by gcongr
      _ ≤ Real.exp x * δ := by gcongr
  calc _ ≤ B * (Real.exp (-x) * X) + 1 * (Real.exp (-x) * X) := by
        gcongr
        exact hBb ε' hε'
    _ = Real.exp (-x) * (B + 1) * X := by ring
    _ ≤ δ * X := by gcongr

/-- **The case `0 < c < 1/2`, `f̄₀ > 0`**: if the coefficient of (1.7) is not zero, the splitting is
large compared with the main term of (1.7): for every `N`,
`|Δ(η^c, ε', η)| ≥ N η^{2c - 1/2} exp[-π|ω̄₂|/(2g√η)]` for small `η`. -/
theorem splitting_large_of_lt_half (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ c ε' : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hc2 : c < 1 / 2)
    (hf0 : 0 < f.f0) (hA : f.Af ≠ 0) (hGε : Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) ≠ 0)
    (N : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
      (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        (Iu α)) →
      (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)
        (Is α)) →
      N * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))
        ≤ |splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs| := by
  have hw : 0 < |ω₂| := abs_pos.mpr hω₂
  obtain ⟨C, hC⟩ : ∃ C, C = -(8 * |ω₂| / g ^ 3) * f.Af
    * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) := ⟨_, rfl⟩
  have hC0 : 0 < |C| := by
    rw [abs_pos, hC]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hA) hGε
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = π * |ω₂| * f.f0 / (12 * J * g ^ 3) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hmem : ε' ∈ Icc (-(|ε'| + 1)) (|ε'| + 1) :=
    ⟨by linarith [neg_abs_le ε'], by linarith [le_abs_self ε']⟩
  filter_upwards [(theorem_1_all f m hm J g ω₁ ω₂ c (|ε'| + 1) hJ hg hω₂ hc (by positivity)).2.2
      (|C| / 2) (by positivity),
    eventually_gEff_bounds hJ hg f.f0 hc, s10_eventually_large hc2 (2 * |N| / (|C| * κ))]
    with η h1 h2 h3 φu Iu φs Is hu hs'
  obtain ⟨hη0, -, b1, b2, b3⟩ := h2
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have h4 := ((h1 ε' hmem).2 φu Iu φs Is hu hs').2
  obtain ⟨G, hG⟩ : ∃ G, G = gEff J g f.f0 (η ^ c) := ⟨_, rfl⟩
  rw [← hG] at b1 b2 b3 h4
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) b2
  obtain ⟨x, hx⟩ : ∃ x, x = π * |ω₂| * f.f0 * (η ^ c / √η) / (2 * J * g * G * (G + g)) :=
    ⟨_, rfl⟩
  have hxl : 2 * |N| / |C| ≤ x := by
    calc 2 * |N| / |C| = κ * (2 * |N| / (|C| * κ)) := by field_simp
      _ ≤ κ * (η ^ c / √η) := by gcongr
      _ ≤ x := by
          rw [hκ, hx]
          exact s10_exponent_lower hJ hg b2 b3 hw hf0.le (by positivity)
  rw [exponent_gEff (w := |ω₂|) hJ hg hs hG0 b1, ← hx, Real.exp_add, ← hC] at h4
  obtain ⟨X, hX⟩ : ∃ X, X = η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have e4 : η ^ (2 * c - 1 / 2) * (Real.exp (-(π * |ω₂| / (2 * g * √η))) * Real.exp x)
      = Real.exp x * X := by
    rw [hX]
    ring
  rw [e4] at h4
  rw [← hX]
  obtain ⟨D, hD⟩ : ∃ D, D = splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
    φu φs := ⟨_, rfl⟩
  rw [← hD] at h4 ⊢
  have h5 : |C| * (Real.exp x * X) ≤ |D| + |C| / 2 * (Real.exp x * X) := by
    have h6 : |C * (Real.exp x * X)| = |C| * (Real.exp x * X) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp x * X)]
    rw [← h6]
    have h7 : C * (Real.exp x * X) = D - (D - C * (Real.exp x * X)) := by ring
    calc |C * (Real.exp x * X)| = |D - (D - C * (Real.exp x * X))| := by rw [← h7]
      _ ≤ |D| + |D - C * (Real.exp x * X)| := abs_sub _ _
      _ ≤ _ := by gcongr
  have h8 : |N| ≤ |C| / 2 * Real.exp x := by
    calc |N| = |C| / 2 * (2 * |N| / |C|) := by field_simp
      _ ≤ |C| / 2 * x := by gcongr
      _ ≤ |C| / 2 * Real.exp x := by
          gcongr
          linarith [Real.add_one_le_exp x]
  calc N * X ≤ |C| / 2 * Real.exp x * X := by
        gcongr
        exact (le_abs_self N).trans h8
    _ ≤ |D| := by linarith

end Separatrix.Main
