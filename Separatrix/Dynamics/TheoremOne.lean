module

public import Separatrix.Dynamics.SectionGraph
public import Separatrix.Dynamics.TwoProp21

/-!
# Theorem 1 for the trajectories of Gallavotti's Hamiltonian, given (E2)

Sections 1.1, 1.2 and 2. Here the results of Section 10.1 are connected with the
invariant manifolds of the Hamiltonian system (1.1).

* `KMf_real`, `analyticOnNhd_KMf`, `norm_KMf_le`, `conj_KMf`: the function
  `K = 1 + μM(θ) + τf(x, θ)` for real parameters.
* `dimless_facts`: for small `h` and `|τ| ≤ h` the trajectories of the dimensionless problem exist
  and are unique, and the splitting determinant (2.5) is `F = D₁₁D₂₂ - D₁₂²`.
* `TrajClaim`, `SplitClaim`: the two claims of Theorem 1 (the trajectories of `W^u` and `W^s` with
  given angles on the section `φ = π` exist and are unique; formula (1.7)).
* `theorem_1_pos`: Theorem 1 for `ω̄₂ > 0`; `reflTP`: the reduction of the case `ω̄₂ < 0`.
* `theorem_1`: **Theorem 1 of the paper, given (E2)**, for every `c > 4`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

namespace Two

/-! ## The function `K` for real parameters -/

theorem KMf_real (m : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) (β : ℝ × ℝ) :
    KMf (dilate2 m) f μ τ (toC β)
      = ((1 + Vpert τ μ (trigR2 f) (trigR m) β : ℝ) : ℂ) := by
  unfold KMf Vpert
  push_cast
  rw [trigR2_cast, trigR_cast, evalC_dilate2]
  have e : (toC β).2 = (β.2 : ℂ) := rfl
  rw [e]
  push_cast
  ring

theorem analyticOnNhd_KMf (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (S : Set (ℂ × ℂ)) :
    AnalyticOnNhd ℂ (KMf M f z τ) S := by
  intro α _
  unfold KMf Separatrix.Borel.TrigPoly.evalC Separatrix.Dynamics.TrigPoly2.evalC
  refine (analyticAt_const.add (analyticAt_const.mul ?_)).add (analyticAt_const.mul ?_)
  · refine Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.mul ?_
    exact ((analyticAt_const.mul analyticAt_snd).mul analyticAt_const).cexp
  · refine Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun ℓ _ =>
      analyticAt_const.mul ?_
    exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_fst).add
      (analyticAt_const.mul analyticAt_snd))).cexp

theorem norm_KMf_le (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) :
    ∀ α ∈ polyStrip 1, ‖KMf M f z τ α‖ ≤ 1 + ‖z‖ * gNorm M 1 + ‖τ‖ * f.wnorm 1 := by
  intro α hα
  unfold KMf
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_one]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_evalC_le M hα.2) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (TrigPoly2.norm_evalC_le f hα) (norm_nonneg _)

/-- `K` is real: `conj K(ᾱ) = K(α)` for real `μ`, `τ`. -/
theorem conj_KMf (M : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) (α : ℂ × ℂ) :
    conj (KMf M f μ τ (conj α.1, conj α.2)) = KMf M f μ τ α := by
  have h1 : conj (M.evalC (conj α.2)) = M.evalC α.2 := by
    rw [← evalC_neg M α.2]
    unfold Separatrix.Borel.TrigPoly.evalC
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_conj, Complex.conj_I, map_intCast]
    ring
  have h2 : conj (f.evalC (conj α.1, conj α.2)) = f.evalC α := by
    rw [← evalC2_neg f α]
    unfold Separatrix.Dynamics.TrigPoly2.evalC
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_I, map_intCast, Prod.fst_neg,
      Prod.snd_neg]
    ring
  unfold KMf
  rw [map_add, map_add, map_mul, map_mul, map_one, Complex.conj_ofReal, Complex.conj_ofReal, h1,
    h2]

theorem Vpert_neg (f : TrigPoly2) (m : TrigPoly) (ε ε' : ℝ) (β : ℝ × ℝ) :
    Vpert ε ε' (trigR2 f) (trigR m) (-β) = Vpert ε ε' (trigR2 f) (trigR m) β := by
  unfold Vpert
  rw [trigR2_neg, Prod.snd_neg, mul_neg, trigR_neg]

end Two

theorem dilate2_meanZero {m : TrigPoly} (hm : m.MeanZero) : (dilate2 m).MeanZero := by
  change (if (0 : ℤ) % 2 = 0 then m.coeff (0 / 2) else 0) = 0
  have h : m.coeff 0 = 0 := hm
  simpa using h

theorem dilate2_periodPi (m : TrigPoly) : (dilate2 m).PeriodPi := by
  intro n hn
  change (if n % 2 = 0 then m.coeff (n / 2) else 0) = 0
  rw [ite_eq_right]
  have := Int.odd_iff.mp hn
  omega

/-! ## The dimensionless problem for real parameters -/

/-- **The dimensionless problem for small `h` and `|τ| ≤ h`**: for every pair of angles the
trajectory of the unstable manifold with the first arrival at `q = π` exists and is unique, the
action integrals converge, the difference `A^u - A^s` is a differentiable function of the angles,
and the splitting determinant (2.5) is the function `F = D₁₁D₂₂ - D₁₂²` of Proposition 2.1. -/
theorem dimless_facts {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν τ : ℝ, |τ| ≤ h →
      (∀ a : ℝ × ℝ, ∃ q p : ℝ → ℝ, IsUnstableTraj (fun t => 1 + Vpert τ μ (trigR2 f) (trigR m)
          (a + t • ((ν, 1 / h) : ℝ × ℝ))) q p ∧
        ∀ q' p' : ℝ → ℝ, IsUnstableTraj (fun t => 1 + Vpert τ μ (trigR2 f) (trigR m)
          (a + t • ((ν, 1 / h) : ℝ × ℝ))) q' p' → ∀ t ≤ 0, q' t = q t ∧ p' t = p t) ∧
      (∀ (a : ℝ × ℝ) (q p : ℝ → ℝ), IsUnstableTraj (fun t => 1 + Vpert τ μ (trigR2 f) (trigR m)
          (a + t • ((ν, 1 / h) : ℝ × ℝ))) q p → ∀ w : ℝ × ℝ,
        IntegrableOn (fun t : ℝ => fderiv ℝ (Vpert τ μ (trigR2 f) (trigR m))
          (a + t • ((ν, 1 / h) : ℝ × ℝ)) w * (1 - Real.cos (q t))) (Iic 0)) ∧
      ∀ φu pu φs ps : ℝ × ℝ → ℝ → ℝ,
        (∀ a, IsUnstableTraj (fun t => 1 + Vpert τ μ (trigR2 f) (trigR m)
          (a + t • ((ν, 1 / h) : ℝ × ℝ))) (φu a) (pu a)) →
        (∀ a, IsStableTraj (fun t => 1 + Vpert τ μ (trigR2 f) (trigR m)
          (a + t • ((ν, 1 / h) : ℝ × ℝ))) (φs a) (ps a)) →
        Differentiable ℝ (fun a => actU (Vpert τ μ (trigR2 f) (trigR m)) (ν, 1 / h) a (φu a)
          - actS (Vpert τ μ (trigR2 f) (trigR m)) (ν, 1 / h) a (φs a)) ∧
        ((splitDet (Vpert τ μ (trigR2 f) (trigR m)) (ν, 1 / h) φu φs : ℝ) : ℂ)
          = Two.D11 (dilate2 m) f h μ ν τ * Two.D22 (dilate2 m) f h μ ν τ
            - Two.D12 (dilate2 m) f h μ ν τ ^ 2 := by
  obtain ⟨h₁, hh₁, hsm⟩ := Two.exists_small_sol (dilate2_meanZero hm) f (R₀ := R₀) hR₀.le
  refine ⟨h₁, hh₁, fun h hh hlt μ hμ ν τ hτ => ?_⟩
  have H := hsm h hh hlt ν (μ : ℂ) (τ : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ)
  have hK : ∀ α ∈ polyStrip 1, conj (Two.KMf (dilate2 m) f μ τ (conj α.1, conj α.2))
      = Two.KMf (dilate2 m) f μ τ α := fun α _ => Two.conj_KMf _ _ _ _ _
  have hKV := Two.KMf_real m f μ τ
  refine ⟨fun a => ?_, fun a q p hT => ?_, fun φu pu φs ps hu hs => ?_⟩
  · obtain ⟨u, -, -, -, -, h1, h2⟩ := H.exists_unique_unstable hK (α := Two.toC a) (a := a) rfl
      (k := fun t => 1 + Vpert τ μ (trigR2 f) (trigR m) (a + t • ((ν, 1 / h) : ℝ × ℝ)))
      (fun t => by rw [Two.shiftA_toC, hKV])
    exact ⟨_, _, h1, h2⟩
  · exact (H.actU_eq (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _) hK hKV hT).1
  · obtain ⟨h1, h2⟩ := H.splitDet_eq (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _)
      hK hKV (Two.Vpert_neg f m τ μ) hu hs
    refine ⟨h1, h2.trans ?_⟩
    obtain ⟨B, B', hIs⟩ := H.sol
    exact Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))

/-! ## The claims of Theorem 1 -/

/-- **The first claim of Theorem 1**: for small `η`, `|ε'| ≤ K` and all angles `α` there is exactly
one trajectory of the unstable manifold with the first arrival at the section `φ = π` at `t = 0`
with the angles `α`, there is exactly one such trajectory of the stable manifold, and the action
integrals (1.3) along them converge. Here `ε = η^c`, `V = ε f(α) + ε' m(2α₂)`. -/
def TrajClaim (f : TrigPoly2) (m : TrigPoly) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ α : ℝ × ℝ,
    (∃ φ I : ℝ → ℝ, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
        φ' I' → ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn (fun t : ℝ => fderiv ℝ (Vpert (η ^ c) ε' (trigR2 f) (trigR m))
        (α + t • omegaH ω₁ ω₂ η) w * (1 - Real.cos (φ t))) (Iic 0)) ∧
    ∃ φ I : ℝ → ℝ, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
        φ' I' → ∀ t : ℝ, 0 ≤ t → φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn (fun t : ℝ => fderiv ℝ (Vpert (η ^ c) ε' (trigR2 f) (trigR m))
        (α + t • omegaH ω₁ ω₂ η) w * (1 - Real.cos (φ t))) (Ioi 0)

/-- **The manifolds near the section are graphs** (Theorem 1): there is `r > 0` such that for small
`η` and `|ε'| ≤ K` the parts of `W^u` and `W^s` near the section, `|φ - π| < r`, are the graphs
`I = I^{u,s}(φ, α)`, `A = A^{u,s}(φ, α)` of real-analytic functions (`GraphU`, `GraphS`). As in the
parametrization of the manifolds before (1.3), these parts are formed by the first arrivals at a
value of `φ` (for `W^s`: by the last passages). Later returns are not considered. -/
def GraphClaim (f : TrigPoly2) (m : TrigPoly) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
    GraphU J g r (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) ∧
      GraphS J g r (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)

/-- **The second claim of Theorem 1**, formula (1.7): for the families of these trajectories the
difference `A^u(α) - A^s(α)` of the actions (1.3) is a differentiable function of `α`, and the
splitting (1.4) satisfies `Δ(η^c, ε', η) = [-(8|ω̄₂|/g³) A_f G_{M, p_f}(μ) + o(1)] η^{2c - 1/2}
exp[-π|ω̄₂|/(2g√η)]` as `η → 0+`, uniformly in `|ε'| ≤ K`, `μ = ε'/(Jg²)`, `M(θ) = m(2θ)`. -/
def SplitClaim (f : TrigPoly2) (m : TrigPoly) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α) (Is α)) →
    Differentiable ℝ (fun α =>
      actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)) ∧
    |splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
        - -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
          * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
      ≤ ε * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))

/-- **Theorem 1 of the paper** with the constant `c₀`, for the Hamiltonian (1.1) with even
trigonometric polynomials `f`, `m`, `m` with zero mean: the series (1.12) for `G_{M, p_f}`
converges, and for every `c > c₀` the trajectories exist and are unique (`TrajClaim`), the manifolds
near the section are graphs (`GraphClaim`), and formula (1.7) holds (`SplitClaim`). -/
def Theorem1Statement (c₀ : ℝ) : Prop :=
  ∀ (f : TrigPoly2) (m : TrigPoly), m.MeanZero → ∀ J g ω₁ ω₂ c K : ℝ, 0 < J → 0 < g → ω₂ ≠ 0 →
    c₀ < c → 0 < K → (∀ μ : ℝ, GSummable (dilate2 m) f.pf μ) ∧ TrajClaim f m J g ω₁ ω₂ c K ∧
      GraphClaim f m J g ω₁ ω₂ c K ∧ SplitClaim f m J g ω₁ ω₂ c K

/-! ## The case `ω̄₂ > 0` -/

/-- The parameters of the dimensionless problem are eventually in the range of `dimless_facts`. -/
theorem eventually_params {J g ω₂ c h₁ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : 1 / 2 < c) (hh₁ : 0 < h₁) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ 0 < g * √η / ω₂ ∧ g * √η / ω₂ < h₁ ∧
      |η ^ c / (J * g ^ 2)| ≤ g * √η / ω₂ := by
  have hcont : Tendsto (fun η : ℝ => g * √η / ω₂) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun η : ℝ => g * √η / ω₂ := by fun_prop
    have := hc'.tendsto (0 : ℝ)
    simpa using this
  filter_upwards [self_mem_nhdsWithin,
    (hcont.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hh₁),
    eventually_tau_le (n := 1) hJ hg hω₂ (by push_cast; exact hc)] with η hη h1 h2
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  refine ⟨hη0, by positivity, h1, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  rwa [pow_one] at h2

theorem mu_mem {J g K ε' : ℝ} (hJ : 0 < J) (hg : 0 < g) (hε' : ε' ∈ Icc (-K) K) :
    ε' / (J * g ^ 2) ∈ Icc (-(K / (J * g ^ 2) + 1)) (K / (J * g ^ 2) + 1) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  have h1 : ε' / (J * g ^ 2) ≤ K / (J * g ^ 2) := by gcongr; exact hε'.2
  have h2 : -K / (J * g ^ 2) ≤ ε' / (J * g ^ 2) := by gcongr; exact hε'.1
  rw [neg_div] at h2
  exact ⟨by linarith, by linarith⟩

/-- The first claim of Theorem 1 for `ω̄₂ > 0`. -/
theorem trajClaim_pos {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ c K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hc : 1 / 2 < c) (hK : 0 < K) :
    TrajClaim f m J g ω₁ ω₂ c K := by
  obtain ⟨h₁, hh₁, hdim⟩ := dimless_facts hm f (R₀ := K / (J * g ^ 2) + 1) (by positivity)
  filter_upwards [eventually_params hJ hg hω₂ hc hh₁] with η hη ε' hε' α
  obtain ⟨hη0, hh0, hlt, hτ⟩ := hη
  obtain ⟨hex, hint, -⟩ := hdim (g * √η / ω₂) hh0 hlt (ε' / (J * g ^ 2)) (mu_mem hJ hg hε')
    (ω₁ * √η / g) (η ^ c / (J * g ^ 2)) hτ
  have hV := Vpert_scale (ε := η ^ c) (ε' := ε') hJ hg (trigR2 f) (trigR m)
  have hω := omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne'
  -- the unstable manifold
  have hWu : ∀ β : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m))
      (omegaH ω₁ ω₂ η) β φ I ∧ (∀ φ' I' : ℝ → ℝ, IsWuTraj J g
        (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) β φ' I' →
          ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn (fun t : ℝ => fderiv ℝ (Vpert (η ^ c) ε' (trigR2 f) (trigR m))
        (β + t • omegaH ω₁ ω₂ η) w * (1 - Real.cos (φ t))) (Iic 0) := by
    intro β
    obtain ⟨q, p, hqp, huniq⟩ := hex β
    refine ⟨_, _, hqp.toWu hJ hg hV hω, fun φ' I' h' t ht => ?_, fun w => ?_⟩
    · have h1 := huniq _ _ (h'.dimless hJ hg hV hω) (g * t)
        (mul_nonpos_of_nonneg_of_nonpos hg.le ht)
      have e : g * t / g = t := by field_simp
      rw [e] at h1
      refine ⟨h1.1, ?_⟩
      rw [← h1.2]
      field_simp
    · have h1 := hint β q p hqp w
      have h2 := integrableOn_comp_mul h1 hg
      refine Integrable.congr (h2.const_mul (J * g ^ 2)) (Eventually.of_forall fun t => ?_)
      simp only
      rw [hV, hω, fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, smul_smul, mul_comm t g]
      ring
  refine ⟨hWu α, ?_⟩
  -- the stable manifold, by reversibility
  have hVe := Two.Vpert_neg f m (η ^ c) ε'
  obtain ⟨φ, I, h1, h2, h3⟩ := hWu (-α)
  refine ⟨fun t => 2 * π - φ (-t), fun t => I (-t), ?_, fun φ' I' h' t ht => ?_, fun w => ?_⟩
  · have := h1.reflect hVe
    rwa [neg_neg] at this
  · have h4 := h2 _ _ (h'.reflect hVe) (-t) (by linarith)
    simp only [neg_neg] at h4
    exact ⟨by linarith [h4.1], h4.2⟩
  · have h5 := (integrableOn_comp_neg (h3 w)).neg
    refine Integrable.congr h5 (Eventually.of_forall fun t => ?_)
    have e : α + t • omegaH ω₁ ω₂ η = -(-α + -t • omegaH ω₁ ω₂ η) := by
      rw [neg_smul, neg_add, neg_neg, neg_neg]
    simp only [Pi.neg_apply]
    rw [e, fderiv_even hVe, Real.cos_two_pi_sub]
    simp

/-- The manifold `W^u` near the section is a graph, for `ω̄₂ > 0`. -/
theorem graphU_pos {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ c K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hc : 1 / 2 < c) (hK : 0 < K) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      GraphU J g rSec (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) := by
  obtain ⟨h₁, hh₁, hsm⟩ := Two.exists_small_sol (dilate2_meanZero hm) f
    (R₀ := K / (J * g ^ 2) + 1) (by positivity)
  filter_upwards [eventually_params hJ hg hω₂ hc hh₁] with η hη ε' hε'
  obtain ⟨hη0, hh0, hlt, hτ⟩ := hη
  have hμ := mu_mem hJ hg hε'
  have H := hsm (g * √η / ω₂) hh0 hlt (ω₁ * √η / g) ((ε' / (J * g ^ 2) : ℝ) : ℂ)
    ((η ^ c / (J * g ^ 2) : ℝ) : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ)
  exact H.graphU (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _)
    (fun α _ => Two.conj_KMf _ _ _ _ _) (Two.KMf_real m f _ _) hJ hg
    (Vpert_scale hJ hg (trigR2 f) (trigR m)) (omegaH_scale hg hη0 hω₂.ne')

/-- The second claim of Theorem 1 for `ω̄₂ > 0`, given (E2). -/
theorem splitClaim_pos (hE2 : E2Statement) {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hc : 4 < c) (hK : 0 < K) :
    SplitClaim f m J g ω₁ ω₂ c K := by
  obtain ⟨h₁, hh₁, hdim⟩ := dimless_facts hm f (R₀ := K / (J * g ^ 2) + 1) (by positivity)
  have hP := Two.prop_2_1_TSol hE2 (dilate2_meanZero hm) (dilate2_periodPi m) f
  intro ε hε
  filter_upwards [eventually_params hJ hg hω₂ (by linarith : 1 / 2 < c) hh₁,
    theorem_1_of_prop_2_1 (ω₁ := ω₁) hP hJ hg hω₂ (c := c) (by norm_num; exact hc) hK hε]
    with η hη hmain ε' hε' φu Iu φs Is hu hs
  obtain ⟨hη0, hh0, hlt, hτ⟩ := hη
  obtain ⟨-, -, hdet⟩ := hdim (g * √η / ω₂) hh0 hlt (ε' / (J * g ^ 2)) (mu_mem hJ hg hε')
    (ω₁ * √η / g) (η ^ c / (J * g ^ 2)) hτ
  have hV := Vpert_scale (ε := η ^ c) (ε' := ε') hJ hg (trigR2 f) (trigR m)
  have hω := omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne'
  obtain ⟨hdiff, hF⟩ := hdet (fun α s => φu α (s / g)) (fun α s => Iu α (s / g) / (J * g))
    (fun α s => φs α (s / g)) (fun α s => Is α (s / g) / (J * g))
    (fun α => (hu α).dimless hJ hg hV hω) (fun α => (hs α).dimless hJ hg hV hω)
  have et : ∀ t : ℝ, g * t / g = t := fun t => by field_simp
  have eu : ∀ (α : ℝ × ℝ) (t : ℝ), φu α t = (fun α s => φu α (s / g)) α (g * t) := fun α t => by
    simp only [et]
  have es : ∀ (α : ℝ × ℝ) (t : ℝ), φs α t = (fun α s => φs α (s / g)) α (g * t) := fun α t => by
    simp only [et]
  constructor
  · have h1 : (fun α => actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α))
        = fun α => (J * g ^ 2 / g) •
          (actU (Vpert (η ^ c / (J * g ^ 2)) (ε' / (J * g ^ 2)) (trigR2 f) (trigR m))
            (ω₁ * √η / g, 1 / (g * √η / ω₂)) α (fun s => φu α (s / g))
          - actS (Vpert (η ^ c / (J * g ^ 2)) (ε' / (J * g ^ 2)) (trigR2 f) (trigR m))
            (ω₁ * √η / g, 1 / (g * √η / ω₂)) α (fun s => φs α (s / g))) := by
      funext α
      rw [actU_rescale (q := fun s => φu α (s / g)) hg hV hω (eu α),
        actS_rescale (q := fun s => φs α (s / g)) hg hV hω (es α), smul_sub]
    rw [h1]
    exact hdiff.const_smul (J * g ^ 2 / g)
  · have h2 := hmain ε' hε'
    rw [splitDet_rescale (qu := fun α s => φu α (s / g)) (qs := fun α s => φs α (s / g))
      hg hV hω eu es]
    have hk : (J * g ^ 2 / g) ^ 2 = (J * g) ^ 2 := by field_simp
    rw [hk, abs_of_pos hω₂, ← Real.norm_eq_abs, ← Complex.norm_real]
    refine le_trans (le_of_eq ?_) h2
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hF]
    push_cast
    ring

/-! ## The case `ω̄₂ < 0` -/

/-- The polynomial `f(α₁, -α₂)`. -/
def reflTP (f : TrigPoly2) : TrigPoly2 where
  coeff k := f.coeff (k.1, -k.2)
  deg := f.deg
  coeff_neg k := by
    have h : (((-k).1, -(-k).2) : ℤ × ℤ) = -(k.1, -k.2) := rfl
    rw [h, f.coeff_neg]
  coeff_eq_zero k hk := f.coeff_eq_zero _ (by simpa using hk)

theorem trigR2_reflTP (f : TrigPoly2) : trigR2 (reflTP f) = trigR2 f ∘ reflE := by
  funext α
  unfold trigR2
  refine Finset.sum_congr rfl fun j _ => ?_
  have hI : ∀ a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, -a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun ℓ _ => ?_
  change f.coeff (j, -ℓ) * _ = f.coeff (j, -ℓ) * _
  rw [reflE_apply]
  push_cast
  rw [neg_mul_neg]

theorem Af_reflTP (f : TrigPoly2) : (reflTP f).Af = f.Af := by
  unfold TrigPoly2.Af
  congr 1

theorem pf_reflTP (f : TrigPoly2) : (reflTP f).pf = f.pf := by
  refine trigPoly_ext (fun ℓ => ?_) rfl
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, -ℓ) else 0)
    = if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0
  congr 1
  have hI : ∀ a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, -a ∈ Finset.Icc (-(f.deg : ℤ)) f.deg := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hI hI (fun a _ => neg_neg a)
    (fun a _ => neg_neg a) fun j _ => ?_
  have h := f.coeff_neg (-j, ℓ)
  simpa using h

/-- A trajectory of `W^u` after the change `(α₂, A₂) ↦ (-α₂, -A₂)`. -/
theorem IsWuTraj.refl {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ I : ℝ → ℝ}
    (h : IsWuTraj J g V ω α φ I) : IsWuTraj J g (V ∘ reflE) (reflE ω) (reflE α) φ I := by
  refine ⟨h.cont_φ, h.cont_I, h.deriv_φ, fun t ht => ?_, h.arrival, h.first, h.lim_φ, h.lim_I⟩
  have e : (V ∘ reflE) (reflE α + t • reflE ω) = V (α + t • ω) := by
    rw [Function.comp_apply, reflE_add_smul]
    congr 2
    simp
  rw [e]
  exact h.deriv_I t ht

/-- A trajectory of `W^s` after the change `(α₂, A₂) ↦ (-α₂, -A₂)`. -/
theorem IsWsTraj.refl {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ} {φ I : ℝ → ℝ}
    (h : IsWsTraj J g V ω α φ I) : IsWsTraj J g (V ∘ reflE) (reflE ω) (reflE α) φ I := by
  refine ⟨h.cont_φ, h.cont_I, h.deriv_φ, fun t ht => ?_, h.arrival, h.last, h.lim_φ, h.lim_I⟩
  have e : (V ∘ reflE) (reflE α + t • reflE ω) = V (α + t • ω) := by
    rw [Function.comp_apply, reflE_add_smul]
    congr 2
    simp
  rw [e]
  exact h.deriv_I t ht

theorem reflE_reflE (α : ℝ × ℝ) : reflE (reflE α) = α := by simp

theorem Vpert_reflTP (f : TrigPoly2) (m : TrigPoly) (ε ε' : ℝ) :
    Vpert ε ε' (trigR2 (reflTP f)) (trigR m) = Vpert ε ε' (trigR2 f) (trigR m) ∘ reflE := by
  rw [trigR2_reflTP]
  exact Vpert_reflect (trigR2 f) (trigR_neg m)

/-- **The first claim of Theorem 1** (no hypothesis is used). -/
theorem trajClaim {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ c K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 1 / 2 < c) (hK : 0 < K) :
    TrajClaim f m J g ω₁ ω₂ c K := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · filter_upwards [trajClaim_pos hm (reflTP f) (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) hc hK]
      with η hη ε' hε' α
    obtain ⟨⟨φ, I, h1, h2, h3⟩, φ', I', h1', h2', h3'⟩ := hη ε' hε' (reflE α)
    rw [Vpert_reflTP, omegaH_reflect] at h1 h2 h3 h1' h2' h3'
    obtain ⟨V, hV⟩ : ∃ V, V = Vpert (η ^ c) ε' (trigR2 f) (trigR m) := ⟨_, rfl⟩
    obtain ⟨ω, hω⟩ : ∃ ω, ω = omegaH ω₁ ω₂ η := ⟨_, rfl⟩
    rw [← hV, ← hω] at h1 h2 h3 h1' h2' h3' ⊢
    have eV : (V ∘ reflE) ∘ reflE = V := by
      funext β
      simp only [Function.comp_apply, reflE_reflE]
    have hfd : ∀ (t : ℝ) (w : ℝ × ℝ), fderiv ℝ (V ∘ reflE) (reflE α + t • reflE ω) (reflE w)
        = fderiv ℝ V (α + t • ω) w := by
      intro t w
      rw [reflE.comp_right_fderiv, ContinuousLinearMap.comp_apply, reflE_add_smul, reflE_reflE]
      congr 1
      exact reflE_reflE w
    refine ⟨⟨φ, I, ?_, fun ψ Y hψ => h2 ψ Y hψ.refl, fun w => ?_⟩, φ', I', ?_,
      fun ψ Y hψ => h2' ψ Y hψ.refl, fun w => ?_⟩
    · have := h1.refl
      rwa [eV, reflE_reflE, reflE_reflE] at this
    · have := h3 (reflE w)
      simp only [hfd] at this
      exact this
    · have := h1'.refl
      rwa [eV, reflE_reflE, reflE_reflE] at this
    · have := h3' (reflE w)
      simp only [hfd] at this
      exact this
  · exact trajClaim_pos hm f hJ hg h hc hK

/-- **The manifolds near the section are graphs** (no hypothesis is used). -/
theorem graphClaim {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ c K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 1 / 2 < c) (hK : 0 < K) :
    GraphClaim f m J g ω₁ ω₂ c K := by
  have hU : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      GraphU J g rSec (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) := by
    rcases lt_or_gt_of_ne hω₂ with h | h
    · filter_upwards [graphU_pos hm (reflTP f) (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) hc hK]
        with η hη ε' hε'
      have h1 := hη ε' hε'
      rw [Vpert_reflTP, omegaH_reflect] at h1
      exact h1.of_reflect
    · exact graphU_pos hm f hJ hg h hc hK
  refine ⟨rSec, rSec_pos, ?_⟩
  filter_upwards [hU] with η hη ε' hε'
  exact ⟨hη ε' hε', (hη ε' hε').graphS (Two.Vpert_neg f m _ ε')⟩

/-- **The second claim of Theorem 1**, formula (1.7), given (E2). -/
theorem splitClaim (hE2 : E2Statement) {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 4 < c) (hK : 0 < K) :
    SplitClaim f m J g ω₁ ω₂ c K := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · intro ε hε
    filter_upwards [splitClaim_pos hE2 hm (reflTP f) (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) hc
      hK ε hε] with η hη ε' hε' φu Iu φs Is hu hs
    have h1 := hη ε' hε' (fun α => φu (reflE α)) (fun α => Iu (reflE α)) (fun α => φs (reflE α))
      (fun α => Is (reflE α))
    rw [Vpert_reflTP, omegaH_reflect] at h1
    obtain ⟨h2, h3⟩ := h1 (fun α => by
      have := (hu (reflE α)).refl
      rwa [reflE_reflE] at this) (fun α => by
      have := (hs (reflE α)).refl
      rwa [reflE_reflE] at this)
    constructor
    · have h4 := (reflE.differentiable.comp h2).comp reflE.differentiable
      have e : (fun α => actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
          - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α))
          = (reflE ∘ fun α => actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m) ∘ reflE)
              (reflE (omegaH ω₁ ω₂ η)) α (φu (reflE α))
            - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m) ∘ reflE)
              (reflE (omegaH ω₁ ω₂ η)) α (φs (reflE α))) ∘ reflE := by
        funext α
        simp only [Function.comp_apply]
        rw [actU_reflect, actS_reflect, ← map_sub, reflE_reflE, reflE_reflE]
      rw [e]
      exact h4
    · rw [splitDet_reflect, Af_reflTP, pf_reflTP, abs_neg] at h3
      exact h3
  · exact splitClaim_pos hE2 hm f hJ hg h hc hK

/-- **Theorem 1 of the paper, given (E2)**, with the constant `c₀ = 4` (the paper has
`c₀ = 148`): for even real trigonometric polynomials `f(α₁, α₂)`, `m(θ)`, `m` with zero mean,
`J, g > 0`, `ω̄₂ ≠ 0`, `c > 4` and small `η`, the trajectories of the unstable and stable manifolds
with given angles on the section `φ = π` exist and are unique, the manifolds near the section are
graphs, and the splitting (1.4) satisfies formula (1.7) uniformly in `|ε'| ≤ K`. -/
theorem theorem_1 (hE2 : E2Statement) : Theorem1Statement 4 := by
  intro f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK
  obtain ⟨G, -, -, hreal, -⟩ := theorem_4_item_1_TSol hE2 (dilate2_meanZero hm) (dilate2_periodPi m)
    (Two.pf_oddHarmonics f)
  exact ⟨fun μ => (hreal μ).1, trajClaim hm f hJ hg hω₂ (by linarith) hK,
    graphClaim hm f hJ hg hω₂ (by linarith) hK, splitClaim hE2 hm f hJ hg hω₂ hc hK⟩

end Separatrix.Dynamics
