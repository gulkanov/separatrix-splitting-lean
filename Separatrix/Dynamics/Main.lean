module

public import Separatrix.Borel.ValueT1Bounds
public import Separatrix.Dynamics.Prop21Final
public import Separatrix.Dynamics.Prop22Final
public import Separatrix.Dynamics.TheoremTwoThree

/-!
# The main theorems of the paper, without hypotheses

Statements (E1) and (E2) (Propositions 3.1 and 3.2 of the paper) are proved in
`Dynamics/E1Proof.lean`, `Dynamics/OsgoodE1.lean` and `Dynamics/E2Proof.lean`, so the theorems of
the introduction hold without any hypothesis.

* `Main.theorem_1`: **Theorem 1**, the splitting (1.4) of the trajectories of the Hamiltonian (1.1),
  for `c > 4` (the paper has `c > 148`; see `Theorem1Statement`, `TrajClaim`, `SplitClaim`).
* `Main.theorem_2`, `Main.theorem_3`: **Theorems 2 and 3**, the two readings of Gallavotti's
  example, with the positivity of the splitting and the value of `T₁`.
* `Main.theorem_4`: **Theorem 4**, the series (1.12): the analyticity of `Ŷ`, `Ê` and the
  convergence, formula (1.18) for the first Stokes constant `χ` (`chiStokes`), the positivity.
* `Main.prop_1_2_i`, `Main.prop_1_2_ii`: items (i) and (ii) of Proposition 1.2; item (iii) is
  `Main.prop_1_2_iii` in `Dynamics/Prop12Item3.lean`.
* `Main.prop_2_1`, `Main.prop_2_2`: **Propositions 2.1 and 2.2** for the splitting determinant
  (2.5) of the dimensionless problem.
* `Main.prop_3_1`, `Main.prop_3_2`: **Propositions 3.1 and 3.2**, statements (E1) and (E2).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Theorem 1.** For even real trigonometric polynomials `f(α₁, α₂)`, `m(θ)`, `m` with zero
mean, `J, g > 0`, `ω̄₂ ≠ 0`, `c > 4`, `K > 0`:
* the series (1.12) for `G_{M, p_f}`, `M(θ) = m(2θ)`, converges;
* for small `η`, `|ε'| ≤ K` and every `α` there is exactly one trajectory of the unstable and
  exactly one trajectory of the stable manifold of the torus `{I = φ = 0, A = 0}` of the
  Hamiltonian system (1.1), `ε = η^c`, with the angles `α` on the section `φ = π`;
* the manifolds near the section are graphs: `I`, `A` are real-analytic functions of `(φ, α)`,
  `|φ - π| < r`;
* the splitting (1.4) satisfies formula (1.7) uniformly in `|ε'| ≤ K` as `η → 0+`. -/
theorem theorem_1 : Theorem1Statement 4 := Dynamics.theorem_1 E2_holds

/-- **Theorem 2**: the strong term `ε' cos 4α₂ (cos φ - 1)`. For `f = cos α₁ + cos α₂` and
`m(θ) = cos 2θ`: `A_f = -1`, `p_f = cos θ`, `M = cos 4θ`; the function `G = G_{cos 4θ, cos θ}` is
the restriction of an even entire function, formula (1.15) holds with `T_j ≥ 0`,
`T₁ = 0.0053202218704…`, and `G(μ) ≥ 2π(1 + T₁μ²)`; for `c > 4` the trajectories exist and are
unique (`TrajClaim`), and formula (1.14) holds uniformly in `|ε'| ≤ K`, with `Δ > 0` for small `η`
(`RelClaim`). -/
theorem theorem_2 {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 4 < c)
    (hK : 0 < K) :
    ((∀ α : ℝ × ℝ, trigR2 fEx α = Real.cos α.1 + Real.cos α.2) ∧
      (∀ θ : ℝ, trigR (TrigPoly.cos 2) θ = Real.cos (2 * θ)) ∧
      fEx.Af = -1 ∧ fEx.pf = TrigPoly.cos 1 ∧ dilate2 (TrigPoly.cos 2) = TrigPoly.cos 4) ∧
      (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ μ, G (-μ) = G μ) ∧
        ∀ μ : ℝ, (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ) = G μ) ∧
      (∀ μ : ℝ, Summable (fun j : ℕ => Tex (j + 1) * μ ^ (2 * (j + 1))) ∧
        Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ
          = 2 * π * (1 + ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1))) ∧
        2 * π * (1 + Tex 1 * μ ^ 2) ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ) ∧
      ((∀ j, 0 ≤ Tex j) ∧ 0.0053202218704 ≤ Tex 1 ∧ Tex 1 < 0.0053202218705) ∧
      TrajClaim fEx (TrigPoly.cos 2) J g ω₁ ω₂ c K ∧
      RelClaim fEx (TrigPoly.cos 2) (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) J g ω₁ ω₂ c K := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    Dynamics.theorem_2 E2_holds hJ hg hω₂ hc hK (ω₁ := ω₁)
  refine ⟨⟨h1, h2, h3, h4, h5⟩, ?_, h6, ⟨h7, Tex_one_bounds⟩, h8, h9⟩
  obtain ⟨G, hG, hsum, hreal, -⟩ := theorem_4_item_1_TSol E2_holds cos_four_meanZero
    cos_four_periodPi cos_one_oddHarmonics
  refine ⟨G, hG, fun μ => (hsum (-μ)).unique ((hsum μ).congr_fun fun j => ?_),
    fun μ => (hreal μ).2⟩
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_pow]
  · rw [Gterm_cos_four_odd hj]
    simp

/-- **Theorem 3**: the strong term `ε' cos 2α₂ (cos φ - 1)`. For `m(θ) = cos θ` one has
`M = cos 2θ`; the series (1.16) for `G_B` converges for all real `μ`, the bounds (1.17) hold,
`G_B > 0` on the real axis, and for `c > 4` formula (1.14) holds with `G_B` in place of `G`, with
`Δ > 0` for small `η`. -/
theorem theorem_3 {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 4 < c)
    (hK : 0 < K) :
    ((∀ θ : ℝ, trigR (TrigPoly.cos 1) θ = Real.cos θ) ∧
      dilate2 (TrigPoly.cos 1) = TrigPoly.cos 2) ∧
      (∀ μ : ℝ, GSummable (TrigPoly.cos 2) (TrigPoly.cos 1) μ ∧
        GB μ = Gfun (TrigPoly.cos 2) (TrigPoly.cos 1) μ ∧
        GB μ = 2 * π * ∑' j : ℕ,
          μ ^ j * (Ehat (TrigPoly.cos 2) j 0 1 + Ehat (TrigPoly.cos 2) j 2 1)) ∧
      ((∀ μ : ℝ, 0 ≤ μ → 2 * π ≤ GB μ) ∧
        (∀ μ : ℝ, μ < 0 →
          Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8)) ≤ GB μ) ∧
        Certificate.kappa0 = 6142921 / 102400000 ∧ ∀ μ : ℝ, 0 < GB μ) ∧
      TrajClaim fEx (TrigPoly.cos 1) J g ω₁ ω₂ c K ∧
      RelClaim fEx (TrigPoly.cos 1) GB J g ω₁ ω₂ c K := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Dynamics.theorem_3 E2_holds hJ hg hω₂ hc hK (ω₁ := ω₁)
  exact ⟨⟨h1, h2⟩, fun μ => ⟨GB_summable μ, rfl, GB_eq μ⟩,
    ⟨h3, h4, rfl, theorem_3_bounds.2.2.2⟩, h5, h6⟩

open scoped Nat in
/-- **Theorem 4.** Let `M` have zero mean and period `π` and let `p` contain only odd harmonics.
1. The functions `Ŷ^{[n]}_{(j)}`, `Ê^{[n]}_{(j)}` of Definition 1.1 (`Yhat`, `Ehat` on `(0, 2)`)
   extend to functions `YC`, `EhatC` of the class `𝔸₂`, in particular analytic in
   `ℂ ∖ {s ∈ ℝ : |s| ≥ 2}`; the series (1.12) converges for all complex `μ`, its sum `G_{M,p}` is
   entire and equals `Gfun M p μ` for real `μ`, and `G_{M,p}(0) = 4π p̂₁`.
2. The first Stokes constant `z ↦ χ[zB]` is entire for every profile `B` with zero mean;
   `[z^{k+1}] χ[z(M + tp)]` is a polynomial in `t` of degree at most `k + 1`, and its coefficient of
   `t` is the coefficient of `μ^k` in the series (1.12) (formula (1.18)).
3. If `M̂_n ≥ 0` for all `n`, then `Ŷ, Ê ≥ 0` on `[0, 2)`; if `μM̂_n ≥ 0` and `p̂_k ≥ 0` for all
   `n`, `k`, then all terms of the series (1.12) are nonnegative and `G_{M,p}(μ) ≥ 4π p̂₁`. -/
theorem theorem_4 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    ((∀ (j : ℕ) (n : ℤ), ClassA 2 (YC M j n) ∧ ClassA 2 (EhatC M j n) ∧
        ∀ s : ℝ, 0 < s → s < 2 →
          YC M j n s = (Yhat M j n s : ℂ) ∧ EhatC M j n s = (Ehat M j n s : ℂ)) ∧
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M p j : ℂ))) (G μ)) ∧
        (∀ μ : ℝ, GSummable M p μ ∧ (Gfun M p μ : ℂ) = G μ) ∧ G 0 = 4 * π * (p.coeff 1 : ℂ)) ∧
      ((∀ B : TrigPoly, B.MeanZero → Differentiable ℂ (chiStokes B)) ∧
        ∀ k : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ k + 1 ∧
          (∀ t : ℝ, iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ)
            = P.eval (t : ℂ)) ∧
          P.coeff 1 = 4 * π * (Gterm M p k : ℂ)) ∧
      ((∀ n, 0 ≤ M.coeff n) → ∀ (j : ℕ) (n : ℤ) (s : ℝ), 0 ≤ s → s < 2 →
        0 ≤ Yhat M j n s ∧ 0 ≤ Ehat M j n s) ∧
      ∀ μ : ℝ, (∀ n, 0 ≤ μ * M.coeff n) → (∀ k, 0 ≤ p.coeff k) →
        (∀ j : ℕ, 0 ≤ μ ^ j * Gterm M p j) ∧ 4 * π * p.coeff 1 ≤ Gfun M p μ := by
  obtain ⟨G, hG, hsum, hreal, hG0, -⟩ := theorem_4_item_1_TSol E2_holds hM0 hM hp
  refine ⟨⟨fun j n => ⟨(theorem_4_item_1_analytic hM j n).1, (theorem_4_item_1_analytic hM j n).2,
      fun s h0 h2 => YC_EhatC_ofReal_all hM j n h0 h2⟩, G, hG, hsum, hreal, hG0⟩,
    ⟨fun B hB => chiStokes_entire E2_holds hB,
      fun k => theorem_4_item_2_chiStokes E2_holds hM0 hM hp k⟩,
    fun hpos j n s hs _ => ⟨Yhat_nonneg M hpos j n hs, Ehat_nonneg M hpos j n hs⟩,
    fun μ hμ hpk => ⟨fun j => ?_, Gfun_ge M p hμ hpk (hreal μ).1⟩⟩
  rw [← Gterm_smul]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hpk k) (Ehat_nonneg _ hμ _ _ zero_le_one)

/-- **Proposition 1.2, item (i)**: `G_{M, p_f}` is the restriction of an entire function to the real
axis, `G_{M, p_f}(0) = 4π p̂_f,1`, and if `A_f ≠ 0`, `p̂_f,1 ≠ 0`, then `A_f G_{M, p_f}(μ) ≠ 0` for
small `|μ|` and for all real `μ` outside a set without finite accumulation points. -/
theorem prop_1_2_i (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) :
    (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ μ : ℝ, (Gfun (dilate2 m) f.pf μ : ℂ) = G μ) ∧
      Gfun (dilate2 m) f.pf 0 = 4 * π * f.pf.coeff 1 ∧
      (f.Af ≠ 0 → f.pf.coeff 1 ≠ 0 →
        (∀ᶠ μ in 𝓝 (0 : ℝ), f.Af * Gfun (dilate2 m) f.pf μ ≠ 0) ∧
          ∀ μ₀ : ℝ, ∀ᶠ μ in 𝓝[≠] μ₀, f.Af * Gfun (dilate2 m) f.pf μ ≠ 0) := by
  obtain ⟨G, hG, -, hreal, hG0, -⟩ := theorem_4_item_1_TSol E2_holds (dilate2_meanZero hm)
    (dilate2_periodPi m) (Two.pf_oddHarmonics f)
  have h0 : Gfun (dilate2 m) f.pf 0 = 4 * π * f.pf.coeff 1 := by
    have h1 := (hreal 0).2
    rw [Complex.ofReal_zero, hG0] at h1
    exact_mod_cast h1
  have hcast : Tendsto (fun μ : ℝ => (μ : ℂ)) (𝓝 0) (𝓝 0) := by
    have := Complex.continuous_ofReal.tendsto (0 : ℝ)
    rwa [Complex.ofReal_zero] at this
  refine ⟨⟨G, hG, fun μ => (hreal μ).2⟩, h0, fun hA hp1 => ?_⟩
  have hG0' : G 0 ≠ 0 := by
    rw [hG0]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hp' : (f.pf.coeff 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1
    exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) hp'
  have key : ∀ μ : ℝ, G μ ≠ 0 → f.Af * Gfun (dilate2 m) f.pf μ ≠ 0 := by
    intro μ hμ
    refine mul_ne_zero hA fun h => hμ ?_
    rw [← (hreal μ).2, h, Complex.ofReal_zero]
  constructor
  · filter_upwards [hcast.eventually (hG.continuous.continuousAt.eventually_ne hG0')] with μ hμ
    exact key μ hμ
  · intro μ₀
    have han : AnalyticOnNhd ℂ G univ := fun z _ => hG.analyticAt z
    have h1 : ∀ᶠ z in 𝓝[≠] (μ₀ : ℂ), G z ≠ 0 := by
      by_contra hcon
      rw [Filter.not_eventually] at hcon
      simp only [not_not] at hcon
      have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (mem_univ (μ₀ : ℂ)) hcon
      exact hG0' (hzero (mem_univ 0))
    have h2 : Tendsto (fun μ : ℝ => (μ : ℂ)) (𝓝[≠] μ₀) (𝓝[≠] (μ₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto μ₀).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      exact fun h => hμ (Complex.ofReal_injective h)
    filter_upwards [h2.eventually h1] with μ hμ
    exact key μ hμ

/-- **Proposition 1.2, item (ii)**: if `μM̂_k ≥ 0` and `p̂_f,k ≥ 0` for all `k`, then
`G_{M, p_f}(μ) ≥ 4π p̂_f,1`. -/
theorem prop_1_2_ii (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {μ : ℝ}
    (hM : ∀ k, 0 ≤ μ * (dilate2 m).coeff k) (hp : ∀ k, 0 ≤ f.pf.coeff k) :
    4 * π * f.pf.coeff 1 ≤ Gfun (dilate2 m) f.pf μ :=
  ((theorem_4 (dilate2_meanZero hm) (dilate2_periodPi m) (Two.pf_oddHarmonics f)).2.2.2 μ hM hp).2

/-- **Proposition 2.1** with `P = 2` for the splitting determinant (2.5) of the equation
`q'' = [1 + μM(θ + t/h) + τf(α + ωt)] sin q`, `ω = (ν, 1/h)`: the trajectories of the unstable and
stable manifolds exist and are unique, the action integrals converge, and
`F = (-8 A_f G_{M, p_f}(μ) + o(1)) τ² L_h` uniformly in `μ ∈ [-R₀, R₀]`, `|ν| ≤ ν₀ h` and real `τ`,
`e^{-a/(2h)} ≤ |τ| ≤ h⁸` (`SplitAtDim`). For complex `τ` see `Dynamics.prop_2_1`. -/
theorem prop_2_1 {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ τ : ℝ, Real.exp (-(aSing / (2 * h))) ≤ |τ| → |τ| ≤ h ^ 8 →
        SplitAtDim (V21 M f μ τ) (ν, 1 / h) (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h)
          (ε * τ ^ 2 * Lh h) :=
  prop_2_1_splitDet hM0 hM f hR₀ hν₀ hε

/-- **Proposition 2.2** with `P = 2` for the splitting determinant (2.5) of the equation
`q'' = [1 + s cos α₁(t) + r cos α₂(t) + μ cos 4α₂(t)] sin q`: the trajectories of the unstable and
stable manifolds exist and are unique, the action integrals converge, and
`F = (8 G(μ) + o(1)) s r L_h` uniformly in `|ν| ≤ ν₀ h` and real `s ≠ 0`, `r`, `|s|, |r| ≤ h⁸`,
`|r| ≥ e^{-2a/h}` (`SplitAtDim`). For complex `s`, `r` see `Dynamics.prop_2_2`. -/
theorem prop_2_2 (μ : ℝ) {ν₀ ε : ℝ} (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℝ, s ≠ 0 →
      |s| ≤ h ^ 8 → |r| ≤ h ^ 8 → Real.exp (-(2 * aSing / h)) ≤ |r| →
        SplitAtDim (V22 μ s r) (ν, 1 / h)
          (8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ * s * r * Lh h) (ε * |s| * |r| * Lh h) :=
  prop_2_2_splitDet μ hν₀ hε

/-- **Proposition 3.1**, statement (E1). -/
theorem prop_3_1 : E1Statement := E1_holds

/-- **Proposition 3.2**, statement (E2). -/
theorem prop_3_2 : E2Statement := E2_holds

end Separatrix.Main
