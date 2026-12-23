# What is proved: the main definitions and statements

Lean checks the proofs. It does not check that a formal statement says what the paper says; this can
be judged only by a reader. This file collects the main statements and **all** definitions of the
project on which they depend. The principal definitions stand next to the statements, the auxiliary
ones are in Section 10. The list is complete: the program `scripts/Definitions.lean` finds every
definition that enters the statements. The Lean texts are copied from the sources without changes.
Proofs are omitted.

**Numbers.** Theorems 1–4, Definition 1.1, Proposition 1.2, Remark 1.3, Corollary 1.4 and the formulas
of Sections 1, 11 and 12 have the numbers of the paper. All other numbers, and the names of the Lean
theorems, follow an earlier, longer version of the paper; see `README.md`, "Numbering".

Conventions of Lean that are useful to remember:

- the sum of a divergent series (`∑'`) is zero by definition, and so is the integral of a function that
  is not integrable. Therefore convergence is always stated and proved separately (`GSummable`,
  `IntegrableOn`);
- `x / 0 = 0`;
- `deriv f x = 0` and `fderiv f x = 0` at the points where the derivative does not exist. Therefore
  differentiability is proved separately as well (`Differentiable`);
- `limUnder` is the limit if it exists and an arbitrary number otherwise. Therefore the existence of the
  limits is proved separately (`def_8_4`, `def_8_4_any`, `Main.lemma_8_2`);
- `∀ᶠ η in 𝓝[>] 0, P η` means "`P η` is true for all sufficiently small `η > 0`";
- `Icc a b` is the interval `[a, b]`, `Iic 0` the half-line `t ≤ 0`, `Ioi 0` the half-line `t > 0`.

## 1. Trigonometric polynomials, $A_f$, $p_f$, $M$

A real even trigonometric polynomial is given by its real Fourier coefficients. The number `deg` is any
upper bound of the degree.

```lean
structure TrigPoly where
  coeff : ℤ → ℝ
  deg : ℕ
  coeff_neg : ∀ n, coeff (-n) = coeff n
  coeff_eq_zero : ∀ n : ℤ, (deg : ℤ) < |n| → coeff n = 0
```

```lean
structure TrigPoly2 where
  coeff : ℤ × ℤ → ℝ
  deg : ℕ
  coeff_neg : ∀ k, coeff (-k) = coeff k
  coeff_eq_zero : ∀ k : ℤ × ℤ, (deg : ℤ) < |k.1| ∨ (deg : ℤ) < |k.2| → coeff k = 0
```

Conditions on the profiles: zero mean, period $\pi$, only odd harmonics.

```lean
/-- Zero mean: `c_0 = 0`. -/
def MeanZero (M : TrigPoly) : Prop := M.coeff 0 = 0

/-- Period `π`: only even harmonics. -/
def PeriodPi (M : TrigPoly) : Prop := ∀ n : ℤ, Odd n → M.coeff n = 0

/-- Only odd harmonics. -/
def OddHarmonics (p : TrigPoly) : Prop := ∀ k : ℤ, Even k → p.coeff k = 0
```

The values at real arguments:

```lean
def trigR (m : TrigPoly) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(m.deg : ℤ)) m.deg, m.coeff n * Real.cos (n * θ)
```

```lean
def trigR2 (f : TrigPoly2) (α : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    f.coeff (j, ℓ) * Real.cos (j * α.1 + ℓ * α.2)
```

Formula (1.6). Only the coefficients of `pf` are shown (the other fields are proofs of evenness and
finiteness). `f0` is the mean $\bar f_0$ of $f(0,\cdot)$:

```lean
def Af (f : TrigPoly2) : ℝ :=
  -∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (j : ℝ) ^ 2 * f.coeff (j, 0)
```

```lean
def pf (f : TrigPoly2) : TrigPoly where
  coeff ℓ := if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0
  deg := f.deg
```

```lean
def TrigPoly2.f0 (f : TrigPoly2) : ℝ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, 0)
```

$M(\theta)=m(2\theta)$, formula (1.5):

```lean
def dilate2 (m : TrigPoly) : TrigPoly where
  coeff n := if n % 2 = 0 then m.coeff (n / 2) else 0
  deg := 2 * m.deg
```

## 2. The Hamiltonian, the trajectories of the manifolds, the splitting

The perturbation $V(\alpha)=\varepsilon f(\alpha)+\varepsilon' m(2\alpha_2)$ and the frequencies
$`\omega=(\sqrt\eta\,\bar\omega_1,\bar\omega_2/\sqrt\eta)`$ of (1.1):

```lean
def Vpert (ε ε' : ℝ) (f : ℝ × ℝ → ℝ) (m : ℝ → ℝ) (α : ℝ × ℝ) : ℝ :=
  ε * f α + ε' * m (2 * α.2)
```

```lean
def omegaH (ω₁ ω₂ η : ℝ) : ℝ × ℝ := (√η * ω₁, ω₂ / √η)
```

The Hamiltonian (1.1) is written as `Ham`, and it is proved that the equations below are its Hamilton
equations (`Ham_equations`). The trajectory of $W^u$ with the angles $\alpha$ at the moment of the first
arrival at the section $\varphi=\pi$, and the trajectory of $W^s$:

```lean
structure IsWuTraj (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Iic 0)
  cont_I : ContinuousOn I (Iic 0)
  deriv_φ : ∀ t < 0, HasDerivAt φ (I t / J) t
  deriv_I : ∀ t < 0, HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = π
  first : ∀ t < 0, 0 < φ t ∧ φ t < π
  lim_φ : Tendsto φ atBot (𝓝 0)
  lim_I : Tendsto I atBot (𝓝 0)
```

```lean
structure IsWsTraj (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Ici 0)
  cont_I : ContinuousOn I (Ici 0)
  deriv_φ : ∀ t : ℝ, 0 < t → HasDerivAt φ (I t / J) t
  deriv_I : ∀ t : ℝ, 0 < t → HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = π
  last : ∀ t : ℝ, 0 < t → π < φ t ∧ φ t < 2 * π
  lim_φ : Tendsto φ atTop (𝓝 (2 * π))
  lim_I : Tendsto I atTop (𝓝 0)
```

The actions (1.3) and the splitting (1.4):

```lean
def actU (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ : ℝ → ℝ) : ℝ × ℝ :=
  (∫ t in Iic (0 : ℝ), fderiv ℝ V (α + t • ω) (1, 0) * (1 - Real.cos (φ t)),
    ∫ t in Iic (0 : ℝ), fderiv ℝ V (α + t • ω) (0, 1) * (1 - Real.cos (φ t)))
```

```lean
def actS (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ : ℝ → ℝ) : ℝ × ℝ :=
  (-∫ t in Ioi (0 : ℝ), fderiv ℝ V (α + t • ω) (1, 0) * (1 - Real.cos (φ t)),
    -∫ t in Ioi (0 : ℝ), fderiv ℝ V (α + t • ω) (0, 1) * (1 - Real.cos (φ t)))
```

```lean
def splitDet (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (φu φs : ℝ × ℝ → ℝ → ℝ) : ℝ :=
  LinearMap.det
    ((fderiv ℝ (fun α => actU V ω α (φu α) - actS V ω α (φs α)) 0 :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
```

## 3. Theorem 1, Remark 1.3 and Corollary 1.4

`SplitAt J g V ω D E` means that the trajectories exist and are unique, the integrals of the actions
converge, the difference of the actions is differentiable, and $|\Delta-D|\le E$.

```lean
/-- For the Hamiltonian system (1.1) with the perturbation `V` and the frequencies `ω`: for all
angles `α` there is exactly one trajectory of the unstable and exactly one trajectory of the stable
manifold with the angles `α` on the section `φ = π`, and the action integrals (1.3) along them
converge; for the families of these trajectories `A^u - A^s` is a differentiable function of `α`,
and the splitting (1.4) differs from `D` by at most `E`. -/
def SplitAt (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (D E : ℝ) : Prop :=
  (∀ α : ℝ × ℝ,
    (∃ φ I : ℝ → ℝ, IsWuTraj J g V ω α φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWuTraj J g V ω α φ' I' → ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Iic 0)) ∧
    ∃ φ I : ℝ → ℝ, IsWsTraj J g V ω α φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWsTraj J g V ω α φ' I' → ∀ t : ℝ, 0 ≤ t → φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Ioi 0)) ∧
  ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ, (∀ α, IsWuTraj J g V ω α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g V ω α (φs α) (Is α)) →
      Differentiable ℝ (fun α => actU V ω α (φu α) - actS V ω α (φs α)) ∧
        |splitDet V ω φu φs - D| ≤ E
```

`GraphClaim` says that near the section $\varphi=\pi$ the manifolds are graphs. There is $r>0$ such that
for $|\varphi_0-\pi|<r$ and all angles $\alpha$ exactly one trajectory of $W^u$ (with the first arrival)
passes through $\varphi=\varphi_0$, and at this point $I$ and $A$ are real-analytic functions of
$(\varphi_0,\alpha)$. The same holds for $W^s$.

```lean
/-- **A trajectory of the unstable manifold `W^u`** of the torus `{I = 0, φ = 0, A = 0}` of the
Hamiltonian system (1.1) that arrives at `φ = φ₀` for the first time at `t = 0`, with the angles `α`
at this moment. For `φ₀ = π` this is `IsWuTraj`. -/
structure IsWuTrajTo (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ₀ : ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Iic 0)
  cont_I : ContinuousOn I (Iic 0)
  deriv_φ : ∀ t < 0, HasDerivAt φ (I t / J) t
  deriv_I : ∀ t < 0, HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = φ₀
  first : ∀ t < 0, 0 < φ t ∧ φ t < φ₀
  lim_φ : Tendsto φ atBot (𝓝 0)
  lim_I : Tendsto I atBot (𝓝 0)

/-- **A trajectory of the stable manifold `W^s`** that passes through `φ = φ₀` for the last time at
`t = 0`, with the angles `α` at this moment. For `φ₀ = π` this is `IsWsTraj`. -/
structure IsWsTrajFrom (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω α : ℝ × ℝ) (φ₀ : ℝ) (φ I : ℝ → ℝ) : Prop where
  cont_φ : ContinuousOn φ (Ici 0)
  cont_I : ContinuousOn I (Ici 0)
  deriv_φ : ∀ t : ℝ, 0 < t → HasDerivAt φ (I t / J) t
  deriv_I : ∀ t : ℝ, 0 < t → HasDerivAt I ((J * g ^ 2 + V (α + t • ω)) * Real.sin (φ t)) t
  arrival : φ 0 = φ₀
  last : ∀ t : ℝ, 0 < t → φ₀ < φ t ∧ φ t < 2 * π
  lim_φ : Tendsto φ atTop (𝓝 (2 * π))
  lim_I : Tendsto I atTop (𝓝 0)

/-- **Near the section `φ = π` the manifold `W^u` is a graph**: there are real-analytic functions
`I^u(φ₀, α)`, `A^u(φ₀, α)` of `|φ₀ - π| < r`, `α ∈ ℝ²` such that for all these `φ₀`, `α` there is
exactly one trajectory of `W^u` that arrives at `φ = φ₀` for the first time at `t = 0` with the
angles `α`, the action integrals (1.3) along it converge, and its point at `t = 0` has
`I = I^u(φ₀, α)`, `A = A^u(φ₀, α)`. -/
def GraphU (J g r : ℝ) (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) : Prop :=
  ∃ (Iu : ℝ × ℝ × ℝ → ℝ) (Au : ℝ × ℝ × ℝ → ℝ × ℝ),
    AnalyticOnNhd ℝ Iu (Ioo (π - r) (π + r) ×ˢ univ) ∧
    AnalyticOnNhd ℝ Au (Ioo (π - r) (π + r) ×ˢ univ) ∧
    ∀ φ₀ ∈ Ioo (π - r) (π + r), ∀ α : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWuTrajTo J g V ω α φ₀ φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWuTrajTo J g V ω α φ₀ φ' I' → ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      (∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Iic 0)) ∧
      I 0 = Iu (φ₀, α) ∧ actU V ω α φ = Au (φ₀, α)

/-- **Near the section `φ = π` the manifold `W^s` is a graph**: the same with the trajectories of
`W^s` that pass through `φ = φ₀` for the last time at `t = 0`. -/
def GraphS (J g r : ℝ) (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) : Prop :=
  ∃ (Is : ℝ × ℝ × ℝ → ℝ) (As : ℝ × ℝ × ℝ → ℝ × ℝ),
    AnalyticOnNhd ℝ Is (Ioo (π - r) (π + r) ×ˢ univ) ∧
    AnalyticOnNhd ℝ As (Ioo (π - r) (π + r) ×ˢ univ) ∧
    ∀ φ₀ ∈ Ioo (π - r) (π + r), ∀ α : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWsTrajFrom J g V ω α φ₀ φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWsTrajFrom J g V ω α φ₀ φ' I' →
        ∀ t : ℝ, 0 ≤ t → φ' t = φ t ∧ I' t = I t) ∧
      (∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Ioi 0)) ∧
      I 0 = Is (φ₀, α) ∧ actS V ω α φ = As (φ₀, α)

/-- **The manifolds near the section are graphs** (Theorem 1): there is `r > 0` such that for small
`η` and `|ε'| ≤ K` the parts of `W^u` and `W^s` near the section, `|φ - π| < r`, are the graphs
`I = I^{u,s}(φ, α)`, `A = A^{u,s}(φ, α)` of real-analytic functions (`GraphU`, `GraphS`). As in the
parametrization of the manifolds before (1.3), these parts are formed by the first arrivals at a
value of `φ` (for `W^s`: by the last passages). Later returns are not considered. -/
def GraphClaim (f : TrigPoly2) (m : TrigPoly) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
    GraphU J g r (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) ∧
      GraphS J g r (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
```

**Theorem 1**: formula (1.7) for every $c>0$, with $g_\varepsilon$ (`gEff`) in the exponent, uniformly in
$|\varepsilon'|\le K$.

```lean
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
```

```lean
theorem theorem_1_all : Theorem1AllStatement
```

The conditions $\bar\omega_1\ne0$ and "the mean of $f$ is zero" are not used, so they are absent from the
statement.

**Remark 1.3**: the same not only for powers of $\eta$, but for all real $\varepsilon$ with
$e^{-\pi/(4h)}\le|\varepsilon|/(Jg^2)\le\rho$, $h=g\sqrt\eta/|\bar\omega_2|$. The number $\rho$ depends on the
accuracy $\delta$, but not on $\eta$:

```lean
theorem remark_1_3_all (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) → |ε| / (J * g ^ 2) ≤ ρ →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η)))))
```

**Corollary 1.4** compares this with the same formula in which $g_\varepsilon$ is replaced by $g$.
`TrajClaim` says that the trajectories exist and are unique and the integrals (1.3) converge, `SplitClaim`
is the formula with $g$ in the exponent, and `Theorem1Statement c₀` is the whole statement for $c>c_0$.

```lean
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
```

```lean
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
```

```lean
def Theorem1Statement (c₀ : ℝ) : Prop :=
  ∀ (f : TrigPoly2) (m : TrigPoly), m.MeanZero → ∀ J g ω₁ ω₂ c K : ℝ, 0 < J → 0 < g → ω₂ ≠ 0 →
    c₀ < c → 0 < K → (∀ μ : ℝ, GSummable (dilate2 m) f.pf μ) ∧ TrajClaim f m J g ω₁ ω₂ c K ∧
      GraphClaim f m J g ω₁ ω₂ c K ∧ SplitClaim f m J g ω₁ ω₂ c K
```

Item (i), $c>\tfrac12$:

```lean
theorem theorem_1_sharp : Theorem1Statement (1 / 2)
```

Item (ii), $c=\tfrac12$: the factor $\exp[\pi|\bar\omega_2|\bar f_0/(4Jg^3)]$ appears.

```lean
theorem asymptotics_half_all (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      SplitAt J g (Vpert (η ^ (1 / 2 : ℝ)) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
        (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
          * Real.exp (π * |ω₂| * f.f0 / (4 * J * g ^ 3))
          * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
        (δ * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
```

Item (iii), $0<c<\tfrac12$: the ratio of $\Delta$ to the main term with $g$ in the exponent tends to zero if
$\bar f_0<0$, and to infinity if $\bar f_0>0$ and the coefficient is not zero.

```lean
theorem splitting_small_of_lt_half (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hc2 : c < 1 / 2)
    (hK : 0 < K) (hf0 : f.f0 < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      SplitAt J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) 0
        (δ * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
```

```lean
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
        ≤ |splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs|
```

## 4. Definition 1.1 and the function $G_{M,p}$

`evens B` are the even integers of absolute value at most `B`. The terms with $|n_1|>j\deg M$ are zero
(`Yhat_eq_zero_of_deg_lt`), so nothing is lost in the finite sum.

```lean
/-- The convolution `(a * b)(s) = ∫₀ˢ a(t) b(s - t) dt`. -/
def conv (a b : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, a t * b (s - t)

/-- The even integers `n` with `|n| ≤ B`. -/
def evens (B : ℕ) : Finset ℤ := (Finset.Icc (-(B : ℤ)) B).filter Even

mutual

/-- `Ŷ^{[n]}_{(j)}(s)`: formula (1.8) for `j = 1`, formula (1.9) for `j ≥ 2`, and `0` for
`j = 0`. -/
def Yhat (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℝ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then (if n = 0 then 0 else (n : ℝ) ^ 2 * M.coeff n / ((n : ℝ) - s) ^ 4)
  else 1 / ((n : ℝ) - s) ^ 4 * ∫ t in (0 : ℝ)..s, ((n : ℝ) - t) ^ 2 * Qhat M j n t
termination_by (j, 1)
decreasing_by exact Prod.Lex.right _ Nat.zero_lt_one

/-- `Q̂^{[n]}_{(j)}(t)`, formula (1.10). The sum runs over `j₁ + j₂ = j` with `j₁, j₂ ≥ 1`, and over
even `n₁`, `n₂ = n - n₁` with `|n₁| ≤ j d`. (`attach` only records that `0 < j₁ < j`.) -/
def Qhat (M : TrigPoly) (j : ℕ) (n : ℤ) (t : ℝ) : ℝ :=
  1 / 2 * ∑ j₁ ∈ (Finset.Ioo 0 j).attach, ∑ n₁ ∈ evens (j * M.deg),
    ∫ u in (0 : ℝ)..t, (((n₁ : ℝ) - u) - (((n - n₁ : ℤ) : ℝ) - t + u)) ^ 2
      * Yhat M j₁ n₁ u * Yhat M (j - j₁) (n - n₁) (t - u)
termination_by (j, 0)
decreasing_by
  all_goals
    have h := Finset.mem_Ioo.mp j₁.property
    exact Prod.Lex.left _ _ (by omega)

end

/-- `(Ŷ^{*r})^{[n]}_{(j)}` for `r ≥ 1`: the coefficient of `z^j e^{inθ}` in the `r`-th power of the
series `Ŷ = Σ_j z^j Σ_n Ŷ^{[n]}_{(j)} e^{inθ}`, the product being the convolution in `s`. -/
def Ypow (M : TrigPoly) : ℕ → ℕ → ℤ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, j, n, s => Yhat M j n s
  | r + 2, j, n, s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ evens (j * M.deg),
      conv (Yhat M j₁ n₁) (Ypow M (r + 1) (j - j₁) (n - n₁)) s

/-- `Ê^{[n]}_{(j)}(s)`, formula (1.11): `Ê^{[0]}_{(0)}(s) = s`, `Ê^{[n]}_{(0)} = 0` for `n ≠ 0`, and
for `j ≥ 1` the sum over `r = 1, …, j` of `(s^{r+1}/r!) * (Ŷ^{*r})^{[n]}_{(j)}`. -/
def Ehat (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℝ) : ℝ :=
  if j = 0 then (if n = 0 then s else 0)
  else ∑ r ∈ Finset.Icc 1 j, conv (fun t => t ^ (r + 1) / r.factorial) (Ypow M r j n) s

/-- The coefficient `Σ_k p̂_k Ê^{[1-k]}_{(j)}(1)` of `4π μ^j` in the series (1.12). -/
def Gterm (M p : TrigPoly) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, p.coeff k * Ehat M j (1 - k) 1

/-- The series (1.12) converges at `μ`. -/
def GSummable (M p : TrigPoly) (μ : ℝ) : Prop := Summable fun j : ℕ => μ ^ j * Gterm M p j

/-- `G_{M,p}(μ) = 4π Σ_{j ≥ 0} μ^j Σ_k p̂_k Ê^{[1-k]}_{(j)}(1)`, formula (1.12), for real `μ`.
Lean's `tsum` of a divergent series is `0`, so statements about `Gfun` prove or assume
convergence (`GSummable`). -/
def Gfun (M p : TrigPoly) (μ : ℝ) : ℝ := 4 * π * ∑' j : ℕ, μ ^ j * Gterm M p j
```

## 5. Theorems 2, 3, 4 and Proposition 1.2

`fEx` is the polynomial $\cos\alpha_1+\cos\alpha_2$ and `TrigPoly.cos n` is $\cos n\theta$ (Section 10). For
this $f$ the mean $\bar f_0$ equals one, so $g_\varepsilon^2=g^2+\varepsilon/J$. `ExampleAllClaim` contains the
graphs, formula (1.14) and the inequality $\Delta>0$ for small $\eta$.

**The asymptotics of Theorems 2 and 3**, for every $c>0$:

```lean
/-- **The splitting for `f = cos α₁ + cos α₂`, `ε = η^c`**: near the section the manifolds are
graphs, the trajectories exist and are unique, and
`Δ(η^c, ε', η) = (8|ω̄₂|/g³) G(μ) η^{2c-1/2} exp[-π|ω̄₂|/(2g_ε√η)] (1 + o(1))`, `g_ε² = g² + η^c/J`,
uniformly in `|ε'| ≤ K`, `μ = ε'/(Jg²)`; moreover `Δ > 0` for small `η`. -/
def ExampleAllClaim (m : TrigPoly) (G : ℝ → ℝ) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  GraphClaim fEx m J g ω₁ ω₂ c K ∧
  (∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
    SplitAt J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η)
      (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * (η ^ (2 * c - 1 / 2)
        * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η)))))
      (δ * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * (η ^ (2 * c - 1 / 2)
        * Real.exp (-(π * |ω₂| / (2 * √(g ^ 2 + η ^ c / J) * √η))))))) ∧
  ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
      (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
      (φs α) (Is α)) →
    0 < splitDet (Vpert (η ^ c) ε' (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
```

```lean
theorem theorem_2_all {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0)
    (hc : 0 < c) (hK : 0 < K) :
    ExampleAllClaim (TrigPoly.cos 2) (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) J g ω₁ ω₂ c K
```

```lean
theorem theorem_3_all {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0)
    (hc : 0 < c) (hK : 0 < K) :
    ExampleAllClaim (TrigPoly.cos 1) GB J g ω₁ ω₂ c K
```

**The functions $G$ and $G_B$ of Theorems 2 and 3**: formula (1.15) with the value of $T_1$, formula (1.16) and
the bounds (1.17). These two theorems also contain the asymptotics for $c>4$ with $g$ in the exponent, in
the form `RelClaim`: the difference $A^u-A^s$ is differentiable, $|\Delta/\text{main term}-1|\le\delta$, and
$\Delta>0$ for small $\eta$.

```lean
def RelClaim (f : TrigPoly2) (m : TrigPoly) (G : ℝ → ℝ) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α) (Is α)) →
    Differentiable ℝ (fun α =>
      actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)) ∧
    |splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
        - 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
          * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
      ≤ ε * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
          * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η)))))) ∧
  ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α) (Is α)) →
    0 < splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
```

```lean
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
      RelClaim fEx (TrigPoly.cos 2) (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) J g ω₁ ω₂ c K
```

```lean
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
      RelClaim fEx (TrigPoly.cos 1) GB J g ω₁ ω₂ c K
```

`Tex j` are the numbers $T_j=\hat E^{[0]}_{(2j)}(1)$ for $M=\cos4\theta$.

**Theorem 4.** `ClassA N f` means that `f` is analytic in $`\Omega_N=\mathbb C\setminus\{s\in\mathbb R:|s|\ge N\}`$ and
polynomially bounded on the sets $\Sigma_\delta$; `YC`, `EhatC` are the functions of Definition 1.1 for
complex `s` (Section 10). Theorem 4 says that on $(0,2)$ they coincide with `Yhat`, `Ehat`. `chiStokes` is
the first Stokes constant (Section 6) and `M.line p t` is $M+tp$.

```lean
/-- `Ω_N = ℂ ∖ {s ∈ ℝ : |s| ≥ N}`. -/
def Omega (N : ℝ) : Set ℂ := {s | s.im = 0 → |s.re| < N}

/-- `Σ_δ = {s : δ ≤ |arg s| ≤ π - δ} ∪ {s : |s| ≤ N/2}`. -/
def Sigma (N δ : ℝ) : Set ℂ :=
  {s | δ ≤ |arg s| ∧ |arg s| ≤ π - δ} ∪ closedBall 0 (N / 2)

/-- **The class `𝔸_N`**: functions holomorphic in `Ω_N` and polynomially bounded on each `Σ_δ`,
that is, `|f(s)| ≤ C_δ (1 + |s|)^{K_δ}` on `Σ_δ`. -/
structure ClassA (N : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (Omega N)
  bound : ∀ δ > 0, ∃ C : ℝ, ∃ K : ℕ, ∀ s ∈ Sigma N δ, ‖f s‖ ≤ C * (1 + ‖s‖) ^ K
```

```lean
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
        (∀ j : ℕ, 0 ≤ μ ^ j * Gterm M p j) ∧ 4 * π * p.coeff 1 ≤ Gfun M p μ
```

Item (2) of Theorem 4 in full. For every $d$ there is an entire function $X$ on $\mathbb C^d$ with
$X(z\hat g_1,\dots,z\hat g_d)=\chi[zg]$ for all real even polynomials $g$ with zero mean and degree at most
$d$ and all complex $z$. If the degrees of $M$ and $p$ are at most $d$, then its derivative at the point
$\mu\hat M$ in the direction $\hat p$ is the sum of the series for $G_{M,p}(\mu)$, for all complex $\mu$.

```lean
theorem chi_entire (d : ℕ) :
    ∃ X : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ X univ ∧
      (∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
        X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) ∧
      ∀ M p : TrigPoly, M.MeanZero → M.PeriodPi → p.OddHarmonics →
        (∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0) → (∀ n : ℤ, (d : ℤ) < |n| → p.coeff n = 0) →
        ∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M p j : ℂ)))
          (fderiv ℂ X (fun j => μ * (M.coeff (j + 1) : ℂ)) fun j => (p.coeff (j + 1) : ℂ))
```

**Proposition 1.2**:

```lean
theorem prop_1_2_i (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) :
    (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ μ : ℝ, (Gfun (dilate2 m) f.pf μ : ℂ) = G μ) ∧
      Gfun (dilate2 m) f.pf 0 = 4 * π * f.pf.coeff 1 ∧
      (f.Af ≠ 0 → f.pf.coeff 1 ≠ 0 →
        (∀ᶠ μ in 𝓝 (0 : ℝ), f.Af * Gfun (dilate2 m) f.pf μ ≠ 0) ∧
          ∀ μ₀ : ℝ, ∀ᶠ μ in 𝓝[≠] μ₀, f.Af * Gfun (dilate2 m) f.pf μ ≠ 0)
```

```lean
theorem prop_1_2_ii (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {μ : ℝ}
    (hM : ∀ k, 0 ≤ μ * (dilate2 m).coeff k) (hp : ∀ k, 0 ≤ f.pf.coeff k) :
    4 * π * f.pf.coeff 1 ≤ Gfun (dilate2 m) f.pf μ
```

```lean
theorem prop_1_2_iii :
    (∀ f : TrigPoly2, (∀ j : ℤ, j ≠ 0 → f.coeff (j, 0) = 0) → f.Af = 0) ∧
      (∀ α : ℝ × ℝ, trigR2 f3 α = Real.cos α.1 + Real.cos (3 * α.2)) ∧
      (∀ θ : ℝ, trigR (TrigPoly.cos 4) θ = Real.cos (4 * θ)) ∧
      ∀ μ : ℝ, Gfun (dilate2 (TrigPoly.cos 4)) f3.pf μ = 0
```

## 6. The periodic problem and the Stokes constant

The number $a=\pi/2$, the function $\psi_0=2/\cosh u$, the strip $|\operatorname{Im}\theta|<\sigma$, the domains
$D^{\rm loc}$, $D^{\rm out}$, the Hamilton–Jacobi equation, the function $E^u$ and the sector $S^u$:

```lean
/-- `a = π/2`: the singularities of the separatrix are at `u = ±ia`. -/
def aSing : ℝ := π / 2

/-- `ψ₀(u) = 2/cosh u` (formula (3.1)). -/
def psi0 (u : ℂ) : ℂ := 2 / Complex.cosh u

/-- The strip `𝕋_σ = {θ : |Im θ| < σ}`. -/
def strip (σ : ℝ) : Set ℂ := {θ | |θ.im| < σ}

/-- `D^loc = {Re u < -ϱ₁}` (formula (3.8)). -/
def Dloc (ϱ₁ : ℝ) : Set ℂ := {u | u.re < -ϱ₁}

/-- `D^out = {|Im u| < a - κ₁h - Re u, Re u > -ϱ₂}` (formula (3.8)). -/
def Dout (ϱ₂ κ₁ h : ℝ) : Set ℂ := {u | |u.im| < aSing - κ₁ * h - u.re ∧ -ϱ₂ < u.re}

/-- A trigonometric polynomial at a complex point, `M(θ) = Σ_{|n| ≤ deg} M_n e^{inθ}`. -/
def _root_.Separatrix.Borel.TrigPoly.evalC (M : TrigPoly) (θ : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg, (M.coeff n : ℂ) * cexp (n * θ * I)

/-- **The Hamilton–Jacobi equation (3.5)** of the periodic problem with profile `zg` at
`(u, θ, z)`: `(1/h) ∂_θT + (∂_uT)²/(2ψ₀²) - (1 + z g(θ)) ψ₀²/2 = 0`. -/
def HJ (g : TrigPoly) (h : ℝ) (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) : Prop :=
  (1 / h) * deriv (fun θ' => T u θ' z) θ + deriv (fun u' => T u' θ z) u ^ 2 / (2 * psi0 u ^ 2)
    - (1 + z * g.evalC θ) * psi0 u ^ 2 / 2 = 0

/-- The function `E` of (3.6): `∂_u T = ψ₀² (1 + E)`. -/
def Eu (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) : ℂ :=
  deriv (fun u' => T u' θ z) u / psi0 u ^ 2 - 1

/-- The sector `S^u` of (E2) in the `ζ`-plane,
`{Im ζ < -tan β₂ Re ζ - κ, Im ζ < -tan β₀ Re ζ - κ}`. -/
def sectorU (κ β₀ β₂ : ℝ) : Set ℂ :=
  {ζ | ζ.im < -Real.tan β₂ * ζ.re - κ ∧ ζ.im < -Real.tan β₀ * ζ.re - κ}
```

Statement (E1): the solution $T^u$ of the Hamilton–Jacobi equation for the profile $zg$ exists, is analytic and
satisfies the estimates collected in `E1Sol`. Statement (E2): the limit of $h^2\partial_uT^u$ in the inner
variable $u=ia+h\zeta$ exists. (Propositions 3.1 and 3.2 of the long version.)

```lean
structure E1Sol (g : TrigPoly) (R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ) (T : ℂ → ℂ → ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
    ((Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1))
  periodic : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1),
    T u (θ + 2 * π) z = T u θ z
  hj : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) (R₀ + 1), HJ g h T u θ z
  bound_loc : ∀ u ∈ Dloc ϱ₁, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
    ‖Eu T u θ z‖ ≤ C_E * ‖z‖ * h
  bound_out : ∀ u ∈ Dout ϱ₂ κ₁ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
    ‖Eu T u θ z‖ ≤ C_E * ‖z‖ * h * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3
```

```lean
def E1Statement : Prop :=
  ∀ R₀ : ℝ, 0 < R₀ → ∀ g : TrigPoly, g.MeanZero →
    ∃ σ ϱ₁ : ℝ, 0 < σ ∧ 0 < ϱ₁ ∧ ∀ ϱ₂ : ℝ, ϱ₁ < ϱ₂ →
      ∃ κ₁ h₁ C_E : ℝ, 0 < κ₁ ∧ 0 < h₁ ∧ 0 < C_E ∧
        ∀ h : ℝ, 0 < h → h < h₁ → ∃ T : ℂ → ℂ → ℂ → ℂ, E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T
```

```lean
def E2Statement : Prop :=
  ∀ (R₀ : ℝ) (g : TrigPoly) (σ ϱ₁ ϱ₂ κ₁ C_E h₁ : ℝ) (T : ℝ → ℂ → ℂ → ℂ → ℂ),
    0 < R₀ → g.MeanZero → 0 < ϱ₁ → ϱ₁ < ϱ₂ → 0 < κ₁ → 0 < h₁ →
    (∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (T h)) →
    ∀ β₀ β₂ : ℝ, 0 < β₀ → β₀ < π / 4 → π / 4 < β₂ → β₂ < π / 2 →
      ∃ κ₆ : ℝ, κ₁ ≤ κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ₆ β₀ β₂,
        ∃ L : ℂ, Tendsto
          (fun h : ℝ => (h : ℂ) ^ 2 * deriv (fun u => T h u θ z) (I * aSing + h * ζ))
          (𝓝[>] 0) (𝓝 L)
```

Both are proved:

```lean
theorem prop_3_1 : E1Statement
```

```lean
theorem prop_3_2 : E2Statement
```

The first Stokes constant is defined through the limit `Jlim` for the solution `TSol` constructed in the project
(Section 10). `DS` is the function $\mathcal D=T^u-T^s$, `partU` the derivative in $u$, `fcoeff F k` a Fourier
coefficient, `Uh` is $U_h=-\partial_\theta^2\mathcal D(0,0)/(2L_h)$ and `Lh` is $L_h=h^{-1}e^{-a/h}$.

```lean
/-- `𝒟(u, θ) = T(u, θ) + T(-u, -θ) = T^u - T^s`. -/
def DS (g : TrigPoly) (h : ℝ) (z : ℂ) (p : ℂ × ℂ) : ℂ :=
  TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z

/-- `∂_u T(u, θ)` for `T : ℂ × ℂ → ℂ`. -/
def partU (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := fderiv ℂ G x ((1 : ℂ), (0 : ℂ))

/-- `∂_θ T(u, θ)` for `T : ℂ × ℂ → ℂ`. -/
def partTh (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := fderiv ℂ G x ((0 : ℂ), (1 : ℂ))

/-- The Fourier coefficient `c_k(F) = (2π)^{-1} ∫_0^{2π} F(x) e^{-ikx} dx`. -/
def fcoeff (F : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ x : ℝ in (0)..(2 * π), F x * cexp (-(I * k * x))

/-- `L_h = h^{-1} e^{-a/h}` (formula (2.8)). -/
def Lh (h : ℝ) : ℝ := h⁻¹ * Real.exp (-(aSing / h))

/-- **The normalized fast entry** `U_h(zg) = -∂²_θ 𝒟(0, 0)/(2 L_h)`, `L_h = h^{-1} e^{-a/h}`
(formula (8.7)). -/
def Uh (g : TrigPoly) (h : ℝ) (z : ℂ) : ℂ :=
  -deriv (fun θ => partTh (DS g h z) (0, θ)) 0 / (2 * (Lh h : ℂ))

/-- **The function `𝓙(x, θ; z) = lim_{h → 0} h² ∂_u 𝒟(i(a - xh), θ; z)`** (formula (8.6)). -/
def Jlim (g : TrigPoly) (x : ℝ) (θ z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun h : ℝ =>
    (h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)

/-- **The first Stokes constant** `χ[zg] = lim_{x → +∞} i e^x 𝓙^{[1]}(x; z)` (formula (8.8)). -/
def chiStokes (g : TrigPoly) (z : ℂ) : ℂ :=
  limUnder atTop fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1
```

```lean
theorem def_8_4 {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) :
    Tendsto (fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1) atTop
        (𝓝 (chiStokes g z)) ∧
      Tendsto (fun h : ℝ => Uh g h z) (𝓝[>] 0) (𝓝 (chiStokes g z))
```

The choice of the solution does not matter: every family of solutions with the properties of (E1), with any
constants, gives the same number. For small $h$ these properties determine the function $E^u$ uniquely
(`Eu_unique`).

```lean
/-- `𝒟(u, θ) = T(u, θ; z) + T(-u, -θ; z)`, the difference `T^u - T^s` for a solution `T = T^u` of
(E1). -/
def symD (T : ℂ → ℂ → ℂ → ℂ) (z : ℂ) (p : ℂ × ℂ) : ℂ := T p.1 p.2 z + T (-p.1) (-p.2) z
```

```lean
theorem def_8_4_any {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h₁ : ℝ} (hR₀ : 0 < R₀)
    (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκ₁ : 0 < κ₁) (hh₁ : 0 < h₁)
    {T : ℝ → ℂ → ℂ → ℂ → ℂ}
    (hT : ∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (T h)) {z : ℂ} (hz : ‖z‖ < R₀) :
    ∃ (κ₆ : ℝ) (J : ℝ → ℂ → ℂ), 0 < κ₆ ∧
      (∀ x : ℝ, κ₆ < x → ∀ θ ∈ strip σ, Tendsto (fun h : ℝ => (h : ℂ) ^ 2
        * partU (symD (T h) z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) (𝓝[>] 0) (𝓝 (J x θ))) ∧
      Tendsto (fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (J x) 1) atTop (𝓝 (chiStokes g z))
```

## 7. The dimensionless problem

The equation $q''=[1+V(\alpha+\omega t)]\sin q$, $\omega=(\nu,1/h)$. `SplitAtDim V ω D E` means that the
trajectories of both manifolds with any angles on the section $q=\pi$ exist and are unique, the integrals of
the actions converge, the difference of the actions is differentiable, and the splitting determinant differs
from `D` by at most `E`.

```lean
/-- **A trajectory of the unstable manifold of `q = p = 0`, parametrized by the first arrival at
`q = π`**: a solution of `q' = p`, `p' = k(t) sin q` for `t ≤ 0` (continuous up to `t = 0`) with
`(q, p) → (0, 0)` as `t → -∞`, `q(0) = π` and `0 < q(t) < π` for `t < 0`. -/
structure IsUnstableTraj (k : ℝ → ℝ) (q p : ℝ → ℝ) : Prop where
  cont_q : ContinuousOn q (Iic 0)
  cont_p : ContinuousOn p (Iic 0)
  deriv_q : ∀ t < 0, HasDerivAt q (p t) t
  deriv_p : ∀ t < 0, HasDerivAt p (k t * Real.sin (q t)) t
  at_zero : q 0 = π
  first : ∀ t < 0, 0 < q t ∧ q t < π
  lim_q : Tendsto q atBot (𝓝 0)
  lim_p : Tendsto p atBot (𝓝 0)

/-- **A trajectory of the stable manifold of the torus** with `q = π` at `t = 0`: a solution of
`q' = p`, `p' = k(t) sin q` for `t ≥ 0` with `(q, p) → (2π, 0)` as `t → +∞`, `q(0) = π` and
`π < q(t) < 2π` for `t > 0`. -/
structure IsStableTraj (k : ℝ → ℝ) (q p : ℝ → ℝ) : Prop where
  cont_q : ContinuousOn q (Ici 0)
  cont_p : ContinuousOn p (Ici 0)
  deriv_q : ∀ t : ℝ, 0 < t → HasDerivAt q (p t) t
  deriv_p : ∀ t : ℝ, 0 < t → HasDerivAt p (k t * Real.sin (q t)) t
  at_zero : q 0 = π
  last : ∀ t : ℝ, 0 < t → π < q t ∧ q t < 2 * π
  lim_q : Tendsto q atTop (𝓝 (2 * π))
  lim_p : Tendsto p atTop (𝓝 0)

/-- **The splitting of the dimensionless problem** `q'' = [1 + V(α + ωt)] sin q`: for all angles
there is exactly one trajectory of the unstable and exactly one trajectory of the stable manifold
with these angles on the section `q = π`, the action integrals (2.4) along them converge, the
difference `A^u - A^s` is a differentiable function of the angles, and the splitting determinant
(2.5) differs from `D` by at most `E`. -/
def SplitAtDim (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (D E : ℝ) : Prop :=
  (∀ a : ℝ × ℝ,
    (∃ q p : ℝ → ℝ, IsUnstableTraj (fun t => 1 + V (a + t • ω)) q p ∧
      (∀ q' p' : ℝ → ℝ, IsUnstableTraj (fun t => 1 + V (a + t • ω)) q' p' →
        ∀ t ≤ 0, q' t = q t ∧ p' t = p t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Iic 0)) ∧
    ∃ q p : ℝ → ℝ, IsStableTraj (fun t => 1 + V (a + t • ω)) q p ∧
      (∀ q' p' : ℝ → ℝ, IsStableTraj (fun t => 1 + V (a + t • ω)) q' p' →
        ∀ t : ℝ, 0 ≤ t → q' t = q t ∧ p' t = p t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (a + t • ω) w * (1 - Real.cos (q t))) (Ioi 0)) ∧
  ∀ qu pu qs ps : ℝ × ℝ → ℝ → ℝ,
    (∀ a, IsUnstableTraj (fun t => 1 + V (a + t • ω)) (qu a) (pu a)) →
    (∀ a, IsStableTraj (fun t => 1 + V (a + t • ω)) (qs a) (ps a)) →
      Differentiable ℝ (fun a => actU V ω a (qu a) - actS V ω a (qs a)) ∧
        |splitDet V ω qu qs - D| ≤ E

/-- `V = μM(θ) + τf(x, θ)`, so that `K = 1 + V` in equation (2.2). -/
def V21 (M : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) (β : ℝ × ℝ) : ℝ :=
  μ * trigR M β.2 + τ * trigR2 f β

/-- The potential `s cos α₁ + r cos α₂ + μ cos 4α₂`. -/
def V22 (μ s r : ℝ) (α : ℝ × ℝ) : ℝ :=
  s * Real.cos α.1 + r * Real.cos α.2 + μ * Real.cos (4 * α.2)
```

Proposition 2.1 for real $\tau$ with $e^{-a/(2h)}\le|\tau|\le s_0$, where $s_0$ does not depend on $h$, if
$\bar f_0=0$. (The paper has complex $\tau$ and the lower bound $e^{-2a/(3h)}$.)

```lean
theorem prop_2_1_slow {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    (hf0 : f.f0 = 0) {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ s₀ : ℝ, 0 < h₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ,
      |ν| ≤ ν₀ * h → ∀ τ : ℝ, Real.exp (-(aSing / (2 * h))) ≤ |τ| → |τ| ≤ s₀ →
        SplitAtDim (V21 M f μ τ) (ν, 1 / h) (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h)
          (ε * τ ^ 2 * Lh h)
```

Propositions 2.1 and 2.2 of the long version, for amplitudes bounded by a power of $h$:

```lean
theorem prop_2_1 {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ τ : ℝ, Real.exp (-(aSing / (2 * h))) ≤ |τ| → |τ| ≤ h ^ 8 →
        SplitAtDim (V21 M f μ τ) (ν, 1 / h) (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h)
          (ε * τ ^ 2 * Lh h)
```

```lean
theorem prop_2_2 (μ : ℝ) {ν₀ ε : ℝ} (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℝ, s ≠ 0 →
      |s| ≤ h ^ 8 → |r| ≤ h ^ 8 → Real.exp (-(2 * aSing / h)) ≤ |r| →
        SplitAtDim (V22 μ s r) (ν, 1 / h)
          (8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ * s * r * Lh h) (ε * |s| * |r| * Lh h)
```

For complex amplitudes the determinant is that of the matrix of the second derivatives of
$\mathcal D(0,\alpha)=T(0,\alpha)+T(0,-\alpha)$, where $T$ is the solution of the Hamilton–Jacobi equation with two
angles. In Lean this is `(hessM (Two.Dsym (Two.TF …) 0) 0).det` and `F22` (Section 10). For real amplitudes it
is the splitting determinant (`Two.SmallSol.splitDet_eq`).

```lean
/-- **The conclusion of Proposition 2.1** (formulas (2.9), (2.10)) for a function `F(h, μ, ν, τ)`:
for all `R₀, ν₀ > 0` and `ε > 0` there is `h₀ > 0` such that for `0 < h < h₀`, `μ ∈ [-R₀, R₀]`,
`|ν| ≤ ν₀ h` and complex `τ` with `e^{-a/(2h)} ≤ |τ| ≤ h^{3P+2}`,
`|F - (-8 A G(μ)) τ² L_h| ≤ ε |τ|² L_h`. -/
def Prop21Concl (F : ℝ → ℝ → ℝ → ℂ → ℂ) (A : ℝ) (G : ℝ → ℂ) (P : ℕ) : Prop :=
  ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ,
      Real.exp (-(aSing / (2 * h))) ≤ ‖τ‖ → ‖τ‖ ≤ h ^ (3 * P + 2) →
        ‖F h μ ν τ - (-8 * A * G μ) * τ ^ 2 * Lh h‖ ≤ ε * ‖τ‖ ^ 2 * Lh h
```

```lean
theorem prop_2_1 {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    Prop21Concl
      (fun h μ ν τ => (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ)) 2
```

```lean
/-- **The conclusion (2.11)–(2.12) of Proposition 2.2** for a function `F(h, ν, s, r)` (fixed `μ`)
and `G = G(μ)`: for `ν₀ > 0` and `ε > 0` there is `h₀ > 0` such that for `0 < h < h₀`, `|ν| ≤ ν₀ h`
and complex `s ≠ 0`, `r` with `|s|, |r| ≤ h^{3P+2}`, `|r| ≥ e^{-2a/h}`,
`|F - 8 G s r L_h| ≤ ε |s| |r| L_h`. -/
def Prop22Concl (F : ℝ → ℝ → ℂ → ℂ → ℂ) (G : ℂ) (P : ℕ) : Prop :=
  ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℂ, s ≠ 0 →
      ‖s‖ ≤ h ^ (3 * P + 2) → ‖r‖ ≤ h ^ (3 * P + 2) → Real.exp (-(2 * aSing / h)) ≤ ‖r‖ →
        ‖F h ν s r - 8 * G * s * r * Lh h‖ ≤ ε * ‖s‖ * ‖r‖ * Lh h
```

```lean
theorem prop_2_2 (μ : ℝ) :
    Prop22Concl (fun h ν s r => F22 μ h ν s r)
      (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ) 2
```

The same in the original variables (Remarks 1.3 and 2.4 of the long version):

```lean
theorem remark_1_3 (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) →
      |ε| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ (3 * 2 + 2) →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
```

```lean
theorem remark_2_4 {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (ε' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ (3 * 2 + 2) →
      |ε₂| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ (3 * 2 + 2) →
      Real.exp (-(π / (g * √η / |ω₂|))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (fun α => ε₁ * Real.cos α.1 + ε₂ * Real.cos α.2 + ε' * Real.cos (4 * α.2))
          (omegaH ω₁ ω₂ η)
          (8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * |8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))|)
```

## 8. Results that are not in the paper

**The exact range of $c$.** The formula with $g$ in the exponent (that is, `Theorem1Statement c₀`) is true if and
only if $c_0\ge\tfrac12$. For $c=\tfrac12$ it fails already for $f=\cos\alpha_1+\cos\alpha_2$ and large $J$.

```lean
theorem theorem_1_iff (c₀ : ℝ) : Theorem1Statement c₀ ↔ 1 / 2 ≤ c₀
```

The same under all conditions of the paper (zero mean of $f$, $\bar\omega_1\bar\omega_2\ne0$):

```lean
theorem theorem_1_iff_paper (c₀ : ℝ) :
    (∀ (f : TrigPoly2) (m : TrigPoly), f.coeff 0 = 0 → m.MeanZero → ∀ J g ω₁ ω₂ c K : ℝ, 0 < J →
      0 < g → ω₁ * ω₂ ≠ 0 → c₀ < c → 0 < K → SplitClaim f m J g ω₁ ω₂ c K) ↔ 1 / 2 ≤ c₀
```

For a given $0<c\le\tfrac12$ it is true if and only if $\bar f_0=0$ (provided that $A_fG_{M,p_f}(\mu)$ is not
identically zero for the $\mu$ under consideration):

```lean
theorem splitClaim_iff_of_le_half (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero)
    {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hK : 0 < K) (hA : f.Af ≠ 0)
    (hG : ∃ ε' ∈ Icc (-K) K, Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) ≠ 0) :
    SplitClaim f m J g ω₁ ω₂ c K ↔ f.f0 = 0
```

The direct proof for $c>\tfrac12$ uses Proposition 2.1 for $e^{-a/(2h)}\le|\tau|\le\delta h$, where $\delta$ depends
on the accuracy $\varepsilon$ and on $R_0$, $\nu_0$, $M$, $f$, and the upper bound of the determinant
$F=\det\partial^2_\alpha\mathcal D(0,0)$ for all $|\tau|\le c_0h$:

```lean
def Prop21ConclO (F : ℝ → ℝ → ℝ → ℂ → ℂ) (A : ℝ) (G : ℝ → ℂ) : Prop :=
  ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ δ : ℝ, 0 < h₀ ∧ 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ,
      Real.exp (-(aSing / (2 * h))) ≤ ‖τ‖ → ‖τ‖ ≤ δ * h →
        ‖F h μ ν τ - (-8 * A * G μ) * τ ^ 2 * Lh h‖ ≤ ε * ‖τ‖ ^ 2 * Lh h
```

```lean
theorem prop_2_1_sharp_det {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    Prop21ConclO
      (fun h μ ν τ => (hessM (Two.Dsym (Two.TF (Two.cMf M f μ τ) (ν, 1 / h)) 0) 0).det)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ))
```

```lean
theorem remark_1_3_sharp (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) →
      |ε| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
```

```lean
theorem half_bound {M : TrigPoly} (hM : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2)
    {R₀ ν₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ c₀ C h₁ : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ c₀ * h → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C * (‖hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0 0 0‖
              + (‖τ‖ * Lh h + h * Lh h ^ 2)) * (‖τ‖ * Lh h + h * Lh h ^ 2)
```

The case $c=\tfrac12$ for $f=V(\alpha_1)+W(\alpha_2)$ (`Separable`), $\varepsilon'=0$ and large $J$ was first
found by another method, with a formula that is uniform in $|\varepsilon|\le kJ\sqrt\eta$:

```lean
def TrigPoly2.Separable (f : TrigPoly2) : Prop :=
  ∀ k : ℤ × ℤ, k.1 ≠ 0 → k.2 ≠ 0 → f.coeff k = 0
```

```lean
theorem asymptotics_half_general {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2}
    (hf : f.Separable) (hA : f.Af ≠ 0) (hf1 : f.coeff (0, 1) ≠ 0) {g ω₁ ω₂ : ℝ} (hg : 0 < g)
    (hω₂ : ω₂ ≠ 0) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ, IsWuTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ, IsWsTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φs α) (Is α)) →
        ∀ R : ℝ, R = -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (0 / (J * g ^ 2))
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))) →
          R ≠ 0 ∧ |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
            φu φs / R - Real.exp (π * |ω₂| * f.f0 / (4 * J * g ^ 3))| ≤ δ
```

```lean
theorem half_expansion {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) {f : TrigPoly2}
    (hf : f.Separable) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ, ‖τ‖ ≤ c₁ * h →
        ‖Two.D11 M f h 0 ν τ * Two.D22 M f h 0 ν τ - Two.D12 M f h 0 ν τ ^ 2
          - -32 * π * f.Af * f.coeff (0, 1) * cexp (aSing * (τ * f.f0) / (2 * h)) * τ ^ 2 * Lh h‖
            ≤ ε * ‖τ‖ ^ 2 * Lh h
```

```lean
theorem asymptotics_uniform {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2} (hf : f.Separable)
    {g ω₁ ω₂ : ℝ} (hg : 0 < g) (hω₂ : ω₂ ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ J : ℝ, 0 < J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε : ℝ,
      |ε| ≤ k * J * √η →
        SplitAt J g (Vpert ε 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(32 * π * |ω₂| / g ^ 3) * f.Af * f.coeff (0, 1)
            * Real.exp (π * |ω₂| * f.f0 * ε / (4 * J * g ^ 3 * √η))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
```

Two independent weak amplitudes of order $o(h)$, and the same in the original variables:

```lean
def Prop22ConclO (F : ℝ → ℝ → ℂ → ℂ → ℂ) (G : ℂ) : Prop :=
  ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ δ : ℝ, 0 < h₀ ∧ 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℂ, s ≠ 0 →
      ‖s‖ ≤ δ * h → ‖r‖ ≤ δ * h → Real.exp (-(2 * aSing / h)) ≤ ‖r‖ →
        ‖F h ν s r - 8 * G * s * r * Lh h‖ ≤ ε * ‖s‖ * ‖r‖ * Lh h
```

```lean
theorem prop_2_2_sharp (μ : ℝ) :
    Prop22ConclO (fun h ν s r => F22 μ h ν s r)
      (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ)
```

```lean
theorem remark_2_4_sharp {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (ε' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
      |ε₂| / (J * g ^ 2) ≤ ρ * (g * √η / |ω₂|) →
      Real.exp (-(π / (g * √η / |ω₂|))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (fun α => ε₁ * Real.cos α.1 + ε₂ * Real.cos α.2 + ε' * Real.cos (4 * α.2))
          (omegaH ω₁ ω₂ η)
          (8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * |8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))|)
```

**The derivative of the Stokes constant in any direction.** The derivative in the direction $q$ equals
$G_{M,q_{\rm odd}}(\mu)$, where $q_{\rm odd}$ (`oddTP q`) is the sum of the odd harmonics of $q$. For
$q=f(0,\cdot)-\bar f_0$ (`f.atZero`) this is $p_f$. Hence the coefficient of (1.7) equals
$`-\frac{8|\bar\omega_2|}{g^3}A_f\,d\chi_{\mu M}[f(0,\cdot)-\bar f_0]`$.

```lean
theorem chi_differential (d : ℕ) :
    ∃ X : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ X univ ∧
      (∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
        X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) ∧
      ∀ M q : TrigPoly, M.MeanZero → M.PeriodPi → q.MeanZero →
        (∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0) → (∀ n : ℤ, (d : ℤ) < |n| → q.coeff n = 0) →
        (∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M (oddTP q) j : ℂ)))
          (fderiv ℂ X (fun j => μ * (M.coeff (j + 1) : ℂ)) fun j => (q.coeff (j + 1) : ℂ))) ∧
        ∀ μ : ℝ, fderiv ℂ X (fun j => (μ : ℂ) * (M.coeff (j + 1) : ℂ))
          (fun j => (q.coeff (j + 1) : ℂ)) = (Gfun M (oddTP q) μ : ℂ)
```

```lean
theorem pf_eq_oddTP (f : TrigPoly2) : f.pf = oddTP f.atZero
```

```lean
/-- The odd harmonics of a polynomial. -/
def oddTP (q : TrigPoly) : TrigPoly where
  coeff n := if Odd n then q.coeff n else 0
  deg := q.deg
  -- the other fields: proofs of evenness and finiteness

/-- The function `f(0, ·)` without its mean. -/
def TrigPoly2.atZero (f : TrigPoly2) : TrigPoly where
  coeff ℓ := if ℓ = 0 then 0 else ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ)
  deg := f.deg
  -- the other fields: proofs of evenness and finiteness
```

The equality $G_{M,p}(\mu)=\partial_r\chi[\mu M+rp]|_{r=0}$ for real $\mu$ (`linTP M p μ r` is $\mu M+rp$):

```lean
theorem remark_9_3 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics)
    (μ : ℝ) :
    HasDerivAt (fun r : ℝ => chiStokes (linTP M p μ r) 1) (Gfun M p μ : ℂ) 0
```

**The splitting function of the periodic problem**: $\partial_\theta\mathcal D(0,\theta)=-2L_h(\chi[zg]\sin\theta+o(1))$
uniformly in real $\theta$, and the area between the two manifolds over $[0,\pi]$, between two adjacent symmetric
homoclinic points, $\mathcal A=4L_h(|\chi[zg]|+o(1))$:

```lean
theorem splitting_function {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ θ : ℝ,
      ‖partTh (DS g h z) (0, (θ : ℂ)) + 2 * Lh h * chiStokes g z * Complex.sin θ‖
        ≤ ε * Lh h
```

```lean
theorem lobe_area {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) :
    Tendsto (fun h : ℝ => (∫ θ in (0 : ℝ)..π, ‖partTh (DS g h z) (0, (θ : ℂ))‖) / (4 * Lh h))
      (𝓝[>] 0) (𝓝 ‖chiStokes g z‖)
```

## 9. Other statements of the text of the paper

**The paragraph after Definition 1.1.** Equation (1.13) has exactly one formal solution $x=\xi-Y$, $Y=O(1/\xi)$, and
the functions $\widehat Y$ and $\widehat E$ of Definition 1.1 are the Borel transforms of the coefficients of the series
$Y$ and $x^{-2}$. The coefficients of the series in $z$ are finite sums $\sum_na_ne^{in\theta}$, where the $a_n$ are
formal series in $1/\xi$ (`PS`). The ring `LS` contains $\xi$ as well, and the equation is written in it literally.

```lean
/-- **A formal solution of equation (1.13)**: a formal series `Y` in `z`, whose coefficients are
finite sums `Σ_n a_n(ξ) e^{inθ}` with formal power series `a_n` in `1/ξ` without constant term
(`Y = O(1/ξ)`), such that `x = ξ - Y` satisfies `(𝖣x)² - x 𝖣²x = 1 + zM(θ)`,
`𝖣 = ∂_ξ - i∂_θ`. -/
structure IsFormalSol (M : TrigPoly) (Y : ZS PS) : Prop where
  small : ∀ (j : ℕ) (n : ℤ), constantCoeff (cf j n Y) = 0
  eq : sD dLS (xiZ - toLS Y) ^ 2 - (xiZ - toLS Y) * sD dLS (sD dLS (xiZ - toLS Y))
    = 1 + X * C (mT LS M)
```

```lean
theorem formal_newton {M : TrigPoly} (hM0 : M.MeanZero) (hMπ : M.PeriodPi) :
    ∃ Y e : ZS PS, IsFormalSol M Y ∧ (∀ Y', IsFormalSol M Y' → Y' = Y) ∧
      toLS e * (xiZ - toLS Y) ^ 2 = 1 ∧
      (∀ (j : ℕ) (n : ℤ), ¬Even n → cf j n Y = 0 ∧ cf j n e = 0) ∧
      ∀ (j : ℕ) (n : ℤ), Even n → constantCoeff (cf j n Y) = 0 ∧ constantCoeff (cf j n e) = 0 ∧
        ∀ s : ℝ, 0 < s → s < 2 →
          HasSum (fun k : ℕ => coeff (k + 1) (cf j n Y) * ((s : ℂ) ^ k / (k.factorial : ℂ)))
            (Yhat M j n s : ℂ) ∧
          HasSum (fun k : ℕ => coeff (k + 1) (cf j n e) * ((s : ℂ) ^ k / (k.factorial : ℂ)))
            (Ehat M j n s : ℂ)
```

The solution exists if and only if the mean of $M$ is zero:

```lean
theorem existsUnique_formalSol_iff (M : TrigPoly) : (∃! Y, IsFormalSol M Y) ↔ M.MeanZero
```

**The functions $\widehat H$ of (12.2) and Lemma 12.1** for all $s$ in
$`\Omega_2=\mathbb C\setminus\{s\in\mathbb R:|s|\ge2\}`$, in particular on $[0,2)$:

```lean
/-- The convolution powers of a family of functions of a complex variable: `famPowC d a r j n` is
the coefficient of `z^j e^{inθ}` of the `r`-th power, `r ≥ 1`, of the series
`Σ_{j ≥ 1} z^j Σ_n a_{j,n}(s) e^{inθ}`. The first index runs over `|n₁| ≤ j d`; no term of the
product is lost (`famPowC_succ_succ_tsum`). `YpowC M` is the case `a = Ŷ` (`YpowC_eq_famPowC`). The
power `r = 0` is the unit `δ`, which is not a function; the value is `0` by convention. -/
def famPowC (d : ℕ) (a : ℕ → ℤ → ℂ → ℂ) : ℕ → ℕ → ℤ → ℂ → ℂ
  | 0, _, _, _ => 0
  | 1, j, n, s => a j n s
  | r + 2, j, n, s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * d),
      convA (a j₁ n₁) (famPowC d a (r + 1) (j - j₁) (n - n₁)) s

/-- `(1 * Ŷ)^{[n]}_{(j)}(s)` for complex `s`. -/
def oneYC (M : TrigPoly) (j : ℕ) (n : ℤ) : ℂ → ℂ := convA (fun _ => 1) (YC M j n)

/-- **`Ĥ^{[n]}_{(j)}(s)` for complex `s`**: the coefficient of `z^j e^{inθ}` of the series
`Ĥ = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^{*ℓ}/ℓ` of (12.2). The terms with `ℓ > j` have no order `j`
(`hasSum_HhatC`). -/
def HhatC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  2 * ∑ ℓ ∈ Finset.Icc 1 j, famPowC M.deg (oneYC M) ℓ j n s / ℓ

/-- `(s * exp_* Ĥ)^{[n]}_{(j)}(s)` for complex `s`, `exp_* Ĥ = Σ_{r ≥ 0} Ĥ^{*r}/r!`. The term
`r = 0` is `s * δ = s`, in the order `0` and the mode `0`; the terms with `r > j` have no order `j`
(`hasSum_sExpHC`). -/
def sExpHC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  (if j = 0 ∧ n = 0 then s else 0)
    + ∑ r ∈ Finset.Icc 1 j, convA (fun t => t) (famPowC M.deg (HhatC M) r j n) s / r.factorial
```

```lean
theorem Hhat_class (j : ℕ) (n : ℤ) :
    ClassA 2 (HhatC (TrigPoly.cos 2) j n) ∧
      (∀ s ∈ Ico (0 : ℝ) 2, (HhatC (TrigPoly.cos 2) j n s).im = 0 ∧
        0 ≤ (HhatC (TrigPoly.cos 2) j n s).re) ∧
      HhatC (TrigPoly.cos 2) j n =O[𝓝 0] fun s => s
```

```lean
theorem lemma_12_1_Omega {j : ℕ} (hj : 1 ≤ j) (n : ℤ) {s : ℂ} (hs : s ∈ Omega 2) :
    EhatC (TrigPoly.cos 2) j n s = sExpHC (TrigPoly.cos 2) j n s ∧
      ((n : ℂ) - s) ^ 2 * HhatC (TrigPoly.cos 2) j n s
        = 2 * EhatC (TrigPoly.cos 2) j n s + EhatC (TrigPoly.cos 2) (j - 1) (n - 2) s
          + EhatC (TrigPoly.cos 2) (j - 1) (n + 2) s
```

**First-order perturbation theory (Section 13.1).** The function $\widehat K$ (`KhatF`), the Melnikov potential
$\mathcal M_f$ (`melnikov`) and the matrix $\mathbf H$ (`Hfirst`), the Hessian at $\alpha=0$ of the derivative
$\partial_\tau\mathcal D(0,\alpha)|_{\tau=0}$. Formula (13.1), the first order and formula (13.2):

```lean
/-- `K̂(σ) = 2πσ/sinh(πσ/2)` with the value `4` at `σ = 0` (formula (13.1)). In Lean `0/0 = 0`, so
the value at zero is given separately; the function is continuous (`continuous_KhatF`). -/
def KhatF (σ : ℝ) : ℝ := if σ = 0 then 4 else 2 * π * σ / Real.sinh (π * σ / 2)

/-- **The Melnikov potential** (formula (13.1)):
`ℳ_f(α) = ∫_{-∞}^{∞} f(α + ωt) 2 cosh^{-2} t dt`, `α = (x, θ)`, `ω = (ν, 1/h)`. -/
def melnikov (f : TrigPoly2) (h ν : ℝ) (α : ℂ × ℂ) : ℂ :=
  ∫ t : ℝ, f.evalC (Two.shiftA α (ν, 1 / h) t) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)

/-- The matrix `𝐃(τ) = ∂²_α 𝒟(0, 0)` for `K = 1 + μM + τf` with `μ = 0`, that is, for `K = 1 + τf`
(no strong term). `𝒟 = T^u - T^s` is the function of Lemma 6.1 with one weak term `τf`. -/
def Dmat (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hessM (fun α => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) 0

/-- **The matrix `𝐇` of Section 13.1**: the second derivative in `α` at zero of the first variation
`∂_τ 𝒟(0, α)|_{τ = 0}` of the difference of the generating functions with respect to `τ`, for
`μ = 0`. -/
def Hfirst (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hessM (fun α => deriv (fun τ : ℂ => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) 0) 0
```

```lean
theorem eq_13_1 (f : TrigPoly2) (h ν : ℝ) (x θ : ℂ) :
    Integrable (fun t : ℝ => f.evalC (x + ν * t, θ + t / h)
        * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)) ∧
      melnikov f h ν (x, θ)
        = ∫ t : ℝ, f.evalC (x + ν * t, θ + t / h) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) ∧
      melnikov f h ν (x, θ)
        = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
          (f.coeff (j, ℓ) : ℂ) * (KhatF (j * ν + ℓ / h) : ℂ) * cexp (I * (j * x + ℓ * θ))
```

```lean
theorem first_order_theory (M : TrigPoly) (f : TrigPoly2) :
    ∃ e h₁ C : ℝ, 0 < e ∧ 0 < h₁ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      (∀ α ∈ polyStrip 1, HasDerivAt
        (fun τ : ℂ => DW M (fun _ : Unit => f) h ν 0 (fun _ => τ) (0, α)) (melnikov f h ν α) 0) ∧
      (Dmat M f h ν 0 = 0 ∧ Hfirst M f h ν = hessM (melnikov f h ν) 0 ∧
        ∀ i j, HasDerivAt (fun τ => Dmat M f h ν τ i j) (Hfirst M f h ν i j) 0) ∧
      iteratedDeriv 2 (fun τ : ℂ => FdetW M (fun _ : Unit => f) h ν 0 (fun _ => τ)) 0 / 2
        = (Hfirst M f h ν).det ∧
      ∀ τ : ℂ, ‖τ‖ ≤ e → ‖FdetW M (fun _ : Unit => f) h ν 0 (fun _ => τ)
        - τ ^ 2 * (Hfirst M f h ν).det‖ ≤ C * ‖τ‖ ^ 3
```

```lean
theorem eq_13_2 (M : TrigPoly) (f : TrigPoly2) {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖Hfirst M f h ν 0 0 - 4 * f.Af‖ ≤ C * h ^ 2 ∧
      ‖Hfirst M f h ν 1 1 - -8 * π * f.pf.coeff 1 * Lh h‖ ≤ C * (h * Lh h) ∧
      ‖Hfirst M f h ν 0 1‖ ≤ C * Lh h ∧ ‖Hfirst M f h ν 1 0‖ ≤ C * Lh h ∧
      ‖(Hfirst M f h ν).det - -32 * π * f.Af * f.pf.coeff 1 * Lh h‖ ≤ C * (h * Lh h)
```

Formula (13.3) with explicit remainders, for the system (1.1) with $\varepsilon'=0$. One of them is $C|\varepsilon|^3$
without an exponential, so the formula is informative for exponentially small $\varepsilon$.

```lean
theorem eq_13_3_first_order (f : TrigPoly2) (m : TrigPoly) {J g ω₁ ω₂ : ℝ} (hJ : 0 < J)
    (hg : 0 < g) (hω₂ : ω₂ ≠ 0) :
    ∃ C η₀ e : ℝ, 0 < C ∧ 0 < η₀ ∧ 0 < e ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, |ε| ≤ e →
      SplitAt J g (Vpert ε 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
        (-(32 * π * |ω₂| / g ^ 3) * f.Af * f.pf.coeff 1
          * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
        (C * √η * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))) + C * |ε| ^ 3)
```

**The factor of the main term.** The long version of the paper finds by a heuristic argument that for
$|\varepsilon|\gtrsim\sqrt\eta$ the main term with $g$ in the exponent is multiplied by $\Theta(\varepsilon\bar f_0/(Jg^2))$
(`Theta134`). This is true for the splitting itself, for every even $f$ and in the range of $\varepsilon$ of Remark 1.3:

```lean
/-- **The factor `Θ(s)` of (13.4)** for a coefficient `G`:
`Θ(s) = (1 + s)^{-3/2} exp[(a/h)(1 - (1 + s)^{-1/2})] G(μ/(1 + s))/G(μ)`. -/
def Theta134 (G : ℝ → ℝ) (μ h s : ℝ) : ℝ :=
  (1 + s) ^ (-(3 / 2) : ℝ) * Real.exp (aSing / h * (1 - 1 / √(1 + s))) * (G (μ / (1 + s)) / G μ)
```

```lean
theorem eq_13_4 (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) ≠ 0 → ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) → |ε| / (J * g ^ 2) ≤ ρ →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))
            * Theta134 (Gfun (dilate2 m) f.pf) (ε' / (J * g ^ 2)) (g * √η / |ω₂|)
              (ε * f.f0 / (J * g ^ 2)))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * gEff J g f.f0 ε * √η)))))
```

The heuristic argument multiplies the slow entry of the matrix by the fast entry of the frozen problem
$K=(1+s)+\mu M(\theta)+r\cos\theta$ (`cPer`). This product is computed as follows:

```lean
/-- The Fourier coefficients of `s + μM(θ) + r cos θ`. -/
def cPer (M : TrigPoly) (μ s r : ℝ) (k : ℤ × ℤ) : ℂ :=
  if k.1 = 0 then (if k.2 = 0 then (s : ℂ) else 0) + μ * M.coeff k.2
    + r * (TrigPoly.cos 1).coeff k.2 else 0
```

```lean
theorem sec132_formula_13_4 {M : TrigPoly} (hM : M.MeanZero) (hMpi : M.PeriodPi) {R₀ ε : ℝ}
    (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ h₀ r₀ s₀ : ℝ, 0 < h₀ ∧ 0 < r₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ s r : ℝ, |μ| ≤ R₀ →
      Gfun M (TrigPoly.cos 1) μ ≠ 0 → |s| ≤ s₀ → Real.exp (-(aSing / (2 * h))) ≤ |r| → |r| ≤ r₀ →
        ‖((-s * ∫ t : ℝ, 2 / Real.cosh (t * √(1 + s)) ^ 2 : ℝ) : ℂ)
            * hes22 (Two.Dsym (Two.TF (cPer M μ s r) (0, 1 / h)) 0)
            - ((8 * Gfun M (TrigPoly.cos 1) μ * s * r * Lh h
              * Theta134 (Gfun M (TrigPoly.cos 1)) μ h s : ℝ) : ℂ)‖
          ≤ ε * |s| * |r| * Lh h
            * ((1 + s) ^ (-(3 / 2) : ℝ) * Real.exp (aSing / h * (1 - 1 / √(1 + s))))
```

Also proved, but not shown here: the independent computation of the sign in Remark 11.7
(`remark_11_7_sign_check`, file `Dynamics/PaperRemark117`), the exact statements about the averaged system in
Section 13.3 (`Dynamics/PaperSec133`), and the derivation of (E1), (E2) from the results of Baldomá, Fontich,
Guardia and Seara (2012) and of Baldomá (2006) (`E1_of_BFGS`, `E2_of_BFGS`, file `Dynamics/PaperAppendixBFGS`).

## 10. Auxiliary definitions

The remaining definitions on which the statements above depend, with the comments of the sources. Examples and
operations with polynomials:

```lean
/-- `cos mθ = (e^{imθ} + e^{-imθ}) / 2`. -/
def cos (m : ℕ) : TrigPoly where
  coeff n := (if n = m then 1 / 2 else 0) + (if n = -m then 1 / 2 else 0)
  deg := m
  -- the other fields: proofs of evenness and finiteness

/-- The profile `M + t p`. -/
def _root_.Separatrix.Borel.TrigPoly.line (M p : TrigPoly) (t : ℝ) : TrigPoly where
  coeff n := M.coeff n + t * p.coeff n
  deg := max M.deg p.deg
  -- the other fields: proofs of evenness and finiteness

/-- The real trigonometric polynomial `μM + rp`. -/
def linTP (M p : TrigPoly) (μ r : ℝ) : TrigPoly where
  coeff n := μ * M.coeff n + r * p.coeff n
  deg := max M.deg p.deg
  -- the other fields: proofs of evenness and finiteness

/-- **`f = cos α₁ + cos α₂`**. -/
def fEx : TrigPoly2 where
  coeff k := (if k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1) then 1 / 2 else 0)
    + (if k.1 = 0 ∧ (k.2 = 1 ∨ k.2 = -1) then 1 / 2 else 0)
  deg := 1
  -- the other fields: proofs of evenness and finiteness

/-- **`f = cos α₁ + cos 3α₂`**. -/
def f3 : TrigPoly2 where
  coeff k := (if k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1) then 1 / 2 else 0)
    + (if k.1 = 0 ∧ (k.2 = 3 ∨ k.2 = -3) then 1 / 2 else 0)
  deg := 3
  -- the other fields: proofs of evenness and finiteness

/-- `G_B = G_{cos 2θ, cos θ}` of Theorem 3, formula (1.16). -/
def GB (μ : ℝ) : ℝ := Gfun (TrigPoly.cos 2) (TrigPoly.cos 1) μ

/-- `T_j = Ê^{[0]}_{(2j)}(1)` of formula (1.15). -/
def Tex (j : ℕ) : ℝ := Ehat (TrigPoly.cos 4) (2 * j) 0 1

/-- `κ₀ = 6142921/102400000` (Theorem 3 and formula (12.1)). -/
def kappa0 : ℝ := 6142921 / 102400000

/-- The profile `g` has period `2π/N`: `ĝ_k = 0` unless `N ∣ k`. -/
def _root_.Separatrix.Borel.TrigPoly.PeriodN (g : TrigPoly) (N : ℕ) : Prop :=
  ∀ k : ℤ, ¬((N : ℤ) ∣ k) → g.coeff k = 0
```

The functions of Definition 1.1 for complex $s$ (Theorem 4):

```lean
/-- `∫₀¹ τ^k f(τ s) dτ`. For `k = 3` and `f(t) = Q̂(t)/t` this is `s^{-4} ∫₀ˢ t² Q̂(t) dt`. -/
def avg (k : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℂ := ∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ k * f ((τ : ℂ) * s)

/-- `(∫₀ˢ f)(s) = s ∫₀¹ f(τ s) dτ`, the integral along the segment `[0, s]`. -/
def intZero (f : ℂ → ℂ) (s : ℂ) : ℂ := s * ∫ τ in (0 : ℝ)..1, f (τ * s)

/-- The convolution `(f * g)(s) = s ∫₀¹ f(s τ) g(s (1 - τ)) dτ` (proof of Lemma 11.5). -/
def convA (f g : ℂ → ℂ) (s : ℂ) : ℂ :=
  s * ∫ τ in (0 : ℝ)..1, f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)

/-- `∫₀ᵗ (a + t - 2u)² f(u) g(t - u) du`, written as a sum of three convolutions using
`(a + t - 2u)² = (a - u)² + 2 (a - u)(t - u) + (t - u)²`. With `a = n₁ - n₂` this is the
integral in (1.10). -/
def kconv (a : ℂ) (f g : ℂ → ℂ) (t : ℂ) : ℂ :=
  convA (fun u => (a - u) ^ 2 * f u) g t + 2 * convA (fun u => (a - u) * f u) (fun u => u * g u) t
    + convA f (fun u => u ^ 2 * g u) t

/-- The integers of absolute value at most `B`. -/
def ints (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) B
```

```lean
mutual

/-- `Ŷ^{[n]}_{(j)}(s)` for complex `s`: formula (1.8) for `j = 1`, formula (1.9) for `j ≥ 2`
(for `n = 0` in the form `∫₀¹ τ³ q(τ s) dτ`, `q(t) = Q̂(t)/t`), and `0` for `j = 0`. -/
def YC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  if j = 0 then 0
  else if j = 1 then (if n = 0 then 0 else (n : ℂ) ^ 2 * (M.coeff n : ℂ) / ((n : ℂ) - s) ^ 4)
  else if n = 0 then avg 3 (dslope (fun t => QC M j 0 t) 0) s
  else intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) s / ((n : ℂ) - s) ^ 4
termination_by (j, 1)
decreasing_by all_goals exact Prod.Lex.right _ Nat.zero_lt_one

/-- `Q̂^{[n]}_{(j)}(t)` for complex `t`, formula (1.10). -/
def QC (M : TrigPoly) (j : ℕ) (n : ℤ) (t : ℂ) : ℂ :=
  1 / 2 * ∑ j₁ ∈ (Finset.Ioo 0 j).attach, ∑ n₁ ∈ ints (j * M.deg),
    kconv ((n₁ : ℂ) - ((n - n₁ : ℤ) : ℂ)) (fun u => YC M j₁ n₁ u)
      (fun u => YC M (j - j₁) (n - n₁) u) t
termination_by (j, 0)
decreasing_by
  all_goals
    have h := Finset.mem_Ioo.mp j₁.property
    exact Prod.Lex.left _ _ (by omega)

end

/-- `(Ŷ^{*r})^{[n]}_{(j)}` for complex `s`. -/
def YpowC (M : TrigPoly) : ℕ → ℕ → ℤ → ℂ → ℂ
  | 0, _, _, _ => 0
  | 1, j, n, s => YC M j n s
  | r + 2, j, n, s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * M.deg),
      convA (YC M j₁ n₁) (YpowC M (r + 1) (j - j₁) (n - n₁)) s

/-- `Ê^{[n]}_{(j)}` for complex `s`, formula (1.11). -/
def EhatC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  if j = 0 then (if n = 0 then s else 0)
  else ∑ r ∈ Finset.Icc 1 j, convA (fun t => t ^ (r + 1) / (r.factorial : ℂ)) (YpowC M r j n) s
```

The solution `TSol` through which `chiStokes` is defined: the rays $d_k$, the integral along a ray, the operator
$G$, the right-hand side, the iterations and the sum of the Fourier series.

```lean
/-- The directions of the rays: `d₀ = 1`, `d_k = (1 - i)/√2` for `k > 0`, `(1 + i)/√2` for
`k < 0`. -/
def rayDir (k : ℤ) : ℂ :=
  if k = 0 then 1 else if 0 < k then ⟨1 / Real.sqrt 2, -(1 / Real.sqrt 2)⟩
    else ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩

/-- The integrand `e^{-λs} f(u - ds)` of `G` along the ray from `u`. -/
def rayInt (d lam : ℂ) (f : ℂ → ℂ) (u : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (-(lam * s)) * f (u - d * s)

/-- `G(u) = d ∫_0^∞ e^{-λt} f(u - dt) dt`. -/
def Gray (d lam : ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ := d * ∫ t in Ioi (0 : ℝ), rayInt d lam f u t

/-- The modes `A_k = z g_k ψ₀²/2` of `A = ½ z g(θ) ψ₀²`. -/
def Amode (z : ℂ) (gk : ℝ) (u : ℂ) : ℂ := z * gk * psi0 u ^ 2 / 2

/-- The modes of `w₀ = G[∂_u A]` for the profile `z g`: `(∂_u A)_k = -z g_k ψ₀² tanh u`. -/
def w0Mode (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h)
    (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) u

/-- The operator `B` mode by mode: `B[f]_k = f_k - (ik/h) G[f]_k`. -/
def BopW (h : ℝ) (k : ℤ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u

/-- `N(w, w')_k = q Σ_l w_l w'_{k-l}`. -/
def bil (q : ℂ → ℂ) (w w' : ℤ → ℂ → ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  q u * ∑' l, w l u * w' (k - l) u

/-- The map `T(w) = w₀ - B[N(w)]` of Lemma A.5. -/
def TT (Bop : ℤ → (ℂ → ℂ) → ℂ → ℂ) (q : ℂ → ℂ) (w₀ w : ℤ → ℂ → ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  w₀ k u - Bop k (bil q w w k) u

/-- The iterations `w^{(0)} = 0`, `w^{(n+1)} = T(w^{(n)})`. -/
def itT (Bop : ℤ → (ℂ → ℂ) → ℂ → ℂ) (q : ℂ → ℂ) (w₀ : ℤ → ℂ → ℂ) : ℕ → ℤ → ℂ → ℂ
  | 0 => fun _ _ => 0
  | n + 1 => TT Bop q w₀ (itT Bop q w₀ n)

/-- The solution of Lemma A.5 for the actual operators: the limit of the iterations. -/
def fixW (h : ℝ) (w₀ : ℤ → ℂ → ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  limUnder atTop fun n => itT (BopW h) (fun v => (2 * psi0 v ^ 2)⁻¹) w₀ n k u

/-- The solution `W(z)` of Lemma A.5 (`W = ∂_u T₁`). -/
def WSol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) : ℤ → ℂ → ℂ := fixW h (w0Mode g h z)

/-- The modes of `N(W) = (∂_u T₁)²/(2ψ₀²)`. -/
def NSol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (v : ℂ) : ℂ :=
  (∑' l, WSol g h z l v * WSol g h z (k - l) v) / (2 * psi0 v ^ 2)

/-- The modes `T₁,k = G[A_k] - G[N_k]`. -/
def T1Sol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) u
    - Gray (rayDir k) (I * k * rayDir k / h) (NSol g h z k) u

/-- **The solution of (3.5)**: `T(u, θ, z) = 4 tanh u + Σ_k T₁,k(u; z) e^{ikθ}`. -/
def TSol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (u θ z : ℂ) : ℂ :=
  4 * Complex.tanh u + ∑' k, T1Sol g h z k u * cexp (k * θ * I)
```

The solution `TF` of the Hamilton–Jacobi equation with two angles, constructed in the same way, and the matrix of
the second derivatives (the propositions of Section 7 for complex amplitudes are written in these terms):

```lean
/-- `λ_k = k · ω`. -/
def lamK (ω : ℝ × ℝ) (k : ℤ × ℤ) : ℝ := k.1 * ω.1 + k.2 * ω.2

/-- The direction of the ray for the frequency `λ`: `(4 - 3i)/5` for `λ ≥ 0`, `(4 + 3i)/5` for
`λ < 0`. -/
def rayS (lam : ℝ) : ℂ := if 0 ≤ lam then ⟨4 / 5, -(3 / 5)⟩ else ⟨4 / 5, 3 / 5⟩

/-- `G_λ[f](u) = d ∫_0^∞ e^{-iλdt} f(u - dt) dt`, `d = rayS λ`: the inverse of `∂_u + iλ`. -/
def Glam (lam : ℝ) (f : ℂ → ℂ) (u : ℂ) : ℂ := Gray (rayS lam) (I * lam * rayS lam) f u

/-- `B_λ[f] = f - iλ G_λ[f]`, the derivative of `G_λ[f]`. -/
def Blam (lam : ℝ) (f : ℂ → ℂ) (u : ℂ) : ℂ := f u - I * lam * Glam lam f u

/-- The modes `A_k = c_k ψ₀²/2`. -/
def AC (a : ℂ) (u : ℂ) : ℂ := a * psi0 u ^ 2 / 2

/-- `e^{ik·α}`. -/
def eK (k : ℤ × ℤ) (α : ℂ × ℂ) : ℂ := cexp (I * (k.1 * α.1 + k.2 * α.2))

/-- The first approximation `B_λ[A_k]`, `A_k = c_k ψ₀²/2`. -/
def w0T (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ := Blam (lamK ω k) (AC (c k)) u

/-- `N(w, w')_k = q Σ_l w_l w'_{k-l}`. -/
def bil (q : ℂ → ℂ) (w w' : ℤ × ℤ → ℂ → ℂ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  q u * ∑' l, w l u * w' (k - l) u

/-- The map `T(w) = w₀ - B[N(w)]` of Lemma A.5. -/
def TT (Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ) (q : ℂ → ℂ) (w₀ w : ℤ × ℤ → ℂ → ℂ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  w₀ k u - Bop k (bil q w w k) u

/-- The iterations `w^{(0)} = 0`, `w^{(n+1)} = T(w^{(n)})`. -/
def itT (Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ) (q : ℂ → ℂ) (w₀ : ℤ × ℤ → ℂ → ℂ) : ℕ → ℤ × ℤ → ℂ → ℂ
  | 0 => fun _ _ => 0
  | n + 1 => TT Bop q w₀ (itT Bop q w₀ n)

/-- The limit of the iterations `W ↦ w₀ - B[N(W)]`. -/
def fixT (ω : ℝ × ℝ) (w₀ : ℤ × ℤ → ℂ → ℂ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  limUnder atTop fun n => itT (fun k => Blam (lamK ω k)) (fun v => (2 * psi0 v ^ 2)⁻¹) w₀ n k u

/-- The modes `W_k` of `∂_u T - ψ₀²`. -/
def WT (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) : ℤ × ℤ → ℂ → ℂ := fixT ω (w0T c ω)

/-- The modes of `N(W) = (∂_u T₁)²/(2ψ₀²)`. -/
def NT (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (v : ℂ) : ℂ :=
  (∑' l, WT c ω l v * WT c ω (k - l) v) / (2 * psi0 v ^ 2)

/-- The modes `T₁,k = G[A_k] - G[N_k]`. -/
def T1T (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  Glam (lamK ω k) (AC (c k)) u - Glam (lamK ω k) (NT c ω k) u

/-- **The solution** `T(u, x, θ) = 4 tanh u + Σ_k T₁,k(u) e^{ik·α}`. -/
def TF (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  4 * Complex.tanh p.1 + ∑' k, T1T c ω k p.1 * eK k p.2

/-- The Fourier coefficients of `zM(θ) + τ f(x, θ)`. -/
def cMf (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then z * M.coeff k.2 else 0) + τ * f.coeff k

/-- `𝒟(u, α) = T(u, α) + T(-u, -α) = T^u - T^s` (formulas (6.1), (6.2)). -/
def Dsym (F : ℂ × ℂ × ℂ → ℂ) (u : ℂ) (α : ℂ × ℂ) : ℂ := F (u, α) + F (-u, -α)

/-- The basis `(1, 0)`, `(0, 1)` of `ℂ²`. -/
def e2 : Fin 2 → ℂ × ℂ := ![(1, 0), (0, 1)]

/-- The Hessian matrix `(∂_i ∂_j f)(x)`. -/
def hessM (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => fderiv ℂ (fderiv ℂ f) x (e2 i) (e2 j)

/-- `∂²_x E(0)`. -/
def hes11 (E : ℂ × ℂ → ℂ) : ℂ := deriv (deriv fun x => E (x, 0)) 0

/-- `∂_θ ∂_x E(0)`: first in `x`, then in `θ`. -/
def hes12 (E : ℂ × ℂ → ℂ) : ℂ := deriv (fun θ => deriv (fun x => E (x, θ)) 0) 0

/-- `∂²_θ E(0)`. -/
def hes22 (E : ℂ × ℂ → ℂ) : ℂ := deriv (deriv fun θ => E (0, θ)) 0

/-- `D₁₁(τ) = ∂²_x 𝒟(0, 0)`. -/
def D11 (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) (τ : ℂ) : ℂ :=
  hes11 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)

/-- `D₁₂(τ) = ∂_θ ∂_x 𝒟(0, 0)`. -/
def D12 (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) (τ : ℂ) : ℂ :=
  hes12 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)

/-- `D₂₂(τ) = ∂²_θ 𝒟(0, 0)`. -/
def D22 (M : TrigPoly) (f : TrigPoly2) (h : ℝ) (z : ℂ) (ν : ℝ) (τ : ℂ) : ℂ :=
  hes22 (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0)

/-- `cos α₁`. -/
def cosX : TrigPoly2 where
  coeff k := if k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1) then 1 / 2 else 0
  deg := 1
  -- the other fields: proofs of evenness and finiteness

/-- `cos α₂`. -/
def cosTh : TrigPoly2 where
  coeff k := if k.1 = 0 ∧ (k.2 = 1 ∨ k.2 = -1) then 1 / 2 else 0
  deg := 1
  -- the other fields: proofs of evenness and finiteness

/-- The profile `μ cos 4θ + s cos x + r cos θ`. -/
def c22 (μ s r : ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then μ * (TrigPoly.cos 4).coeff k.2 else 0) + s * cosX.coeff k
    + r * cosTh.coeff k

/-- `𝒟(0, ·)` for the profile `c22`. -/
def Dl (μ : ℂ) (h ν : ℝ) (s r : ℂ) : ℂ × ℂ → ℂ := Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0

/-- **The determinant** `F(s, r) = D₁₁D₂₂ - D₁₂²` for the profile `μ cos 4θ + s cos x + r cos θ`. -/
def F22 (μ : ℂ) (h ν : ℝ) (s r : ℂ) : ℂ :=
  hes11 (Dl μ h ν s r) * hes22 (Dl μ h ν s r) - hes12 (Dl μ h ν s r) ^ 2
```

The generating functions for several weak amplitudes, in terms of which the statements of Section 13.1 are written:
the strip $|\operatorname{Im}\alpha_i|<\sigma$ (`polyStrip`), the shift $\alpha+\omega t$ (`Two.shiftA`), the Fourier
coefficients of $K-1$ (`cW`), the solution of the Hamilton–Jacobi equation (`FW`), $T^u$, $T^s$, $\mathcal D$ (`TuW`,
`TsW`, `DW`) and the determinant $F=\det\partial^2_\alpha\mathcal D(0,0)$ (`FdetW`):

```lean
/-- `f(x, θ) = Σ_{j,ℓ} f̂_{j,ℓ} e^{i(jx + ℓθ)}` at complex arguments. -/
def TrigPoly2.evalC (f : TrigPoly2) (α : ℂ × ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    (f.coeff (j, ℓ) : ℂ) * cexp (I * (j * α.1 + ℓ * α.2))

/-- The polystrip `𝕋²_r = {|Im α₁| < r, |Im α₂| < r}` in the covering space `ℂ²`. -/
def polyStrip (r : ℝ) : Set (ℂ × ℂ) := {α | |α.1.im| < r ∧ |α.2.im| < r}

/-- `α + ωt`. -/
def shiftA (α : ℂ × ℂ) (ω : ℝ × ℝ) (t : ℝ) : ℂ × ℂ := (α.1 + t * ω.1, α.2 + t * ω.2)

/-- The Fourier coefficients of `zM(θ) + Σ_i ε_i f_i(α)`. -/
def cW (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then z * M.coeff k.2 else 0) + ∑ i, ε i * ((f i).coeff k : ℂ)

/-- **The generating function `T^u`** of the unstable manifold. -/
def TuW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  FW M f h ν z ε p + 4

/-- `T^s(u, α) = -T^u(-u, -α)`. -/
def TsW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  -TuW M f h ν z ε (-p)

/-- `𝒟 = T^u - T^s`. -/
def DW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  TuW M f h ν z ε p - TsW M f h ν z ε p

/-- **The solution `F` of the Hamilton–Jacobi equation (6.4)** for `K = 1 + zM + Σ_i ε_i f_i`. -/
def FW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) : ℂ × ℂ × ℂ → ℂ :=
  Two.TF (cW M f z ε) (ν, 1 / h)

/-- **Definition 6.3**: the splitting determinant `F = det ∂²_α 𝒟(0, 0)` of equation (A). -/
def FdetW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) : ℂ :=
  (hessM (fun α => DW M f h ν z ε (0, α)) 0).det
```

Formal series and derivations for equation (1.13): `TP A` are the finite sums $\sum_na_ne^{in\theta}$ with
$a_n\in A$, `ZS A` the series in $z$ over them, `sD` is the operator $\mathsf D=\partial_\xi-i\partial_\theta$, `cf j n` the
coefficient of $z^je^{in\theta}$, and `xiZ` is $\xi$.

```lean
/-- The formal power series in `w = 1/ξ`. -/
abbrev PS := PowerSeries ℂ

/-- The finite sums `Σ_n a_n e^{inθ}` with coefficients `a_n` in `A`. -/
abbrev TP (A : Type*) [CommRing A] := AddMonoidAlgebra A ℤ

/-- The formal series in `z` whose coefficients are finite sums `Σ_n a_n e^{inθ}`, `a_n ∈ A`. -/
abbrev ZS (A : Type*) [CommRing A] := PowerSeries (TP A)

/-- The linear maps `φ n` applied to the coefficients `a_n` of `Σ_n a_n e^{inθ}`. -/
def modeMap (φ : ℤ → A →ₗ[ℂ] A) : TP A →ₗ[ℂ] TP A where
  toFun P := P.coeff.sum fun n a => AddMonoidAlgebra.single n (φ n a)
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro n
      rw [map_zero, AddMonoidAlgebra.single_zero]
    · intro n a b
      rw [map_add, AddMonoidAlgebra.single_add]
  map_smul' c P := by
    rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · simp only [map_smul, AddMonoidAlgebra.smul_single]
    · intro n
      rw [map_zero, AddMonoidAlgebra.single_zero]

/-- `∂_ξ` on the finite sums `Σ_n a_n(ξ) e^{inθ}`: the derivation `d` applied to the
coefficients. -/
def dXi (d : Derivation ℂ A A) : Derivation ℂ (TP A) (TP A) :=
  Derivation.mk' (A := TP A) (M := TP A) (modeMap fun _ => d.toLinearMap) fun P Q => by
    rw [smul_eq_mul, smul_eq_mul]
    exact modeMap_mul _ (fun m n a b => by
      change d (a * b) = a * d b + b * d a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) P Q

/-- `∂_θ` on the finite sums: `e^{inθ} ↦ in e^{inθ}`. -/
def dTheta : Derivation ℂ (TP A) (TP A) :=
  Derivation.mk' (A := TP A) (M := TP A)
    (modeMap fun n => (I * n : ℂ) • LinearMap.id) fun P Q => by
    rw [smul_eq_mul, smul_eq_mul]
    exact modeMap_mul _ (fun m n a b => by
      change (I * ((m + n : ℤ) : ℂ)) • (a * b) = a * ((I * (n : ℂ)) • b) + b * ((I * (m : ℂ)) • a)
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Int.cast_add, mul_add, map_add]
      ring) P Q

/-- The derivation `D` applied to every coefficient of a series in `z`. -/
def liftD (D : Derivation ℂ R R) : R⟦X⟧ →+ R⟦X⟧ where
  toFun F := mk fun n => D (coeff n F)
  map_zero' := by
    ext n
    simp
  map_add' F G := by
    ext n
    simp

/-- `𝒟 = ∂ₓ - i ∂_θ` on series in `z`. -/
def calD (F : R⟦X⟧) : R⟦X⟧ := liftD Dx F - C (algebraMap ℂ R Complex.I) * liftD Dθ F

/-- **The operator `𝖣 = ∂_ξ - i∂_θ`** of (1.13) on the formal series in `z`. -/
def sD (d : Derivation ℂ A A) (F : ZS A) : ZS A := calD (dXi d) (dTheta A) F

/-- The coefficient of `z^j e^{inθ}`. -/
def cf (j : ℕ) (n : ℤ) (F : ZS A) : A := (coeff j F).coeff n

/-- The background `M(θ) = Σ_n M̂_n e^{inθ}`. -/
def mT (A : Type*) [CommRing A] [Algebra ℂ A] (M : TrigPoly) : TP A :=
  ∑ n ∈ Finset.Icc (-(M.deg : ℤ)) M.deg,
    AddMonoidAlgebra.single n (algebraMap ℂ A (M.coeff n : ℂ))

/-- **`∂_ξ = -w² d/dw`** on the power series in `w = 1/ξ`: `∂_ξ ξ^{-k} = -k ξ^{-k-1}`. -/
def dPS : Derivation ℂ PS PS := (-(X : PS) ^ 2) • derivative

/-- The quotient rule: the value at `n/d` of the extension of a derivation to the field of
fractions. -/
def quotD (D : Derivation ℂ R R) (n d : R) : FractionRing R :=
  (algebraMap R (FractionRing R) (D n) * algebraMap R (FractionRing R) d
    - algebraMap R (FractionRing R) n * algebraMap R (FractionRing R) (D d))
      / algebraMap R (FractionRing R) d ^ 2

/-- The extension of a derivation to the field of fractions, as a function. -/
def fracDfun (D : Derivation ℂ R R) (a : FractionRing R) : FractionRing R :=
  quotD D (exists_frac a).choose.1 (exists_frac a).choose.2

/-- **The extension of a derivation of a domain to its field of fractions** by the quotient rule. -/
def fracD (D : Derivation ℂ R R) : Derivation ℂ (FractionRing R) (FractionRing R) :=
  Derivation.mk' (A := FractionRing R) (M := FractionRing R)
    { toFun := fracDfun D
      map_add' := fun a b => by
        obtain ⟨⟨n, d⟩, hd, rfl⟩ := exists_frac a
        obtain ⟨⟨m, e⟩, he, rfl⟩ := exists_frac b
        simp only at hd he ⊢
        have h1 := algebraMap_ne hd
        have h2 := algebraMap_ne he
        have h3 : algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d
            + algebraMap R (FractionRing R) m / algebraMap R (FractionRing R) e
            = algebraMap R (FractionRing R) (n * e + m * d)
              / algebraMap R (FractionRing R) (d * e) := by
          rw [map_add, map_mul, map_mul, map_mul]
          field_simp
        rw [h3, fracDfun_div D _ (mul_ne_zero hd he), fracDfun_div D _ hd, fracDfun_div D _ he]
        unfold quotD
        simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
        field_simp
        ring
      map_smul' := fun c a => by
        obtain ⟨⟨n, d⟩, hd, rfl⟩ := exists_frac a
        simp only [RingHom.id_apply] at hd ⊢
        have h3 : c • (algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d)
            = algebraMap R (FractionRing R) (c • n) / algebraMap R (FractionRing R) d := by
          rw [← algebraMap_smul R c (algebraMap R (FractionRing R) n
            / algebraMap R (FractionRing R) d), Algebra.smul_def, Algebra.smul_def, map_mul,
            mul_div_assoc]
        have h4 : D (c • n) = algebraMap ℂ R c * D n := by
          rw [Derivation.map_smul, Algebra.smul_def]
        rw [h3, fracDfun_div D _ hd, fracDfun_div D _ hd]
        unfold quotD
        rw [h4, Algebra.smul_def c n, map_mul, map_mul, ← algebraMap_smul R c
          ((algebraMap R (FractionRing R) (D n) * algebraMap R (FractionRing R) d
            - algebraMap R (FractionRing R) n * algebraMap R (FractionRing R) (D d))
              / algebraMap R (FractionRing R) d ^ 2), Algebra.smul_def]
        ring }
    fun a b => by
      obtain ⟨⟨n, d⟩, hd, rfl⟩ := exists_frac a
      obtain ⟨⟨m, e⟩, he, rfl⟩ := exists_frac b
      simp only at hd he
      have h1 := algebraMap_ne hd
      have h2 := algebraMap_ne he
      change fracDfun D _ = _ • fracDfun D _ + _ • fracDfun D _
      have h3 : algebraMap R (FractionRing R) n / algebraMap R (FractionRing R) d
          * (algebraMap R (FractionRing R) m / algebraMap R (FractionRing R) e)
          = algebraMap R (FractionRing R) (n * m) / algebraMap R (FractionRing R) (d * e) := by
        rw [map_mul, map_mul]
        field_simp
      simp only
      rw [h3, fracDfun_div D _ (mul_ne_zero hd he), fracDfun_div D _ hd, fracDfun_div D _ he]
      unfold quotD
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      field_simp
      ring

/-- **The formal Laurent series** `ℂ((w))` in `w = 1/ξ`: the field of fractions of the ring of
the power series in `w`. -/
abbrev LS := FractionRing PS

/-- The variable `ξ = w⁻¹`. -/
def xiL : LS := (algebraMap PS LS X)⁻¹

/-- `∂_ξ` on the Laurent series: the extension of `-w² d/dw`. -/
def dLS : Derivation ℂ LS LS := fracD dPS

/-- The inclusion of the series with coefficients in `ℂ⟦1/ξ⟧` into the series with coefficients in
the Laurent series. -/
def toLS : ZS PS →+* ZS LS :=
  PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ (algebraMap PS LS))

/-- **The variable `ξ`** as a series in `z` (of order `z⁰`, with the single mode `0`). -/
def xiZ : ZS LS := C (AddMonoidAlgebra.single 0 xiL)
```
