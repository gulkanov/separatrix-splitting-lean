# Correspondence between the paper and the Lean files

The formalization was written from an earlier, longer version of the paper (6 December 2026, 88 pages). The
present version is shorter: Theorem 1 is stated for every $c>0$, and Sections 5–10 contain a new proof. The names
of the Lean files and theorems and the numbers in their comments follow the **long version**. Its statements are
reproduced in [the blueprint](../blueprint/blueprint.pdf).

The numbers of Theorems 1–4 and of all statements and formulas of Sections 1, 11, 12 and Appendix B are the same in
both versions. The content of three statements is different. In the long version

- Theorem 1 is stated for $c>148$, and formula (1.7) has $g$ in the exponent. The present version has
  $g_\varepsilon=\sqrt{g^2+\varepsilon\bar f_0/J}$ and every $c>0$;
- Theorems 2 and 3 are stated for the same $c$, and formula (1.14) has $g$ in the exponent;
- item (2) of Theorem 4 identifies the coefficients of the series (1.12) with mixed Taylor coefficients of
  $\chi[z(M+tp)]$ in $z$ and $t$. In the present version $\chi$ is an entire function of the coefficients of the
  profile, and $G_{M,p}$ is its derivative.

Names without a prefix are in the namespace `Separatrix.Dynamics`, `Main.` means `Separatrix.Main`, and the other
prefixes are also inside `Separatrix`. The files are in `Separatrix/`.

## 1. The present version of the paper

| Paper | Lean | Remarks |
|---|---|---|
| Theorem 1 | `Main.theorem_1_all` | the hypotheses $\bar\omega_1\ne0$ and "the mean of $f$ is zero" are not needed |
| Definition 1.1 | `Borel.Yhat`, `Borel.Qhat`, `Borel.Ehat`, `Borel.Gfun` | |
| Proposition 1.2 | `Main.prop_1_2_i`, `Main.prop_1_2_ii`, `Main.prop_1_2_iii` | item (ii) without the condition $p_f^{[1]}>0$ |
| Remark 1.3, the range of $\varepsilon$ | `Main.remark_1_3_all` | |
| Corollary 1.4 | (i) `Main.theorem_1_sharp`; (ii) `Main.asymptotics_half_all`; (iii) `Main.splitting_small_of_lt_half`, `Main.splitting_large_of_lt_half` | |
| Theorem 2 | `Main.theorem_2_all`, `Main.theorem_2` | the first is the asymptotics (1.14), the second contains formula (1.15), $T_1=0.0053202218704\ldots$ and the bound of $G$ |
| Theorem 3 | `Main.theorem_3_all`, `Main.theorem_3` | the second contains (1.16) and the bounds (1.17) |
| Theorem 4 | (1), (3) `Main.theorem_4`; (2) `Main.chi_entire` | |
| Proposition 2.1 | `Cyl.prop_2_1_slow` | for real $\tau$ with $e^{-a/(2h)}\le\lvert\tau\rvert\le s_0$; the paper has complex $\tau$ and $\lvert\tau\rvert\ge e^{-2a/(3h)}$ |
| Section 5, the rays of slope 3/4 and the weights | files `Dynamics/CylSlow*` | |
| Section 7, the bounds near $x=0$, the cylinders, the harmonics, the determinant | files `Dynamics/CylInput*`; `CylOperator*`, `CylExist*`; `CylHarmonics*`; `CylHessian*` | |
| Lemma 8.1 for one angle | `Main.prop_3_2` | statement (E2) of the long version |
| Proposition 9.1(1): $\chi$ is entire | `Main.chi_entire` | |
| Definition 9.2 | `chiStokes` | the same limit (9.1); in the long version it is formula (8.8) in Definition 8.4 |
| Sections 11, 12, Appendix B | see the tables of Section 2 | the same numbers |
| Formulas (13.4)–(13.6) | `Main.GB_growth`, `Main.remark_12_12`; `sec133_separatrix`, `sec133_sing_strip` | (13.5)–(13.7) of the long version |

**Steps of the present proof that are not formalized**: Lemma 8.1 for two angles, the proof of Proposition 9.1 by
invariant cylinders, Section 10, and Remark 10.1 (two independent amplitudes). The formal proof of
`Main.theorem_1_all` compares the full problem with the problem frozen at $\alpha_1=0$ instead. It goes as follows.
Let $\bar f_0=0$ (the mean is included in the frequency). The weak perturbation is divided into the slow part
$V(x)$ and the fast part, which gets its own complex amplitude $z$, $|z|<1$. Since $V(x)=O(x^2)$, near $x=0$ the
problem is close to the frozen one, which has one angle and is known.

1. The solution of the Hamilton–Jacobi equation with a slow part of fixed size, not small compared with $h$, up to
   the distance $\kappa h$ from the singularities (`CylSlow*`).
2. The comparison with the frozen problem near $x=0$ (`CylFrozen*`, `CylInput*`).
3. Cylinders in complex time: surfaces $u=iy+\gamma(y,\theta)$, $x=b+i\nu y$, invariant under the characteristic flow
   of the transport equation. They are found by a contraction in the supremum norm (`CylOperator*`, `CylExist*`).
4. On a cylinder the difference $\mathcal D$ of the generating functions is exactly a sum of
   $d_\ell e^{\ell y/h}e^{i\ell\theta}$, so its harmonics with $\ell\ne0$ are exponentially small at $y=0$. The first
   harmonics of the full and of the frozen problem vanish for $z=0$, so by the Schwarz lemma they differ by
   $O(|z|)\cdot o(L_h)$ (`CylHarmonics*`).
5. The determinant is expressed through these harmonics by the kernel of the Hessian matrix of $\mathcal D$ at the
   homoclinic point (`CylHessian*`, `CylEntries`, `CylProp21`).

## 2. The long version of the paper

From here on all numbers are those of the long version, and "the paper" means the long version.

### The main statements

In this table the names without a prefix are in the namespace `Separatrix.Main`.

| Paper | Lean | Remarks |
|---|---|---|
| Theorem 1 | `theorem_1 : Theorem1Statement 4` | for `c > 4` (the paper: `c > 148`); the trajectories of the Hamiltonian system (1.1) exist and are unique (`TrajClaim`), near the section `φ = π` the manifolds are graphs of real-analytic functions (`GraphClaim`), formula (1.7) holds for the splitting (1.4) (`SplitClaim`) |
| Proposition 1.2 | `prop_1_2_i`, `prop_1_2_ii`, `prop_1_2_iii` | item (ii) without the condition `p̂_f,1 > 0` |
| Theorem 2 | `theorem_2` | with `T₁ = 0.0053202218704…` |
| Theorem 3 | `theorem_3` | the bounds (1.17) by the certificate of Lemma 12.11 |
| Theorem 4 | `theorem_4` | the first Stokes constant is `chiStokes` (Definition 8.4) |
| Proposition 2.1 | `prop_2_1`; for complex `τ`: `Dynamics.prop_2_1` | `P = 2` (the paper: `P = 98`). For real `τ` the statement is about the trajectories and the determinant (2.5) (`SplitAtDim`), for complex `τ` about the Hessian determinant `det ∂²_α 𝒟(0, 0)` |
| Proposition 2.2 | `prop_2_2`; for complex `s`, `r`: `Dynamics.prop_2_2` | `P = 2`, in the same two forms |
| Proposition 3.1, (E1) | `prop_3_1 : E1Statement` | the direct proof of Appendix A |
| Proposition 3.2, (E2) | `prop_3_2 : E2Statement` | a proof different from that of [BFGS12] |

### The other numbered statements

| Paper | Lean | File |
|---|---|---|
| Definition 1.1 | `Borel.Yhat`, `Borel.Qhat`, `Borel.Ehat`, `Borel.Gfun` | `Borel/Defs` |
| Equation (1.13): its formal solution exists and is unique, and `Ŷ`, `Ê` are the Borel transforms of `Y`, `x⁻²` (the paragraph after Definition 1.1) | `FormalNewton.formal_newton`, `FormalNewton.existsUnique_formalSol_iff` | `Laplace/PaperFormalNewton` |
| Remark 1.3 | `Main.remark_1_3` | `Dynamics/PaperRemarks12` |
| Remark 2.4 | `Main.remark_2_4` | `Dynamics/PaperRemarks12` |
| Lemma 5.1 | `lemma_5_1_label_TSol`, `lemma_5_1_label_unique`; item 2 for both singularities: `lemma_5_1_item2_both` | `Dynamics/LabelTraj`, `Dynamics/Lemma51Both` |
| Lemma 5.2 | `lemma_5_2` (items 1-3), `lemma_5_2_item4_paper`, `Gam_zero_eps` (the last sentence) | `Dynamics/PaperLemma52` |
| Lemma 5.3 | `lemma_5_3_item1_paper`, `lemma_5_3_item2`, `lemma_5_3_item3`; the stable graph: `lemma_5_3_stable`; the uniqueness of `p^u`: `lemma_5_3_unique`, `lemma_5_3_unique_item2`, `lemma_5_3_unique_item3` | `Dynamics/PaperLemma53Item1`, `Dynamics/PaperLemma53`, `Dynamics/PaperLemma53Unique` |
| Lemma 6.1 | `lemma_6_1`, `lemma_6_1_item5_real` | `Dynamics/PaperLemma61`, `Dynamics/PaperLemma64` |
| Remark 6.2 | `remark_6_2_paper` | `Dynamics/PaperRemark62` |
| Definition 6.3 | `FdetW` | `Dynamics/PaperLemma64` |
| Section 6.2: `F` is analytic in the amplitudes | `FdetW_analytic` | `Dynamics/PaperSec62` |
| Lemma 6.4 | `lemma_6_4` | `Dynamics/PaperLemma64` |
| Lemma 7.1 | `lemma_7_1_i`, `lemma_7_1_ii` | `Dynamics/Norms` |
| Lemma 7.2 | `lemma_7_2` (conclusions: `Straightening`) | `Dynamics/PaperLemma72` |
| Lemma 7.3 | `lemma_7_3` | `Dynamics/PaperLemma73Final` |
| Lemma 8.1 | `lemma_8_1` | `Dynamics/PaperLemma81` |
| Lemma 8.2 | `Main.lemma_8_2` | `Dynamics/PaperLemma82` |
| Corollary 8.3, Definition 8.4, Proposition 8.6 | `Main.cor_8_3`, `chiStokes` with `Main.def_8_4`, `Main.prop_8_6` | `Dynamics/PaperSec89` |
| Definition 8.4 for any solution with the properties of (E1) | `Main.def_8_4_any` | `Dynamics/ChiAnySolution` |
| Lemma 9.1 | `lemma_9_1_TSol`, `lemma_9_1_of_W` | `Dynamics/Lemma91TSol` |
| Lemma 9.2, Corollary 9.4 | `Main.lemma_9_2`, `Main.cor_9_4` | `Dynamics/PaperSec89` |
| Remark 9.3 | `Main.remark_9_3`, `Main.chi_entire`  | `Dynamics/StokesResponse`, `Dynamics/StokesEntire` |
| Lemma 10.1 | `lemma_10_1_paper_TSol`, `lemma_10_1_all_TSol` | `Dynamics/Lemma101Paper`, `Dynamics/LabelTraj` |
| Remark 10.3 | `remark_10_3_prop_2_1`, `remark_10_3_prop_2_2` | `Dynamics/PaperRemark103` |
| Proposition 11.1, Lemmas 11.2, 11.4 | `Main.prop_11_1` (every `N ≥ 2`), `Main.lemma_11_2`, `Main.lemma_11_4` | `Dynamics/PaperSec11` |
| Lemmas 11.3, 11.5, 11.6 | `Laplace.lemma_11_3`, `Laplace.ClassA.*`, `Laplace.lemma_11_6_3`, `Laplace.lemma_11_6_4` and the rules for `Lplus`, `Lminus` | `Laplace/*` |
| Remarks 11.7, 11.8 | `remark_11_7`, `inner_characteristics`, `inner_reference_system` | `Dynamics/PaperRemark118` |
| Remark 11.7, the independent computation | `remark_11_7_sign_check`, `charU_eq_Lplus`, `charS_eq_Lminus`, `charU_sub_charS_mode` | `Dynamics/PaperRemark117` |
| Lemma 11.9 | `Laplace.lemma_11_9_N` (every `N`), `Borel.lemma_11_9` (`N = 2`) | `Laplace/PositivityN`, `Borel/Positivity` |
| Remark 11.10 | `remark_11_10`, `Borel.Ehat_one_one` | `Dynamics/PaperRemark118`, `Laplace/Remark1110` |
| Lemmas 12.1-12.8, Proposition 12.9 | `Borel.lemma_12_1_a` (on `(0, 1]`), …, `Borel.prop_12_9` | `Borel/*` |
| The functions `Ĥ` of (12.2) and Lemma 12.1 for all `s ∈ Ω₂`, in particular on `[0, 2)` | `Laplace.Hhat_class`, `Laplace.lemma_12_1_Omega`, `Laplace.lemma_12_1_Ico` | `Laplace/PaperHhat` |
| Lemma 12.11 | `Certificate.lemma_12_11` | `Certificate/Lemma` |
| Remark 12.12 and the bounds (13.5) | `Main.remark_12_12`, `Main.GB_growth` | `Dynamics/PaperGrowth` |
| First order: formula (13.3) for `ε' → 0` (Sections 1.3, 13.1, and the case `T > 0` in Section 13.3), Remark 13.1 | `Main.first_order_asymptotics`, `Main.remark_13_1` | `Dynamics/PaperSec13` |
| Section 13.1: formulas (13.1), (13.2), `F = τ² det 𝐇 + O(τ³)`; (13.3) with explicit remainders, one of them `C\|ε\|³`, so that it is informative for exponentially small `ε` | `eq_13_1`, `eq_13_2`, `first_order_theory`, `eq_13_3_first_order` | `Dynamics/PaperMelnikov` |
| Sections 13.2, 13.3: the exact statements inside the heuristic arguments; `sec132_formula_13_4` is the product of the slow and the fast entry, for the determinant see `Main.eq_13_4` | `sec132_TF`, `sec132_slow_entry`, `sec132_formula_13_4`, `Theta134_asymp`, `sec133_separatrix`, `sec133_sing_strip` | `Dynamics/PaperSec132`, `Dynamics/PaperSec133` |
| Sections A.1-A.4: what the paper derives from the results of [BFGS12] and [Baldoma06] | `bfgs_HP2`, `E1_of_BFGS`, `bfgsOuterStatement_holds`, `E2_of_BFGS`, `bfgsInnerEq_iff_A11` | `Dynamics/PaperAppendixBFGS` |
| Lemmas A.2, A.3 | `lemma_A_2`, `lemma_A_3_weight` | `Dynamics/AppendixA`, `Dynamics/AppendixAWeight` |
| Lemmas A.4, A.5 | `lemma_A_4_paper`, `lemma_A_5_paper` | `Dynamics/PaperAppendixA` |
| The space `X` is complete (Section A.7) | `X_complete` | `Dynamics/PaperSpaceX` |
| Theorem 1, Propositions 2.1, 2.2 (complex amplitudes) and the bound of the determinant in Lemma 7.3 with `c₀ = 148`, `P = 98` | `Main.theorem_1_paper`, `Main.prop_2_1_paper`, `Main.prop_2_2_paper`, `Main.lemma_7_3_paper` | `Dynamics/PaperLiteral` |

## 3. Where the formal text differs from the long version

1. **The perturbed manifold.** The paper continues it along trajectories, by comparison with the
   background and Gronwall's inequality (Lemma 5.3). Here the Hamilton-Jacobi equation (6.4) with
   two angles is solved directly by the method of Appendix A (`TwoSol`, `TF`), and `p^u`, `T^u`
   are defined through this solution (`pU`, `TuW`). Lemmas 5.3 and 6.1 are then proved for these
   functions. They are the functions of the paper: every perturbed solution of Section 5.3 with
   `|ε| ≤ c₃ δ(u₀)²` that ends over `q⁰(u)` has there the momentum `p^u(u, α)` (`lemma_5_3_unique`).
   This contains the ranges of all three items of Lemma 5.3, up to the value of the constant `c₃`.
   For real data the trajectories are unique (`Two.SmallSol.exists_unique_unstable`). This gives
   `P = 2` in Propositions 2.1 and 2.2 and `c₀ = 4` in Theorem 1 instead of `P = 98` and `c₀ = 148`.
2. **Lemma 7.3** holds for `|ε| ≤ h³` instead of `|ε| ≤ h^{98}`, with `ρ = 1`, `ς = 1/8`,
   `ρ₂ = 5/8` (the paper has `σ/2`, `σ/12`, `σ/4`). The proof of Propositions 2.1 and 2.2 does not
   use it. It uses the same bound of the determinant for `|τ| ≤ A h²` (`Two.det_bound_N`).
3. **(E2)** is proved by passing to the limit `u = ia + hζ`, `h → 0`, in the iterations of
   Appendix A (`E2Proof`), not by the argument of [BFGS12].
4. **Fixed numbers.** In the lemmas of Sections 5-7 with weak terms `σ = 1`, `ϱ₁ = 1`, and the time
   `t_*` is the number `tStar`. This is no restriction: the profiles are trigonometric polynomials,
   and the solution of Section A.7 exists for all `σ, ϱ₁ > 0`. In Lemma 5.1 `ϱ₂ = 2t_* + 1`, as in
   the paper. The domain `Two.Drho` of the solution with two angles is written with `ϱ₂ = 2`; the
   union of the two domains (3.8) is the same for every `ϱ₂ > ϱ₁`.
5. **Constants.** Lemma 5.1 has the tube `min(d/16, 1/20)` instead of `min(d/8, 1/10)` and a
   different `κ_*`, and the uniqueness of the label trajectory is stated for the solutions in the
   tube `|U - u₀ - t| ≤ d/8`. In Lemma 8.2 the threshold `κ₆` may be larger than the `κ₀ + 2` of the
   paper. Lemma 7.2 has `|𝔟_y - α| ≤ 18 A_E h/δ + 4ah`, half of the bound in the paper. The constants
   `A_E`, `A₀` of Lemma 7.3 and `C₃` of Lemma A.5 are only claimed to exist.
6. **Section 9.** In Steps 3-5 of Lemma 9.1 the slow angle and the complex frequency are removed by
   the factor `e^{ijντ}`, `τ = u + W`, so Lemma 7.2 is needed for one angle only.
7. **Conditions that turned out to be unnecessary.** Theorem 1 does not need `ω̄₁ ≠ 0` or a zero
   mean of `f`, and Proposition 1.2(ii) does not need `p̂_f,1 > 0`.
8. **Uniform statements.** For Proposition 2.1 the claim of Remark 10.3 is proved uniformly on discs
   `|μ| ≤ R₀`; for Proposition 2.2 it is proved for every fixed complex `μ`, as in the paper.
   Remark 13.1, which the paper only sketches, is proved.
9. **The Stokes constant** `chiStokes` is defined through the solution `TSol` of Section A.7. Any
   family of solutions with the properties of (E1) gives the same number (`Main.def_8_4_any`).
10. **Ends of intervals and special points.** Item 5 of Lemma 7.2 and items 2-4 of Lemma 8.1 are
    stated for `|y| < y_*`. In Lemma 11.3 both the assumptions and the conclusion are for real `θ`.
    The bounds of Remark 12.12 and (13.5) are stated for `μ ≠ 0` and `μ > 0`, because in Lean
    `sinh 0/0 = 0`; at `μ = 0` both functions are `2π`.

## 4. Results that are not in the long version

Some of them are in the present version of the paper.

**The exponent $c$.** The formula with $g$ in the exponent is true for every $c>1/2$ and false for $c=1/2$.

| Statement | Lean | File |
|---|---|---|
| Theorem 1 for every `c > 1/2` | `Main.theorem_1_sharp : Theorem1Statement (1 / 2)` | `Dynamics/SharpTheorem1` |
| The asymptotic formulas of Theorems 2, 3 for `c > 1/2` | `Main.theorem_2_sharp`, `Main.theorem_3_sharp` | `Dynamics/SharpTheorem1` |
| **Theorem 1 with the constant `c₀` is true if and only if `c₀ ≥ 1/2`** | `Main.theorem_1_iff`; for `f` with zero mean and `ω̄₁ω̄₂ ≠ 0`, as in the paper: `Main.theorem_1_iff_paper` | `Dynamics/SharpnessHalf` |
| Formula (1.7) fails for `c = 1/2`, `f = cos α₁ + cos α₂`, `ω̄₂ > 0` and large `J` | `Main.theorem_1_half_fails` | `Dynamics/SharpnessHalf` |
| **One formula for all `\|ε\| ≤ kJ√η` when `f = V(α₁) + W(α₂)`, `ε' = 0`**: the right-hand side of (1.7) times `exp[π\|ω̄₂\|f̄₀ε/(4Jg³√η)] + o(1)`, uniformly in `ε`, for every `J` | `Main.asymptotics_uniform`; dimensionless: `half_splitDet` | `Dynamics/HalfUniform` |
| The splitting for `f = V(α₁) + W(α₂)`, `A_f ≠ 0`, `f̂_{0,1} ≠ 0`, `ε = η^{1/2}`, `ε' = 0` and large `J` | `Main.asymptotics_half_general`; for `f = cos α₁ + cos α₂`: `Main.asymptotics_half`; for the dimensionless problem and `\|τ\| ≤ c₁h`: `half_expansion` | `Dynamics/HalfExponent` |
| The first two terms in `τ/h` for `f = cos α₁ + cos α₂`, with an explicit remainder | `threshold_expansion`, `half_asymptotics` | `Dynamics/SharpThreshold`, `Dynamics/SharpnessHalf` |
| Proposition 2.1 for `e^{-a/(2h)} ≤ \|τ\| = o(h)` | `prop_2_1_sharp`, `prop_2_1_sharp_det` | `Dynamics/SharpProp21`, `Dynamics/SharpRange` |
| Remark 1.3 for `\|ε\|/(Jg²) = o(h)` | `Main.remark_1_3_sharp` | `Dynamics/SharpRange` |
| Proposition 2.2 for `\|s\|, \|r\| = o(h)`, `\|r\| ≥ e^{-2a/h}` | `prop_2_2_sharp`, `prop_2_2_splitDet_sharp` | `Dynamics/SharpProp22`, `Dynamics/SharpRange22` |
| Remark 2.4 for amplitudes of order `o(h)` | `Main.remark_2_4_sharp` | `Dynamics/SharpRange22` |

The proof for $c>1/2$: the weak part of the solution is $O(|\tau|)$ in the weight $|\psi_0|^2$ (`WeakWeight`); for a
background of period $\pi$ the odd harmonics of $\theta$ in the straightened difference are of order $|\tau|$
(`SharpParity`, `SharpTransport`); in the straightened angles only one entry of the Hessian matrix is not
exponentially small (`SharpEntries`). Together this gives a bound of the determinant of the order of the leading
term for $|\tau|\le c_0h$ (`SharpHalf`). For $c=1/2$ the slow part of $f$ shifts the singularity of the homoclinic
trajectory and thereby the exponent. The proof continues the homoclinic trajectory to complex time (`HomCurve`) and
uses a conservation law for the first variation along it (`VarModes`, `CurveVar`, `HalfFactor`, `HalfFast`).

**Every $c>0$.** This is Theorem 1 of the present version.

| Statement | Lean | File |
|---|---|---|
| The formula with $g_\varepsilon$ for every $c>0$; near the section the manifolds are graphs | `Main.theorem_1_all` | `Dynamics/AllCTheorem1` |
| The same for all real $\varepsilon$ with $e^{-\pi/(4h)}\le\lvert\varepsilon\rvert/(Jg^2)\le\rho$, where $\rho$ does not depend on $\eta$ | `Main.remark_1_3_all` | `Dynamics/AllCTheorem1` |
| Theorems 2 and 3 for every $c>0$ | `Main.theorem_2_all`, `Main.theorem_3_all` | `Dynamics/AllCExamples` |
| Formula (13.4) for the splitting itself, in the same range of $\varepsilon$, for every $f$ and $J$ | `Main.eq_13_4` | `Dynamics/PaperSec132` |
| The case $c=1/2$ for every $f$, $J$, $\varepsilon'$ | `Main.asymptotics_half_all` | `Dynamics/AllCTheorem1` |
| For $0<c\le1/2$ the formula with $g$ in the exponent holds if and only if $\bar f_0=0$ | `Main.splitClaim_iff_of_le_half` | `Dynamics/AllCTheorem1` |
| For $0<c<1/2$ the ratio of $\Delta$ to the main term with $g$ in the exponent tends to zero if $\bar f_0<0$ and to infinity if $\bar f_0>0$ | `Main.splitting_small_of_lt_half`, `Main.splitting_large_of_lt_half` | `Dynamics/AllCTheorem1` |

**The Stokes constant as a function of the profile.**

| Statement | Lean | File |
|---|---|---|
| **`χ` is an entire function of the coefficients `ĝ₁, …, ĝ_d` of the profile, and its derivative at `μM` in the direction `p` is `G_{M,p}(μ) = Σ_j 4πG_j μ^j`** for all complex `μ` | `Main.chi_entire` | `Dynamics/StokesEntire` |
| **The derivative in any direction `q` is `G_{M,q_odd}(μ)`**, `q_odd` the odd harmonics of `q`. Let `f̄₀` be the mean of `f(0, ·)`. For `q = f(0, ·) - f̄₀` one has `q_odd = p_f`, so the coefficient of (1.7) is `-(8\|ω̄₂\|/g³) A_f dχ_{μM}[f(0, ·) - f̄₀]` | `Main.chi_differential`, `pf_eq_oddTP` | `Dynamics/StokesDifferential` |
| Remark 9.3: `G_{M,p}(μ) = ∂_r χ[μM + rp]\|_{r = 0}` for real `μ` | `Main.remark_9_3` | `Dynamics/StokesResponse` |
| `∂_θ 𝒟(0, θ) = -2L_h (χ[zg] sin θ + o(1))` uniformly in real `θ` | `Main.splitting_function`, `splitting_function_TSol` | `Dynamics/SplittingFunction` |
| The area of the lobe `𝒜 = ∫₀^π \|∂_θ 𝒟(0, θ)\| dθ = 4L_h (\|χ[zg]\| + o(1))` | `Main.lobe_area` | `Dynamics/SplittingFunction` |

For complex coefficients of the profile the normalized fast entry $U_h$ is bounded uniformly in $h$ (`NoParity`) and
holomorphic. For real coefficients it converges to $\chi$. Vitali's theorem, applied to one coefficient after another,
gives the convergence for all complex coefficients (`VitaliReal`), and the limit is entire by Osgood's lemma
(`OsgoodN`).

## 5. What is not formalized

- The steps of the present proof listed in Section 1.
- The remarks of the long version that are comments on the proofs: 2.3, 6.5, 7.4, 8.5, 10.2 and 12.10.
- The conclusion of the heuristic argument about a growing amplitude of the strong term (Section 13.3). The paper
  says there that it is not a proof.
- The results of [BFGS12] and [Baldoma06] on the inner equation, Theorems 4.12(1) and 4.16 of [BFGS12]. They are
  hypotheses of `E2_of_BFGS`. The proof of (E2) in this project does not use them. The comparison with other papers in
  Appendix A is formalized only in part (`Dynamics/PaperAppendixBFGS`, `Main.lobe_area`).
- The sentence before Lemma 12.1 that $\hat H$ is the Borel transform of $\log(\xi^2/x^2)$. The proof of Lemma 12.1 in
  this project does not need it.
- Numbers computed in the paper for illustration, except $T_1$, $\varkappa_0$ and the certificate.

## References

- [BFGS12] I. Baldomá, E. Fontich, M. Guardia, T. M. Seara, *Exponentially small splitting of separatrices beyond
  Melnikov analysis: rigorous results*, J. Differential Equations **253** (2012), 3304–3439.
- [Baldoma06] I. Baldomá, *The inner equation for one and a half degrees of freedom rapidly forced Hamiltonian
  systems*, Nonlinearity **19** (2006), 1415–1445.
