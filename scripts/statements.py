# Generates STATEMENTS.md: the main definitions and statements, taken verbatim from the sources.
# Usage: python scripts/statements.py   (after a build)
# The list of the definitions on which the statements depend is computed by Lean
# (scripts/Definitions.lean); the script fails if one of them is not shown.
import io, os, re, subprocess, sys
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..') + '/'


def rd(f):
    return io.open(ROOT + 'Separatrix/' + f + '.lean', encoding='utf-8').read()


def grab(f, kind, name, stop=None):
    """The declaration `kind name` of the file f, up to its proof (theorem) or its end (def)."""
    t = rd(f)
    m = re.search(r'^(?:open scoped [^\n]* in\n)?' + kind + r' ' + re.escape(name) + r'(?=[\s:({\[])', t, re.M)
    assert m, (f, kind, name)
    i = m.start()
    if kind == 'theorem':
        cands = [x for x in (t.find(':= by\n', i), t.find(' :=\n', i), t.find('\n\n', i)) if x > 0]
        j = min(cands)
        # one-line proofs `:= term`
        k = t.find(' := ', i)
        if 0 < k < j and '\n\n' not in t[i:k]:
            j = k
        s = t[i:j].rstrip()
    else:
        j = t.find('\n\n', i)
        s = t[i:j].rstrip()
        if stop:
            s = s[:s.index(stop)].rstrip()
    return '```lean\n' + s + '\n```\n'


def dependencies():
    """name -> (file, first line, last line) for all definitions behind the statements"""
    r = subprocess.run(['lake', 'env', 'lean', 'scripts/Definitions.lean'], cwd=ROOT,
                       capture_output=True, encoding='utf-8')
    res = {}
    for l in r.stdout.split('\n'):
        if l.startswith('DEP|'):
            _, n, mod, a, b = l.strip().split('|')
            res[n] = (mod.replace('Separatrix.', '', 1).replace('.', '/'), int(a), int(b))
    if r.returncode != 0 or not res:
        sys.exit('scripts/Definitions.lean failed:\n' + r.stdout[-2000:] + r.stderr[-2000:])
    return res


DEPS = dependencies()
SHOWN = set()
FORMAL = ['PS', 'TP', 'ZS', 'modeMap', 'dXi', 'dTheta', 'liftD', 'calD', 'sD', 'cf', 'mT', 'dPS', 'quotD',
          'fracDfun', 'fracD', 'LS', 'xiL', 'dLS', 'toLS', 'xiZ']


def full(name):
    c = [n for n in DEPS if n == name or n.endswith('.' + name)]
    assert len(c) == 1, (name, c)
    return c[0]


def defn(*names):
    """the definitions with their comments, by the line numbers given by Lean"""
    parts = []
    for name in names:
        f, a, b = DEPS[full(name)]
        t = '\n'.join(rd(f).split('\n')[a - 1:b])
        k = t.find('\n  coeff_neg')
        if k > 0 and not t.lstrip().startswith('structure') and 'structure ' not in t[:k]:
            t = t[:k] + '\n  -- the other fields: proofs of evenness and finiteness'
        parts.append(t.rstrip())
    return '```lean\n' + '\n\n'.join(parts) + '\n```\n'


out = []
w = out.append
w(r'''# What is proved: the main definitions and statements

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
''')
w(r'''## 1. Trigonometric polynomials, $A_f$, $p_f$, $M$

A real even trigonometric polynomial is given by its real Fourier coefficients. The number `deg` is any
upper bound of the degree.
''')
w(grab('Borel/Defs', 'structure', 'TrigPoly'))
w(grab('Dynamics/Theorems23', 'structure', 'TrigPoly2'))
w('Conditions on the profiles: zero mean, period $\\pi$, only odd harmonics.\n')
w(defn('TrigPoly.MeanZero', 'TrigPoly.PeriodPi', 'TrigPoly.OddHarmonics'))
w('The values at real arguments:\n')
w(grab('Dynamics/HamSetting', 'def', 'trigR'))
w(grab('Dynamics/HamSetting', 'def', 'trigR2'))
w('Formula (1.6). Only the coefficients of `pf` are shown (the other fields are proofs of evenness and\n'
  'finiteness). `f0` is the mean $\\bar f_0$ of $f(0,\\cdot)$:\n')
w(grab('Dynamics/Theorems23', 'def', 'Af'))
w(grab('Dynamics/Theorems23', 'def', 'pf', stop='  coeff_neg'))
w(grab('Dynamics/HalfFactor', 'def', 'TrigPoly2.f0'))
w('$M(\\theta)=m(2\\theta)$, formula (1.5):\n')
w(grab('Dynamics/Theorems23', 'def', 'dilate2', stop='  coeff_neg'))
w(r'''## 2. The Hamiltonian, the trajectories of the manifolds, the splitting

The perturbation $V(\alpha)=\varepsilon f(\alpha)+\varepsilon' m(2\alpha_2)$ and the frequencies
$\omega=(\sqrt\eta\,\bar\omega_1,\bar\omega_2/\sqrt\eta)$ of (1.1):
''')
w(grab('Dynamics/Dimensionless', 'def', 'Vpert'))
w(grab('Dynamics/Dimensionless', 'def', 'omegaH'))
w(r'''The Hamiltonian (1.1) is written as `Ham`, and it is proved that the equations below are its Hamilton
equations (`Ham_equations`). The trajectory of $W^u$ with the angles $\alpha$ at the moment of the first
arrival at the section $\varphi=\pi$, and the trajectory of $W^s$:
''')
w(grab('Dynamics/HamSetting', 'structure', 'IsWuTraj'))
w(grab('Dynamics/HamSetting', 'structure', 'IsWsTraj'))
w('The actions (1.3) and the splitting (1.4):\n')
w(grab('Dynamics/Dimensionless', 'def', 'actU'))
w(grab('Dynamics/Dimensionless', 'def', 'actS'))
w(grab('Dynamics/Dimensionless', 'def', 'splitDet'))
w(r'''## 3. Theorem 1, Remark 1.3 and Corollary 1.4

`SplitAt J g V ω D E` means that the trajectories exist and are unique, the integrals of the actions
converge, the difference of the actions is differentiable, and $|\Delta-D|\le E$.
''')
w(defn('SplitAt'))
w(r'''`GraphClaim` says that near the section $\varphi=\pi$ the manifolds are graphs. There is $r>0$ such that
for $|\varphi_0-\pi|<r$ and all angles $\alpha$ exactly one trajectory of $W^u$ (with the first arrival)
passes through $\varphi=\varphi_0$, and at this point $I$ and $A$ are real-analytic functions of
$(\varphi_0,\alpha)$. The same holds for $W^s$.
''')
w(defn('IsWuTrajTo', 'IsWsTrajFrom', 'GraphU', 'GraphS', 'GraphClaim'))
w(r'''**Theorem 1**: formula (1.7) for every $c>0$, with $g_\varepsilon$ (`gEff`) in the exponent, uniformly in
$|\varepsilon'|\le K$.
''')
w(defn('gEff', 'Theorem1AllStatement'))
w(grab('Dynamics/AllCTheorem1', 'theorem', 'theorem_1_all'))
w(r'''The conditions $\bar\omega_1\ne0$ and "the mean of $f$ is zero" are not used, so they are absent from the
statement.

**Remark 1.3**: the same not only for powers of $\eta$, but for all real $\varepsilon$ with
$e^{-\pi/(4h)}\le|\varepsilon|/(Jg^2)\le\rho$, $h=g\sqrt\eta/|\bar\omega_2|$. The number $\rho$ depends on the
accuracy $\delta$, but not on $\eta$:
''')
w(grab('Dynamics/AllCTheorem1', 'theorem', 'remark_1_3_all'))
w(r'''**Corollary 1.4** compares this with the same formula in which $g_\varepsilon$ is replaced by $g$.
`TrajClaim` says that the trajectories exist and are unique and the integrals (1.3) converge, `SplitClaim`
is the formula with $g$ in the exponent, and `Theorem1Statement c₀` is the whole statement for $c>c_0$.
''')
w(grab('Dynamics/TheoremOne', 'def', 'TrajClaim'))
w(grab('Dynamics/TheoremOne', 'def', 'SplitClaim'))
w(grab('Dynamics/TheoremOne', 'def', 'Theorem1Statement'))
w('Item (i), $c>\\tfrac12$:\n')
w(grab('Dynamics/SharpTheorem1', 'theorem', 'theorem_1_sharp'))
w('Item (ii), $c=\\tfrac12$: the factor $\\exp[\\pi|\\bar\\omega_2|\\bar f_0/(4Jg^3)]$ appears.\n')
w(grab('Dynamics/AllCTheorem1', 'theorem', 'asymptotics_half_all'))
w(r'''Item (iii), $0<c<\tfrac12$: the ratio of $\Delta$ to the main term with $g$ in the exponent tends to zero if
$\bar f_0<0$, and to infinity if $\bar f_0>0$ and the coefficient is not zero.
''')
w(grab('Dynamics/AllCTheorem1', 'theorem', 'splitting_small_of_lt_half'))
w(grab('Dynamics/AllCTheorem1', 'theorem', 'splitting_large_of_lt_half'))
w(r'''## 4. Definition 1.1 and the function $G_{M,p}$

`evens B` are the even integers of absolute value at most `B`. The terms with $|n_1|>j\deg M$ are zero
(`Yhat_eq_zero_of_deg_lt`), so nothing is lost in the finite sum.
''')
t = rd('Borel/Defs')
i = t.index('/-- The convolution `(a * b)(s)'); j = t.index('/-- `G_B = G_{cos 2θ, cos θ}`')
w('```lean\n' + t[i:j].rstrip() + '\n```\n')
w(r'''## 5. Theorems 2, 3, 4 and Proposition 1.2

`fEx` is the polynomial $\cos\alpha_1+\cos\alpha_2$ and `TrigPoly.cos n` is $\cos n\theta$ (Section 10). For
this $f$ the mean $\bar f_0$ equals one, so $g_\varepsilon^2=g^2+\varepsilon/J$. `ExampleAllClaim` contains the
graphs, formula (1.14) and the inequality $\Delta>0$ for small $\eta$.

**The asymptotics of Theorems 2 and 3**, for every $c>0$:
''')
w(defn('ExampleAllClaim'))
w(grab('Dynamics/AllCExamples', 'theorem', 'theorem_2_all'))
w(grab('Dynamics/AllCExamples', 'theorem', 'theorem_3_all'))
w(r'''**The functions $G$ and $G_B$ of Theorems 2 and 3**: formula (1.15) with the value of $T_1$, formula (1.16) and
the bounds (1.17). These two theorems also contain the asymptotics for $c>4$ with $g$ in the exponent, in
the form `RelClaim`: the difference $A^u-A^s$ is differentiable, $|\Delta/\text{main term}-1|\le\delta$, and
$\Delta>0$ for small $\eta$.
''')
w(grab('Dynamics/TheoremTwoThree', 'def', 'RelClaim'))
w(grab('Dynamics/Main', 'theorem', 'theorem_2'))
w(grab('Dynamics/Main', 'theorem', 'theorem_3'))
w(r'''`Tex j` are the numbers $T_j=\hat E^{[0]}_{(2j)}(1)$ for $M=\cos4\theta$.

**Theorem 4.** `ClassA N f` means that `f` is analytic in $\Omega_N=\mathbb C\setminus\{s\in\mathbb R:|s|\ge N\}$ and
polynomially bounded on the sets $\Sigma_\delta$; `YC`, `EhatC` are the functions of Definition 1.1 for
complex `s` (Section 10). Theorem 4 says that on $(0,2)$ they coincide with `Yhat`, `Ehat`. `chiStokes` is
the first Stokes constant (Section 6) and `M.line p t` is $M+tp$.
''')
w(defn('Omega', 'Sigma', 'ClassA'))
w(grab('Dynamics/Main', 'theorem', 'theorem_4'))
w(r'''Item (2) of Theorem 4 in full. For every $d$ there is an entire function $X$ on $\mathbb C^d$ with
$X(z\hat g_1,\dots,z\hat g_d)=\chi[zg]$ for all real even polynomials $g$ with zero mean and degree at most
$d$ and all complex $z$. If the degrees of $M$ and $p$ are at most $d$, then its derivative at the point
$\mu\hat M$ in the direction $\hat p$ is the sum of the series for $G_{M,p}(\mu)$, for all complex $\mu$.
''')
w(grab('Dynamics/StokesEntire', 'theorem', 'chi_entire'))
w('**Proposition 1.2**:\n')
w(grab('Dynamics/Main', 'theorem', 'prop_1_2_i'))
w(grab('Dynamics/Main', 'theorem', 'prop_1_2_ii'))
w(grab('Dynamics/Prop12Item3', 'theorem', 'prop_1_2_iii'))
w(r'''## 6. The periodic problem and the Stokes constant

The number $a=\pi/2$, the function $\psi_0=2/\cosh u$, the strip $|\operatorname{Im}\theta|<\sigma$, the domains
$D^{\rm loc}$, $D^{\rm out}$, the Hamilton–Jacobi equation, the function $E^u$ and the sector $S^u$:
''')
w(defn('aSing', 'psi0', 'strip', 'Dloc', 'Dout', 'TrigPoly.evalC', 'HJ', 'Eu', 'sectorU'))
w(r'''Statement (E1): the solution $T^u$ of the Hamilton–Jacobi equation for the profile $zg$ exists, is analytic and
satisfies the estimates collected in `E1Sol`. Statement (E2): the limit of $h^2\partial_uT^u$ in the inner
variable $u=ia+h\zeta$ exists. (Propositions 3.1 and 3.2 of the long version.)
''')
w(grab('Dynamics/Periodic', 'structure', 'E1Sol'))
w(grab('Dynamics/Periodic', 'def', 'E1Statement'))
w(grab('Dynamics/Periodic', 'def', 'E2Statement'))
w('Both are proved:\n')
w(grab('Dynamics/Main', 'theorem', 'prop_3_1'))
w(grab('Dynamics/Main', 'theorem', 'prop_3_2'))
w(r'''The first Stokes constant is defined through the limit `Jlim` for the solution `TSol` constructed in the project
(Section 10). `DS` is the function $\mathcal D=T^u-T^s$, `partU` the derivative in $u$, `fcoeff F k` a Fourier
coefficient, `Uh` is $U_h=-\partial_\theta^2\mathcal D(0,0)/(2L_h)$ and `Lh` is $L_h=h^{-1}e^{-a/h}$.
''')
w(defn('DS', 'partU', 'partTh', 'fcoeff', 'Lh', 'Uh', 'Jlim', 'chiStokes'))
w(grab('Dynamics/PaperSec89', 'theorem', 'def_8_4'))
w(r'''The choice of the solution does not matter: every family of solutions with the properties of (E1), with any
constants, gives the same number. For small $h$ these properties determine the function $E^u$ uniquely
(`Eu_unique`).
''')
w(defn('symD'))
w(grab('Dynamics/ChiAnySolution', 'theorem', 'def_8_4_any'))
w(r'''## 7. The dimensionless problem

The equation $q''=[1+V(\alpha+\omega t)]\sin q$, $\omega=(\nu,1/h)$. `SplitAtDim V ω D E` means that the
trajectories of both manifolds with any angles on the section $q=\pi$ exist and are unique, the integrals of
the actions converge, the difference of the actions is differentiable, and the splitting determinant differs
from `D` by at most `E`.
''')
w(defn('IsUnstableTraj', 'IsStableTraj', 'SplitAtDim', 'V21', 'V22'))
w(r'''Proposition 2.1 for real $\tau$ with $e^{-a/(2h)}\le|\tau|\le s_0$, where $s_0$ does not depend on $h$, if
$\bar f_0=0$. (The paper has complex $\tau$ and the lower bound $e^{-2a/(3h)}$.)
''')
w(grab('Dynamics/CylProp21', 'theorem', 'prop_2_1_slow'))
w('Propositions 2.1 and 2.2 of the long version, for amplitudes bounded by a power of $h$:\n')
w(grab('Dynamics/Main', 'theorem', 'prop_2_1'))
w(grab('Dynamics/Main', 'theorem', 'prop_2_2'))
w(r'''For complex amplitudes the determinant is that of the matrix of the second derivatives of
$\mathcal D(0,\alpha)=T(0,\alpha)+T(0,-\alpha)$, where $T$ is the solution of the Hamilton–Jacobi equation with two
angles. In Lean this is `(hessM (Two.Dsym (Two.TF …) 0) 0).det` and `F22` (Section 10). For real amplitudes it
is the splitting determinant (`Two.SmallSol.splitDet_eq`).
''')
w(defn('Prop21Concl'))
w(grab('Dynamics/Prop21Final', 'theorem', 'prop_2_1'))
w(defn('Prop22Concl'))
w(grab('Dynamics/Prop22Final', 'theorem', 'prop_2_2'))
w('The same in the original variables (Remarks 1.3 and 2.4 of the long version):\n')
w(grab('Dynamics/PaperRemarks12', 'theorem', 'remark_1_3'))
w(grab('Dynamics/PaperRemarks12', 'theorem', 'remark_2_4'))
w(r'''## 8. Results that are not in the paper

**The exact range of $c$.** The formula with $g$ in the exponent (that is, `Theorem1Statement c₀`) is true if and
only if $c_0\ge\tfrac12$. For $c=\tfrac12$ it fails already for $f=\cos\alpha_1+\cos\alpha_2$ and large $J$.
''')
w(grab('Dynamics/SharpnessHalf', 'theorem', 'theorem_1_iff'))
w('The same under all conditions of the paper (zero mean of $f$, $\\bar\\omega_1\\bar\\omega_2\\ne0$):\n')
w(grab('Dynamics/SharpnessHalf', 'theorem', 'theorem_1_iff_paper'))
w(r'''For a given $0<c\le\tfrac12$ it is true if and only if $\bar f_0=0$ (provided that $A_fG_{M,p_f}(\mu)$ is not
identically zero for the $\mu$ under consideration):
''')
w(grab('Dynamics/AllCTheorem1', 'theorem', 'splitClaim_iff_of_le_half'))
w(r'''The direct proof for $c>\tfrac12$ uses Proposition 2.1 for $e^{-a/(2h)}\le|\tau|\le\delta h$, where $\delta$ depends
on the accuracy $\varepsilon$ and on $R_0$, $\nu_0$, $M$, $f$, and the upper bound of the determinant
$F=\det\partial^2_\alpha\mathcal D(0,0)$ for all $|\tau|\le c_0h$:
''')
w(grab('Dynamics/SharpProp21', 'def', 'Prop21ConclO'))
w(grab('Dynamics/SharpRange', 'theorem', 'prop_2_1_sharp_det'))
w(grab('Dynamics/SharpRange', 'theorem', 'remark_1_3_sharp'))
w(grab('Dynamics/SharpHalf', 'theorem', 'half_bound'))
w(r'''The case $c=\tfrac12$ for $f=V(\alpha_1)+W(\alpha_2)$ (`Separable`), $\varepsilon'=0$ and large $J$ was first
found by another method, with a formula that is uniform in $|\varepsilon|\le kJ\sqrt\eta$:
''')
w(grab('Dynamics/HalfExponent', 'def', 'TrigPoly2.Separable'))
w(grab('Dynamics/HalfExponent', 'theorem', 'asymptotics_half_general'))
w(grab('Dynamics/HalfExponent', 'theorem', 'half_expansion'))
w(grab('Dynamics/HalfUniform', 'theorem', 'asymptotics_uniform'))
w('Two independent weak amplitudes of order $o(h)$, and the same in the original variables:\n')
w(grab('Dynamics/SharpProp22', 'def', 'Prop22ConclO'))
w(grab('Dynamics/SharpProp22', 'theorem', 'prop_2_2_sharp'))
w(grab('Dynamics/SharpRange22', 'theorem', 'remark_2_4_sharp'))
w(r'''**The derivative of the Stokes constant in any direction.** The derivative in the direction $q$ equals
$G_{M,q_{\rm odd}}(\mu)$, where $q_{\rm odd}$ (`oddTP q`) is the sum of the odd harmonics of $q$. For
$q=f(0,\cdot)-\bar f_0$ (`f.atZero`) this is $p_f$. Hence the coefficient of (1.7) equals
$-\frac{8|\bar\omega_2|}{g^3}A_f\,d\chi_{\mu M}[f(0,\cdot)-\bar f_0]$.
''')
w(grab('Dynamics/StokesDifferential', 'theorem', 'chi_differential'))
w(grab('Dynamics/StokesDifferential', 'theorem', 'pf_eq_oddTP'))
w(defn('oddTP', 'TrigPoly2.atZero'))
w('The equality $G_{M,p}(\\mu)=\\partial_r\\chi[\\mu M+rp]|_{r=0}$ for real $\\mu$ (`linTP M p μ r` is $\\mu M+rp$):\n')
w(grab('Dynamics/StokesResponse', 'theorem', 'remark_9_3'))
w(r'''**The splitting function of the periodic problem**: $\partial_\theta\mathcal D(0,\theta)=-2L_h(\chi[zg]\sin\theta+o(1))$
uniformly in real $\theta$, and the area between the two manifolds over $[0,\pi]$, between two adjacent symmetric
homoclinic points, $\mathcal A=4L_h(|\chi[zg]|+o(1))$:
''')
w(grab('Dynamics/SplittingFunction', 'theorem', 'splitting_function'))
w(grab('Dynamics/SplittingFunction', 'theorem', 'lobe_area'))
w(r'''## 9. Other statements of the text of the paper

**The paragraph after Definition 1.1.** Equation (1.13) has exactly one formal solution $x=\xi-Y$, $Y=O(1/\xi)$, and
the functions $\widehat Y$ and $\widehat E$ of Definition 1.1 are the Borel transforms of the coefficients of the series
$Y$ and $x^{-2}$. The coefficients of the series in $z$ are finite sums $\sum_na_ne^{in\theta}$, where the $a_n$ are
formal series in $1/\xi$ (`PS`). The ring `LS` contains $\xi$ as well, and the equation is written in it literally.
''')
w(defn('IsFormalSol'))
w(grab('Laplace/PaperFormalNewton', 'theorem', 'formal_newton'))
w('The solution exists if and only if the mean of $M$ is zero:\n')
w(grab('Laplace/PaperFormalNewton', 'theorem', 'existsUnique_formalSol_iff'))
w(r'''**The functions $\widehat H$ of (12.2) and Lemma 12.1** for all $s$ in
$\Omega_2=\mathbb C\setminus\{s\in\mathbb R:|s|\ge2\}$, in particular on $[0,2)$:
''')
w(defn('famPowC', 'oneYC', 'HhatC', 'sExpHC'))
w(grab('Laplace/PaperHhat', 'theorem', 'Hhat_class'))
w(grab('Laplace/PaperHhat', 'theorem', 'lemma_12_1_Omega'))
w(r'''**First-order perturbation theory (Section 13.1).** The function $\widehat K$ (`KhatF`), the Melnikov potential
$\mathcal M_f$ (`melnikov`) and the matrix $\mathbf H$ (`Hfirst`), the Hessian at $\alpha=0$ of the derivative
$\partial_\tau\mathcal D(0,\alpha)|_{\tau=0}$. Formula (13.1), the first order and formula (13.2):
''')
w(defn('KhatF', 'melnikov', 'Dmat', 'Hfirst'))
w(grab('Dynamics/PaperMelnikov', 'theorem', 'eq_13_1'))
w(grab('Dynamics/PaperMelnikov', 'theorem', 'first_order_theory'))
w(grab('Dynamics/PaperMelnikov', 'theorem', 'eq_13_2'))
w(r'''Formula (13.3) with explicit remainders, for the system (1.1) with $\varepsilon'=0$. One of them is $C|\varepsilon|^3$
without an exponential, so the formula is informative for exponentially small $\varepsilon$.
''')
w(grab('Dynamics/PaperMelnikov', 'theorem', 'eq_13_3_first_order'))
w(r'''**The factor of the main term.** The long version of the paper finds by a heuristic argument that for
$|\varepsilon|\gtrsim\sqrt\eta$ the main term with $g$ in the exponent is multiplied by $\Theta(\varepsilon\bar f_0/(Jg^2))$
(`Theta134`). This is true for the splitting itself, for every even $f$ and in the range of $\varepsilon$ of Remark 1.3:
''')
w(defn('Theta134'))
w(grab('Dynamics/PaperSec132', 'theorem', 'eq_13_4'))
w(r'''The heuristic argument multiplies the slow entry of the matrix by the fast entry of the frozen problem
$K=(1+s)+\mu M(\theta)+r\cos\theta$ (`cPer`). This product is computed as follows:
''')
w(defn('cPer'))
w(grab('Dynamics/PaperSec132', 'theorem', 'sec132_formula_13_4'))
w(r'''Also proved, but not shown here: the independent computation of the sign in Remark 11.7
(`remark_11_7_sign_check`, file `Dynamics/PaperRemark117`), the exact statements about the averaged system in
Section 13.3 (`Dynamics/PaperSec133`), and the derivation of (E1), (E2) from the results of Baldomá, Fontich,
Guardia and Seara (2012) and of Baldomá (2006) (`E1_of_BFGS`, `E2_of_BFGS`, file `Dynamics/PaperAppendixBFGS`).

## 10. Auxiliary definitions

The remaining definitions on which the statements above depend, with the comments of the sources. Examples and
operations with polynomials:
''')
w(defn('TrigPoly.cos', 'TrigPoly.line', 'linTP', 'fEx', 'f3', 'GB', 'Tex', 'kappa0', 'TrigPoly.PeriodN'))
w('The functions of Definition 1.1 for complex $s$ (Theorem 4):\n')
w(defn('avg', 'intZero', 'convA', 'kconv', 'ints'))
t = rd('Laplace/HatComplex')
i = t.index('mutual\n\n/-- `Ŷ^{[n]}_{(j)}(s)` for complex `s`'); j = t.index('/-! ## The vanishing modes -/')
w('```lean\n' + t[i:j].rstrip() + '\n```\n')
SHOWN.update(('Separatrix.Laplace.YC', 'Separatrix.Laplace.QC', 'Separatrix.Laplace.YpowC', 'Separatrix.Laplace.EhatC'))
w(r'''The solution `TSol` through which `chiStokes` is defined: the rays $d_k$, the integral along a ray, the operator
$G$, the right-hand side, the iterations and the sum of the Fourier series.
''')
w(defn('rayDir', 'rayInt', 'Gray', 'Amode', 'w0Mode', 'BopW', 'Separatrix.Dynamics.bil', 'Separatrix.Dynamics.TT',
       'Separatrix.Dynamics.itT', 'fixW', 'WSol', 'NSol', 'T1Sol', 'TSol'))
w(r'''The solution `TF` of the Hamilton–Jacobi equation with two angles, constructed in the same way, and the matrix of
the second derivatives (the propositions of Section 7 for complex amplitudes are written in these terms):
''')
w(defn('lamK', 'rayS', 'Glam', 'Blam', 'AC', 'Two.eK', 'Two.w0T', 'Two.bil', 'Two.TT', 'Two.itT', 'Two.fixT',
       'Two.WT', 'Two.NT', 'Two.T1T', 'Two.TF', 'Two.cMf', 'Two.Dsym', 'Separatrix.Dynamics.e2', 'hessM', 'hes11', 'hes12', 'hes22',
       'Two.D11', 'Two.D12', 'Two.D22', 'cosX', 'cosTh', 'c22', 'Dl', 'F22'))
w(r'''The generating functions for several weak amplitudes, in terms of which the statements of Section 13.1 are written:
the strip $|\operatorname{Im}\alpha_i|<\sigma$ (`polyStrip`), the shift $\alpha+\omega t$ (`Two.shiftA`), the Fourier
coefficients of $K-1$ (`cW`), the solution of the Hamilton–Jacobi equation (`FW`), $T^u$, $T^s$, $\mathcal D$ (`TuW`,
`TsW`, `DW`) and the determinant $F=\det\partial^2_\alpha\mathcal D(0,0)$ (`FdetW`):
''')
w(defn('TrigPoly2.evalC', 'polyStrip', 'Two.shiftA', 'cW', 'TuW', 'TsW', 'DW', 'FW', 'FdetW'))
w(r'''Formal series and derivations for equation (1.13): `TP A` are the finite sums $\sum_na_ne^{in\theta}$ with
$a_n\in A$, `ZS A` the series in $z$ over them, `sD` is the operator $\mathsf D=\partial_\xi-i\partial_\theta$, `cf j n` the
coefficient of $z^je^{in\theta}$, and `xiZ` is $\xi$.
''')
w(defn(*FORMAL))
s = '\n'.join(out)
code = '\n'.join(re.findall(r'```lean\n(.*?)```', s, re.S))
names = re.findall(r'^(?:def|structure|abbrev|inductive)\s+([^\s:({\[]+)', code, re.M)
names = [n[len('_root_.'):] if n.startswith('_root_.') else n for n in names]
missing = [n for n in DEPS if not any(n == x or n.endswith('.' + x) for x in names) and n not in SHOWN]
if missing:
    sys.exit('not shown in STATEMENTS.md: ' + ', '.join(missing))
io.open(ROOT + 'STATEMENTS.md', 'w', encoding='utf-8', newline='\n').write(s)
print(len(s.split('\n')), 'lines,', len(DEPS), 'definitions, all shown')
