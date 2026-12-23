# Separatrix splitting in Gallavotti's problem: a Lean 4 formalization

This repository contains a formalization in Lean 4, with Mathlib, of the main results of the paper

> A. Gulkanov, *Asymptotics of separatrix splitting in Gallavotti's problem*, preprint, 2026.

The paper studies a question posed by G. Gallavotti in 1998 (problem 9805 of the collection *Some
Problems in Mathematical Physics*, edited by M. Aizenman). A pendulum is coupled to two rotators, one
slow and one fast:

```math
H=\omega\cdot A+\frac{I^2}{2J}+\bigl[Jg^2+\varepsilon f(\alpha)+\varepsilon' m(2\alpha_2)\bigr](\cos\varphi-1),\qquad
\omega=\Bigl(\sqrt\eta\,\bar\omega_1,\ \frac{\bar\omega_2}{\sqrt\eta}\Bigr).
```

Here $f(\alpha_1,\alpha_2)$ and $m(\theta)$ are even trigonometric polynomials. The invariant torus of the
pendulum has an unstable and a stable manifold, and their splitting $\Delta$ is the Jacobian determinant of
the difference of the actions at the homoclinic point. The term with $\varepsilon'$ is not small. Theorem 1
gives the asymptotics of $\Delta$ for $\varepsilon=\eta^c$ with **every** $c>0$, uniformly in
$|\varepsilon'|\le K$:

```math
\Delta=\Bigl[-\frac{8|\bar\omega_2|}{g^3}\,A_f\,G_{M,p_f}(\mu)+o(1)\Bigr]\,\eta^{2c-1/2}
\exp\Bigl[-\frac{\pi|\bar\omega_2|}{2g_\varepsilon\sqrt\eta}\Bigr],\qquad
g_\varepsilon=\sqrt{g^2+\varepsilon\bar f_0/J},\quad \mu=\frac{\varepsilon'}{Jg^2},\qquad \eta\to0 .
```

The coefficient $G_{M,p_f}$ is an entire function given by an explicit convergent series. It is the
derivative of the Stokes constant of the inner equation in the direction of a profile determined by $f$.

## What is proved

All statements of the table are proved without additional hypotheses. The names are in the namespace
`Separatrix.Main`, unless another one is given; the files are in `Separatrix/`.

| Paper | Lean | File |
|---|---|---|
| **Theorem 1**, for every $c>0$. The trajectories of the manifolds exist and are unique, and near the section the manifolds are graphs of real-analytic functions | `theorem_1_all` | `Dynamics/AllCTheorem1` |
| Definition 1.1: the functions $\hat Y$, $\hat Q$, $\hat E$ and $G_{M,p}$ | `Borel.Yhat`, `Borel.Qhat`, `Borel.Ehat`, `Borel.Gfun` | `Borel/Defs` |
| Proposition 1.2 | `prop_1_2_i`, `prop_1_2_ii`, `prop_1_2_iii` | `Dynamics/Main`, `Dynamics/Prop12Item3` |
| Remark 1.3, the range of $\varepsilon$ | `remark_1_3_all` | `Dynamics/AllCTheorem1` |
| Corollary 1.4 | (i) `theorem_1_sharp`; (ii) `asymptotics_half_all`; (iii) `splitting_small_of_lt_half`, `splitting_large_of_lt_half` | `Dynamics/SharpTheorem1`, `Dynamics/AllCTheorem1` |
| **Theorem 2** | the asymptotics: `theorem_2_all`; the function $G$ and the value of $T_1$: `theorem_2` | `Dynamics/AllCExamples`, `Dynamics/Main` |
| **Theorem 3** | the asymptotics: `theorem_3_all`; the function $G_B$ and its lower bounds: `theorem_3` | `Dynamics/AllCExamples`, `Dynamics/Main` |
| **Theorem 4** | (1), (3) `theorem_4`; (2) `chi_entire` | `Dynamics/Main`, `Dynamics/StokesEntire` |
| Section 11: Proposition 11.1, Lemmas 11.2–11.9 | `prop_11_1`, `lemma_11_2`, `lemma_11_4`, … | `Dynamics/PaperSec11`, `Laplace/` |
| Section 12: Lemmas 12.1–12.8, Proposition 12.9 | `Borel.lemma_12_1_a`, …, `Borel.prop_12_9` | `Borel/` |
| Lemma 12.11 and Appendix B: the certificate, 37 polynomial inequalities | `Certificate.lemma_12_11` | `Certificate/` |

[docs/CORRESPONDENCE.md](docs/CORRESPONDENCE.md) has the complete tables, a list of the differences between the
formal text and the paper, the results that are not in the paper, and a list of what is not formalized.

Lean checks the proofs. Whether the formal statements say what the paper says has to be judged by a reader.
[STATEMENTS.md](STATEMENTS.md) is meant for this: it collects the main statements and all definitions on which
they depend, copied from the sources. The list of these definitions is computed by Lean.

## The formal proof and the proof in the paper

The formal proof of Theorem 1 was written from an earlier version of the paper and does not follow the present
text line by line. It compares the full problem with the problem in which the slow angle is frozen, while the
paper does without this comparison. The following steps are not formalized in the form in which the paper has
them: Lemma 8.1 for two angles, the proof of Proposition 9.1 by invariant cylinders, Section 10, and Remark 10.1.

## Numbering

The names of the files and theorems (`lemma_7_3`, `prop_2_2`, …) and the numbers in the comments follow an
earlier, longer version of the paper, of 6 December 2026. The numbers of Theorems 1–4 and of the statements and
formulas of Sections 1, 11, 12 and Appendix B are the same in both versions. In the other sections they are
different: for example, Lemma 7.3 of the long version is not Lemma 7.3 of the paper. The statements of the long
version are reproduced, with their numbers, in [blueprint/blueprint.pdf](blueprint/blueprint.pdf).

## Building

Install [elan](https://github.com/leanprover/elan), the version manager of Lean. Then, in the folder of the
repository:

```
lake exe cache get     # downloads the compiled Mathlib (several GB)
lake build
```

The project itself is built in about half an hour on a computer with 16 GB of memory, when four files are compiled at
the same time (`LEAN_NUM_THREADS=4 lake build`; without this limit the memory may run short). The versions are fixed in
`lean-toolchain` (Lean v4.37.0-rc2) and `lake-manifest.json`.

## Checking

```
lake env lean scripts/CheckAxioms.lean
```

prints the number of theorems and the axioms on which they depend. These are the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

`scripts/external_check.sh` exports the main statements with all their dependencies and checks them with
[nanoda](https://github.com/ammkrn/nanoda_lib), an independent implementation of the Lean kernel in Rust.

## Contents

| Folder | Contents |
|---|---|
| `Separatrix/Poly.lean`, `Separatrix/Certificate/` | polynomials with rational coefficients, Bernstein certificates, Lemma 12.11 |
| `Separatrix/Borel/` | the function $G_{M,p}$ of Definition 1.1 and the lower bounds of Section 12 |
| `Separatrix/Laplace/` | Borel and Laplace transforms, the inner equation, Section 11 |
| `Separatrix/Dynamics/` | the dynamical part: the Hamilton–Jacobi equation, the splitting determinant, the Stokes constant, Theorems 1–4 |
| `docs/` | [CORRESPONDENCE.md](docs/CORRESPONDENCE.md): paper and Lean; [FILES.md](docs/FILES.md): what each file contains |
| `blueprint/` | the statements of the long version of the paper with the names of the Lean theorems |
| `scripts/` | the checks, the generator of `STATEMENTS.md`, the generator of the certificates |

The certificate of Lemma 12.11 was first verified by two Python programs, which are published separately:
<https://doi.org/10.5281/zenodo.24615549>. The verification in Lean does not depend on them.

## Authorship

The author of the paper is Aleksandr Gulkanov. The formalization was carried out with the help of Claude (Anthropic).

## License

Copyright 2026 Aleksandr Gulkanov. Released under the Apache License, Version 2.0; see [LICENSE](LICENSE).
