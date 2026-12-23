module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Definition 1.1: the functions `Ŷ`, `Q̂`, `Ê` and `G_{M,p}`

Equation numbers refer to the English version of the paper.

A real even trigonometric polynomial `θ ↦ Σ_n c_n e^{inθ}` is given by its Fourier coefficients
(`TrigPoly`). The paper's sums over `n₁ + n₂ = n` run over even integers. They are finite because
`Ŷ^{[n]}_{(j)} = 0` for `|n| > j deg M`. In Lean they run over even `n₁` with `|n₁| ≤ j d`, where
`d` is a bound for the degree of `M`; the lemma `Yhat_eq_zero_of_deg_lt` shows that no nonzero
term is lost.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open scoped Real

/-- A real even trigonometric polynomial `θ ↦ Σ_n c_n e^{inθ}`, given by its real Fourier
coefficients `c_n`, with `c_{-n} = c_n` and `c_n = 0` for `|n| > deg`. The number `deg` is a bound
for the degree. -/
structure TrigPoly where
  coeff : ℤ → ℝ
  deg : ℕ
  coeff_neg : ∀ n, coeff (-n) = coeff n
  coeff_eq_zero : ∀ n : ℤ, (deg : ℤ) < |n| → coeff n = 0

namespace TrigPoly

/-- Zero mean: `c_0 = 0`. -/
def MeanZero (M : TrigPoly) : Prop := M.coeff 0 = 0

/-- Period `π`: only even harmonics. -/
def PeriodPi (M : TrigPoly) : Prop := ∀ n : ℤ, Odd n → M.coeff n = 0

/-- Only odd harmonics. -/
def OddHarmonics (p : TrigPoly) : Prop := ∀ k : ℤ, Even k → p.coeff k = 0

/-- `cos mθ = (e^{imθ} + e^{-imθ}) / 2`. -/
def cos (m : ℕ) : TrigPoly where
  coeff n := (if n = m then 1 / 2 else 0) + (if n = -m then 1 / 2 else 0)
  deg := m
  coeff_neg n := by
    rw [add_comm]
    congr 1
    · simp only [neg_inj]
    · simp only [neg_eq_iff_eq_neg]
  coeff_eq_zero n h := by
    have h1 : n ≠ m := by
      rintro rfl
      simp at h
    have h2 : n ≠ -m := by
      rintro rfl
      simp at h
    simp [h1, h2]

/-- The trigonometric polynomial `c M`. -/
def smul (c : ℝ) (M : TrigPoly) : TrigPoly where
  coeff n := c * M.coeff n
  deg := M.deg
  coeff_neg n := by rw [M.coeff_neg]
  coeff_eq_zero n h := by rw [M.coeff_eq_zero n h, mul_zero]

end TrigPoly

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

/-- `G_B = G_{cos 2θ, cos θ}` of Theorem 3, formula (1.16). -/
def GB (μ : ℝ) : ℝ := Gfun (TrigPoly.cos 2) (TrigPoly.cos 1) μ

end Separatrix.Borel
