module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The objects of Lemma 12.11 (certificate)

Definitions of Sections 12.5 and 12.6 of the paper, written as close to the text as possible.
Equation numbers refer to the English version of the paper.

All functions are polynomials in `s`. The convolution operations of the paper are
`one_conv a s = (1 * a)(s) = ∫₀ˢ a(t) dt` and `conv a b s = (a * b)(s) = ∫₀ˢ a(t) b(s - t) dt`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Certificate

/-- `r₊ = 141422/100000` (Section 12.5). -/
def rPlus : ℝ := 141422 / 100000

/-- `r₋ = 141421/100000` (Section 12.5). -/
def rMinus : ℝ := 141421 / 100000

/-- `κ₀ = 6142921/102400000` (Theorem 3 and formula (12.1)). -/
def kappa0 : ℝ := 6142921 / 102400000

/-- The frequencies `(k₀, …, k₅) = (12, 2, 4, 6, -4, -2)` of formula (12.21). -/
def kfreq : Fin 6 → ℤ := ![12, 2, 4, 6, -4, -2]

/-- `K_i(s) = 2 / (k_i - s)²`, formula (12.21). -/
def K (i : Fin 6) (s : ℝ) : ℝ := 2 / ((kfreq i : ℝ) - s) ^ 2

/-- `p_i = 1` for even `i` and `p_i = 2` for odd `i` (Section 12.6). -/
def pexp (i : Fin 6) : ℕ := if (i : ℕ) % 2 = 0 then 1 else 2

/-! ## The majorants (12.26) -/

def B1hat (s : ℝ) : ℝ :=
  rPlus / 4 * (∑ k ∈ Finset.range 7, ((k : ℝ) + 1) * (s / 2) ^ k + 9 / 64 * s ^ 7)

def B5hat (s : ℝ) : ℝ :=
  rPlus / 4 * ∑ k ∈ Finset.range 7, ((k : ℝ) + 1) * (-s / 2) ^ k

def dhat (s : ℝ) : ℝ :=
  rPlus / 2 * (s ^ 2 * (12 - s ^ 2) / 16) * (1 + s ^ 2 / 2 + 3 * s ^ 4 / 16 + 13 / 144 * s ^ 6)

def dhatMinus (s : ℝ) : ℝ :=
  rMinus / 2 * (s ^ 2 * (12 - s ^ 2) / 16) * (1 + s ^ 2 / 2 + 3 * s ^ 4 / 16)

/-- `B̂_i`, with `B̂_i = 0` for `i ≠ 1, 5` (Section 12.5). -/
def Bhat (i : Fin 6) (s : ℝ) : ℝ := if i = 1 then B1hat s else if i = 5 then B5hat s else 0

/-! ## The upper functions (12.28) and Table 2 -/

/-- Table 2: numerators of the coefficients of `1, s, s², s³` in `g^D_i`. -/
def tabD : Fin 6 → Fin 4 → ℤ :=
  ![![73, 24, -15, 70], ![1334, 3252, -5707, 9421], ![320, 550, -635, 1326],
    ![40, 21, -9, 49], ![328, -313, 229, -56], ![1393, -1438, 1108, -304]]

/-- Table 2: numerators of the coefficients of `1, s, s², s³` in `g^N_i`. -/
def tabN : Fin 6 → Fin 4 → ℤ :=
  ![![1302, 299, -152, 1647], ![1147, 502, -30, 803], ![642, 1079, -1095, 2639],
    ![202, 40, 4, 231], ![655, -610, 484, -46], ![1150, -344, 303, 110]]

/-- Table 2: numerators of the coefficients of `1, s, s², s³` in `g^S`. -/
def tabS : Fin 4 → ℤ := ![5132, 409, 71, 2285]

/-- The cubic polynomial with coefficients `c_j / 10⁴`. -/
def cubic (c : Fin 4 → ℤ) (s : ℝ) : ℝ := ∑ j : Fin 4, (c j : ℝ) / 10 ^ 4 * s ^ (j : ℕ)

def gD (i : Fin 6) (s : ℝ) : ℝ := cubic (tabD i) s
def gN (i : Fin 6) (s : ℝ) : ℝ := cubic (tabN i) s
def gS (s : ℝ) : ℝ := cubic tabS s

def Dbar (i : Fin 6) (s : ℝ) : ℝ := s ^ pexp i * gD i s
def Nbar (i : Fin 6) (s : ℝ) : ℝ := s ^ pexp i * gN i s
def Sbar (s : ℝ) : ℝ := s * gS s

/-! ## Formula (12.24) -/

def Wbar (i : Fin 6) (s : ℝ) : ℝ := Bhat i s + Dbar i s + if i = 0 then Sbar s else 0
def Ubar (i : Fin 6) (s : ℝ) : ℝ := Wbar i s + Nbar i s
def Rbar (s : ℝ) : ℝ := Dbar 1 s + Dbar 5 s + Nbar 1 s + Nbar 5 s

/-! ## The operations `1 * a` and `a * b` -/

/-- `(1 * a)(s) = ∫₀ˢ a(t) dt`. -/
def one_conv (a : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, a t

/-- `(a * b)(s) = ∫₀ˢ a(t) b(s - t) dt`. -/
def conv (a b : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, a t * b (s - t)

/-! ## The conditions of Proposition 12.9 -/

/-- Inequalities (12.23) for the majorants, on `(0, 1]`. -/
def Majorants : Prop :=
  ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    rPlus / (2 - s) ^ 2 ≤ B1hat s ∧ rPlus / (2 + s) ^ 2 ≤ B5hat s ∧
    rPlus * s ^ 2 * (12 - s ^ 2) / (2 * (4 - s ^ 2) ^ 2) ≤ dhat s ∧
    0 ≤ dhatMinus s ∧ dhatMinus s ≤ rMinus * s ^ 2 * (12 - s ^ 2) / (2 * (4 - s ^ 2) ^ 2)

/-- Conditions (I) with strict inequalities, on `(0, 1]`. Class indices are taken modulo 6. -/
def CondI : Prop :=
  ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    (∀ i : Fin 6,
      K i s * (rPlus / 2) * one_conv (fun t => Ubar (i - 1) t + Ubar (i + 1) t) s < Dbar i s) ∧
    (∀ i : Fin 6,
      ∑ h : Fin 6, conv (fun t => t * Wbar h t) (Ubar (i - h)) s < s * Nbar i s) ∧
    rPlus * one_conv (fun t => dhat t + Rbar t) s < s ^ 2 * Sbar s

/-- Conditions (II), on `(0, 1]`. -/
def CondII : Prop :=
  ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    (∀ i : Fin 6, one_conv (Ubar i) s ≤ rMinus / 2 * (Ubar (i - 1) s + Ubar (i + 1) s)) ∧
    one_conv (Ubar 0) s ≤ rMinus / 2 * (dhatMinus s + Rbar s)

/-- `f` is bounded on `(0, 1]`. -/
def BoundedOn01 (f : ℝ → ℝ) : Prop := ∃ C, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |f s| ≤ C

/-- The other hypotheses of Proposition 12.9 on these functions. Section 12.5 asks that
`B̂₁, B̂₅, d̂, d̂₋` be bounded on `(0, 1]` and that `D̄_i, N̄_i, S̄` be nonnegative, bounded and
measurable on `(0, 1]`; by the conventions of Section 12 all functions considered there are
measurable. Measurability is stated on all of `ℝ`, which implies measurability on `(0, 1]`. -/
def Regularity : Prop :=
  (BoundedOn01 B1hat ∧ BoundedOn01 B5hat ∧ BoundedOn01 dhat ∧ BoundedOn01 dhatMinus) ∧
  (Measurable B1hat ∧ Measurable B5hat ∧ Measurable dhat ∧ Measurable dhatMinus) ∧
  (∀ s ∈ Set.Ioc (0 : ℝ) 1, (∀ i, 0 ≤ Dbar i s) ∧ (∀ i, 0 ≤ Nbar i s) ∧ 0 ≤ Sbar s) ∧
  ((∀ i, BoundedOn01 (Dbar i)) ∧ (∀ i, BoundedOn01 (Nbar i)) ∧ BoundedOn01 Sbar) ∧
  ((∀ i, Measurable (Dbar i)) ∧ (∀ i, Measurable (Nbar i)) ∧ Measurable Sbar)

end Separatrix.Certificate
