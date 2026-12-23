module

public import Separatrix.Poly
public import Separatrix.Certificate.Defs

/-!
# The objects of Lemma 12.11 as coefficient lists

For each function of `Separatrix.Certificate.Defs` we write its coefficient list and prove
that the list has this function as its value (`ev_lB1`, …, `ev_lU`). The lists are built by the
same formulas as the functions, so that the kernel can compute everything from Table 2.

At the end we define the 37 polynomials of Appendix B, items (a)–(d), as lists computed from
these data by the operations of `Separatrix.Poly`.
-/

@[expose] public section

namespace Separatrix.Certificate

open Separatrix.Poly

/-! ## Data as rational numbers -/

def rPlusQ : ℚ := 141422 / 100000
def rMinusQ : ℚ := 141421 / 100000

/-! ## Coefficient lists -/

def lB1 : List ℚ := smul (rPlusQ / 4) [1, 1, 3 / 4, 1 / 2, 5 / 16, 3 / 16, 7 / 64, 9 / 64]
def lB5 : List ℚ := smul (rPlusQ / 4) [1, -1, 3 / 4, -1 / 2, 5 / 16, -3 / 16, 7 / 64]
/-- `s² (12 - s²) / 16` -/
def lBase : List ℚ := [0, 0, 12 / 16, 0, -1 / 16]
def ldhat : List ℚ := smul (rPlusQ / 2) (mul lBase [1, 0, 1 / 2, 0, 3 / 16, 0, 13 / 144])
def ldhatMinus : List ℚ := smul (rMinusQ / 2) (mul lBase [1, 0, 1 / 2, 0, 3 / 16])
def lBhat (i : Fin 6) : List ℚ := if i = 1 then lB1 else if i = 5 then lB5 else []

def lcubic (c : Fin 4 → ℤ) : List ℚ :=
  [(c 0 : ℚ) / 10 ^ 4, (c 1 : ℚ) / 10 ^ 4, (c 2 : ℚ) / 10 ^ 4, (c 3 : ℚ) / 10 ^ 4]

def lD (i : Fin 6) : List ℚ := shift (pexp i) (lcubic (tabD i))
def lN (i : Fin 6) : List ℚ := shift (pexp i) (lcubic (tabN i))
def lS : List ℚ := shift 1 (lcubic tabS)
def lW (i : Fin 6) : List ℚ := add (add (lBhat i) (lD i)) (if i = 0 then lS else [])
def lU (i : Fin 6) : List ℚ := add (lW i) (lN i)
def lR : List ℚ := add (add (lD 1) (lD 5)) (add (lN 1) (lN 5))
/-- `(k_i - s)²` -/
def lK (i : Fin 6) : List ℚ := [(kfreq i : ℚ) ^ 2, -2 * (kfreq i : ℚ), 1]

/-! ## The lists have the right values -/

theorem ev_lB1 (s : ℝ) : ev lB1 s = B1hat s := by
  simp [lB1, B1hat, ev_smul, Finset.sum_range_succ, rPlusQ, rPlus]
  ring

theorem ev_lB5 (s : ℝ) : ev lB5 s = B5hat s := by
  simp [lB5, B5hat, ev_smul, Finset.sum_range_succ, rPlusQ, rPlus]
  ring

theorem ev_ldhat (s : ℝ) : ev ldhat s = dhat s := by
  simp [ldhat, lBase, dhat, ev_smul, ev_mul, rPlusQ, rPlus]
  ring

theorem ev_ldhatMinus (s : ℝ) : ev ldhatMinus s = dhatMinus s := by
  simp [ldhatMinus, lBase, dhatMinus, ev_smul, ev_mul, rMinusQ, rMinus]
  ring

theorem ev_lBhat (i : Fin 6) (s : ℝ) : ev (lBhat i) s = Bhat i s := by
  unfold lBhat Bhat
  split_ifs <;> simp [ev_lB1, ev_lB5]

theorem ev_lcubic (c : Fin 4 → ℤ) (s : ℝ) : ev (lcubic c) s = cubic c s := by
  simp [lcubic, cubic, Fin.sum_univ_four]
  ring

theorem ev_lD (i : Fin 6) (s : ℝ) : ev (lD i) s = Dbar i s := by
  simp [lD, Dbar, gD, ev_shift, ev_lcubic]

theorem ev_lN (i : Fin 6) (s : ℝ) : ev (lN i) s = Nbar i s := by
  simp [lN, Nbar, gN, ev_shift, ev_lcubic]

theorem ev_lS (s : ℝ) : ev lS s = Sbar s := by
  simp [lS, Sbar, gS, ev_shift, ev_lcubic]

theorem ev_lW (i : Fin 6) (s : ℝ) : ev (lW i) s = Wbar i s := by
  unfold lW Wbar
  rw [ev_add, ev_add, ev_lBhat, ev_lD]
  split_ifs <;> simp [ev_lS]

theorem ev_lU (i : Fin 6) (s : ℝ) : ev (lU i) s = Ubar i s := by
  simp [lU, Ubar, ev_add, ev_lW, ev_lN]

theorem ev_lR (s : ℝ) : ev lR s = Rbar s := by
  simp [lR, Rbar, ev_add, ev_lD, ev_lN]
  ring

theorem ev_lK (i : Fin 6) (s : ℝ) : ev (lK i) s = ((kfreq i : ℝ) - s) ^ 2 := by
  simp [lK]
  ring

/-! ## The 37 polynomials of Appendix B

The polynomials of items (c) and (d) are obtained from the lists `…Full` after division by a
power of `s`; the lemma checks that the dropped coefficients vanish. -/

/-- `M₁ = B̂₁ (2 - s)² - r₊`, item (a). -/
def polyM1 : List ℚ := sub (mul lB1 [4, -4, 1]) [rPlusQ]
/-- `M₅ = B̂₅ (2 + s)² - r₊`, item (a). -/
def polyM5 : List ℚ := sub (mul lB5 [4, 4, 1]) [rPlusQ]
/-- `2 (4 - s²)² d̂ - r₊ s² (12 - s²) = s² M_d`, item (a). -/
def polyMdFull : List ℚ :=
  sub (smul 2 (mul ldhat [16, 0, -8, 0, 1])) (smul rPlusQ [0, 0, 12, 0, -1])
def polyMd : List ℚ := polyMdFull.drop 2
/-- `r₋ s² (12 - s²) - 2 (4 - s²)² d̂₋ = s² M_{d-}`, item (a). -/
def polyMdmFull : List ℚ :=
  sub (smul rMinusQ [0, 0, 12, 0, -1]) (smul 2 (mul ldhatMinus [16, 0, -8, 0, 1]))
def polyMdm : List ℚ := polyMdmFull.drop 2

/-- `(k_i - s)² D̄_i - r₊ 1*(Ū_{i-1} + Ū_{i+1}) = s^{p_i} Q^D_i`, item (c). -/
def polyQDFull (i : Fin 6) : List ℚ :=
  sub (mul (lK i) (lD i)) (smul rPlusQ (integ (add (lU (i - 1)) (lU (i + 1)))))
def polyQD (i : Fin 6) : List ℚ := (polyQDFull i).drop (pexp i)

/-- `s N̄_i - ∑_h (s W̄_h) * Ū_{i-h} = s^{p_i + 1} Q^N_i`, item (c). -/
def polyQNFull (i : Fin 6) : List ℚ :=
  sub (shift 1 (lN i))
    (sum ((List.finRange 6).map fun h => Poly.conv (shift 1 (lW h)) (lU (i - h))))
def polyQN (i : Fin 6) : List ℚ := (polyQNFull i).drop (pexp i + 1)

/-- `s² S̄ - r₊ 1*(d̂ + R̄) = s³ Q^S`, item (c). -/
def polyQSFull : List ℚ := sub (shift 2 lS) (smul rPlusQ (integ (add ldhat lR)))
def polyQS : List ℚ := polyQSFull.drop 3

/-- `(r₋/2)(Ū_{i-1} + Ū_{i+1}) - 1*Ū_i = s^{p_i - 1} T_i`, item (d). -/
def polyTFull (i : Fin 6) : List ℚ :=
  sub (smul (rMinusQ / 2) (add (lU (i - 1)) (lU (i + 1)))) (integ (lU i))
def polyT (i : Fin 6) : List ℚ := (polyTFull i).drop (pexp i - 1)

/-- `(r₋/2)(d̂₋ + R̄) - 1*Ū₀ = s² T_S`, item (d). -/
def polyTSFull : List ℚ := sub (smul (rMinusQ / 2) (add ldhatMinus lR)) (integ (lU 0))
def polyTS : List ℚ := polyTSFull.drop 2

end Separatrix.Certificate
