import Separatrix.Certificate.Lists

/-!
Prints the 37 polynomials of Lemma 12.11 as Lean computes them from the definitions, one per
line: `name  deg-check  [num/den, ...]`. The output is read by `gen_certificate.py`, which finds
Bernstein certificates for them. Not part of the proof.

Run from the project folder: `lake env lean scripts/DumpPolys.lean > scripts/polys.txt`
-/

open Separatrix.Poly Separatrix.Certificate

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"
def showP (p : List ℚ) : String := "[" ++ ", ".intercalate (p.map showQ) ++ "]"

/-- name, polynomial, strict? -/
def polys : List (String × List ℚ × Bool) :=
  [("M1", polyM1, false), ("M5", polyM5, false), ("Md", polyMd, false), ("Mdm", polyMdm, false)] ++
  (List.finRange 6).flatMap (fun i =>
    [(s!"gD{i.val}", lcubic (tabD i), true), (s!"gN{i.val}", lcubic (tabN i), true)]) ++
  [("gS", lcubic tabS, true)] ++
  (List.finRange 6).flatMap (fun i =>
    [(s!"QD{i.val}", polyQD i, true), (s!"QN{i.val}", polyQN i, true)]) ++
  [("QS", polyQS, true)] ++
  (List.finRange 6).map (fun i => (s!"T{i.val}", polyT i, false)) ++
  [("TS", polyTS, false)]

/-- The coefficients dropped by the division by a power of `s` (must be zero). -/
def dropped : List (String × List ℚ) :=
  [("Md", polyMdFull.take 2), ("Mdm", polyMdmFull.take 2), ("QS", polyQSFull.take 3),
   ("TS", polyTSFull.take 2)] ++
  (List.finRange 6).flatMap (fun i =>
    [(s!"QD{i.val}", (polyQDFull i).take (pexp i)), (s!"QN{i.val}", (polyQNFull i).take (pexp i + 1)),
     (s!"T{i.val}", (polyTFull i).take (pexp i - 1))])

#eval do
  for x in polys do
    let (n, p, strict) := x
    IO.println s!"POLY {n} {cond strict "strict" "nonneg"} {showP p}"
  for (n, p) in dropped do
    IO.println s!"DROPPED {n} {showP p}"
  IO.println s!"INTEGRAL_U1 {showQ (integ (lU 1)).sum}"
  IO.println s!"U1 {showP (lU 1)}"
