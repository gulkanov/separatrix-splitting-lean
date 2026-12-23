module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Polynomials with rational coefficients as lists

A polynomial is a list of rational coefficients, constant term first. The operations below are
computable, so that the kernel can evaluate them on concrete data (`decide +kernel`). Each
operation comes with a theorem describing its value at a real point, `ev`:

* `ev_add`, `ev_smul`, `ev_sub`, `ev_mul`, `ev_pow`, `ev_shift`, `ev_drop`;
* `integral_ev`: `∫₀ˢ p(t) dt = ev (integ p) s`, the operation `1 * p` of the paper;
* `integral_conv`: `∫₀ˢ p(t) q(s - t) dt = ev (conv p q) s`, the convolution `p * q`;
* `Cert.pos`, `Cert.nonneg`: a polynomial is positive (nonnegative) on `[0, 1]` if it has
  a certificate in Bernstein form on the pieces of a partition of `[0, 1]`.

Nothing here is specific to the paper.
-/

@[expose] public section

namespace Separatrix.Poly

/-! ## Operations -/

def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

def sub (p q : List ℚ) : List ℚ := add p (smul (-1) q)

def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

def pow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => mul p (pow p n)

/-- Multiplication by `s ^ n`. -/
def shift (n : ℕ) (p : List ℚ) : List ℚ := List.replicate n 0 ++ p

/-- The sum of a list of polynomials. -/
def sum (ps : List (List ℚ)) : List ℚ := ps.foldr add []

def intAux : List ℚ → ℕ → List ℚ
  | [], _ => []
  | a :: p, k => a / (k + 1) :: intAux p (k + 1)

/-- The coefficients of `s ↦ ∫₀ˢ p(t) dt`. -/
def integ (p : List ℚ) : List ℚ := 0 :: intAux p 0

/-- `beta x y = x! y! / (x + y + 1)!`, so that `∫₀ˢ tˣ (s - t)ʸ dt = beta x y * s ^ (x + y + 1)`. -/
def beta (x y : ℕ) : ℚ := (x.factorial * y.factorial : ℚ) / ((x + y + 1).factorial : ℚ)

def convRow (a : ℚ) (x : ℕ) : List ℚ → ℕ → List ℚ
  | [], _ => []
  | b :: q, y => add (shift (x + y + 1) [a * b * beta x y]) (convRow a x q (y + 1))

def convAux : List ℚ → ℕ → List ℚ → List ℚ
  | [], _, _ => []
  | a :: p, x, q => add (convRow a x q 0) (convAux p (x + 1) q)

/-- The coefficients of `s ↦ ∫₀ˢ p(t) q(s - t) dt`. -/
def conv (p q : List ℚ) : List ℚ := convAux p 0 q

/-- All coefficients vanish. -/
def isZero (p : List ℚ) : Bool := p.all (fun a => decide (a = 0))

/-- Value at a rational point. -/
def evQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, r => a + r * evQ p r

/-! ## Values at real points -/

/-- The value of the polynomial at a real point (Horner's scheme). -/
noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, s => (a : ℝ) + s * ev p s

@[simp] theorem ev_nil (s : ℝ) : ev [] s = 0 := rfl

@[simp] theorem ev_cons (a : ℚ) (p : List ℚ) (s : ℝ) : ev (a :: p) s = (a : ℝ) + s * ev p s := rfl

theorem ev_add (p q : List ℚ) (s : ℝ) : ev (add p q) s = ev p s + ev q s := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih]; push_cast; ring

theorem ev_smul (c : ℚ) (p : List ℚ) (s : ℝ) : ev (smul c p) s = (c : ℝ) * ev p s := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    simp only [smul, List.map_cons, ev_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem ev_sub (p q : List ℚ) (s : ℝ) : ev (sub p q) s = ev p s - ev q s := by
  simp only [sub, ev_add, ev_smul]; push_cast; ring

theorem ev_mul (p q : List ℚ) (s : ℝ) : ev (mul p q) s = ev p s * ev q s := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih]; push_cast; ring

theorem ev_pow (p : List ℚ) (n : ℕ) (s : ℝ) : ev (pow p n) s = ev p s ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow, ev_mul, ih]; ring

theorem ev_shift (n : ℕ) (p : List ℚ) (s : ℝ) : ev (shift n p) s = s ^ n * ev p s := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    simp only [shift, List.replicate_succ, List.cons_append, ev_cons, Rat.cast_zero,
      zero_add] at ih ⊢
    rw [ih]; ring

theorem ev_sum (ps : List (List ℚ)) (s : ℝ) : ev (sum ps) s = (ps.map (ev · s)).sum := by
  induction ps with
  | nil => simp [sum]
  | cons p ps ih =>
    simp only [sum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ev_add, ih]

theorem ev_eq_zero_of_isZero {p : List ℚ} (h : isZero p = true) (s : ℝ) : ev p s = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, ih h.2]

theorem ev_eq_of_isZero_sub {p q : List ℚ} (h : isZero (sub p q) = true) (s : ℝ) :
    ev p s = ev q s := by
  have := ev_eq_zero_of_isZero h s
  rw [ev_sub] at this
  linarith

/-- If the first `n` coefficients vanish, then `p = sⁿ · (p without them)`. -/
theorem ev_drop {p : List ℚ} {n : ℕ} (h : isZero (p.take n) = true) (s : ℝ) :
    ev p s = s ^ n * ev (p.drop n) s := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => simp
    | cons a p =>
      simp only [List.take_succ_cons, isZero, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at h
      simp only [ev_cons, List.drop_succ_cons, h.1, Rat.cast_zero, zero_add]
      rw [ih h.2]; ring

theorem ev_cast (p : List ℚ) (r : ℚ) : ev p (r : ℝ) = (evQ p r : ℝ) := by
  induction p with
  | nil => simp [evQ]
  | cons a p ih => simp [evQ, ih]

theorem ev_one (p : List ℚ) : ev p 1 = (p.sum : ℝ) := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]

theorem continuous_ev (p : List ℚ) : Continuous (ev p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    have : ev (a :: p) = fun s => (a : ℝ) + s * ev p s := rfl
    rw [this]
    exact continuous_const.add (continuous_id.mul ih)

/-! ## Integrals -/

theorem beta_succ_right (x y : ℕ) : beta x (y + 1) = beta x y - beta (x + 1) y := by
  have h1 : x + (y + 1) + 1 = (x + y + 1) + 1 := by ring
  have h2 : x + 1 + y + 1 = (x + y + 1) + 1 := by ring
  simp only [beta, h1, h2, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Beta integral for natural exponents. -/
theorem integral_pow_mul_pow_sub (x y : ℕ) (s : ℝ) :
    ∫ t in (0:ℝ)..s, t ^ x * (s - t) ^ y = (beta x y : ℝ) * s ^ (x + y + 1) := by
  induction y generalizing x with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, beta, Nat.factorial_zero, Nat.cast_one,
      add_zero, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  | succ y ih =>
    have h : ∀ t : ℝ, t ^ x * (s - t) ^ (y + 1)
        = s * (t ^ x * (s - t) ^ y) - t ^ (x + 1) * (s - t) ^ y := by
      intro t; ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, ih x, ih (x + 1),
      beta_succ_right]
    · push_cast; ring
    · exact (by fun_prop : Continuous fun t : ℝ => s * (t ^ x * (s - t) ^ y)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ (x + 1) * (s - t) ^ y).intervalIntegrable _ _

theorem integral_pow_mul_ev (p : List ℚ) (k : ℕ) (s : ℝ) :
    ∫ t in (0:ℝ)..s, t ^ k * ev p t = s ^ (k + 1) * ev (intAux p k) s := by
  induction p generalizing k with
  | nil => simp [intAux]
  | cons a p ih =>
    have h : ∀ t : ℝ, t ^ k * ev (a :: p) t = (a : ℝ) * t ^ k + t ^ (k + 1) * ev p t := by
      intro t; simp only [ev_cons]; ring
    simp_rw [h]
    have hc := continuous_ev p
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
      ih (k + 1)]
    · simp only [intAux, ev_cons]
      push_cast
      field_simp
      ring
    · exact (by fun_prop : Continuous fun t : ℝ => (a : ℝ) * t ^ k).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ (k + 1) * ev p t).intervalIntegrable _ _

/-- `∫₀ˢ p = ev (integ p) s`. -/
theorem integral_ev (p : List ℚ) (s : ℝ) : ∫ t in (0:ℝ)..s, ev p t = ev (integ p) s := by
  have := integral_pow_mul_ev p 0 s
  simp only [pow_zero, one_mul, zero_add, pow_one] at this
  rw [this, integ, ev_cons]
  simp

theorem integral_convRow (a : ℚ) (x : ℕ) (q : List ℚ) (y : ℕ) (s : ℝ) :
    ∫ t in (0:ℝ)..s, (a : ℝ) * t ^ x * ((s - t) ^ y * ev q (s - t)) = ev (convRow a x q y) s := by
  induction q generalizing y with
  | nil => simp [convRow]
  | cons b q ih =>
    have h : ∀ t : ℝ, (a : ℝ) * t ^ x * ((s - t) ^ y * ev (b :: q) (s - t))
        = ((a * b : ℚ) : ℝ) * (t ^ x * (s - t) ^ y)
          + (a : ℝ) * t ^ x * ((s - t) ^ (y + 1) * ev q (s - t)) := by
      intro t; simp only [ev_cons]; push_cast; ring
    simp_rw [h]
    have hc := continuous_ev q
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      integral_pow_mul_pow_sub, ih (y + 1)]
    · simp only [convRow, ev_add, ev_shift, ev_cons, ev_nil]
      push_cast
      ring
    · exact (by fun_prop : Continuous fun t : ℝ =>
        ((a * b : ℚ) : ℝ) * (t ^ x * (s - t) ^ y)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (a : ℝ) * t ^ x * ((s - t) ^ (y + 1) * ev q (s - t))).intervalIntegrable _ _

theorem integral_convAux (p : List ℚ) (x : ℕ) (q : List ℚ) (s : ℝ) :
    ∫ t in (0:ℝ)..s, t ^ x * ev p t * ev q (s - t) = ev (convAux p x q) s := by
  induction p generalizing x with
  | nil => simp [convAux]
  | cons a p ih =>
    have h : ∀ t : ℝ, t ^ x * ev (a :: p) t * ev q (s - t)
        = (a : ℝ) * t ^ x * ((s - t) ^ 0 * ev q (s - t))
          + t ^ (x + 1) * ev p t * ev q (s - t) := by
      intro t; simp only [ev_cons, pow_zero, one_mul]; ring
    simp_rw [h]
    have hp := continuous_ev p
    have hq := continuous_ev q
    rw [intervalIntegral.integral_add, integral_convRow, ih (x + 1)]
    · simp only [convAux, ev_add]
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (a : ℝ) * t ^ x * ((s - t) ^ 0 * ev q (s - t))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ =>
        t ^ (x + 1) * ev p t * ev q (s - t)).intervalIntegrable _ _

/-- `∫₀ˢ p(t) q(s - t) dt = ev (conv p q) s`. -/
theorem integral_conv (p q : List ℚ) (s : ℝ) :
    ∫ t in (0:ℝ)..s, ev p t * ev q (s - t) = ev (conv p q) s := by
  have := integral_convAux p 0 q s
  simp only [pow_zero, one_mul] at this
  exact this

/-! ## Bernstein certificates -/

def bernAux (a b : ℚ) (n : ℕ) : List ℚ → ℕ → List ℚ
  | [], _ => []
  | c :: cs, k =>
    add (smul c (mul (pow [-a, 1] k) (pow [b, -1] (n - k)))) (bernAux a b n cs (k + 1))

/-- `∑ₖ cₖ (s - a)ᵏ (b - s)ⁿ⁻ᵏ`. -/
def bern (a b : ℚ) (n : ℕ) (cs : List ℚ) : List ℚ := bernAux a b n cs 0

@[simp] theorem ev_lin_left (a : ℚ) (s : ℝ) : ev [-a, 1] s = s - a := by simp; ring

@[simp] theorem ev_lin_right (b : ℚ) (s : ℝ) : ev [b, -1] s = b - s := by simp; ring

theorem ev_bernAux_nonneg (a b : ℚ) (n : ℕ) (cs : List ℚ) (k : ℕ) (hc : ∀ c ∈ cs, 0 ≤ c)
    {s : ℝ} (hs : (a : ℝ) ≤ s ∧ s ≤ b) : 0 ≤ ev (bernAux a b n cs k) s := by
  induction cs generalizing k with
  | nil => simp [bernAux]
  | cons c cs ih =>
    simp only [bernAux, ev_add, ev_smul, ev_mul, ev_pow, ev_lin_left, ev_lin_right]
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast hc c (by simp)
    have h2 : (0 : ℝ) ≤ s - a := by linarith [hs.1]
    have h3 : (0 : ℝ) ≤ b - s := by linarith [hs.2]
    have := ih (k + 1) (fun c' hc' => hc c' (by simp [hc']))
    exact add_nonneg (mul_nonneg h1 (mul_nonneg (pow_nonneg h2 _) (pow_nonneg h3 _))) this

/-- A certificate of positivity (nonnegativity) on `[0, 1]`: a partition `breaks` of `[0, 1]`
and, on each of its pieces `[a, b]`, the coefficients of the polynomial in the basis
`(s - a)ᵏ (b - s)ⁿ⁻ᵏ`. -/
structure Cert where
  deg : ℕ
  breaks : List ℚ
  coeffs : List (List ℚ)

def checkPiece (q : List ℚ) (n : ℕ) (strict : Bool) (a b : ℚ) (cs : List ℚ) : Bool :=
  decide (a < b) && isZero (sub (bern a b n cs) q) && cs.all (fun c => decide (0 ≤ c)) &&
    (!strict || (decide (0 < cs.headD 0) && decide (0 < evQ q b)))

def checkPieces (q : List ℚ) (n : ℕ) (strict : Bool) : List ℚ → List (List ℚ) → Bool
  | [_], [] => true
  | a :: b :: rest, cs :: css =>
    checkPiece q n strict a b cs && checkPieces q n strict (b :: rest) css
  | _, _ => false

def Cert.check (c : Cert) (q : List ℚ) (strict : Bool) : Bool :=
  c.breaks.head? == some 0 && c.breaks.getLast? == some 1 &&
    checkPieces q c.deg strict c.breaks c.coeffs

/-- What a certificate gives at a point. -/
def Good (strict : Bool) (v : ℝ) : Prop := if strict then 0 < v else 0 ≤ v

theorem checkPiece_spec {q : List ℚ} {n : ℕ} {strict : Bool} {a b : ℚ} {cs : List ℚ}
    (h : checkPiece q n strict a b cs = true) {s : ℝ} (hs : (a : ℝ) ≤ s ∧ s ≤ b) :
    Good strict (ev q s) := by
  simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hab, hz⟩, hc⟩, hstr⟩ := h
  have heq : ev q s = ev (bern a b n cs) s := (ev_eq_of_isZero_sub hz s).symm
  have hnn : 0 ≤ ev (bern a b n cs) s := ev_bernAux_nonneg a b n cs 0 hc hs
  cases strict with
  | false =>
    simp only [Good, Bool.false_eq_true, ↓reduceIte]
    linarith
  | true =>
    simp only [Good, ↓reduceIte]
    simp only [Bool.true_eq_false, false_or] at hstr
    obtain ⟨hhead, hend⟩ := hstr
    rcases hs.2.lt_or_eq with hlt | heqb
    · -- `s < b`: the first term is positive
      cases cs with
      | nil => simp at hhead
      | cons c cs =>
        simp only [List.headD_cons] at hhead
        rw [heq]
        simp only [bern, bernAux, ev_add, ev_smul, ev_mul, ev_pow, ev_lin_left, ev_lin_right,
          pow_zero, Nat.sub_zero, one_mul]
        have h1 : (0 : ℝ) < c := by exact_mod_cast hhead
        have h3 : (0 : ℝ) < b - s := by linarith
        have := ev_bernAux_nonneg a b n cs 1 (fun c' hc' => hc c' (by simp [hc'])) hs
        exact add_pos_of_pos_of_nonneg (mul_pos h1 (pow_pos h3 _)) this
    · -- `s = b`: the value at `b` is positive
      rw [heqb, ev_cast]
      exact_mod_cast hend

theorem checkPieces_spec {q : List ℚ} {n : ℕ} {strict : Bool} :
    ∀ (a b : ℚ) (rest : List ℚ) (css : List (List ℚ)),
      checkPieces q n strict (a :: b :: rest) css = true →
      ∀ s : ℝ, (a : ℝ) ≤ s → s ≤ ((b :: rest).getLast (by simp) : ℚ) → Good strict (ev q s) := by
  intro a b rest
  induction rest generalizing a b with
  | nil =>
    intro css h s h1 h2
    match css, h with
    | [cs], h =>
      simp only [checkPieces, Bool.and_true] at h
      exact checkPiece_spec h ⟨h1, by simpa using h2⟩
    | cs :: c2 :: css, h => simp [checkPieces] at h
  | cons c rest ih =>
    intro css h s h1 h2
    match css, h with
    | cs :: css, h =>
      simp only [checkPieces, Bool.and_eq_true] at h
      rcases le_or_gt s b with hsb | hsb
      · exact checkPiece_spec h.1 ⟨h1, hsb⟩
      · exact ih b c css h.2 s hsb.le (by simpa using h2)

theorem Cert.spec {c : Cert} {q : List ℚ} {strict : Bool} (h : c.check q strict = true)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Good strict (ev q s) := by
  simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hhead, hlast⟩, hp⟩ := h
  match hb : c.breaks, hhead, hlast, hp with
  | a :: b :: rest, hhead, hlast, hp =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have hl : (b :: rest).getLast (by simp) = 1 := by
      rw [List.getLast?_eq_some_getLast (by simp)] at hlast
      simp only [List.getLast_cons_cons, Option.some.injEq] at hlast
      simpa using hlast
    refine checkPieces_spec a b rest c.coeffs hp s ?_ ?_
    · rw [hhead]; simpa using hs.1
    · rw [hl]; simpa using hs.2
  | [a], hhead, hlast, hp => simp_all
  | [], hhead, hlast, hp => simp_all

theorem Cert.pos {c : Cert} {q : List ℚ} (h : c.check q true = true) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < ev q s := by
  have := Cert.spec h hs
  simpa [Good] using this

theorem Cert.nonneg {c : Cert} {q : List ℚ} (h : c.check q false = true) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ev q s := by
  have := Cert.spec h hs
  simpa [Good] using this

end Separatrix.Poly
