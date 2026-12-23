module

public import Separatrix.Laplace.CoeffParam
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The coefficients `γ_j` as polynomials in `t`; the series `v`, `w` (Section 11.1)

`Sol M p` collects what Section 11.1 uses about the Taylor coefficients `γ_j(t)` of `γ^u` (or of
`γ^s`) for the profiles `g_t = M + t p`: for each real `t` a domain `D t` (open, convex, containing
the ray `x → +∞` and a ray along which `Re x → -∞`, the same rays for finitely many `t`), the
regularity `Reg` of Lemma 11.3, the bound `|γ_j| ≤ C_j/|x|`, `γ_0 = 0` and equation (11.7).

* `lag n l`, `lagB n l`: the Lagrange basis for the nodes `t = 0, 1, …, n`; `PolyLE n F`: `F` is a
  polynomial in `t` of degree at most `n`, and then `F` is determined by its values at the nodes
  (`PolyLE.interp`).
* `Sol.interp`: **`γ_j(t)` is a polynomial in `t` of degree at most `j`**, namely
  `γ_j(t) = Σ_l ℓ_l(t) γ_j(l)` on `D t ∩ D 0 ∩ … ∩ D j`. As in the paper: by induction on `j`
  the right-hand side of (11.7) is a polynomial in `t` of degree at most `j`, so both sides solve
  the same equation, and they coincide by Lemma 11.3.
* `Sol.v j = γ_j(0)`, `Sol.w j = Σ_l ℓ_l'(0) γ_j(l)` (the coefficient of `t`), formula (11.8)
  (`Sol.eq_11_8`), and the linearized equation (11.9) for `w` order by order (`Sol.eq_11_9`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex MeasureTheory Filter Topology Metric Finset Polynomial
open scoped Real Interval

/-! ## Lagrange interpolation at the nodes `0, 1, …, n` -/

/-- The Lagrange basis polynomial `ℓ^{(n)}_l` for the nodes `0, 1, …, n`. -/
def lagB (n l : ℕ) : Polynomial ℂ := Lagrange.basis (range (n + 1)) (fun i : ℕ => (i : ℂ)) l

/-- `ℓ^{(n)}_l(t)` for real `t`. -/
def lag (n l : ℕ) (t : ℝ) : ℂ := (lagB n l).eval (t : ℂ)

theorem injOn_natCast (n : ℕ) : Set.InjOn (fun i : ℕ => (i : ℂ)) (range (n + 1)) :=
  fun _ _ _ _ h => Nat.cast_injective h

theorem lag_node {n l m : ℕ} (hl : l ∈ range (n + 1)) (hm : m ∈ range (n + 1)) :
    lag n l m = if l = m then 1 else 0 := by
  simp only [lag, ofReal_natCast, lagB]
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (injOn_natCast n) hl
  · exact Lagrange.eval_basis_of_ne h hm

theorem lag_zero {n l : ℕ} (hl : l ∈ range (n + 1)) : lag n l 0 = if l = 0 then 1 else 0 := by
  have h := lag_node hl (m := 0) (by simp)
  simpa using h

theorem natDegree_lagB {n l : ℕ} (hl : l ∈ range (n + 1)) : (lagB n l).natDegree = n := by
  rw [lagB, Lagrange.natDegree_basis (injOn_natCast n) hl, card_range, Nat.add_sub_cancel]

theorem hasDerivAt_lag (n l : ℕ) (t : ℝ) :
    HasDerivAt (lag n l) ((derivative (lagB n l)).eval (t : ℂ)) t :=
  ((lagB n l).hasDerivAt (t : ℂ)).comp_ofReal

theorem eval_derivative_zero (P : Polynomial ℂ) : (derivative P).eval 0 = P.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp

/-- `F` is a polynomial in `t` of degree at most `n`. -/
def PolyLE (n : ℕ) (F : ℝ → ℂ) : Prop :=
  ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ t : ℝ, F t = P.eval (t : ℂ)

namespace PolyLE

variable {m n : ℕ} {F G : ℝ → ℂ}

/-- **Lagrange interpolation**: a polynomial of degree at most `n` is determined by its values at
the nodes `0, 1, …, n`. -/
theorem interp (hF : PolyLE n F) (t : ℝ) : F t = ∑ l ∈ range (n + 1), lag n l t * F l := by
  obtain ⟨P, hP, hPF⟩ := hF
  have hdeg : P.degree < ((range (n + 1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  have h := Lagrange.eq_interpolate (injOn_natCast n) hdeg
  rw [hPF t, h, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun l _ => ?_
  simp only [eval_mul, eval_C]
  rw [hPF l, ofReal_natCast]
  simp only [Separatrix.Laplace.lag, lagB]
  ring

theorem mono (h : PolyLE m F) (hmn : m ≤ n) : PolyLE n F := by
  obtain ⟨P, hP, hPF⟩ := h
  exact ⟨P, hP.trans hmn, hPF⟩

theorem const (n : ℕ) (c : ℂ) : PolyLE n fun _ => c :=
  ⟨C c, by rw [natDegree_C]; exact Nat.zero_le n, fun _ => by rw [eval_C]⟩

theorem ofReal : PolyLE 1 fun t => (t : ℂ) :=
  ⟨X, natDegree_X_le, fun _ => by rw [eval_X]⟩

theorem add (h₁ : PolyLE n F) (h₂ : PolyLE n G) : PolyLE n fun t => F t + G t := by
  obtain ⟨P, hP, hPF⟩ := h₁
  obtain ⟨Q, hQ, hQG⟩ := h₂
  exact ⟨P + Q, (natDegree_add_le P Q).trans (max_le hP hQ), fun t => by
    simp only [eval_add, hPF, hQG]⟩

theorem mul (h₁ : PolyLE m F) (h₂ : PolyLE n G) : PolyLE (m + n) fun t => F t * G t := by
  obtain ⟨P, hP, hPF⟩ := h₁
  obtain ⟨Q, hQ, hQG⟩ := h₂
  exact ⟨P * Q, natDegree_mul_le.trans (Nat.add_le_add hP hQ), fun t => by
    simp only [eval_mul, hPF, hQG]⟩

theorem const_mul (c : ℂ) (h : PolyLE n F) : PolyLE n fun t => c * F t := by
  have h' := (const 0 c).mul h
  rw [zero_add] at h'
  exact h'

theorem neg (h : PolyLE n F) : PolyLE n fun t => -F t := by
  have h' := h.const_mul (-1)
  simp only [neg_one_mul] at h'
  exact h'

theorem sub (h₁ : PolyLE n F) (h₂ : PolyLE n G) : PolyLE n fun t => F t - G t := by
  have h := h₁.add h₂.neg
  simp only [← sub_eq_add_neg] at h
  exact h

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, PolyLE n (F i)) :
    PolyLE n fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const n 0
  | insert a s ha ih =>
    have e : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
      funext t
      rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem lag {l : ℕ} (hl : l ∈ range (n + 1)) : PolyLE n (Separatrix.Laplace.lag n l) :=
  ⟨lagB n l, (natDegree_lagB hl).le, fun _ => rfl⟩

/-- A combination `Σ_l ℓ_l(t) c_l` is a polynomial of degree at most `n`. -/
theorem lag_sum (c : ℕ → ℂ) :
    PolyLE n fun t => ∑ l ∈ range (n + 1), Separatrix.Laplace.lag n l t * c l :=
  sum _ fun l hl => by
    have h := (PolyLE.lag hl).mul (const 0 (c l))
    rw [add_zero] at h
    exact h

end PolyLE

/-! ## Solutions of (11.7) for the profiles `M + t p` -/

/-- **Solutions `γ_j(t)` of (11.7)** for the profiles `M + t p`, on domains `D t`: what Section 11.1
uses about the coefficients `γ^u_j` (or `γ^s_j`). -/
structure Sol (M p : ℂ → ℂ) where
  /-- The domain of `γ(t)` in the `x`-plane. -/
  D : ℝ → Set ℂ
  /-- The coefficients `γ_j(t)(x, θ)`. -/
  γ : ℝ → ℕ → ℂ → ℝ → ℂ
  isOpen : ∀ t, IsOpen (D t)
  convex : ∀ t, Convex ℝ (D t)
  /-- Finitely many of the domains contain common rays `x → +∞` and `Re x → -∞`. -/
  rays : ∀ T : Finset ℝ, ∃ x₀ : ℝ, ∃ α : ℝ, Real.cos α < 0 ∧ ∀ t ∈ T, ∀ s : ℝ, 0 ≤ s →
    (x₀ : ℂ) + s ∈ D t ∧ (x₀ : ℂ) + s * cexp (α * I) ∈ D t
  reg : ∀ t j, Reg (D t) (γ t j)
  bound : ∀ t j, ∃ C, ∀ x ∈ D t, ∀ θ : ℝ, ‖γ t j x θ‖ ≤ C / ‖x‖
  zero : ∀ t, ∀ x ∈ D t, ∀ θ : ℝ, γ t 0 x θ = 0
  /-- Equation (11.7). -/
  eq : ∀ t, ∀ x ∈ D t, ∀ θ : ℝ, ∀ j : ℕ,
    x * (deriv (fun y => γ t j y θ) x - I * deriv (fun θ' => γ t j x θ') θ) - 2 * γ t j x θ
      = x * ∑ kl ∈ antidiagonal j, γ t kl.1 x θ * deriv (fun y => γ t kl.2 y θ) x
        - ∑ kl ∈ antidiagonal j, γ t kl.1 x θ * γ t kl.2 x θ
        + if j = 1 then M θ + t * p θ else 0

namespace Sol

variable {M p : ℂ → ℂ} (S : Sol M p)

/-- The common domain `D 0 ∩ D 1 ∩ … ∩ D n` of the nodes. -/
def Dom (n : ℕ) : Set ℂ := {x | ∀ l ∈ range (n + 1), x ∈ S.D l}

theorem isOpen_Dom (n : ℕ) : IsOpen (S.Dom n) := by
  have : S.Dom n = ⋂ l ∈ range (n + 1), S.D l := by
    ext x
    simp [Dom]
  rw [this]
  exact isOpen_biInter_finset fun l _ => S.isOpen l

theorem convex_Dom (n : ℕ) : Convex ℝ (S.Dom n) := by
  have : S.Dom n = ⋂ l ∈ range (n + 1), S.D l := by
    ext x
    simp [Dom]
  rw [this]
  exact convex_iInter₂ fun l _ => S.convex l

theorem Dom_mono {m n : ℕ} (hmn : m ≤ n) {x : ℂ} (hx : x ∈ S.Dom n) : x ∈ S.Dom m :=
  fun l hl => hx l (range_subset_range.mpr (Nat.add_le_add_right hmn 1) hl)

theorem mem_D_of_mem_Dom {n l : ℕ} (hl : l ≤ n) {x : ℂ} (hx : x ∈ S.Dom n) : x ∈ S.D l :=
  hx l (mem_range.mpr (Nat.lt_succ_of_le hl))

/-- The interpolant `γ̂_j(t) = Σ_l ℓ^{(j)}_l(t) γ_j(l)`, defined on `Dom j` for all `t`. -/
def γhat (j : ℕ) (t : ℝ) (x : ℂ) (θ : ℝ) : ℂ := ∑ l ∈ range (j + 1), lag j l t * S.γ l j x θ

/-- The operator `L d = x (∂ₓ - i∂_θ) d - 2d` of (11.7) and of Lemma 11.3. -/
def L (d : ℂ → ℝ → ℂ) (x : ℂ) (θ : ℝ) : ℂ :=
  x * (deriv (fun y => d y θ) x - I * deriv (fun θ' => d x θ') θ) - 2 * d x θ

/-- The right-hand side of (11.7) built from functions `f a`. -/
def rhs (f : ℕ → ℂ → ℝ → ℂ) (j : ℕ) (q : ℂ) (x : ℂ) (θ : ℝ) : ℂ :=
  x * ∑ kl ∈ antidiagonal j, f kl.1 x θ * deriv (fun y => f kl.2 y θ) x
    - ∑ kl ∈ antidiagonal j, f kl.1 x θ * f kl.2 x θ + if j = 1 then q else 0

theorem eq' (t : ℝ) {x : ℂ} (hx : x ∈ S.D t) (θ : ℝ) (j : ℕ) :
    L (S.γ t j) x θ = rhs (S.γ t) j (M θ + t * p θ) x θ :=
  S.eq t x hx θ j

theorem reg_Dom (j : ℕ) {n l : ℕ} (hl : l ≤ n) : Reg (S.Dom n) (S.γ l j) :=
  (S.reg l j).mono fun _ hx => S.mem_D_of_mem_Dom hl hx

theorem reg_γhat (j : ℕ) (t : ℝ) : Reg (S.Dom j) (S.γhat j t) := by
  refine Reg.sum _ fun l hl => ?_
  exact (S.reg_Dom j (Nat.lt_succ_iff.mp (mem_range.mp hl))).const_mul _

/-- `L` is linear on regular functions. -/
theorem L_sub {U : Set ℂ} {d₁ d₂ : ℂ → ℝ → ℂ} (h₁ : Reg U d₁) (h₂ : Reg U d₂) {x : ℂ}
    (hx : x ∈ U) (θ : ℝ) :
    L (fun x θ => d₁ x θ - d₂ x θ) x θ = L d₁ x θ - L d₂ x θ := by
  simp only [L]
  rw [deriv_fun_sub (h₁.diff_x x hx θ) (h₂.diff_x x hx θ),
    deriv_fun_sub (h₁.diff_θ x hx θ) (h₂.diff_θ x hx θ)]
  ring

/-- `L` of a combination of the `γ_j(l)` with coefficients `c_l`. -/
theorem L_sum (j : ℕ) (c : ℕ → ℂ) {x : ℂ} (hx : x ∈ S.Dom j) (θ : ℝ) :
    L (fun x θ => ∑ l ∈ range (j + 1), c l * S.γ l j x θ) x θ
      = ∑ l ∈ range (j + 1), c l * L (S.γ l j) x θ := by
  have hdx : ∀ l ∈ range (j + 1), DifferentiableAt ℂ (fun y => c l * S.γ l j y θ) x :=
    fun l hl => ((S.reg l j).diff_x x (hx l hl) θ).const_mul _
  have hdθ : ∀ l ∈ range (j + 1), DifferentiableAt ℝ (fun θ' => c l * S.γ l j x θ') θ :=
    fun l hl => ((S.reg l j).diff_θ x (hx l hl) θ).const_mul _
  simp only [L]
  rw [deriv_fun_sum hdx, deriv_fun_sum hdθ]
  have e1 : ∀ l ∈ range (j + 1), deriv (fun y => c l * S.γ l j y θ) x
      = c l * deriv (fun y => S.γ l j y θ) x :=
    fun l hl => deriv_const_mul _ ((S.reg l j).diff_x x (hx l hl) θ)
  have e2 : ∀ l ∈ range (j + 1), deriv (fun θ' => c l * S.γ l j x θ') θ
      = c l * deriv (fun θ' => S.γ l j x θ') θ :=
    fun l hl => deriv_const_mul _ ((S.reg l j).diff_θ x (hx l hl) θ)
  rw [sum_congr rfl e1, sum_congr rfl e2]
  have e3 : ∑ l ∈ range (j + 1), c l * (x * (deriv (fun y => S.γ l j y θ) x
        - I * deriv (fun θ' => S.γ l j x θ') θ) - 2 * S.γ l j x θ)
      = x * ∑ l ∈ range (j + 1), c l * deriv (fun y => S.γ l j y θ) x
        - x * I * ∑ l ∈ range (j + 1), c l * deriv (fun θ' => S.γ l j x θ') θ
        - 2 * ∑ l ∈ range (j + 1), c l * S.γ l j x θ := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    ring
  rw [e3]
  ring

/-- `γ̂_0 = 0`. -/
theorem γhat_zero (t : ℝ) {x : ℂ} (hx : x ∈ S.D 0) (θ : ℝ) : S.γhat 0 t x θ = 0 := by
  simp only [γhat, zero_add, range_one, sum_singleton, Nat.cast_zero]
  rw [S.zero 0 x hx θ, mul_zero]

theorem deriv_γhat_zero (t : ℝ) {x : ℂ} (hx : x ∈ S.D 0) (θ : ℝ) :
    deriv (fun y => S.γhat 0 t y θ) x = 0 := by
  have h : (fun y => S.γhat 0 t y θ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(S.isOpen 0).mem_nhds hx] with y hy
    exact S.γhat_zero t hy θ
  rw [h.deriv_eq, deriv_const]

theorem deriv_γ_zero (t : ℝ) {x : ℂ} (hx : x ∈ S.D t) (θ : ℝ) :
    deriv (fun y => S.γ t 0 y θ) x = 0 := by
  have h : (fun y => S.γ t 0 y θ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(S.isOpen t).mem_nhds hx] with y hy
    exact S.zero t y hy θ
  rw [h.deriv_eq, deriv_const]

/-- The derivative in `x` of an interpolant is the interpolant of the derivatives. -/
theorem deriv_γhat (b : ℕ) (t : ℝ) {x : ℂ} (hx : x ∈ S.Dom b) (θ : ℝ) :
    deriv (fun y => S.γhat b t y θ) x
      = ∑ l ∈ range (b + 1), lag b l t * deriv (fun y => S.γ l b y θ) x := by
  have hdx : ∀ l ∈ range (b + 1), DifferentiableAt ℂ (fun y => lag b l t * S.γ l b y θ) x :=
    fun l hl => ((S.reg l b).diff_x x (hx l hl) θ).const_mul _
  simp only [γhat]
  rw [deriv_fun_sum hdx]
  refine sum_congr rfl fun l hl => ?_
  exact deriv_const_mul _ ((S.reg l b).diff_x x (hx l hl) θ)

/-- The right-hand side of (11.7) for the interpolants is a polynomial in `t` of degree at
most `j`. -/
theorem polyLE_rhs (j : ℕ) {x : ℂ} (hx : x ∈ S.Dom j) (θ : ℝ) :
    PolyLE j fun t => rhs (fun a => S.γhat a t) j (M θ + t * p θ) x θ := by
  have hd : ∀ b ≤ j, ∀ t : ℝ, deriv (fun y => S.γhat b t y θ) x
      = ∑ l ∈ range (b + 1), lag b l t * deriv (fun y => S.γ l b y θ) x :=
    fun b hb t => S.deriv_γhat b t (S.Dom_mono hb hx) θ
  have hterm : ∀ kl ∈ antidiagonal j,
      PolyLE j fun t => S.γhat kl.1 t x θ * deriv (fun y => S.γhat kl.2 t y θ) x := by
    intro kl hkl
    have hsum := mem_antidiagonal.mp hkl
    have h2 : PolyLE kl.2 fun t => deriv (fun y => S.γhat kl.2 t y θ) x := by
      have e : (fun t => deriv (fun y => S.γhat kl.2 t y θ) x)
          = fun t => ∑ l ∈ range (kl.2 + 1), lag kl.2 l t * deriv (fun y => S.γ l kl.2 y θ) x := by
        funext t
        exact hd kl.2 (by omega) t
      rw [e]
      exact PolyLE.lag_sum _
    have h := (PolyLE.lag_sum (n := kl.1) fun l => S.γ l kl.1 x θ).mul h2
    rw [hsum] at h
    exact h
  have hterm' : ∀ kl ∈ antidiagonal j,
      PolyLE j fun t => S.γhat kl.1 t x θ * S.γhat kl.2 t x θ := by
    intro kl hkl
    have h := (PolyLE.lag_sum (n := kl.1) fun l => S.γ l kl.1 x θ).mul
      (PolyLE.lag_sum (n := kl.2) fun l => S.γ l kl.2 x θ)
    rw [mem_antidiagonal.mp hkl] at h
    exact h
  have hq : PolyLE j fun t : ℝ => if j = 1 then M θ + t * p θ else 0 := by
    by_cases hj : j = 1
    · simp only [hj, ↓reduceIte]
      exact (PolyLE.const 1 _).add ((PolyLE.ofReal.mul (PolyLE.const 0 (p θ))).mono (by norm_num))
    · simp only [hj, ↓reduceIte]
      exact PolyLE.const j 0
  exact (((PolyLE.sum _ hterm).const_mul x).sub (PolyLE.sum _ hterm')).add hq

/-- Given the statement for the orders `a < j`, the right-hand side of (11.7) for `γ_j(t)` is the
one for the interpolants. -/
theorem rhs_eq_rhs_γhat (j : ℕ)
    (ih : ∀ a < j, ∀ t : ℝ, ∀ x ∈ S.D t, x ∈ S.Dom a → ∀ θ : ℝ, S.γ t a x θ = S.γhat a t x θ)
    (t : ℝ) {x : ℂ} (hxt : x ∈ S.D t) (hx : x ∈ S.Dom j) (θ : ℝ) :
    rhs (S.γ t) j (M θ + t * p θ) x θ = rhs (fun a => S.γhat a t) j (M θ + t * p θ) x θ := by
  have hU : IsOpen (S.D t ∩ S.Dom j) := (S.isOpen t).inter (S.isOpen_Dom j)
  have hx0 : x ∈ S.D 0 := by simpa using S.mem_D_of_mem_Dom (Nat.zero_le j) hx
  have hval : ∀ a < j, S.γ t a x θ = S.γhat a t x θ := fun a ha =>
    ih a ha t x hxt (S.Dom_mono ha.le hx) θ
  have hder : ∀ a < j, deriv (fun y => S.γ t a y θ) x = deriv (fun y => S.γhat a t y θ) x := by
    intro a ha
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU.mem_nhds ⟨hxt, hx⟩] with y hy
    exact ih a ha t y hy.1 (S.Dom_mono ha.le hy.2) θ
  -- in each product either both orders are `< j`, or a factor of order `0` vanishes
  have h1 : ∀ kl ∈ antidiagonal j, S.γ t kl.1 x θ * deriv (fun y => S.γ t kl.2 y θ) x
      = S.γhat kl.1 t x θ * deriv (fun y => S.γhat kl.2 t y θ) x := by
    intro kl hkl
    have hs := mem_antidiagonal.mp hkl
    rcases Nat.eq_zero_or_pos kl.1 with h0 | h0
    · rw [h0, S.zero t x hxt θ, S.γhat_zero t hx0 θ, zero_mul, zero_mul]
    rcases Nat.eq_zero_or_pos kl.2 with h0' | h0'
    · rw [h0', S.deriv_γ_zero t hxt θ, S.deriv_γhat_zero t hx0 θ, mul_zero, mul_zero]
    rw [hval kl.1 (by omega), hder kl.2 (by omega)]
  have h2 : ∀ kl ∈ antidiagonal j, S.γ t kl.1 x θ * S.γ t kl.2 x θ
      = S.γhat kl.1 t x θ * S.γhat kl.2 t x θ := by
    intro kl hkl
    have hs := mem_antidiagonal.mp hkl
    rcases Nat.eq_zero_or_pos kl.1 with h0 | h0
    · rw [h0, S.zero t x hxt θ, S.γhat_zero t hx0 θ, zero_mul, zero_mul]
    rcases Nat.eq_zero_or_pos kl.2 with h0' | h0'
    · rw [h0', S.zero t x hxt θ, S.γhat_zero t hx0 θ, mul_zero, mul_zero]
    rw [hval kl.1 (by omega), hval kl.2 (by omega)]
  simp only [rhs]
  rw [sum_congr rfl h1, sum_congr rfl h2]

/-- At the nodes, `L γ_j(l)` is the right-hand side of (11.7) for the interpolants. -/
theorem L_node (j : ℕ)
    (ih : ∀ a < j, ∀ t : ℝ, ∀ x ∈ S.D t, x ∈ S.Dom a → ∀ θ : ℝ, S.γ t a x θ = S.γhat a t x θ)
    {x : ℂ} (hx : x ∈ S.Dom j) (θ : ℝ) {l : ℕ} (hl : l ∈ range (j + 1)) :
    L (S.γ l j) x θ = rhs (fun a => S.γhat a l) j (M θ + (l : ℝ) * p θ) x θ := by
  rw [S.eq' l (hx l hl) θ j]
  exact S.rhs_eq_rhs_γhat j ih l (hx l hl) hx θ

/-- `L γ̂_j(t)` is the right-hand side of (11.7) for the interpolants, for every real `t`. -/
theorem L_γhat (j : ℕ)
    (ih : ∀ a < j, ∀ t : ℝ, ∀ x ∈ S.D t, x ∈ S.Dom a → ∀ θ : ℝ, S.γ t a x θ = S.γhat a t x θ)
    {x : ℂ} (hx : x ∈ S.Dom j) (θ : ℝ) (t : ℝ) :
    L (S.γhat j t) x θ = rhs (fun a => S.γhat a t) j (M θ + t * p θ) x θ := by
  have hLhat : L (S.γhat j t) x θ = ∑ l ∈ range (j + 1), lag j l t * L (S.γ l j) x θ :=
    S.L_sum j (fun l => lag j l t) hx θ
  rw [hLhat, (S.polyLE_rhs j hx θ).interp t]
  refine sum_congr rfl fun l hl => ?_
  rw [S.L_node j ih hx θ hl]

/-- **`γ_j(t)` is a polynomial in `t` of degree at most `j`**: on `D t ∩ Dom j`,
`γ_j(t) = Σ_l ℓ_l(t) γ_j(l)` (Section 11.1, by Lemma 11.3 and induction on `j`). -/
theorem interp (j : ℕ) : ∀ t : ℝ, ∀ x ∈ S.D t, x ∈ S.Dom j → ∀ θ : ℝ,
    S.γ t j x θ = S.γhat j t x θ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro t x hxt hx θ
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hx0 : x ∈ S.D 0 := by simpa using S.mem_D_of_mem_Dom le_rfl hx
    rw [S.zero t x hxt θ, S.γhat_zero t hx0 θ]
  -- the difference `d = γ_j(t) - γ̂_j(t)` on `U = D t ∩ Dom j`
  have hUo : IsOpen (S.D t ∩ S.Dom j) := (S.isOpen t).inter (S.isOpen_Dom j)
  have hUc : Convex ℝ (S.D t ∩ S.Dom j) := (S.convex t).inter (S.convex_Dom j)
  have hr₁ : Reg (S.D t ∩ S.Dom j) (S.γ t j) := (S.reg t j).mono Set.inter_subset_left
  have hr₂ : Reg (S.D t ∩ S.Dom j) (S.γhat j t) := (S.reg_γhat j t).mono Set.inter_subset_right
  -- the common rays
  obtain ⟨x₀, α, hα, hrays⟩ := S.rays (insert t ((range (j + 1)).image fun l : ℕ => (l : ℝ)))
  have hray : ∀ s : ℝ, 0 ≤ s → (x₀ : ℂ) + s ∈ S.D t ∩ S.Dom j
      ∧ (x₀ : ℂ) + s * cexp (α * I) ∈ S.D t ∩ S.Dom j := by
    intro s hs
    have ht := hrays t (mem_insert_self _ _) s hs
    have hl : ∀ l ∈ range (j + 1),
        (x₀ : ℂ) + s ∈ S.D l ∧ (x₀ : ℂ) + s * cexp (α * I) ∈ S.D l :=
      fun l hl => hrays l (mem_insert_of_mem (mem_image_of_mem _ hl)) s hs
    exact ⟨⟨ht.1, fun l hl' => (hl l hl').1⟩, ⟨ht.2, fun l hl' => (hl l hl').2⟩⟩
  -- the bound
  obtain ⟨C₁, hC₁⟩ := S.bound t j
  have hC : ∀ l ∈ range (j + 1), ∃ C, ∀ x ∈ S.D l, ∀ θ : ℝ, ‖S.γ l j x θ‖ ≤ C / ‖x‖ :=
    fun l _ => S.bound l j
  choose! Cl hCl using hC
  have hb : ∀ y ∈ S.D t ∩ S.Dom j, y ≠ 0 → ∀ θ : ℝ, ‖S.γ t j y θ - S.γhat j t y θ‖
      ≤ (C₁ + ∑ l ∈ range (j + 1), ‖lag j l t‖ * Cl l) / ‖y‖ := by
    intro y hy _ θ
    have hγhat : S.γhat j t y θ = ∑ l ∈ range (j + 1), lag j l t * S.γ l j y θ := rfl
    calc ‖S.γ t j y θ - S.γhat j t y θ‖ ≤ ‖S.γ t j y θ‖ + ‖S.γhat j t y θ‖ := norm_sub_le _ _
      _ ≤ C₁ / ‖y‖ + ∑ l ∈ range (j + 1), ‖lag j l t‖ * (Cl l / ‖y‖) := by
          refine add_le_add (hC₁ y hy.1 θ) ?_
          rw [hγhat]
          refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hCl l hl y (hy.2 l hl) θ) (norm_nonneg _)
      _ = (C₁ + ∑ l ∈ range (j + 1), ‖lag j l t‖ * Cl l) / ‖y‖ := by
          rw [add_div, sum_div]
          congr 1
          refine sum_congr rfl fun l _ => ?_
          ring
  -- the equation `L d = 0`
  have heq : ∀ y ∈ S.D t ∩ S.Dom j, ∀ θ : ℝ,
      L (fun x θ => S.γ t j x θ - S.γhat j t x θ) y θ = 0 := by
    intro y hy θ
    rw [L_sub hr₁ hr₂ hy θ, S.eq' t hy.1 θ j, S.rhs_eq_rhs_γhat j ih t hy.1 hy.2 θ,
      S.L_γhat j ih hy.2 θ t, sub_self]
  have hzero := lemma_11_3_reg hUo hUc.isPreconnected (fun s hs => (hray s hs).1) hα
    (fun s hs => (hray s hs).2) (hr₁.sub hr₂) hb heq
  exact sub_eq_zero.mp (hzero x ⟨hxt, hx⟩ θ)

/-! ## The series `v` and `w`; formulas (11.8), (11.9) -/

/-- `v_j = γ_j(0)`: the coefficients of the solution for the profile `M`. -/
def v (j : ℕ) : ℂ → ℝ → ℂ := S.γ 0 j

/-- `w_j = Σ_l ℓ_l'(0) γ_j(l)`: the coefficient of `t` in `γ_j(t)`. -/
def w (j : ℕ) (x : ℂ) (θ : ℝ) : ℂ := ∑ l ∈ range (j + 1), (lagB j l).coeff 1 * S.γ l j x θ

/-- The polynomial `t ↦ γ_j(t)(x, θ)`. -/
def poly (j : ℕ) (x : ℂ) (θ : ℝ) : Polynomial ℂ := ∑ l ∈ range (j + 1), C (S.γ l j x θ) * lagB j l

theorem eval_poly (j : ℕ) (x : ℂ) (θ : ℝ) (t : ℝ) :
    (S.poly j x θ).eval (t : ℂ) = S.γhat j t x θ := by
  simp only [poly, γhat, eval_finsetSum, eval_mul, eval_C, lag]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- `γ̂_j(0) = v_j`. -/
theorem γhat_at_zero (j : ℕ) : S.γhat j 0 = S.v j := by
  funext x θ
  have e : ∀ l ∈ range (j + 1), lag j l 0 * S.γ l j x θ = if l = 0 then S.γ l j x θ else 0 := by
    intro l hl
    rw [lag_zero hl]
    split_ifs <;> ring
  simp only [γhat]
  rw [sum_congr rfl e, sum_ite_eq' (range (j + 1)) 0 fun l : ℕ => S.γ l j x θ]
  simp [v]

/-- **Formula (11.8)**, `γ_j = v_j + t w_j + O(t²)`: for `x ∈ Dom j` the function
`t ↦ γ_j(t)(x, θ)` is the polynomial `poly j x θ` of degree at most `j`, with constant term `v_j`
and coefficient `w_j` of `t`. -/
theorem eq_11_8 (j : ℕ) {x : ℂ} (hx : x ∈ S.Dom j) (θ : ℝ) :
    (S.poly j x θ).natDegree ≤ j ∧ (S.poly j x θ).coeff 0 = S.v j x θ
      ∧ (S.poly j x θ).coeff 1 = S.w j x θ
      ∧ ∀ t : ℝ, x ∈ S.D t → S.γ t j x θ = (S.poly j x θ).eval (t : ℂ) := by
  refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    exact (natDegree_C_mul_le _ _).trans (natDegree_lagB hl).le
  · rw [coeff_zero_eq_eval_zero, ← ofReal_zero, S.eval_poly j x θ 0, S.γhat_at_zero]
  · simp only [poly, finsetSum_coeff, coeff_C_mul, w]
    exact sum_congr rfl fun l _ => mul_comm _ _
  · rw [S.eval_poly, S.interp j t x ht hx θ]

theorem reg_v (j : ℕ) : Reg (S.D 0) (S.v j) := S.reg 0 j

theorem reg_w (j : ℕ) : Reg (S.Dom j) (S.w j) := by
  refine Reg.sum _ fun l hl => ?_
  exact (S.reg_Dom j (Nat.lt_succ_iff.mp (mem_range.mp hl))).const_mul _

theorem bound_w (j : ℕ) : ∃ C, ∀ x ∈ S.Dom j, ∀ θ : ℝ, ‖S.w j x θ‖ ≤ C / ‖x‖ := by
  have hC : ∀ l ∈ range (j + 1), ∃ C, ∀ x ∈ S.D l, ∀ θ : ℝ, ‖S.γ l j x θ‖ ≤ C / ‖x‖ :=
    fun l _ => S.bound l j
  choose! Cl hCl using hC
  refine ⟨∑ l ∈ range (j + 1), ‖(lagB j l).coeff 1‖ * Cl l, fun x hx θ => ?_⟩
  calc ‖S.w j x θ‖ ≤ ∑ l ∈ range (j + 1), ‖(lagB j l).coeff 1‖ * (Cl l / ‖x‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hCl l hl x (hx l hl) θ) (norm_nonneg _)
    _ = (∑ l ∈ range (j + 1), ‖(lagB j l).coeff 1‖ * Cl l) / ‖x‖ := by
        rw [sum_div]
        refine sum_congr rfl fun l _ => ?_
        ring

/-- The `t`-derivative at `0` of an interpolant. -/
theorem hasDerivAt_interp_zero (b : ℕ) (c : ℕ → ℂ) :
    HasDerivAt (fun t : ℝ => ∑ l ∈ range (b + 1), lag b l t * c l)
      (∑ l ∈ range (b + 1), (lagB b l).coeff 1 * c l) 0 := by
  have h := HasDerivAt.fun_sum (u := range (b + 1)) (A := fun l (t : ℝ) => lag b l t * c l)
    (x := (0 : ℝ)) fun l _ => (hasDerivAt_lag b l 0).mul_const (c l)
  simp only [ofReal_zero, eval_derivative_zero] at h
  exact h

/-- **Equation (11.9)** for `w`, in order `j`:
`L w_j = x Σ_{a+b=j} (w_a ∂ₓv_b + v_a ∂ₓw_b) - Σ_{a+b=j} (w_a v_b + v_a w_b) + p δ_{j1}`, the
coefficient of `z^{j-1}` in `x [(1 - v) ∂ₓ - i∂_θ] w = (2 - 2v + x vₓ) w + p`. -/
theorem eq_11_9 (j : ℕ) {x : ℂ} (hx : x ∈ S.Dom j) (θ : ℝ) :
    L (S.w j) x θ
      = x * ∑ kl ∈ antidiagonal j, (S.w kl.1 x θ * deriv (fun y => S.v kl.2 y θ) x
          + S.v kl.1 x θ * deriv (fun y => S.w kl.2 y θ) x)
        - ∑ kl ∈ antidiagonal j, (S.w kl.1 x θ * S.v kl.2 x θ + S.v kl.1 x θ * S.w kl.2 x θ)
        + if j = 1 then p θ else 0 := by
  have ih : ∀ a < j, ∀ t : ℝ, ∀ x ∈ S.D t, x ∈ S.Dom a → ∀ θ : ℝ,
      S.γ t a x θ = S.γhat a t x θ := fun a _ => S.interp a
  -- `F t = L γ̂_j(t)` and `G t` = the right-hand side agree for all `t`
  have hFG : (fun t : ℝ => ∑ l ∈ range (j + 1), lag j l t * L (S.γ l j) x θ)
      = fun t => rhs (fun a => S.γhat a t) j (M θ + t * p θ) x θ := by
    funext t
    rw [← S.L_γhat j ih hx θ t]
    exact (S.L_sum j (fun l => lag j l t) hx θ).symm
  -- the derivative of `F`
  have hF := hasDerivAt_interp_zero j fun l => L (S.γ l j) x θ
  have hLw : ∑ l ∈ range (j + 1), (lagB j l).coeff 1 * L (S.γ l j) x θ = L (S.w j) x θ :=
    (S.L_sum j (fun l => (lagB j l).coeff 1) hx θ).symm
  rw [hLw, hFG] at hF
  -- the derivative of `G`
  have hval : ∀ a ≤ j, HasDerivAt (fun t : ℝ => S.γhat a t x θ) (S.w a x θ) 0 := fun a _ =>
    hasDerivAt_interp_zero a fun l => S.γ l a x θ
  have hder : ∀ b ≤ j, HasDerivAt (fun t : ℝ => deriv (fun y => S.γhat b t y θ) x)
      (deriv (fun y => S.w b y θ) x) 0 := by
    intro b hb
    have hxb := S.Dom_mono hb hx
    have h := hasDerivAt_interp_zero b fun l => deriv (fun y => S.γ l b y θ) x
    have e : deriv (fun y => S.w b y θ) x
        = ∑ l ∈ range (b + 1), (lagB b l).coeff 1 * deriv (fun y => S.γ l b y θ) x := by
      have hdx : ∀ l ∈ range (b + 1),
          DifferentiableAt ℂ (fun y => (lagB b l).coeff 1 * S.γ l b y θ) x :=
        fun l hl => ((S.reg l b).diff_x x (hxb l hl) θ).const_mul _
      simp only [w]
      rw [deriv_fun_sum hdx]
      refine sum_congr rfl fun l hl => ?_
      exact deriv_const_mul _ ((S.reg l b).diff_x x (hxb l hl) θ)
    rw [e]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact S.deriv_γhat b t hxb θ
  have h0 : ∀ a, S.γhat a 0 x θ = S.v a x θ := fun a => by rw [S.γhat_at_zero]
  have h0' : ∀ b, deriv (fun y => S.γhat b 0 y θ) x = deriv (fun y => S.v b y θ) x := fun b => by
    rw [S.γhat_at_zero]
  have hG1 : HasDerivAt (fun t : ℝ => ∑ kl ∈ antidiagonal j,
        S.γhat kl.1 t x θ * deriv (fun y => S.γhat kl.2 t y θ) x)
      (∑ kl ∈ antidiagonal j, (S.w kl.1 x θ * deriv (fun y => S.v kl.2 y θ) x
          + S.v kl.1 x θ * deriv (fun y => S.w kl.2 y θ) x)) 0 := by
    refine HasDerivAt.fun_sum fun kl hkl => ?_
    have hs := mem_antidiagonal.mp hkl
    have h := (hval kl.1 (by omega)).mul (hder kl.2 (by omega))
    rw [h0, h0'] at h
    exact h
  have hG2 : HasDerivAt (fun t : ℝ => ∑ kl ∈ antidiagonal j,
        S.γhat kl.1 t x θ * S.γhat kl.2 t x θ)
      (∑ kl ∈ antidiagonal j, (S.w kl.1 x θ * S.v kl.2 x θ + S.v kl.1 x θ * S.w kl.2 x θ)) 0 := by
    refine HasDerivAt.fun_sum fun kl hkl => ?_
    have hs := mem_antidiagonal.mp hkl
    have h := (hval kl.1 (by omega)).mul (hval kl.2 (by omega))
    rw [h0, h0] at h
    exact h
  have hG3 : HasDerivAt (fun t : ℝ => if j = 1 then M θ + t * p θ else 0)
      (if j = 1 then p θ else 0) 0 := by
    by_cases hj : j = 1
    · simp only [hj, ↓reduceIte]
      have h : HasDerivAt (fun t : ℝ => M θ + t * p θ) (0 + ((1 : ℝ) : ℂ) * p θ) 0 :=
        (hasDerivAt_const (0 : ℝ) (M θ)).add
          (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (p θ))
      exact h.congr_deriv (by simp)
    · simp only [hj, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hG := ((hG1.const_mul x).sub hG2).add hG3
  exact hF.unique hG

end Sol

end Separatrix.Laplace
