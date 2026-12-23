module

public import Separatrix.Laplace.InnerH1
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The periodic problem: separatrix, domains, statements (E1) and (E2) (Sections 3.1–3.2)

* The separatrix (3.1): `q⁰(u) = 4 arctan e^u` (`q0`, real labels) and `ψ₀(u) = 2/cosh u`
  (`psi0`, complex labels); the identities (3.2): `(q⁰)' = ψ₀`, `sin q⁰ = -2 sinh u/cosh² u`,
  `1 - cos q⁰ = ψ₀²/2`, `q⁰(-u) = 2π - q⁰(u)`. For complex labels the functions `sin q⁰`,
  `cos q⁰` are the meromorphic functions `sinq0`, `cosq0` given by these identities.
* `aSing = π/2`, `dlt u = a - |Im u|`, the set of labels `𝒰^γ_κ` (3.3) (`Uset`), the domains
  `D^loc`, `D^out` of (3.8) (`Dloc`, `Dout`).
* `HJ`: the Hamilton–Jacobi equation (3.5); `Eu`: the function `E` of (3.6),
  `∂_u T = ψ₀² (1 + E)`.
* `E1Sol`, `E1Statement`, `E2Statement`: statements (E1) and (E2) (Propositions 3.1, 3.2). They
  are `Prop`s that later theorems take as hypotheses. They are proved in `Dynamics/E1Proof.lean` and
  `Dynamics/E2Proof.lean`. (E2) is stated for every family of solutions with the properties of
  (E1), `0 < ϱ₁ < ϱ₂`; the function `E^u` of such a solution is unique
  (`Dynamics/EuUnique.lean`), so this is the statement of the paper.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The separatrix -/

/-- `a = π/2`: the singularities of the separatrix are at `u = ±ia`. -/
def aSing : ℝ := π / 2

/-- `q⁰(u) = 4 arctan e^u` (formula (3.1)) for real labels. -/
def q0 (u : ℝ) : ℝ := 4 * Real.arctan (Real.exp u)

/-- `ψ₀(u) = 2/cosh u` (formula (3.1)). -/
def psi0 (u : ℂ) : ℂ := 2 / Complex.cosh u

/-- `sin q⁰(u) = -2 sinh u/cosh² u` as a meromorphic function of the label (formula (3.2)). -/
def sinq0 (u : ℂ) : ℂ := -2 * Complex.sinh u / Complex.cosh u ^ 2

/-- `cos q⁰(u) = 1 - ψ₀(u)²/2` as a meromorphic function of the label (formula (3.2)). -/
def cosq0 (u : ℂ) : ℂ := 1 - psi0 u ^ 2 / 2

theorem cosh_pos' (u : ℝ) : 0 < Real.cosh u := Real.cosh_pos u

/-- `1 + e^{2u} = 2 e^u cosh u`. -/
theorem one_add_exp_sq (u : ℝ) : 1 + Real.exp u ^ 2 = 2 * Real.exp u * Real.cosh u := by
  rw [Real.cosh_eq]
  have h : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [h]

/-- **`(q⁰)' = ψ₀`** (formula (3.2)). -/
theorem hasDerivAt_q0 (u : ℝ) : HasDerivAt q0 (2 / Real.cosh u) u := by
  have h1 := (Real.hasDerivAt_arctan (Real.exp u)).comp u (Real.hasDerivAt_exp u)
  have h2 : HasDerivAt q0 (4 * (1 / (1 + Real.exp u ^ 2) * Real.exp u)) u := h1.const_mul 4
  convert h2 using 1
  rw [one_add_exp_sq]
  have he := Real.exp_pos u
  have hc := Real.cosh_pos u
  field_simp
  norm_num

/-- The values of `sin`, `cos` at `2 arctan x`. -/
theorem sin_two_arctan (x : ℝ) : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  rw [hsq]

theorem cos_two_arctan (x : ℝ) : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  field_simp
  ring

/-- **`sin q⁰ = -2 sinh u/cosh² u`** (formula (3.2)). -/
theorem sin_q0 (u : ℝ) : Real.sin (q0 u) = -2 * Real.sinh u / Real.cosh u ^ 2 := by
  have e : q0 u = 2 * (2 * Real.arctan (Real.exp u)) := by rw [q0]; ring
  rw [e, Real.sin_two_mul, sin_two_arctan, cos_two_arctan, one_add_exp_sq]
  have he := Real.exp_pos u
  have hc := Real.cosh_pos u
  have hsinh : 1 - Real.exp u ^ 2 = -(2 * Real.exp u * Real.sinh u) := by
    rw [Real.sinh_eq]
    have h : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [h]
  rw [hsinh]
  field_simp

/-- **`1 - cos q⁰ = ψ₀²/2`** (formula (3.2)). -/
theorem one_sub_cos_q0 (u : ℝ) : 1 - Real.cos (q0 u) = (2 / Real.cosh u) ^ 2 / 2 := by
  have e : q0 u = 2 * (2 * Real.arctan (Real.exp u)) := by rw [q0]; ring
  rw [e, Real.cos_two_mul, cos_two_arctan, one_add_exp_sq]
  have he := Real.exp_pos u
  have hc := Real.cosh_pos u
  have hsinh : 1 - Real.exp u ^ 2 = -(2 * Real.exp u * Real.sinh u) := by
    rw [Real.sinh_eq]
    have h : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [h]
  rw [hsinh]
  have hch : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp
  nlinarith [hch]

/-- **`q⁰(-u) = 2π - q⁰(u)`** (formula (3.2)). -/
theorem q0_neg (u : ℝ) : q0 (-u) = 2 * π - q0 u := by
  rw [q0, q0, Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos u)]
  ring

/-- `q⁰(0) = π`: the label `u = 0` corresponds to `q = π`. -/
theorem q0_zero : q0 0 = π := by
  rw [q0, Real.exp_zero, Real.arctan_one]
  ring

/-- On real labels `sinq0`, `cosq0`, `psi0` are `sin q⁰`, `cos q⁰`, `2/cosh u`. -/
theorem psi0_ofReal (u : ℝ) : psi0 u = ((2 / Real.cosh u : ℝ) : ℂ) := by
  rw [psi0, ← Complex.ofReal_cosh]
  push_cast
  ring

theorem sinq0_ofReal (u : ℝ) : sinq0 u = (Real.sin (q0 u) : ℂ) := by
  rw [sin_q0, sinq0, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

theorem cosq0_ofReal (u : ℝ) : cosq0 u = (Real.cos (q0 u) : ℂ) := by
  have h := one_sub_cos_q0 u
  rw [cosq0, psi0_ofReal]
  have hc : Real.cos (q0 u) = 1 - (2 / Real.cosh u) ^ 2 / 2 := by linarith
  rw [hc]
  push_cast
  ring

/-! ## Domains -/

/-- `δ(u) = a - |Im u|`. -/
def dltU (u : ℂ) : ℝ := aSing - |u.im|

/-- The set of labels `𝒰^γ_κ = {δ(u) ≥ κh, |Re u| ≤ γ δ(u)}` (formula (3.3)). -/
def Uset (γ κ h : ℝ) : Set ℂ := {u | κ * h ≤ dltU u ∧ |u.re| ≤ γ * dltU u}

/-- `D^loc = {Re u < -ϱ₁}` (formula (3.8)). -/
def Dloc (ϱ₁ : ℝ) : Set ℂ := {u | u.re < -ϱ₁}

/-- `D^out = {|Im u| < a - κ₁h - Re u, Re u > -ϱ₂}` (formula (3.8)). -/
def Dout (ϱ₂ κ₁ h : ℝ) : Set ℂ := {u | |u.im| < aSing - κ₁ * h - u.re ∧ -ϱ₂ < u.re}

/-! ## The Hamilton–Jacobi equation and statements (E1), (E2) -/

/-- The function `E` of (3.6): `∂_u T = ψ₀² (1 + E)`. -/
def Eu (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) : ℂ :=
  deriv (fun u' => T u' θ z) u / psi0 u ^ 2 - 1

/-- **The Hamilton–Jacobi equation (3.5)** of the periodic problem with profile `zg` at
`(u, θ, z)`: `(1/h) ∂_θT + (∂_uT)²/(2ψ₀²) - (1 + z g(θ)) ψ₀²/2 = 0`. -/
def HJ (g : TrigPoly) (h : ℝ) (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) : Prop :=
  (1 / h) * deriv (fun θ' => T u θ' z) θ + deriv (fun u' => T u' θ z) u ^ 2 / (2 * psi0 u ^ 2)
    - (1 + z * g.evalC θ) * psi0 u ^ 2 / 2 = 0

/-- **A solution with the properties of (E1)** for the given constants and `h`: analytic in
`(u, θ, z)` on `(D^loc ∪ D^out) × 𝕋_σ × {|z| < R₀ + 1}`, `2π`-periodic in `θ`, a solution of
(3.5) there, with the estimates (3.9) of `E^u` for `|z| ≤ R₀`. -/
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

/-- **Statement (E1)** (Proposition 3.1): for every `R₀ > 0` and profile `g` (a real even
trigonometric polynomial with zero mean) there are `σ, ϱ₁ > 0` and, for every `ϱ₂ > ϱ₁`,
constants `κ₁, h₁, C_E > 0` such that for `0 < h < h₁` equation (3.5) has a solution with the
properties of `E1Sol`. -/
def E1Statement : Prop :=
  ∀ R₀ : ℝ, 0 < R₀ → ∀ g : TrigPoly, g.MeanZero →
    ∃ σ ϱ₁ : ℝ, 0 < σ ∧ 0 < ϱ₁ ∧ ∀ ϱ₂ : ℝ, ϱ₁ < ϱ₂ →
      ∃ κ₁ h₁ C_E : ℝ, 0 < κ₁ ∧ 0 < h₁ ∧ 0 < C_E ∧
        ∀ h : ℝ, 0 < h → h < h₁ → ∃ T : ℂ → ℂ → ℂ → ℂ, E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h T

/-- **Statement (E2)** (Proposition 3.2): for every family `T_h` of solutions with the properties of
(E1), `0 < ϱ₁ < ϱ₂`, and angles `β₀ ∈ (0, π/4)`, `β₂ ∈ (π/4, π/2)` there is `κ₆ ≥ κ₁` such that for
`|z| < R₀`, `θ ∈ 𝕋_σ` and `ζ ∈ S^u` the limit
`Φ^u_0(ζ, θ; z) = lim_{h → 0} h² ∂_u T^u(ia + hζ, θ; z)` exists (formula (3.11)).

The conditions `0 < ϱ₁ < ϱ₂` are those of `E1Statement` and are essential: without them the
statement is false (`scripts/OldE2False.lean`), because for `ϱ₂ < 0` the points near `ia` lie
outside `D^loc ∪ D^out`, where `T_h` is arbitrary. With them the statement is
equivalent to the same statement for the solution `TSol` alone (`E2Statement_iff`). -/
def E2Statement : Prop :=
  ∀ (R₀ : ℝ) (g : TrigPoly) (σ ϱ₁ ϱ₂ κ₁ C_E h₁ : ℝ) (T : ℝ → ℂ → ℂ → ℂ → ℂ),
    0 < R₀ → g.MeanZero → 0 < ϱ₁ → ϱ₁ < ϱ₂ → 0 < κ₁ → 0 < h₁ →
    (∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (T h)) →
    ∀ β₀ β₂ : ℝ, 0 < β₀ → β₀ < π / 4 → π / 4 < β₂ → β₂ < π / 2 →
      ∃ κ₆ : ℝ, κ₁ ≤ κ₆ ∧ ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ₆ β₀ β₂,
        ∃ L : ℂ, Tendsto
          (fun h : ℝ => (h : ℂ) ^ 2 * deriv (fun u => T h u θ z) (I * aSing + h * ζ))
          (𝓝[>] 0) (𝓝 L)

/-! ## Basic facts about the domains -/

/-- The zeros of `cosh` are the points `u = -i(2k+1)π/2`. -/
theorem cosh_eq_zero_imp {u : ℂ} (h : Complex.cosh u = 0) :
    u.re = 0 ∧ ∃ k : ℤ, -u.im = (2 * k + 1) * π / 2 := by
  rw [← Complex.cos_mul_I] at h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp only [mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_sub, add_zero] at hre him
  have hr : ((2 * (k : ℂ) + 1) * π / 2).re = (2 * k + 1) * π / 2 := by
    rw [show ((2 * (k : ℂ) + 1) * π / 2) = (((2 * k + 1) * π / 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_re]
  have hi : ((2 * (k : ℂ) + 1) * π / 2).im = 0 := by
    rw [show ((2 * (k : ℂ) + 1) * π / 2) = (((2 * k + 1) * π / 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_im]
  rw [hr] at hre
  rw [hi] at him
  exact ⟨him, k, hre⟩

/-- `cosh` does not vanish off the imaginary axis. -/
theorem cosh_ne_zero_of_re_ne {u : ℂ} (hu : u.re ≠ 0) : Complex.cosh u ≠ 0 := fun h =>
  hu (cosh_eq_zero_imp h).1

/-- `cosh` does not vanish in the strip `|Im u| < a`. -/
theorem cosh_ne_zero_of_abs_im_lt {u : ℂ} (hu : |u.im| < aSing) : Complex.cosh u ≠ 0 := by
  intro h
  obtain ⟨-, k, hk⟩ := cosh_eq_zero_imp h
  have him : u.im = -((2 * k + 1) * π / 2) := by linarith
  rw [him, abs_neg, aSing] at hu
  have hk' : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs (by omega)
    exact_mod_cast this
  have : |(2 * (k : ℝ) + 1) * π / 2| = |2 * (k : ℝ) + 1| * (π / 2) := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    ring
  rw [this] at hu
  nlinarith [Real.pi_pos]

/-- On `D^loc ∪ D^out` the function `cosh` has no zeros (for `κ₁ h > 0`). -/
theorem cosh_ne_zero_of_mem {ϱ₁ ϱ₂ κ₁ h : ℝ} (hϱ₁ : 0 < ϱ₁) (hκh : 0 < κ₁ * h) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) : Complex.cosh u ≠ 0 := by
  rcases hu with hu | hu
  · exact cosh_ne_zero_of_re_ne (by have : u.re < -ϱ₁ := hu; linarith)
  · rcases eq_or_ne u.re 0 with h0 | h0
    · refine cosh_ne_zero_of_abs_im_lt ?_
      have h1 := hu.1
      rw [h0] at h1
      linarith
    · exact cosh_ne_zero_of_re_ne h0

end Separatrix.Dynamics
