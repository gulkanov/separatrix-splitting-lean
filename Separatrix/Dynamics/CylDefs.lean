module

public import Separatrix.Dynamics.SharpRange
public import Separatrix.Dynamics.TwoLabel
public import Separatrix.Dynamics.StokesDifferential
public import Separatrix.Dynamics.HalfUniform
public import Separatrix.Dynamics.SectionGraph

/-!
# Cylinders in complex time: definitions

The proof of the asymptotics of the splitting for all `c > 0`. The profile is
`K = 1 + μM(θ) + τ·(slow part of f) + z·(fast part of f)`; the slow part consists of the harmonics
`e^{ijx}` of `f`, the fast part of the harmonics `e^{i(jx + ℓθ)}`, `ℓ ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The profile -/

/-- The Fourier coefficients of `μM(θ) + τ·(slow part of f) + z·(fast part of f)`. -/
def cSF (M : TrigPoly) (f : TrigPoly2) (μ τ z : ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then μ * M.coeff k.2 else 0) + (if k.2 = 0 then τ else z) * f.coeff k

/-- The Fourier coefficients of the profile frozen at `x = 0`, without its mean:
`μM(θ) + z·Σ_{j, ℓ ≠ 0} f̂_{j,ℓ} e^{iℓθ}`. -/
def cFr (M : TrigPoly) (f : TrigPoly2) (μ z : ℂ) (k : ℤ × ℤ) : ℂ :=
  if k.1 = 0 ∧ k.2 ≠ 0 then
    μ * M.coeff k.2 + z * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, k.2) : ℂ) else 0

/-- The solution of (6.4) for the profile `cSF`, `ω = (ν, 1/h)`. -/
def FS (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (μ τ z : ℂ) : ℂ × ℂ × ℂ → ℂ :=
  Two.TF (cSF M f μ τ z) (ν, 1 / h)

/-- The solution of (6.4) for the frozen profile `cFr`; it does not depend on `x`. -/
def FF (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (μ z : ℂ) : ℂ × ℂ × ℂ → ℂ :=
  Two.TF (cFr M f μ z) (ν, 1 / h)

/-! ## The solution with a slow part of fixed size: bounds of the modes -/

/-- **The bounds of the modes** `W_k = WT c ω k`, `T₁,k = T1T c ω k` on `D_{κh}` for a profile whose
slow part (the harmonics with `k₂ = 0`) has size `s`. The weights: `|ψ₀|²(s + h(1 + |tanh u|))` for
all `W_k`, `h|ψ₀|²(1 + |tanh u|)` for the fast harmonics, `|ψ₀|²(s + h)` for `T₁,k`. -/
structure SlowModes (C κ h s : ℝ) (ω : ℝ × ℝ) (c : ℤ × ℤ → ℂ) : Prop where
  /-- `TF c ω` is a solution of (6.4) (through `Two.Modes.isSol`). -/
  modes : ∃ S S' : ℤ × ℤ → ℝ, Two.Modes c ω (Two.Drho (κ * h)) 2 S S'
  bound : ∃ S : ℤ × ℤ → ℝ, (∀ k, 0 ≤ S k) ∧ Summable (fun k => Two.wtS 2 k * S k) ∧
    Two.nrmS 2 S ≤ C ∧
    (∀ k, ∀ u ∈ Two.Drho (κ * h), ‖Two.WT c ω k u‖
      ≤ ‖psi0 u‖ ^ 2 * (s + h * (1 + ‖Complex.tanh u‖)) * S k) ∧
    (∀ k : ℤ × ℤ, k.2 ≠ 0 → ∀ u ∈ Two.Drho (κ * h), ‖Two.WT c ω k u‖ ≤ h * mWeight u * S k) ∧
    ∀ k, ∀ u ∈ Two.Drho (κ * h), ‖Two.T1T c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * S k

/-! ## The symmetrized field and the region -/

/-- `E = ½(E^u + E^s)`: `E(p) = ½(E^u(p) + E^u(-p))`. -/
def Esym (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := (Two.Efun F p + Two.Efun F (-p)) / 2

/-- `𝒟(p) = F(p) + F(-p) = T^u - T^s` as a function of one point `p = (u, x, θ)`. -/
def DD (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := F p + F (-p)

/-- The neighbourhood `{δ(u) ≥ 2κh, |Re u| ≤ δ(u)/8}` of the segment; `u` and `-u` lie in
`D_{κh}`. -/
def NR (κ h : ℝ) : Set ℂ := Uset (1 / 8) (2 * κ) h

/-- **The input of the method of cylinders**: a family `F z` of solutions with two angles and a
family `F₀ z` of solutions that do not depend on `x`, `|z| < 1`, on `D_{κh} × 𝕋²₁`, with the bounds
of the field `E`, of its mean in `θ`, of `𝒟`, and the bounds of the differences `F - F₀` near
`x = 0`. The constant `A` does not depend on `κ`. -/
structure CylInput (A κ s h ν : ℝ) (F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ) : Prop where
  sol : ∀ z ∈ ball (0 : ℂ) 1, ∃ (K : ℂ × ℂ → ℂ) (B B' : ℝ), (∀ α, K (-α) = K α) ∧
    Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' (F z)
  sol₀ : ∀ z ∈ ball (0 : ℂ) 1, ∃ (K : ℂ × ℂ → ℂ) (B B' : ℝ), (∀ α, K (-α) = K α) ∧
    Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' (F₀ z)
  /-- joint analyticity in the parameter `z` and the point -/
  joint : AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ => F q.1 q.2)
    (ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1))
  joint₀ : AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ => F₀ q.1 q.2)
    (ball (0 : ℂ) 1 ×ˢ (Two.Drho (κ * h) ×ˢ polyStrip 1))
  per : ∀ z u x θ, F z (u, x, θ + 2 * π) = F z (u, x, θ)
  per₀ : ∀ z u x θ, F₀ z (u, x, θ + 2 * π) = F₀ z (u, x, θ)
  indep : ∀ z u x x' θ, F₀ z (u, x, θ) = F₀ z (u, x', θ)
  /-- for `z = 0` the period in `θ` is `π` -/
  perPi : ∀ u x θ, F 0 (u, x, θ + π) = F 0 (u, x, θ)
  perPi₀ : ∀ u x θ, F₀ 0 (u, x, θ + π) = F₀ 0 (u, x, θ)
  E_le : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, ‖x‖ ≤ 2 * √h → θ ∈ strip (1 / 2) →
    ‖Esym (F z) (u, x, θ)‖ ≤ A * h / dltU u
  E_mean : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x : ℂ, ‖x‖ ≤ 2 * √h →
    ‖fcoeff (fun θ => Esym (F z) (u, x, θ)) 0‖ ≤ A * ((h / dltU u) ^ 2 + h)
  E₀_le : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, θ ∈ strip (1 / 2) →
    ‖Esym (F₀ z) (u, x, θ)‖ ≤ A * h / dltU u
  E₀_mean : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x : ℂ,
    ‖fcoeff (fun θ => Esym (F₀ z) (u, x, θ)) 0‖ ≤ A * ((h / dltU u) ^ 2 + h)
  cmpE : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, ‖x‖ ≤ 2 * |ν| → θ ∈ strip (1 / 2) →
    ‖Esym (F z) (u, x, θ) - Esym (F₀ z) (u, x, θ)‖ ≤ A * h * (s + h / dltU u)
  cmpD : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, ‖x‖ ≤ 2 * |ν| → θ ∈ strip (1 / 2) →
    ‖DD (F z) (u, x, θ) - DD (F₀ z) (u, x, θ)‖ ≤ A * h * (s + h) / dltU u ^ 2
  D_le : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, ‖x‖ ≤ 2 * √h → θ ∈ strip (1 / 2) →
    ‖DD (F z) (u, x, θ)‖ ≤ A / dltU u ^ 2
  D₀_le : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, θ ∈ strip (1 / 2) →
    ‖DD (F₀ z) (u, x, θ)‖ ≤ A / dltU u ^ 2
  dD₀_le : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ NR κ h, ∀ x θ : ℂ, θ ∈ strip (1 / 2) →
    ‖dirD (1, 0, 0) (DD (F₀ z)) (u, x, θ)‖ ≤ A / dltU u ^ 2

/-! ## Cylinders -/

/-- `δ(y) = a - |y|`, the distance from `iy` to the nearer singularity. -/
def dy (y : ℝ) : ℝ := aSing - |y|

/-- The domain of the field of the equation of a cylinder: `|y| ≤ Y`, `|ζ| < δ(y)/16`,
`|Im θ| < 1/2`. -/
def cylDom (Y : ℝ) : Set (ℝ × ℂ × ℂ) :=
  {p | |p.1| ≤ Y ∧ ‖p.2.1‖ < dy p.1 / 16 ∧ p.2.2 ∈ strip (1 / 2)}

/-- **The hypotheses on the field `𝓔(y, ζ, θ)`** of the equation of a cylinder. -/
structure CylField (A Y h : ℝ) (𝓔 : ℝ → ℂ → ℂ → ℂ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℂ × ℂ => 𝓔 p.1 p.2.1 p.2.2) (cylDom Y)
  holo : ∀ y : ℝ, |y| ≤ Y → DifferentiableOn ℂ (fun p : ℂ × ℂ => 𝓔 y p.1 p.2)
    (ball 0 (dy y / 16) ×ˢ strip (1 / 2))
  per : ∀ y : ℝ, |y| ≤ Y → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16), ∀ θ ∈ strip (1 / 2),
    𝓔 y ζ (θ + 2 * π) = 𝓔 y ζ θ
  bound : ∀ y : ℝ, |y| ≤ Y → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16), ∀ θ ∈ strip (1 / 2),
    ‖𝓔 y ζ θ‖ ≤ A * h / dy y
  mean : ∀ y : ℝ, |y| ≤ Y → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16),
    ‖fcoeff (𝓔 y ζ) 0‖ ≤ A * ((h / dy y) ^ 2 + h)

/-- **A cylinder in complex time**: a solution `g(y, θ)`, `|y| ≤ Y`, `|Im θ| < 1/2`, of
`-i∂_y g + h^{-1}∂_θ g = 𝓔(y, g, θ)`, bounded by `r`, analytic and `2π`-periodic in `θ`. Then
`(y, θ) ↦ (iy + g(y, θ), b + iνy, θ)` parametrizes a surface invariant under the flow of
`(1 + E)∂_u + ν∂_x + h^{-1}∂_θ`, on which `t = iy` is the time. -/
structure IsCyl (r h Y : ℝ) (𝓔 : ℝ → ℂ → ℂ → ℂ) (g : ℝ → ℂ → ℂ) : Prop where
  bound : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), ‖g y θ‖ ≤ r
  per : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), g y (θ + 2 * π) = g y θ
  holo : ∀ y : ℝ, |y| ≤ Y → DifferentiableOn ℂ (g y) (strip (1 / 2))
  cont : ContinuousOn (fun p : ℝ × ℂ => g p.1 p.2) (Icc (-Y) Y ×ˢ strip (1 / 2))
  pde : ∀ y : ℝ, |y| ≤ Y → ∀ θ ∈ strip (1 / 2), HasDerivWithinAt (fun y' => g y' θ)
    (I * 𝓔 y (g y θ) θ - I / h * deriv (g y) θ) (Icc (-Y) Y) y

/-- The Fourier coefficients `g_ℓ(y)` of the solution of `-i∂_y g + h^{-1}∂_θ g = f`: for `ℓ > 0`
the integral from `y` to `Y`, for `ℓ < 0` from `-Y` to `y`, for `ℓ = 0` from `0` to `y`. -/
def Gmode (h Y : ℝ) (f : ℝ → ℂ → ℂ) (ℓ : ℤ) (y : ℝ) : ℂ :=
  if ℓ = 0 then I * ∫ v in (0 : ℝ)..y, fcoeff (f v) 0
  else if 0 < ℓ then -(I * ∫ v in y..Y, cexp (-(ℓ * (v - y) / h)) * fcoeff (f v) ℓ)
  else I * ∫ v in (-Y)..y, cexp (ℓ * (y - v) / h) * fcoeff (f v) ℓ

/-- **The solution operator** of `-i∂_y g + h^{-1}∂_θ g = f` on `|y| ≤ Y`. -/
def Gcyl (h Y : ℝ) (f : ℝ → ℂ → ℂ) (y : ℝ) (θ : ℂ) : ℂ :=
  ∑' ℓ : ℤ, Gmode h Y f ℓ y * cexp (I * ℓ * θ)

/-- The iterations `g₀ = 0`, `g_{n+1} = 𝒢[𝓔(y, g_n, θ)]`. -/
def cylIt (h Y : ℝ) (𝓔 : ℝ → ℂ → ℂ → ℂ) : ℕ → ℝ → ℂ → ℂ
  | 0 => fun _ _ => 0
  | n + 1 => Gcyl h Y fun y θ => 𝓔 y (cylIt h Y 𝓔 n y θ) θ

/-- **The cylinder**: the limit of the iterations. -/
def cylSol (h Y : ℝ) (𝓔 : ℝ → ℂ → ℂ → ℂ) (y : ℝ) (θ : ℂ) : ℂ :=
  limUnder atTop fun n => cylIt h Y 𝓔 n y θ

/-- The field `𝓔(y, ζ, θ) = E(iy + ζ, b + iνy, θ)` of the cylinder with the slow phase `b`. -/
def fieldOf (F : ℂ × ℂ × ℂ → ℂ) (ν : ℝ) (b : ℂ) (y : ℝ) (ζ θ : ℂ) : ℂ :=
  Esym F (y * I + ζ, b + ν * y * I, θ)

/-- The end of the segment for the cylinders: `Y = a - 3κh`. -/
def Yk (κ h : ℝ) : ℝ := aSing - 3 * κ * h

/-- The cylinder of the solution `F` with the slow phase `b`. -/
def gC (F : ℂ × ℂ × ℂ → ℂ) (κ h ν : ℝ) (b : ℂ) : ℝ → ℂ → ℂ :=
  cylSol h (Yk κ h) (fieldOf F ν b)

/-- `𝒟` on the cylinder: `P(y, θ) = 𝒟(iy + g(y, θ), b + iνy, θ)`. -/
def pull (F : ℂ × ℂ × ℂ → ℂ) (κ h ν : ℝ) (b : ℂ) (y : ℝ) (θ : ℂ) : ℂ :=
  DD F (y * I + gC F κ h ν b y θ, b + ν * y * I, θ)

end Separatrix.Dynamics.Cyl
