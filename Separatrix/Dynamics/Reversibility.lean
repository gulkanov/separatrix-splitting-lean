module

public import Separatrix.Dynamics.SeparatrixStrip

/-!
# Reversibility (Section 5.3)

The paper, Section 5.3, "Reversibility": "Since `K(-α) = K(α)`,
the map `q(t) ↦ 2π - q(-t)` takes solutions of (A) with phases `α` to solutions with phases
`-α`. ... Since `q⁰(-u) = 2π - q⁰(u)`, the stable graph over the label `u` is expressed through
the unstable one", formula (5.10): `p^s(u, α) = p^u(-u, -α)`, `E^s(u, α) = E^u(-u, -α)`.

* `reversibility_A`: if `(q, p)` solves `q' = p`, `p' = K₁ sin q` at `-t` and `K₂(t) = K₁(-t)`,
  then `(2π - q(-·), p(-·))` solves `q' = p`, `p' = K₂ sin q` at `t`.
* `reversibility_phases`: for even `K`, `K(-α + tω) = K(α + (-t)ω)`, so `K₂(t) = K₁(-t)` for the
  coefficients `K₁(t) = K(α + tω)`, `K₂(t) = K(-α + tω)` of (A) with the phases `α` and `-α`.
* `psi0_neg`, `q0C_neg`: `ψ₀` is even, and `q⁰(-u) = 2π - q⁰(u)` in the strip `|Im u| < π/2`
  (the derivative of `q⁰(u) + q⁰(-u)` vanishes, and `q⁰(0) = π`).
* `E_reversibility`: the second identity (5.10) from the first one, `p = ψ₀(1 + E)` and the
  evenness of `ψ₀`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set

/-- **Reversibility of equation (A)**: if `q' = p`, `p' = K₁ sin q` at `-t` and `K₂(t) = K₁(-t)`,
then `q̃(s) = 2π - q(-s)`, `p̃(s) = p(-s)` satisfy `q̃' = p̃`, `p̃' = K₂ sin q̃` at `t`. -/
theorem reversibility_A {q p K₁ K₂ : ℝ → ℂ} {t : ℝ} (hK : K₂ t = K₁ (-t))
    (hq : HasDerivAt q (p (-t)) (-t))
    (hp : HasDerivAt p (K₁ (-t) * Complex.sin (q (-t))) (-t)) :
    HasDerivAt (fun s => 2 * (Real.pi : ℂ) - q (-s)) (p (-t)) t ∧
      HasDerivAt (fun s => p (-s)) (K₂ t * Complex.sin (2 * Real.pi - q (-t))) t := by
  have h1 := hq.scomp t (hasDerivAt_neg t)
  have h2 := hp.scomp t (hasDerivAt_neg t)
  rw [neg_one_smul] at h1 h2
  constructor
  · have h3 := (hasDerivAt_const t (2 * (Real.pi : ℂ))).sub h1
    rw [zero_sub, neg_neg] at h3
    exact h3
  · rw [hK, Complex.sin_two_pi_sub]
    exact h2.congr_deriv (by ring)

/-- For even `K`, the coefficient of the reflected solution is that of equation (A) with the
phases `-α`: `K(-α + tω) = K(α + (-t)ω)`. -/
theorem reversibility_phases {Kα : ℝ × ℝ → ℂ} (hK : ∀ x, Kα (-x) = Kα x) (α ω : ℝ × ℝ)
    (t : ℝ) : Kα (-α + t • ω) = Kα (α + (-t) • ω) := by
  rw [← hK (α + (-t) • ω), neg_add, neg_smul, neg_neg]

/-- `ψ₀` is even. -/
theorem psi0_neg (u : ℂ) : psi0 (-u) = psi0 u := by
  simp [psi0, Complex.cosh_neg]

/-- **`q⁰(-u) = 2π - q⁰(u)`** in the strip `|Im u| < π/2`. -/
theorem q0C_neg {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    q0C (-u) = 2 * (Real.pi : ℂ) - q0C u := by
  -- the segment from `0` to `u` lies in the strip
  have hseg : ∀ w ∈ segment ℝ (0 : ℂ) u, |w.im| < Real.pi / 2 := by
    intro w hw
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    simp only [smul_zero, zero_add, Complex.smul_im, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    nlinarith [abs_nonneg u.im]
  -- the derivative of `q⁰(w) + q⁰(-w)` vanishes there
  have h0 : ∀ w ∈ segment ℝ (0 : ℂ) u, HasDerivAt (fun w => q0C w + q0C (-w)) 0 w := by
    intro w hw
    have hw1 := hseg w hw
    have hw2 : |(-w).im| < Real.pi / 2 := by rwa [Complex.neg_im, abs_neg]
    have h1 := hasDerivAt_q0C_strip hw1
    have h2 := (hasDerivAt_q0C_strip hw2).comp w (hasDerivAt_neg w)
    have h3 := h1.add h2
    rw [psi0_neg] at h3
    exact h3.congr_deriv (by ring)
  have hconst := (convex_segment (0 : ℂ) u).norm_image_sub_le_of_norm_deriv_le
    (f := fun w => q0C w + q0C (-w)) (C := 0) (fun w hw => (h0 w hw).differentiableAt)
    (fun w hw => by rw [(h0 w hw).deriv, norm_zero]) (left_mem_segment ℝ 0 u)
    (right_mem_segment ℝ 0 u)
  rw [zero_mul] at hconst
  have hg : q0C u + q0C (-u) = q0C 0 + q0C (-0) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hconst)
  have hq00 : q0C 0 = Real.pi := by
    simp only [q0C, Complex.exp_zero]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_arctan, Real.arctan_one]
    push_cast
    ring
  rw [neg_zero, hq00] at hg
  linear_combination hg

/-- **The second identity (5.10)**: if `p^s(u) = p^u(-u)` (with the phases `α` and `-α`
fixed), `p^u = ψ₀(1 + E^u)` and `p^s = ψ₀(1 + E^s)`, then `E^s(u) = E^u(-u)`. -/
theorem E_reversibility {pU EU ES : ℂ → ℂ} {u : ℂ} (hψ : psi0 u ≠ 0)
    (hU : pU (-u) = psi0 (-u) * (1 + EU (-u))) (hS : pU (-u) = psi0 u * (1 + ES u)) :
    ES u = EU (-u) := by
  rw [psi0_neg] at hU
  have h := mul_left_cancel₀ hψ (hU.symm.trans hS)
  linear_combination -h

end Separatrix.Dynamics
