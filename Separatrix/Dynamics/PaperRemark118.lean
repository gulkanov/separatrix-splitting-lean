module

public import Separatrix.Dynamics.Lemma92TSol
public import Separatrix.Dynamics.PaperSec11
public import Separatrix.Laplace.Remark1110

/-!
# Remarks 11.7, 11.8 and 11.10

* `remark_11_7`: the sign check of **Remark 11.7**: formula (11.1) for `k = 1` gives
  `[t¹][z¹] χ[z(M + tp)] = 4π p̂₁`, in agreement with Proposition 8.6.
* `inner_characteristics`: **Remark 11.8**, the exact identity `ζ'² - ζ ζ'' = 1 + z g(θ)` along the
  characteristics of the Hamiltonian `Π - ζ²Π²/8 + 2zg(θ)/ζ²` of the inner equation.
* `remark_11_10`: **Remark 11.10**, the value and the derivative of `G_{M,p}` at `μ = 0`.
* `inner_reference_system`: for `ζ = √2 e^{-u/2}` this is the reference system
  `u'' = (1 + z g(θ)) e^u`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex Filter Topology Separatrix.Borel Separatrix.Laplace
open scoped Real Nat

/-- **Remark 11.7**: for `k = 1` the right-hand side of (11.1) is `4π p̂₁`. -/
theorem remark_11_7 {M p : TrigPoly} {N : ℕ} (hN : 2 ≤ N) (hM0 : M.MeanZero) (hM : M.PeriodN N)
    (hp0 : p.MeanZero) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 1 ∧
      (∀ t : ℝ, deriv (chiStokes (M.line p t)) 0 = P.eval (t : ℂ)) ∧
      P.coeff 1 = 4 * π * (p.coeff 1 : ℂ) := by
  obtain ⟨P, hdeg, hval, h1⟩ := (Separatrix.Main.prop_11_1 hN hM0 hM hp0).2 1 le_rfl
  refine ⟨P, hdeg, fun t => ?_, ?_⟩
  · have h2 := hval t
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h2
    exact h2
  · rw [h1]
    congr 1
    have hterm : ∀ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, m ≠ 1 →
        (p.coeff m : ℂ) * EhatC M (1 - 1) (1 - m) 1 = 0 := by
      intro m _ hm
      have h3 : 1 - m ≠ 0 := fun h => hm (by omega)
      simp [EhatC, h3]
    by_cases hd : (1 : ℤ) ∈ Finset.Icc (-(p.deg : ℤ)) p.deg
    · rw [Finset.sum_eq_single_of_mem 1 hd hterm]
      simp [EhatC]
    · have h4 : p.coeff 1 = 0 := by
        refine p.coeff_eq_zero 1 ?_
        rw [Finset.mem_Icc, not_and_or] at hd
        rw [abs_one]
        have : (0 : ℤ) ≤ p.deg := Int.natCast_nonneg _
        rcases hd with h | h <;> omega
      rw [Finset.sum_eq_zero fun m hm => hterm m hm fun h => hd (h ▸ hm), h4]
      simp

/-- **Remark 11.8**: along the characteristics `θ' = 1`, `ζ' = 1 - ζ²Π/4`,
`Π' = ζΠ²/4 + 4zg(θ)/ζ³` of the inner equation, the identity `ζ'² - ζ ζ'' = 1 + z g(θ)` holds
exactly. Here `P(t)`, `G(t)` are the values of `Π` and `g` along the characteristic. -/
theorem inner_characteristics {ζ P G : ℝ → ℂ} {z : ℂ} {t : ℝ} (hζ0 : ζ t ≠ 0)
    (hζ : ∀ s, HasDerivAt ζ (1 - ζ s ^ 2 * P s / 4) s)
    (hP : HasDerivAt P (ζ t * P t ^ 2 / 4 + 4 * z * G t / ζ t ^ 3) t) :
    deriv ζ t ^ 2 - ζ t * deriv (deriv ζ) t = 1 + z * G t := by
  have h1 : deriv ζ = fun s => 1 - ζ s ^ 2 * P s / 4 := funext fun s => (hζ s).deriv
  have h2 : HasDerivAt (fun s => 1 - ζ s ^ 2 * P s / 4)
      (-((2 * ζ t * (1 - ζ t ^ 2 * P t / 4) * P t
        + ζ t ^ 2 * (ζ t * P t ^ 2 / 4 + 4 * z * G t / ζ t ^ 3)) / 4)) t := by
    have h3 := ((((hζ t).pow 2).mul hP).div_const 4).const_sub 1
    refine h3.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [h1, h2.deriv]
  field_simp
  ring

/-- **Remark 11.8, the reference system**: if `ζ = √2 e^{-u/2}`, then `ζ'² - ζ ζ'' = 1 + z g` is
equivalent to `u'' = (1 + z g) e^u`. -/
theorem inner_reference_system {u v : ℝ → ℂ} {a c : ℂ} {t : ℝ} (hu : ∀ s, HasDerivAt u (v s) s)
    (hv : HasDerivAt v a t) :
    (deriv (fun s => ((√2 : ℝ) : ℂ) * cexp (-(u s) / 2)) t ^ 2
        - ((√2 : ℝ) : ℂ) * cexp (-(u t) / 2)
          * deriv (deriv fun s => ((√2 : ℝ) : ℂ) * cexp (-(u s) / 2)) t = c)
      ↔ a = c * cexp (u t) := by
  have h2 : (((√2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : ∀ s, HasDerivAt (fun s => ((√2 : ℝ) : ℂ) * cexp (-(u s) / 2))
      (((√2 : ℝ) : ℂ) * (cexp (-(u s) / 2) * (-(v s) / 2))) s := fun s =>
    (((hu s).neg.div_const 2).cexp).const_mul _
  have h3 : (deriv fun s => ((√2 : ℝ) : ℂ) * cexp (-(u s) / 2))
      = fun s => ((√2 : ℝ) : ℂ) * (cexp (-(u s) / 2) * (-(v s) / 2)) :=
    funext fun s => (h1 s).deriv
  have h4 : HasDerivAt (fun s => ((√2 : ℝ) : ℂ) * (cexp (-(u s) / 2) * (-(v s) / 2)))
      (((√2 : ℝ) : ℂ) * (cexp (-(u t) / 2) * (-(v t) / 2) * (-(v t) / 2)
        + cexp (-(u t) / 2) * (-a / 2))) t :=
    ((((hu t).neg.div_const 2).cexp).mul (hv.neg.div_const 2)).const_mul _
  have h5 : cexp (-(u t) / 2) ^ 2 = cexp (-(u t)) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have key : deriv (fun s => ((√2 : ℝ) : ℂ) * cexp (-(u s) / 2)) t ^ 2
      - ((√2 : ℝ) : ℂ) * cexp (-(u t) / 2)
        * deriv (deriv fun s => ((√2 : ℝ) : ℂ) * cexp (-(u s) / 2)) t = a * cexp (-(u t)) := by
    rw [h3, h4.deriv]
    simp only
    calc _ = (((√2 : ℝ) : ℂ)) ^ 2 * cexp (-(u t) / 2) ^ 2 * (a / 2) := by ring
      _ = _ := by
          rw [h2, h5]
          ring
  rw [key, Complex.exp_neg]
  have h6 : cexp (u t) ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    rw [← h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-- **Remark 11.10**: `G_{M,p}(μ) = 4π p̂₁ - (4πμ/3) Σ_{k ≠ 0,1} p̂_k M̂_{1-k}/(k(1 - k)) + O(μ²)`
for real `μ`: the value and the derivative of the sum of the series (1.12) at zero. For `G_B` see
`Borel.Gterm_one_B`. -/
theorem remark_11_10 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    Gfun M p 0 = 4 * π * p.coeff 1 ∧
      HasDerivAt (Gfun M p) (-(4 * π / 3) * ∑ k ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        if k = 0 ∨ k = 1 then 0 else p.coeff k * M.coeff (1 - k) / (k * (1 - k))) 0 := by
  obtain ⟨H, -, ⟨h2⟩⟩ := exists_H2_TSol E2_holds hM0 hM hp
  obtain ⟨-, -, hreal⟩ := theorem_4_item_1 h2 hM0 hM hp
  obtain ⟨G, -, -, hreal', hG0, -⟩ := theorem_4_item_1_TSol E2_holds hM0 hM hp
  have e : Gfun M p = fun μ : ℝ => (h2.G μ).re := by
    funext μ
    rw [← (hreal μ).2, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · have h1 := (hreal' 0).2
    rw [Complex.ofReal_zero, hG0] at h1
    exact_mod_cast h1
  · have h3 : HasDerivAt h2.G (deriv h2.G 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (h2.entire 0).hasDerivAt
    rw [h2.deriv_G_zero hM0 hM hp] at h3
    have h4 := h3.real_of_complex
    rw [Complex.ofReal_re] at h4
    rw [e]
    exact h4

end Separatrix.Dynamics
