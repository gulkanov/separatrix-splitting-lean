module

public import Separatrix.Dynamics.KernelExact
public import Separatrix.Dynamics.Section9
public import Separatrix.Dynamics.Formula1034

/-!
# The computation in the proof of Proposition 8.6

The paper, proof of Proposition 8.6: for zero background the first variation with respect to the
amplitude of `zg` is
`∂_z 𝒟(0, θ)|_{z=0} = ∫ g(θ + t/h) 2 cosh^{-2} t dt = Σ_ℓ ĝ_ℓ e^{iℓθ} K̂(ℓ/h)`,
`K̂(s) = 2πs/sinh(πs/2)`; hence `∂²_θ 𝒟(0, 0) = -z Σ_ℓ ℓ² ĝ_ℓ K̂(ℓ/h) + O(z²)`, the harmonics
`ℓ = ±1` contribute `-2z ĝ₁ · 4π L_h (1 + O(e^{-2a/h}))` and the others are exponentially smaller,
so `[z¹] U_h(zg) → 4π ĝ₁`. Here everything after the first-variation formula is proved: the
expansion of the integral (with the closed form of `K̂`, `Khat_eq`), its second derivative in
`θ`, and the limit of the normalized second derivative.

* `firstVar0`: `I_h(θ) = ∫ g(θ + t/h) 2 cosh^{-2} t dt` for complex `θ`.
* `firstVar0_eq`: `I_h(θ) = Σ_ℓ ĝ_ℓ e^{iℓθ} K̂(ℓ/h)` with `K̂(s) = 2πs/sinh(πs/2)`.
* `deriv2_firstVar0`: `∂²_θ I_h(0) = -Σ_ℓ ℓ² ĝ_ℓ K̂(ℓ/h)`.
* `prop_8_6_computation`: **`-∂²_θ I_h(0)/(2 L_h) → 4π ĝ₁`** as `h → 0+`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology MeasureTheory Separatrix.Borel

/-- The closed form `K(s) = 2πs/sinh(πs/2)`. -/
def Kreal (s : ℝ) : ℝ := 2 * Real.pi * s / Real.sinh (Real.pi * s / 2)

theorem Kreal_neg (s : ℝ) : Kreal (-s) = Kreal s := by
  unfold Kreal
  rw [show Real.pi * -s / 2 = -(Real.pi * s / 2) by ring, Real.sinh_neg]
  ring

/-- `I_h(θ) = ∫ g(θ + t/h) 2 cosh^{-2} t dt`: the first variation for zero background on the
section `u = 0` (formula (6.3) with `1 - cos q⁰(t) = 2 cosh^{-2} t`). -/
def firstVar0 (g : TrigPoly) (h : ℝ) (θ : ℂ) : ℂ := ∫ t : ℝ, g.evalC (θ + t / h) * kerC t

/-- The expansion in harmonics: `I_h(θ) = Σ_ℓ ĝ_ℓ e^{iℓθ} K̂(ℓ/h)`. -/
theorem firstVar0_eq_Khat (g : TrigPoly) (h : ℝ) (θ : ℂ) :
    firstVar0 g h θ = ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      (g.coeff ℓ : ℂ) * cexp (ℓ * θ * I) * Khat ((ℓ : ℝ) / h) := by
  have hmode : ∀ t : ℝ, g.evalC (θ + t / h) * kerC t
      = ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg, (g.coeff ℓ : ℂ) * cexp (ℓ * θ * I)
          * (cexp (I * (((ℓ : ℝ) / h : ℝ) : ℂ) * t) * kerC t) := by
    intro t
    unfold TrigPoly.evalC
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have e : (ℓ : ℂ) * (θ + (t : ℂ) / (h : ℂ)) * I
        = (ℓ : ℂ) * θ * I + I * (((ℓ : ℝ) / h : ℝ) : ℂ) * t := by
      push_cast
      ring
    rw [e, Complex.exp_add]
    ring
  unfold firstVar0
  simp_rw [hmode]
  rw [integral_finsetSum _ fun ℓ _ => (integrable_cexp_mul_kerC _).const_mul _]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul]
  rfl

/-- **`I_h(θ) = Σ_ℓ ĝ_ℓ e^{iℓθ} K(ℓ/h)`** with `K(s) = 2πs/sinh(πs/2)`, for `g` with zero
mean and `h ≠ 0`. -/
theorem firstVar0_eq (g : TrigPoly) (hg : g.MeanZero) {h : ℝ} (hh : h ≠ 0) (θ : ℂ) :
    firstVar0 g h θ = ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      (g.coeff ℓ : ℂ) * cexp (ℓ * θ * I) * (Kreal ((ℓ : ℝ) / h) : ℂ) := by
  rw [firstVar0_eq_Khat]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have h0 : (g.coeff 0 : ℂ) = 0 := by rw [hg, Complex.ofReal_zero]
    rw [h0, zero_mul, zero_mul, zero_mul]
  · have hs : (ℓ : ℝ) / h ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hℓ) hh
    rw [Khat_eq _ hs]
    rfl

/-- **`∂²_θ I_h(0) = -Σ_ℓ ℓ² ĝ_ℓ K(ℓ/h)`**. -/
theorem deriv2_firstVar0 (g : TrigPoly) (hg : g.MeanZero) {h : ℝ} (hh : h ≠ 0) :
    deriv (deriv (firstVar0 g h)) 0 = -∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      ((ℓ : ℝ) ^ 2 * g.coeff ℓ * Kreal ((ℓ : ℝ) / h) : ℝ) := by
  have e0 : firstVar0 g h = fun θ => ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      (g.coeff ℓ : ℂ) * cexp (ℓ * θ * I) * (Kreal ((ℓ : ℝ) / h) : ℂ) :=
    funext (firstVar0_eq g hg hh)
  have hd1 : ∀ θ : ℂ, HasDerivAt (firstVar0 g h) (∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      (g.coeff ℓ : ℂ) * (cexp (ℓ * θ * I) * (ℓ * I)) * (Kreal ((ℓ : ℝ) / h) : ℂ)) θ := by
    intro θ
    rw [e0]
    refine HasDerivAt.fun_sum fun ℓ _ => ?_
    have hl : HasDerivAt (fun θ : ℂ => (ℓ : ℂ) * θ * I) ((ℓ : ℂ) * I) θ := by
      have h0 := (hasDerivAt_id (θ : ℂ)).const_mul ((ℓ : ℂ) * I)
      refine h0.congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun y => by simp only [id]; ring
    exact (hl.cexp.const_mul (g.coeff ℓ : ℂ)).mul_const _
  have e1 : deriv (firstVar0 g h) = fun θ => ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      (g.coeff ℓ : ℂ) * (cexp (ℓ * θ * I) * (ℓ * I)) * (Kreal ((ℓ : ℝ) / h) : ℂ) :=
    funext fun θ => (hd1 θ).deriv
  have hd2 : HasDerivAt (deriv (firstVar0 g h)) (∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      (g.coeff ℓ : ℂ) * ((cexp (ℓ * (0 : ℂ) * I) * (ℓ * I)) * (ℓ * I))
        * (Kreal ((ℓ : ℝ) / h) : ℂ)) 0 := by
    rw [e1]
    refine HasDerivAt.fun_sum fun ℓ _ => ?_
    have hl : HasDerivAt (fun θ : ℂ => (ℓ : ℂ) * θ * I) ((ℓ : ℂ) * I) 0 := by
      have h0 := (hasDerivAt_id (0 : ℂ)).const_mul ((ℓ : ℂ) * I)
      refine h0.congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun y => by simp only [id]; ring
    exact ((hl.cexp.mul_const ((ℓ : ℂ) * I)).const_mul (g.coeff ℓ : ℂ)).mul_const _
  rw [hd2.deriv]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
  have hI : I * I = -1 := I_mul_I
  linear_combination ((g.coeff ℓ : ℂ) * (ℓ : ℂ) ^ 2 * (Kreal ((ℓ : ℝ) / h) : ℂ)) * hI

/-- The normalized harmonic `T_n(h) = n² K(n/h)/(2 L_h)`. -/
def Tharm (n : ℕ) (h : ℝ) : ℝ := (n : ℝ) ^ 2 * Kreal ((n : ℝ) / h) / (2 * Lh h)

theorem Tharm_tendsto (n : ℕ) :
    Tendsto (Tharm n) (𝓝[>] 0) (𝓝 (if n = 1 then 2 * Real.pi else 0)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have e : Tharm 0 = fun _ => 0 := funext fun h => by simp [Tharm]
      rw [e]
      simp only [zero_ne_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [↓reduceIte]
      refine prop_8_6_harmonic_one_tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : 0 < h := hh
      rw [← prop_8_6_harmonic_one hh0]
      simp only [Tharm, Kreal, Lh, aSing, Nat.cast_one, one_pow, one_mul]
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte]
    refine (prop_8_6_harmonic_high hn).congr' ?_
    filter_upwards with h
    simp only [Tharm, Kreal, Lh, aSing]
    ring_nf

/-- **The limit in the proof of Proposition 8.6**: `-∂²_θ I_h(0)/(2 L_h) → 4π ĝ₁` as `h → 0+`
for a real even trigonometric polynomial `g` with zero mean. With the first-variation formula
`∂_z 𝒟(0, θ)|_{z=0} = I_h(θ)` this is `[z¹] U_h(zg) → 4π ĝ₁`. -/
theorem prop_8_6_computation (g : TrigPoly) (hg : g.MeanZero) :
    Tendsto (fun h : ℝ => -deriv (deriv (firstVar0 g h)) 0 / (2 * Lh h)) (𝓝[>] 0)
      (𝓝 ((4 * Real.pi * g.coeff 1 : ℝ) : ℂ)) := by
  -- the real normalized sum
  set S : ℝ → ℝ := fun h => ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
    g.coeff ℓ * Tharm ℓ.natAbs h with hS
  -- the terms
  have hterm : ∀ (ℓ : ℤ) (h : ℝ), (ℓ : ℝ) ^ 2 * g.coeff ℓ * Kreal ((ℓ : ℝ) / h) / (2 * Lh h)
      = g.coeff ℓ * Tharm ℓ.natAbs h := by
    intro ℓ h
    unfold Tharm
    have hsq : ((ℓ.natAbs : ℕ) : ℝ) ^ 2 = (ℓ : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have hK : Kreal (((ℓ.natAbs : ℕ) : ℝ) / h) = Kreal ((ℓ : ℝ) / h) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_cases (ℓ : ℝ) with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]
      · rw [h1, neg_div, Kreal_neg]
    rw [hsq, hK]
    ring
  have heq : ∀ h : ℝ, 0 < h → -deriv (deriv (firstVar0 g h)) 0 / (2 * Lh h) = (S h : ℂ) := by
    intro h hh
    rw [deriv2_firstVar0 g hg hh.ne', neg_neg, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact_mod_cast hterm ℓ h
  -- the limit of the real sum
  have hlim : Tendsto S (𝓝[>] 0) (𝓝 (∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      g.coeff ℓ * (if ℓ.natAbs = 1 then 2 * Real.pi else 0))) :=
    tendsto_finsetSum _ fun ℓ _ => (Tharm_tendsto ℓ.natAbs).const_mul (g.coeff ℓ)
  have hval : ∑ ℓ ∈ Finset.Icc (-(g.deg : ℤ)) g.deg,
      g.coeff ℓ * (if ℓ.natAbs = 1 then 2 * Real.pi else 0) = 4 * Real.pi * g.coeff 1 := by
    have hpt : ∀ ℓ : ℤ, g.coeff ℓ * (if ℓ.natAbs = 1 then 2 * Real.pi else 0)
        = (if ℓ = 1 then 2 * Real.pi * g.coeff ℓ else 0)
          + (if ℓ = -1 then 2 * Real.pi * g.coeff ℓ else 0) := by
      intro ℓ
      by_cases h1 : ℓ = 1
      · subst h1
        simp
        ring
      · by_cases h2 : ℓ = -1
        · subst h2
          simp
          ring
        · have h3 : ℓ.natAbs ≠ 1 := by omega
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun ℓ _ => hpt ℓ, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    by_cases hd : 1 ≤ g.deg
    · have h1 : (1 : ℤ) ∈ Finset.Icc (-(g.deg : ℤ)) g.deg := by
        rw [Finset.mem_Icc]
        constructor <;> omega
      have h2 : (-1 : ℤ) ∈ Finset.Icc (-(g.deg : ℤ)) g.deg := by
        rw [Finset.mem_Icc]
        constructor <;> omega
      simp only [h1, h2, ↓reduceIte]
      rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, g.coeff_neg]
      ring
    · have h1 : (1 : ℤ) ∉ Finset.Icc (-(g.deg : ℤ)) g.deg := by
        rw [Finset.mem_Icc]
        omega
      have h2 : (-1 : ℤ) ∉ Finset.Icc (-(g.deg : ℤ)) g.deg := by
        rw [Finset.mem_Icc]
        omega
      have hc : g.coeff 1 = 0 := g.coeff_eq_zero 1 (by simp; omega)
      simp only [h1, h2, ↓reduceIte, hc]
      ring
  rw [hval] at hlim
  have hlimC := (Complex.continuous_ofReal.tendsto _).comp hlim
  refine hlimC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (heq h hh).symm

/-! ## Proposition 8.6 from the first-variation formula and Lemma 8.2(4) -/

/-- For zero background the first variation is taken along the separatrix `q⁰(t)`: with
`1 - cos q⁰(t) = 2 cosh^{-2} t`, `∫ g(θ + t/h)(1 - cos q⁰(t)) dt = I_h(θ)`. -/
theorem firstVar0_eq_separatrix (g : TrigPoly) (h : ℝ) (θ : ℂ) :
    ∫ t : ℝ, g.evalC (θ + t / h) * (1 - Complex.cos (q0C (t : ℂ))) = firstVar0 g h θ := by
  unfold firstVar0
  congr 1
  funext t
  rw [one_sub_cos_q0C (Or.inr (by rw [Complex.ofReal_im, abs_zero]; positivity))]
  rfl

/-- **Proposition 8.6 from the first-variation formula and Lemma 8.2(4)**: if
`[z¹] U_h(zg) = -∂²_θ I_h(0)/(2 L_h)` for `h > 0` (the first-variation formula for zero background,
formula (6.3)) and `[z¹] U_h(zg) → c` as `h → 0+` (Lemma 8.2(4), `c = [z¹] χ[zg]`), then
`c = 4π ĝ₁`. -/
theorem prop_8_6_of_first_variation {g : TrigPoly} (hg : g.MeanZero) {U1 : ℝ → ℂ} {c : ℂ}
    (hU : ∀ h : ℝ, 0 < h → U1 h = -deriv (deriv (firstVar0 g h)) 0 / (2 * Lh h))
    (h82 : Tendsto U1 (𝓝[>] 0) (𝓝 c)) : c = ((4 * Real.pi * g.coeff 1 : ℝ) : ℂ) := by
  have hlim : Tendsto U1 (𝓝[>] 0) (𝓝 ((4 * Real.pi * g.coeff 1 : ℝ) : ℂ)) := by
    refine (prop_8_6_computation g hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hU h hh).symm
  exact tendsto_nhds_unique h82 hlim

end Separatrix.Dynamics
