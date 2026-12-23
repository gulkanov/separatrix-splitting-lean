module

public import Separatrix.Dynamics.AppendixAWeight

/-!
# Appendix A.7: property (m4) of the weight and the estimates (E1)

Property (m4) of the weight `m = |ψ₀|²(1 + |tanh u|)` and the last step of the direct
proof of (E1): the estimates (3.9) of `E^u = w/ψ₀²` from the bound `|w| ≤ m W₀` of the solution
of Lemma A.5.

* `norm_sq_add_aSing_sq`: `|u² + a²| = |u - ia| |u + ia|`.
* `weight_m4`: **(m4)**: on `D^out`, `1 + |tanh u| ≤ C₄ |cosh u|²/|u² + a²|³` and
  `m(u) ≤ C₅ |u² + a²|^{-3}`, with `C₄, C₅` depending only on `ϱ₂` (near `±ia` from
  `cosh u = ±i sinh w`, `|w|/2 ≤ |sinh w|`, on the rest of `D^out` by compactness).
* `E1_of_weight_bound`: **the estimates (E1)**: if `|w(u)| ≤ m(u) W₀`, then `E^u = w/ψ₀²`
  satisfies `|E^u| ≤ (2 + 1/sinh ϱ₁) W₀` on `D^loc` and `|E^u| ≤ C₄ W₀ |cosh u|²/|u² + a²|³` on
  `D^out`; with `W₀ = 2C_P‖g‖_*|z|h` (Lemma A.5) this is (3.9) with
  `C_E = 2C_P‖g‖_* max(2 + 1/sinh ϱ₁, C₄)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex

/-- `|u² + a²| = |u - ia| |u + ia|`. -/
theorem norm_sq_add_aSing_sq (u : ℂ) :
    ‖u ^ 2 + (aSing : ℂ) ^ 2‖ = ‖u - (aSing : ℂ) * I‖ * ‖u + (aSing : ℂ) * I‖ := by
  rw [← norm_mul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Near a pole, in terms of `W = |u ∓ ia|` and `V = |u ± ia|`: if `0 < W ≤ 1/2`, `V ≤ 2a + 1/2`,
`|cosh u| ≥ W/2`, `|tanh u| ≤ 2 cosh(1/2)/W`, `m ≤ 16(1/2 + 2 cosh(1/2)) W⁻³`, then
`1 + |tanh u| ≤ A |cosh u|²/(WV)³` and `m ≤ B/(WV)³` with
`A = 4(2a + 1/2)³(1/2 + 2 cosh(1/2))`, `B = 16(1/2 + 2 cosh(1/2))(2a + 1/2)³`. -/
theorem m4_near_aux {W V Ch T m : ℝ} (hW0 : 0 < W) (hW : W ≤ 1 / 2) (hV0 : 0 < V)
    (hV : V ≤ 2 * aSing + 1 / 2) (hCh : W / 2 ≤ Ch)
    (hT : T ≤ 2 * Real.cosh (1 / 2) / W) (hm : m ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * W⁻¹ ^ 3) :
    1 + T ≤ 4 * (2 * aSing + 1 / 2) ^ 3 * (1 / 2 + 2 * Real.cosh (1 / 2)) * Ch ^ 2 / (W * V) ^ 3 ∧
      m ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * (2 * aSing + 1 / 2) ^ 3 / (W * V) ^ 3 := by
  have hc : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
  have hWV : 0 < (W * V) ^ 3 := by positivity
  have hV3 : V ^ 3 ≤ (2 * aSing + 1 / 2) ^ 3 := pow_le_pow_left₀ hV0.le hV 3
  constructor
  · rw [le_div_iff₀ hWV]
    -- `(1 + T) W ≤ 1/2 + 2 cosh(1/2)`
    have h1 : (1 + T) * W ≤ 1 / 2 + 2 * Real.cosh (1 / 2) := by
      have : T * W ≤ 2 * Real.cosh (1 / 2) := (le_div_iff₀ hW0).mp hT
      nlinarith
    have h2 : W ^ 2 ≤ 4 * Ch ^ 2 := by nlinarith
    have e : (1 + T) * (W * V) ^ 3 = ((1 + T) * W) * W ^ 2 * V ^ 3 := by ring
    rw [e]
    have h3 : ((1 + T) * W) * W ^ 2 ≤ (1 / 2 + 2 * Real.cosh (1 / 2)) * (4 * Ch ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : ((1 + T) * W) * W ^ 2 * V ^ 3
        ≤ (1 / 2 + 2 * Real.cosh (1 / 2)) * (4 * Ch ^ 2) * (2 * aSing + 1 / 2) ^ 3 :=
      mul_le_mul h3 hV3 (by positivity) (by positivity)
    nlinarith
  · rw [le_div_iff₀ hWV]
    have h1 : m * (W * V) ^ 3 ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * W⁻¹ ^ 3 * (W * V) ^ 3 :=
      mul_le_mul_of_nonneg_right hm hWV.le
    have e : 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * W⁻¹ ^ 3 * (W * V) ^ 3
        = 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * V ^ 3 := by
      field_simp
    rw [e] at h1
    have h2 : 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * V ^ 3
        ≤ 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * (2 * aSing + 1 / 2) ^ 3 :=
      mul_le_mul_of_nonneg_left hV3 (by positivity)
    linarith

/-- **Property (m4)** of the weight: on `D^out`, `1 + |tanh u| ≤ C₄ |cosh u|²/|u² + a²|³` and
`m(u) ≤ C₅ |u² + a²|^{-3}`, with `C₄, C₅` depending only on `ϱ₂`. -/
theorem weight_m4 {ϱ₂ : ℝ} (hϱ₂ : 0 ≤ ϱ₂) :
    ∃ C₄ C₅ : ℝ, 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ ∀ κ h : ℝ, 0 ≤ κ * h → ∀ u ∈ Dout ϱ₂ κ h,
      1 + ‖Complex.tanh u‖ ≤ C₄ * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 ∧
        mWeight u ≤ C₅ / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by
  have hK := isCompact_Kset hϱ₂
  obtain ⟨Ci, hCi⟩ := hK.exists_bound_of_continuousOn (f := fun u => (Complex.cosh u)⁻¹)
    (fun u hu => (Complex.continuous_cosh.continuousAt.inv₀
      (cosh_ne_zero_of_Kset hu)).continuousWithinAt)
  obtain ⟨Cs, hCs⟩ := hK.exists_bound_of_continuousOn Complex.continuous_sinh.continuousOn
  obtain ⟨Cp, hCp⟩ := hK.exists_bound_of_continuousOn
    (f := fun u : ℂ => u ^ 2 + (aSing : ℂ) ^ 2) (by fun_prop)
  obtain ⟨Ci', hCi'⟩ : ∃ x : ℝ, x = max Ci 1 := ⟨_, rfl⟩
  obtain ⟨Cs', hCs'⟩ : ∃ x : ℝ, x = max Cs 0 := ⟨_, rfl⟩
  obtain ⟨Cp', hCp'⟩ : ∃ x : ℝ, x = max Cp 1 := ⟨_, rfl⟩
  have hCi1 : 1 ≤ Ci' := hCi' ▸ le_max_right _ _
  have hCs0 : 0 ≤ Cs' := hCs' ▸ le_max_right _ _
  have hCp1 : 1 ≤ Cp' := hCp' ▸ le_max_right _ _
  have hc : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
  have ha : 0 < aSing := by unfold aSing; positivity
  obtain ⟨A, hA⟩ : ∃ x : ℝ,
      x = 4 * (2 * aSing + 1 / 2) ^ 3 * (1 / 2 + 2 * Real.cosh (1 / 2)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ,
      x = 16 * (1 / 2 + 2 * Real.cosh (1 / 2)) * (2 * aSing + 1 / 2) ^ 3 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨AK, hAK⟩ : ∃ x : ℝ, x = (1 + Cs' * Ci') * Ci' ^ 2 * Cp' ^ 3 := ⟨_, rfl⟩
  obtain ⟨BK, hBK⟩ : ∃ x : ℝ, x = (2 * Ci') ^ 2 * (1 + Cs' * Ci') * Cp' ^ 3 := ⟨_, rfl⟩
  have hAK0 : 0 ≤ AK := by rw [hAK]; positivity
  have hBK0 : 0 ≤ BK := by rw [hBK]; positivity
  refine ⟨max A AK, max B BK, le_max_of_le_left hA0, le_max_of_le_left hB0, ?_⟩
  intro κ h hκh u hu
  obtain ⟨hp1, hp2⟩ := ne_poles_of_Dout hκh hu
  have hP := norm_sq_add_aSing_sq u
  have hpi := Real.two_le_pi
  have ha1 : 1 ≤ aSing := by unfold aSing; linarith
  have htri := norm_pole_add_sub u
  have hP0 : 0 < ‖u ^ 2 + (aSing : ℂ) ^ 2‖ := by rw [hP]; positivity
  have hP3 : 0 < ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by positivity
  have hT0 := norm_nonneg (Complex.tanh u)
  -- the triangle inequality for the farther pole
  have hfar1 : ‖u + (aSing : ℂ) * I‖ ≤ ‖u - (aSing : ℂ) * I‖ + 2 * aSing := by
    have e : u + (aSing : ℂ) * I = (u - (aSing : ℂ) * I) + ((2 * aSing : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e]
    calc ‖(u - (aSing : ℂ) * I) + ((2 * aSing : ℝ) : ℂ) * I‖
        ≤ ‖u - (aSing : ℂ) * I‖ + ‖((2 * aSing : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = ‖u - (aSing : ℂ) * I‖ + 2 * aSing := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
  have hfar2 : ‖u - (aSing : ℂ) * I‖ ≤ ‖u + (aSing : ℂ) * I‖ + 2 * aSing := by
    have e : u - (aSing : ℂ) * I = (u + (aSing : ℂ) * I) - ((2 * aSing : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e]
    calc ‖(u + (aSing : ℂ) * I) - ((2 * aSing : ℝ) : ℂ) * I‖
        ≤ ‖u + (aSing : ℂ) * I‖ + ‖((2 * aSing : ℝ) : ℂ) * I‖ := norm_sub_le _ _
      _ = ‖u + (aSing : ℂ) * I‖ + 2 * aSing := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
  by_cases hn1 : ‖u - (aSing : ℂ) * I‖ < 1 / 2
  · obtain ⟨hs1, -⟩ := norm_sinh_near hn1.le
    have hCh : ‖u - (aSing : ℂ) * I‖ / 2 ≤ ‖Complex.cosh u‖ := by
      rw [norm_cosh_eq_ia]
      exact hs1
    have hT := tanh_near_pole hp1 hn1.le (norm_cosh_eq_ia u) (norm_sinh_eq_ia u)
    obtain ⟨-, hm⟩ := weight_near_ia hp1 hn1.le
    obtain ⟨h1, h2⟩ := m4_near_aux hp1 hn1.le hp2 (by linarith) hCh hT hm
    rw [← hA] at h1
    rw [← hB] at h2
    rw [hP]
    constructor
    · calc 1 + ‖Complex.tanh u‖ ≤ A * ‖Complex.cosh u‖ ^ 2
            / (‖u - (aSing : ℂ) * I‖ * ‖u + (aSing : ℂ) * I‖) ^ 3 := h1
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc mWeight u ≤ B / (‖u - (aSing : ℂ) * I‖ * ‖u + (aSing : ℂ) * I‖) ^ 3 := h2
        _ ≤ _ := by gcongr; exact le_max_left _ _
  by_cases hn2 : ‖u + (aSing : ℂ) * I‖ < 1 / 2
  · obtain ⟨hs1, -⟩ := norm_sinh_near hn2.le
    have hCh : ‖u + (aSing : ℂ) * I‖ / 2 ≤ ‖Complex.cosh u‖ := by
      rw [norm_cosh_eq_neg_ia]
      exact hs1
    have hT := tanh_near_pole hp2 hn2.le (norm_cosh_eq_neg_ia u) (norm_sinh_eq_neg_ia u)
    obtain ⟨-, hm⟩ := weight_near_neg_ia hp2 hn2.le
    obtain ⟨h1, h2⟩ := m4_near_aux hp2 hn2.le hp1 (by linarith) hCh hT hm
    rw [← hA] at h1
    rw [← hB] at h2
    rw [hP, mul_comm ‖u - (aSing : ℂ) * I‖]
    constructor
    · calc 1 + ‖Complex.tanh u‖ ≤ A * ‖Complex.cosh u‖ ^ 2
            / (‖u + (aSing : ℂ) * I‖ * ‖u - (aSing : ℂ) * I‖) ^ 3 := h1
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc mWeight u ≤ B / (‖u + (aSing : ℂ) * I‖ * ‖u - (aSing : ℂ) * I‖) ^ 3 := h2
        _ ≤ _ := by gcongr; exact le_max_left _ _
  -- the compact part
  have hk2 : |u.im| ≤ aSing - u.re := by have := hu.1; linarith
  have huK : u ∈ Kset ϱ₂ := ⟨⟨⟨hu.2.le, hk2⟩, not_lt.mp hn1⟩, not_lt.mp hn2⟩
  have hx : ‖(Complex.cosh u)⁻¹‖ ≤ Ci' := (hCi u huK).trans (hCi' ▸ le_max_left _ _)
  have hy : ‖Complex.sinh u‖ ≤ Cs' := (hCs u huK).trans (hCs' ▸ le_max_left _ _)
  have hp : ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ≤ Cp' := (hCp u huK).trans (hCp' ▸ le_max_left _ _)
  have hcpos : 0 < ‖Complex.cosh u‖ := norm_pos_iff.mpr (cosh_ne_zero_of_Kset huK)
  have hx0 := norm_nonneg ((Complex.cosh u)⁻¹)
  have hy0 := norm_nonneg (Complex.sinh u)
  have hP3le : ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 ≤ Cp' ^ 3 := pow_le_pow_left₀ hP0.le hp 3
  have htK : 1 + ‖Complex.tanh u‖ ≤ 1 + Cs' * Ci' := by
    rw [Complex.tanh, div_eq_mul_inv, norm_mul]
    have := mul_le_mul hy hx hx0 hCs0
    linarith
  constructor
  · -- `|cosh u| ≥ 1/Ci'`, so `1 ≤ Ci'² |cosh u|²`
    have hch : 1 ≤ Ci' * ‖Complex.cosh u‖ := by
      have h1 : ‖Complex.cosh u‖⁻¹ ≤ Ci' := by rwa [← norm_inv]
      have h2 := (inv_le_iff_one_le_mul₀' hcpos).mp h1
      linarith [mul_comm Ci' ‖Complex.cosh u‖]
    have hch2 : 1 ≤ Ci' ^ 2 * ‖Complex.cosh u‖ ^ 2 := by nlinarith
    rw [le_div_iff₀ hP3]
    calc (1 + ‖Complex.tanh u‖) * ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3
        ≤ (1 + Cs' * Ci') * Cp' ^ 3 := mul_le_mul htK hP3le hP3.le (by positivity)
      _ ≤ (1 + Cs' * Ci') * Cp' ^ 3 * (Ci' ^ 2 * ‖Complex.cosh u‖ ^ 2) :=
          le_mul_of_one_le_right (by positivity) hch2
      _ = AK * ‖Complex.cosh u‖ ^ 2 := by rw [hAK]; ring
      _ ≤ max A AK * ‖Complex.cosh u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [le_div_iff₀ hP3]
    have hm : mWeight u ≤ (2 * Ci') ^ 2 * (1 + Cs' * Ci') := by
      rw [mWeight_eq]
      have h1 : (2 * ‖(Complex.cosh u)⁻¹‖) ^ 2 ≤ (2 * Ci') ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : 1 + ‖Complex.sinh u‖ * ‖(Complex.cosh u)⁻¹‖ ≤ 1 + Cs' * Ci' := by
        have := mul_le_mul hy hx hx0 hCs0
        linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    calc mWeight u * ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3
        ≤ (2 * Ci') ^ 2 * (1 + Cs' * Ci') * Cp' ^ 3 := mul_le_mul hm hP3le hP3.le (by positivity)
      _ = BK := by rw [hBK]
      _ ≤ max B BK := le_max_right _ _

/-- **The estimates (E1) from the bound of the solution of Lemma A.5** (end of the direct proof
of (E1)): there is `C₄`, depending only on `ϱ₂`, such that if `|w| ≤ m(u) W₀`, then
`E^u = w/ψ₀²` satisfies `|E^u| ≤ (2 + 1/sinh ϱ₁) W₀` for `u ∈ D^loc` and
`|E^u| ≤ C₄ W₀ |cosh u|²/|u² + a²|³` for `u ∈ D^out`. With `W₀ = 2C_P‖g‖_*|z|h` this is (3.9). -/
theorem E1_of_weight_bound {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ κ h : ℝ, 0 ≤ κ * h → ∀ (w u : ℂ) (W₀ : ℝ), 0 ≤ W₀ →
      ‖w‖ ≤ mWeight u * W₀ →
      (u ∈ Dloc ϱ₁ → ‖w / psi0 u ^ 2‖ ≤ (2 + 1 / Real.sinh ϱ₁) * W₀) ∧
      (u ∈ Dout ϱ₂ κ h →
        ‖w / psi0 u ^ 2‖ ≤ C₄ * W₀ * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3) := by
  obtain ⟨C₄, C₅, hC₄, -, hm4⟩ := weight_m4 (ϱ₂ := ϱ₂) (by linarith)
  refine ⟨C₄, hC₄, ?_⟩
  intro κ h hκh w u W₀ hW₀ hw
  -- `|w/ψ₀²| ≤ (1 + |tanh u|) W₀`
  have key : ‖w / psi0 u ^ 2‖ ≤ (1 + ‖Complex.tanh u‖) * W₀ := by
    rw [norm_div, norm_pow]
    by_cases hψ : ‖psi0 u‖ = 0
    · rw [hψ]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      have := norm_nonneg (Complex.tanh u)
      positivity
    · have hψ2 : 0 < ‖psi0 u‖ ^ 2 := by positivity
      rw [div_le_iff₀ hψ2]
      calc ‖w‖ ≤ mWeight u * W₀ := hw
        _ = (1 + ‖Complex.tanh u‖) * W₀ * ‖psi0 u‖ ^ 2 := by unfold mWeight; ring
  constructor
  · intro hloc
    have hre : u.re < -ϱ₁ := hloc
    have h1 := tanh_le_of_re_le hϱ1 hre.le
    calc ‖w / psi0 u ^ 2‖ ≤ (1 + ‖Complex.tanh u‖) * W₀ := key
      _ ≤ (2 + 1 / Real.sinh ϱ₁) * W₀ := mul_le_mul_of_nonneg_right h1 hW₀
  · intro hout
    have h1 := (hm4 κ h hκh u hout).1
    calc ‖w / psi0 u ^ 2‖ ≤ (1 + ‖Complex.tanh u‖) * W₀ := key
      _ ≤ C₄ * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 * W₀ :=
          mul_le_mul_of_nonneg_right h1 hW₀
      _ = C₄ * W₀ * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by ring

end Separatrix.Dynamics
