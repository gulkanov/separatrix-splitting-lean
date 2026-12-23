module

public import Separatrix.Dynamics.CylDefs

/-!
# S2, part a. The operators `G_λ`, `B_λ` in the weights of the frozen comparison

`D = D^loc ∪ D^out`, `m = |ψ₀|²(1 + |tanh u|)` (`mWeight`), `m_s = |ψ₀|²(s + h(1 + |tanh u|))`
(`s2Wt`).

* `s2_cosh_ray_ge`: `|cosh(u - dt)| ≥ t/20` along the rays of slope `3/4`: the distance to the
  poles `±ia` is at least of order `t`.
* `s2_Glam_mass`: **the gain of one power of the distance**: if `|f| ≤ m S` on `D`, then
  `|G_λ[f]| ≤ C |ψ₀|² S`, uniformly in `λ ∈ ℝ`.
* `s2_Blam_wt`: `|B_λ[f]| ≤ C m_s S` if `|f| ≤ m_s S`, uniformly in `λ ∈ ℝ`, `s ≥ 0`, `h ≥ 0`.
* `s2_eq_Glam`: **uniqueness of the decaying solution**: if `f' + iλf = g` on `D` and `f`, `f'` are
  bounded in the weight `m`, then `f = G_λ[g]` and `f' = B_λ[g]`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The weight `m_s(u) = |ψ₀|²(s + h(1 + |tanh u|))`. -/
def s2Wt (s h : ℝ) (u : ℂ) : ℝ := ‖psi0 u‖ ^ 2 * (s + h * (1 + ‖Complex.tanh u‖))

/-- `m_s = s|ψ₀|² + h m`. -/
theorem s2Wt_eq (s h : ℝ) (u : ℂ) : s2Wt s h u = s * ‖psi0 u‖ ^ 2 + h * mWeight u := by
  unfold s2Wt mWeight
  ring

/-- `m_s ≥ 0`. -/
theorem s2Wt_nonneg {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (u : ℂ) : 0 ≤ s2Wt s h u := by
  unfold s2Wt
  positivity

/-- `m_s ≤ (s + h) m`. -/
theorem s2Wt_le_mWeight {s h : ℝ} (hs : 0 ≤ s) (u : ℂ) : s2Wt s h u ≤ mWeight u * (s + h) := by
  have h1 : 0 ≤ s * (‖psi0 u‖ ^ 2 * ‖Complex.tanh u‖) := by positivity
  unfold s2Wt mWeight
  nlinarith

/-- `|ψ₀|² ≤ m`. -/
theorem s2_psi_le_mWeight (u : ℂ) : ‖psi0 u‖ ^ 2 ≤ mWeight u := by
  have h1 : 0 ≤ ‖psi0 u‖ ^ 2 * ‖Complex.tanh u‖ := by positivity
  unfold mWeight
  nlinarith

/-- **The distance to the poles along a ray**: `|cosh(u - dt)| ≥ t/20` for `u ∈ D`, `t ≥ 0`. -/
theorem s2_cosh_ray_ge {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 ≤ κ * h) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t / 20 ≤ ‖Complex.cosh (u - rayS lam * t)‖ := by
  obtain ⟨v, hv⟩ : ∃ v, v = u - rayS lam * t := ⟨_, rfl⟩
  rw [← hv]
  have hre : v.re = u.re - 4 * (t / 5) := by
    rw [hv, Complex.sub_re, Complex.mul_re, rayS_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : |v.im| ≤ |u.im| + 3 * (t / 5) := by
    have h1 : v.im = u.im - (rayS lam).im * t := by
      rw [hv, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, rayS_abs_im, abs_of_nonneg ht]
    linarith
  have hsq := norm_cosh_sq v.re v.im
  rw [Complex.re_add_im] at hsq
  have hc0 : 0 ≤ ‖Complex.cosh v‖ := norm_nonneg _
  refine abs_le_of_sq_le_sq' ?_ hc0 |>.2
  rw [hsq]
  rcases le_or_gt (t / 20) |v.re| with hc | hc
  · have h1 : |v.re| ≤ |Real.sinh v.re| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    have h2 : (t / 20) ^ 2 ≤ Real.sinh v.re ^ 2 := by
      rw [← sq_abs (Real.sinh v.re)]
      exact pow_le_pow_left₀ (by positivity) (hc.trans h1) 2
    have := sq_nonneg (Real.cos v.im)
    linarith
  · have h1 := (abs_lt.mp hc).1
    have h2 : 0 < u.re := by
      have h3 : 0 < t := by
        have := abs_nonneg v.re
        linarith
      linarith
    have huo : u ∈ Dout ϱ₂ κ h := by
      rcases hu with h5 | h5
      · have h6 : u.re < -ϱ₁ := h5
        linarith
      · exact h5
    have h3 : |u.im| < aSing - κ * h - u.re := huo.1
    have h4 : 3 / 20 * t ≤ aSing - |v.im| := by linarith
    have h5 : aSing - |v.im| ≤ π / 2 := by
      have := abs_nonneg v.im
      unfold aSing
      linarith
    have h6 : Real.cos v.im = Real.sin (aSing - |v.im|) := by
      unfold aSing
      rw [Real.sin_pi_div_two_sub, Real.cos_abs]
    have h7 := Real.mul_le_sin (by linarith : 0 ≤ aSing - |v.im|) h5
    have h8 : 1 / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_le_four]
    have h9 : t / 20 ≤ Real.cos v.im := by
      rw [h6]
      refine le_trans ?_ h7
      calc t / 20 ≤ 1 / 2 * (3 / 20 * t) := by linarith
        _ ≤ 2 / π * (aSing - |v.im|) := mul_le_mul h8 h4 (by positivity) (by positivity)
    have h10 : (t / 20) ^ 2 ≤ Real.cos v.im ^ 2 := pow_le_pow_left₀ (by positivity) h9 2
    have := sq_nonneg (Real.sinh v.re)
    linarith

/-- `∫_0^∞ (a + bt)^{-3} dt = 1/(2ba²)`. -/
theorem s2_integral_cube {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (a + b * t)⁻¹ ^ 3) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (a + b * t)⁻¹ ^ 3 = 1 / (2 * b * a ^ 2) := by
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < a + b * t := fun t ht => by positivity
  have hder : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / (2 * b)) * (a + b * t)⁻¹ ^ 2) ((a + b * t)⁻¹ ^ 3) t := by
    intro t ht
    have h0 := (hpos t ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => a + b * t) b t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_add a
    refine (((h1.inv h0).pow 2).const_mul (-(1 / (2 * b)))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.inv_apply]
    field_simp
    norm_num
    exact mul_inv_cancel₀ h0
  have hlim : Tendsto (fun t : ℝ => -(1 / (2 * b)) * (a + b * t)⁻¹ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => a + b * t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hb)
    have h2 := ((tendsto_inv_atTop_zero.comp h1).pow 2).const_mul (-(1 / (2 * b)))
    simpa using h2
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (a + b * t)⁻¹ ^ 3 := fun t ht => by
    have := hpos t (le_of_lt ht)
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn hlim]
  rw [mul_zero, add_zero]
  field_simp
  norm_num

/-- **The gain of one power of the distance**: `∫_0^∞ m(u - dt) dt ≤ C |ψ₀(u)|²`, in the form of the
bound of `G_λ`: if `|f| ≤ m S` on `D`, then `|G_λ[f]| ≤ C |ψ₀|² S`, uniformly in `λ ∈ ℝ`. -/
theorem s2_Glam_mass {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Glam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * (C * S) := by
  obtain ⟨C, hC, hw⟩ := psi0_sq_ray hϱ1 hϱ
  refine ⟨3 * C + 80 * (C + 1) ^ 2, by positivity, ?_⟩
  intro κ h hκh lam f S hS hfb u hu
  have hcu := cosh_ne_zero_of_D hϱ1.le hκh.le hu
  obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 u‖ := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact norm_pos_iff.mpr (div_ne_zero two_ne_zero hcu)
  obtain ⟨A, hA⟩ : ∃ A, A = (C + 1) * p := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  -- the bound of `|ψ₀|` along the ray
  have hray : ∀ t : ℝ, 0 ≤ t → ‖psi0 (u - rayS lam * t)‖ ≤ 2 * (1 / A + 1 / 40 * t)⁻¹ := by
    intro t ht
    have hv : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := rayS_mem_D hϱ hu lam ht
    have hcv := cosh_ne_zero_of_D hϱ1.le hκh.le hv
    obtain ⟨X, hX⟩ : ∃ X, X = ‖psi0 (u - rayS lam * t)‖ := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := hX ▸ norm_nonneg _
    have h1 : X ≤ A := by
      have h2 := hw κ h hκh u hu lam t ht
      rw [← hX, ← hp] at h2
      have h3 : Real.exp (-(2 / 3 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      refine le_of_sq_le_sq ?_ hA0.le
      calc X ^ 2 ≤ C * p ^ 2 * Real.exp (-(2 / 3 * t)) := h2
        _ ≤ C * p ^ 2 * 1 := by gcongr
        _ ≤ (C + 1) ^ 2 * p ^ 2 := by
            nlinarith [sq_nonneg p, mul_nonneg hC (sq_nonneg p),
              mul_nonneg (sq_nonneg C) (sq_nonneg p)]
        _ = A ^ 2 := by rw [hA]; ring
    have h2 : X * t ≤ 40 := by
      have h3 := s2_cosh_ray_ge hϱ1 hκh.le hu lam ht
      have h4 : 0 < ‖Complex.cosh (u - rayS lam * t)‖ := norm_pos_iff.mpr hcv
      have h5 : X * ‖Complex.cosh (u - rayS lam * t)‖ = 2 := by
        rw [hX, psi0, norm_div, Complex.norm_ofNat]
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h3 hX0]
    have h6 : 0 < 1 / A + 1 / 40 * t := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h6]
    have h7 : X * (1 / A) ≤ 1 := by
      rw [mul_one_div, div_le_one hA0]
      exact h1
    nlinarith
  -- the weight along the ray
  have hm : ∀ t : ℝ, 0 ≤ t → mWeight (u - rayS lam * t)
      ≤ 2 * C * p ^ 2 * Real.exp (-(2 / 3) * t) + 4 * (1 / A + 1 / 40 * t)⁻¹ ^ 3 := by
    intro t ht
    have hv : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := rayS_mem_D hϱ hu lam ht
    obtain ⟨-, -, h1⟩ := mWeight_psi0 (cosh_ne_zero_of_D hϱ1.le hκh.le hv)
    have h2 := hw κ h hκh u hu lam t ht
    rw [← hp] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hray t ht) 3
    have h4 : Real.exp (-(2 / 3) * t) = Real.exp (-(2 / 3 * t)) := by
      congr 1
      ring
    rw [h4]
    have h5 : (2 * (1 / A + 1 / 40 * t)⁻¹) ^ 3 = 8 * (1 / A + 1 / 40 * t)⁻¹ ^ 3 := by ring
    rw [h5] at h3
    nlinarith
  obtain ⟨hi1, hi2⟩ := s2_integral_cube (a := 1 / A) (b := 1 / 40) (by positivity) (by norm_num)
  have hi3 := integrableOn_exp_mul_Ioi (a := -(2 / 3)) (by norm_num) 0
  have hint : IntegrableOn (fun t : ℝ => (2 * C * p ^ 2 * Real.exp (-(2 / 3) * t)
      + 4 * (1 / A + 1 / 40 * t)⁻¹ ^ 3) * S) (Ioi 0) :=
    ((hi3.const_mul _).add (hi1.const_mul _)).mul_const _
  unfold Glam Gray
  rw [norm_mul, norm_rayS, one_mul]
  refine (norm_integral_le_of_norm_le hint ?_).trans ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    unfold rayInt
    rw [norm_mul, norm_exp_rayS]
    have h1 : Real.exp (-(3 / 5 * |lam| * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 3 / 5 * |lam| * t := by positivity
      linarith)
    calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
        ≤ 1 * ‖f (u - rayS lam * t)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ mWeight (u - rayS lam * t) * S := by
          rw [one_mul]
          exact hfb _ (rayS_mem_D hϱ hu lam ht0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm t ht0) hS
  · rw [integral_mul_const, integral_add (hi3.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul, hi2, integral_exp_mul_Ioi (by norm_num), ← hp]
    apply le_of_eq
    rw [mul_zero, Real.exp_zero, hA]
    field_simp
    ring

/-- **The operator `B_λ` in the weight `m_s`**, uniformly in `λ ∈ ℝ`, `s ≥ 0` and `h ≥ 0`. -/
theorem s2_Blam_wt {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ h : ℝ, 0 < κ * h → 0 ≤ h → ∀ s : ℝ, 0 ≤ s → ∀ (lam : ℝ) (f : ℂ → ℂ)
      (S : ℝ), 0 ≤ S → (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f v‖ ≤ s2Wt s h v * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam lam f u‖ ≤ s2Wt s h u * (C * S) := by
  obtain ⟨C₁, hC₁, hw₁⟩ := psi0_sq_ray hϱ1 hϱ
  obtain ⟨C₂, hC₂, hw₂⟩ := weight_ray_exp hϱ1 hϱ
  refine ⟨1 + 5 / 3 * (C₁ + C₂), by linarith, ?_⟩
  intro κ h hκh hh s hs lam f S hS hfb u hu
  have hW0 := s2Wt_nonneg hs hh u
  -- the weight along the ray
  have hray : ∀ t : ℝ, 0 ≤ t → s2Wt s h (u - rayS lam * t)
      ≤ (C₁ + C₂) * s2Wt s h u * Real.exp (-(2 / 3 * t)) := by
    intro t ht
    have h1 := hw₁ κ h hκh u hu lam t ht
    have h2 := hw₂ κ h hκh u hu lam t ht
    have hm0 : 0 ≤ mWeight u := Two.mWeight_nonneg u
    have h3 : Real.exp (-t) ≤ Real.exp (-(2 / 3 * t)) := Real.exp_le_exp.mpr (by linarith)
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(2 / 3 * t)) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
    rw [← hE] at h1 h3 ⊢
    have h4 : mWeight (u - rayS lam * t) ≤ C₂ * mWeight u * E :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC₂ hm0))
    rw [s2Wt_eq, s2Wt_eq]
    have h5 : 0 ≤ C₂ * (s * ‖psi0 u‖ ^ 2) * E := by positivity
    have h6 : 0 ≤ C₁ * (h * mWeight u) * E := by positivity
    calc s * ‖psi0 (u - rayS lam * t)‖ ^ 2 + h * mWeight (u - rayS lam * t)
        ≤ s * (C₁ * ‖psi0 u‖ ^ 2 * E) + h * (C₂ * mWeight u * E) := by gcongr
      _ ≤ (C₁ + C₂) * (s * ‖psi0 u‖ ^ 2 + h * mWeight u) * E := by linarith
  have hrate : 0 < 2 / 3 + 3 / 5 * |lam| := by positivity
  have hb : ‖Glam lam f u‖ ≤ (C₁ + C₂) * s2Wt s h u * S / (2 / 3 + 3 / 5 * |lam|) := by
    unfold Glam Gray
    rw [norm_mul, norm_rayS, one_mul]
    have h1 := integrableOn_exp_mul_Ioi (a := -(2 / 3 + 3 / 5 * |lam|)) (by linarith) 0
    refine (norm_integral_le_of_norm_le (h1.const_mul ((C₁ + C₂) * s2Wt s h u * S)) ?_).trans ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      unfold rayInt
      rw [norm_mul, norm_exp_rayS]
      have h2 := hfb _ (rayS_mem_D hϱ hu lam (le_of_lt ht))
      have h3 := hray t (le_of_lt ht)
      calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
          ≤ Real.exp (-(3 / 5 * |lam| * t))
            * (((C₁ + C₂) * s2Wt s h u * Real.exp (-(2 / 3 * t))) * S) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = (C₁ + C₂) * s2Wt s h u * S
            * (Real.exp (-(3 / 5 * |lam| * t)) * Real.exp (-(2 / 3 * t))) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      rw [mul_zero, Real.exp_zero, div_eq_mul_inv ((C₁ + C₂) * s2Wt s h u * S)]
      apply le_of_eq
      congr 1
      rw [neg_div_neg_eq, one_div]
  have h2 : |lam| * ‖Glam lam f u‖ ≤ 5 / 3 * ((C₁ + C₂) * s2Wt s h u * S) := by
    calc |lam| * ‖Glam lam f u‖
        ≤ |lam| * ((C₁ + C₂) * s2Wt s h u * S / (2 / 3 + 3 / 5 * |lam|)) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |lam| / (2 / 3 + 3 / 5 * |lam|) * ((C₁ + C₂) * s2Wt s h u * S) := by ring
      _ ≤ 5 / 3 * ((C₁ + C₂) * s2Wt s h u * S) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hrate]
          linarith
  unfold Blam
  calc ‖f u - I * lam * Glam lam f u‖ ≤ ‖f u‖ + ‖I * lam * Glam lam f u‖ := norm_sub_le _ _
    _ ≤ s2Wt s h u * S + 5 / 3 * ((C₁ + C₂) * s2Wt s h u * S) := by
        refine add_le_add (hfb u hu) ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact h2
    _ = s2Wt s h u * ((1 + 5 / 3 * (C₁ + C₂)) * S) := by ring

/-- **Uniqueness of the decaying solution** of `f' + iλf = g` on `D`: if `f` and `f'` are bounded in
the weight `m`, then `f = G_λ[g]` and `f' = B_λ[g]`. In particular, a solution for another frequency
`λ'`, `f' + iλ'f = g`, is `f = G_λ[g + i(λ - λ')f]`. -/
theorem s2_eq_Glam {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h) (lam : ℝ)
    {f f' g : ℂ → ℂ} {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hf : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt f (f' u) u)
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S)
    (hf'b : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f' s‖ ≤ mWeight s * S')
    (heq : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f' u + I * lam * f u = g u) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) : f u = Glam lam g u ∧ f' u = Blam lam g u := by
  have hfd : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun v hv =>
    (hf v hv).differentiableAt.differentiableWithinAt
  have hf'b' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv f s‖ ≤ mWeight s * S' := fun s hs => by
    rw [(hf s hs).deriv]
    exact hf'b s hs
  have h1 := Glam_deriv hϱ1 hϱ hκh lam hS hS' hfd hfb hf'b' hu
  have h2 : Glam lam g u = Glam lam (fun v => deriv f v - -(I * lam) * f v) u :=
    Glam_congr hϱ lam (fun v hv => by
      rw [(hf v hv).deriv, ← heq v hv]
      ring) hu
  have h3 := Glam_sub hϱ1 hϱ hκh lam (f := deriv f) (g := fun v => -(I * lam) * f v)
    (S := S') (S' := |lam| * S) hS' (by positivity) (hfd.deriv isOpen_D) (hfd.const_mul _) hf'b'
    (fun s hs => by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc |lam| * ‖f s‖ ≤ |lam| * (mWeight s * S) :=
            mul_le_mul_of_nonneg_left (hfb s hs) (abs_nonneg _)
        _ = mWeight s * (|lam| * S) := by ring) hu
  have h4 : f u = Glam lam g u := by
    rw [h2, h3, h1, Glam_const_mul]
    unfold Blam
    ring
  refine ⟨h4, ?_⟩
  unfold Blam
  rw [← h4, ← heq u hu]
  ring

end Separatrix.Dynamics.Cyl
