module

public import Separatrix.Dynamics.CylDefs

/-!
# S1, part a. The operators `G_λ`, `B_λ` in the weight `m_s`

The weight `m_s(u) = |ψ₀|²(s + h(1 + |tanh u|))` interpolates between `|ψ₀|²` (the slow part of the
profile, of size `s`) and `h m`, `m = |ψ₀|²(1 + |tanh u|)` (the fast part).

* `s1mS`: the weight `m_s`; `s1_mS_ray`: `m_s(u - dt) ≤ C m_s(u) e^{-2t/3}` along the rays of slope
  `3/4`, uniformly in `s`, `h`.
* `s1_Glam_weight`: `G_λ` and `B_λ` in a weight that decays along the rays, uniformly in `λ ∈ ℝ`.
* `s1_cosh_ray_ge`: `|cosh(u - dt)| ≥ t/16`; `s1_psi0_ray`: hence
  `|ψ₀(u - dt)| ≤ 2AB/(B + At)`, `A = C|ψ₀(u)|`, `B = 32`.
* `s1_Glam_mS`: **the gain of one power of the distance**: `|G_λ[f]| ≤ C|ψ₀|²(s + h)S` if
  `|f| ≤ m_s S`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The weight `m_s(u) = |ψ₀|²(s + h(1 + |tanh u|))`. -/
def s1mS (s h : ℝ) (u : ℂ) : ℝ := ‖psi0 u‖ ^ 2 * (s + h * (1 + ‖Complex.tanh u‖))

theorem s1mS_eq (s h : ℝ) (u : ℂ) : s1mS s h u = s * ‖psi0 u‖ ^ 2 + h * mWeight u := by
  unfold s1mS mWeight
  ring

theorem s1mS_nonneg {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (u : ℂ) : 0 ≤ s1mS s h u := by
  unfold s1mS
  positivity

/-! ## `|cosh|` along the rays -/

/-- **`|cosh|` along the rays of slope `3/4`**: `|cosh(u - dt)| ≥ t/16` for `u ∈ D`, `t ≥ 0`. -/
theorem s1_cosh_ray_ge {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 ≤ κ * h) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t / 16 ≤ ‖Complex.cosh (u - rayS lam * t)‖ := by
  obtain ⟨v, hv⟩ : ∃ v, v = u - rayS lam * t := ⟨_, rfl⟩
  rw [← hv]
  have hre : v.re = u.re - 4 / 5 * t := by
    rw [hv, Complex.sub_re, Complex.mul_re, rayS_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : |v.im| ≤ |u.im| + 3 / 5 * t := by
    have h1 : v.im = u.im - (rayS lam).im * t := by
      rw [hv, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, rayS_abs_im, abs_of_nonneg ht]
  have hsq := norm_cosh_sq v.re v.im
  rw [Complex.re_add_im] at hsq
  have hn := norm_nonneg (Complex.cosh v)
  rcases le_or_gt u.re (7 / 10 * t) with h1 | h1
  · -- the real part is large
    have h2 : t / 10 ≤ -v.re := by rw [hre]; linarith
    have h3 : -v.re ≤ Real.sinh (-v.re) := Real.self_le_sinh_iff.mpr (by linarith)
    have h4 : (t / 16) ^ 2 ≤ Real.sinh v.re ^ 2 := by
      have e : Real.sinh v.re ^ 2 = Real.sinh (-v.re) ^ 2 := by rw [Real.sinh_neg]; ring
      rw [e]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine le_of_sq_le_sq ?_ hn
    rw [hsq]
    nlinarith [sq_nonneg (Real.cos v.im)]
  · -- the imaginary part stays away from `±a`
    have hu0 : 0 < u.re := by linarith
    have huo : u ∈ Dout ϱ₂ κ h := by
      rcases hu with h5 | h5
      · have h6 : u.re < -ϱ₁ := h5
        linarith
      · exact h5
    have h2 : |u.im| < aSing - κ * h - u.re := huo.1
    have h3 : |v.im| ≤ π / 2 - t / 10 := by
      have : aSing = π / 2 := rfl
      rw [this] at h2
      linarith
    have h4 : 1 - 2 / π * |v.im| ≤ Real.cos |v.im| :=
      Real.one_sub_mul_le_cos (abs_nonneg _) (by linarith)
    have h5 : t / 16 ≤ 1 - 2 / π * |v.im| := by
      have h6 : 2 / π * |v.im| ≤ 2 / π * (π / 2 - t / 10) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 2 / π * (π / 2 - t / 10) = 1 - t / (5 * π) := by
        field_simp
        ring
      have h8 : t / 16 ≤ t / (5 * π) := by
        apply div_le_div_of_nonneg_left ht (by positivity)
        linarith [Real.pi_lt_d2]
      linarith
    rw [Real.cos_abs] at h4
    refine le_of_sq_le_sq ?_ hn
    rw [hsq]
    have h9 : (t / 16) ^ 2 ≤ Real.cos v.im ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h5.trans h4) 2
    nlinarith [sq_nonneg (Real.sinh v.re)]

/-! ## The integral of the cube of `1/(r + t)` -/

/-- `∫₀^∞ (2AB/(B + At))³ dt = 4A²B`. -/
theorem s1_integral_cube {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ => (2 * A * B / (B + A * t)) ^ 3) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (2 * A * B / (B + A * t)) ^ 3 = 4 * A ^ 2 * B := by
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ => -(4 * A ^ 2 * B ^ 3 / (B + A * t) ^ 2))
      ((2 * A * B / (B + A * t)) ^ 3) t := by
    intro t ht
    have h0 : 0 < B + A * t := by positivity
    have h1 : HasDerivAt (fun t : ℝ => B + A * t) A t := by
      simpa using ((hasDerivAt_id t).const_mul A).const_add B
    have h2 := ((h1.pow 2).fun_inv (pow_ne_zero 2 h0.ne')).const_mul (-(4 * A ^ 2 * B ^ 3))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp only [Pi.pow_apply]
      field_simp
      ring
    · change -(4 * A ^ 2 * B ^ 3 / (B + A * x) ^ 2) = -(4 * A ^ 2 * B ^ 3) * ((B + A * x) ^ 2)⁻¹
      rw [div_eq_mul_inv]
      ring
  have hlim : Tendsto (fun t : ℝ => -(4 * A ^ 2 * B ^ 3 / (B + A * t) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => B + A * t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hA)
    have h2 : Tendsto (fun t : ℝ => (B + A * t) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp h1
    have h3 := (h2.const_div_atTop (4 * A ^ 2 * B ^ 3)).neg
    rwa [neg_zero] at h3
  have hc : ContinuousWithinAt (fun t : ℝ => -(4 * A ^ 2 * B ^ 3 / (B + A * t) ^ 2)) (Ici 0) 0 :=
    (hd 0 le_rfl).continuousAt.continuousWithinAt
  have hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (2 * A * B / (B + A * t)) ^ 3 := fun t ht => by
    have : 0 < t := ht
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc (fun t ht => hd t (le_of_lt ht)) hn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc (fun t ht => hd t (le_of_lt ht)) hn hlim]
  field_simp
  ring

/-- If `p ≤ A` and `p t ≤ B`, then `p ≤ 2AB/(B + At)`. -/
theorem s1_le_harmonic {p A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 ≤ t)
    (h1 : p ≤ A) (h2 : p * t ≤ B) : p ≤ 2 * A * B / (B + A * t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hB.le, mul_le_mul_of_nonneg_left h2 hA.le]

/-! ## The operators in a weight -/

/-- The bound of `G_λ[f](u)` by the integral of a majorant along the ray. -/
theorem s1_Glam_le {lam : ℝ} {f : ℂ → ℂ} {u : ℂ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t : ℝ, 0 < t → Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖ ≤ g t) :
    ‖Glam lam f u‖ ≤ ∫ t in Ioi (0 : ℝ), g t := by
  unfold Glam Gray
  rw [norm_mul, norm_rayS, one_mul]
  refine norm_integral_le_of_norm_le hg ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t ht => ?_
  unfold rayInt
  rw [norm_mul, norm_exp_rayS]
  exact h t ht

/-- **`G_λ` and `B_λ` in a weight `w` that decays along the rays**: if
`w(u - dt) ≤ C w(u) e^{-2t/3}` on `D` and `|f| ≤ w S`, then `(1 + |λ|)|G_λ[f]| ≤ 4C w S` and
`|B_λ[f]| ≤ (1 + 4C) w S`. -/
theorem s1_Glam_weight {ϱ₁ ϱ₂ κ h C : ℝ} (hϱ : ϱ₁ < ϱ₂) {w : ℂ → ℝ} (hw0 : ∀ u, 0 ≤ w u)
    (hC : 0 ≤ C) (hw : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ lam t : ℝ, 0 ≤ t →
      w (u - rayS lam * t) ≤ C * w u * Real.exp (-(2 / 3 * t)))
    (lam : ℝ) {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hf : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f v‖ ≤ w v * S) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    (1 + |lam|) * ‖Glam lam f u‖ ≤ 4 * C * (w u * S) ∧
      ‖Blam lam f u‖ ≤ w u * ((1 + 4 * C) * S) := by
  have hrate : 0 < 2 / 3 + 3 / 5 * |lam| := by positivity
  have hwu := hw0 u
  have h1 := integrableOn_exp_mul_Ioi (a := -(2 / 3 + 3 / 5 * |lam|)) (by linarith) 0
  have hb : ‖Glam lam f u‖ ≤ C * w u * S / (2 / 3 + 3 / 5 * |lam|) := by
    refine (s1_Glam_le (h1.const_mul (C * w u * S)) fun t ht => ?_).trans ?_
    · have h2 := hf _ (rayS_mem_D hϱ hu lam ht.le)
      have h3 := hw u hu lam t ht.le
      calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
          ≤ Real.exp (-(3 / 5 * |lam| * t)) * ((C * w u * Real.exp (-(2 / 3 * t))) * S) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = C * w u * S * (Real.exp (-(3 / 5 * |lam| * t)) * Real.exp (-(2 / 3 * t))) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      rw [mul_zero, Real.exp_zero, div_eq_mul_inv (C * w u * S)]
      apply le_of_eq
      congr 1
      rw [neg_div_neg_eq, one_div]
  have hX : 0 ≤ C * w u * S := by positivity
  have h2 : (1 + |lam|) * ‖Glam lam f u‖ ≤ 4 * C * (w u * S) := by
    calc (1 + |lam|) * ‖Glam lam f u‖
        ≤ (1 + |lam|) * (C * w u * S / (2 / 3 + 3 / 5 * |lam|)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 + |lam|) / (2 / 3 + 3 / 5 * |lam|) * (C * w u * S) := by ring
      _ ≤ 4 * (C * w u * S) := by
          apply mul_le_mul_of_nonneg_right _ hX
          rw [div_le_iff₀ hrate]
          have := abs_nonneg lam
          linarith
      _ = 4 * C * (w u * S) := by ring
  refine ⟨h2, ?_⟩
  unfold Blam
  have h3 : ‖I * lam * Glam lam f u‖ ≤ 4 * C * (w u * S) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have := norm_nonneg (Glam lam f u)
    linarith
  calc ‖f u - I * lam * Glam lam f u‖ ≤ ‖f u‖ + ‖I * lam * Glam lam f u‖ := norm_sub_le _ _
    _ ≤ w u * S + 4 * C * (w u * S) := add_le_add (hf u hu) h3
    _ = w u * ((1 + 4 * C) * S) := by ring

/-! ## The weight `m_s` -/

/-- **The weight `m_s` along the rays**: `m_s(u - dt) ≤ C m_s(u) e^{-2t/3}`, with `C` independent
of `s`, `h` and of the size of the hole of the domain. -/
theorem s1_mS_ray {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ h₁ : ℝ, 0 < κ * h₁ → ∀ s h : ℝ, 0 ≤ s → 0 ≤ h →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h₁, ∀ lam t : ℝ, 0 ≤ t →
        s1mS s h (u - rayS lam * t) ≤ C * s1mS s h u * Real.exp (-(2 / 3 * t)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := psi0_sq_ray hϱ1 hϱ
  obtain ⟨C₁, hC₁, h₁⟩ := weight_ray_exp hϱ1 hϱ
  refine ⟨C₀ + C₁, by positivity, fun κ h₂ hκh s h hs hh u hu lam t ht => ?_⟩
  have a1 := h₀ κ h₂ hκh u hu lam t ht
  have a2 := h₁ κ h₂ hκh u hu lam t ht
  have hm := Two.mWeight_nonneg u
  have he : Real.exp (-t) ≤ Real.exp (-(2 / 3 * t)) := Real.exp_le_exp.mpr (by linarith)
  have he0 := Real.exp_pos (-(2 / 3 * t))
  rw [s1mS_eq, s1mS_eq]
  have b1 : s * ‖psi0 (u - rayS lam * t)‖ ^ 2
      ≤ s * ((C₀ + C₁) * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3 * t))) := by
    refine mul_le_mul_of_nonneg_left (a1.trans ?_) hs
    gcongr
    linarith
  have b2 : h * mWeight (u - rayS lam * t)
      ≤ h * ((C₀ + C₁) * mWeight u * Real.exp (-(2 / 3 * t))) := by
    refine mul_le_mul_of_nonneg_left (a2.trans ?_) hh
    gcongr
    linarith
  calc s * ‖psi0 (u - rayS lam * t)‖ ^ 2 + h * mWeight (u - rayS lam * t)
      ≤ s * ((C₀ + C₁) * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3 * t)))
        + h * ((C₀ + C₁) * mWeight u * Real.exp (-(2 / 3 * t))) := add_le_add b1 b2
    _ = _ := by ring

/-- **`|ψ₀|` along a ray**: `|ψ₀(u - dt)| ≤ 2AB/(B + At)`, `A = C|ψ₀(u)|`, `B = 32`. -/
theorem s1_psi0_ray {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ h₁ : ℝ, 0 < κ * h₁ → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h₁, ∀ lam t : ℝ, 0 ≤ t →
      ‖psi0 (u - rayS lam * t)‖ ≤ 2 * (C * ‖psi0 u‖) * 32 / (32 + C * ‖psi0 u‖ * t) := by
  obtain ⟨C₀, hC₀, h₀⟩ := psi0_sq_ray hϱ1 hϱ
  refine ⟨C₀ + 1, by positivity, fun κ h₁ hκh u hu lam t ht => ?_⟩
  have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hu
  have hψ : 0 < ‖psi0 u‖ := norm_pos_iff.mpr (div_ne_zero two_ne_zero hc)
  have hu' : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h₁ := rayS_mem_D hϱ hu lam ht
  have hc' : 0 < ‖Complex.cosh (u - rayS lam * t)‖ :=
    norm_pos_iff.mpr (cosh_ne_zero_of_D hϱ1.le hκh.le hu')
  refine s1_le_harmonic (by positivity) (by norm_num) ht ?_ ?_
  · have a1 := h₀ κ h₁ hκh u hu lam t ht
    refine le_of_sq_le_sq (a1.trans ?_) (by positivity)
    have he : Real.exp (-(2 / 3 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc C₀ * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3 * t)) ≤ C₀ * ‖psi0 u‖ ^ 2 * 1 := by gcongr
      _ ≤ (C₀ + 1) ^ 2 * ‖psi0 u‖ ^ 2 := by
          rw [mul_one]
          gcongr
          nlinarith
      _ = ((C₀ + 1) * ‖psi0 u‖) ^ 2 := by ring
  · have a2 := s1_cosh_ray_ge hϱ1 hκh.le hu lam ht
    have e : ‖psi0 (u - rayS lam * t)‖ = 2 / ‖Complex.cosh (u - rayS lam * t)‖ := by
      rw [psi0, norm_div, Complex.norm_ofNat]
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hc']
    linarith

/-- **The gain of one power of the distance**: if `|f| ≤ m_s S` on `D`, then
`|G_λ[f]| ≤ C |ψ₀|²(s + h) S`, uniformly in `λ ∈ ℝ`. -/
theorem s1_Glam_mS {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ h₁ : ℝ, 0 < κ * h₁ → ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → ∀ (lam : ℝ) (f : ℂ → ℂ)
      (S : ℝ), 0 ≤ S → (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h₁, ‖f v‖ ≤ s1mS s h v * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h₁, ‖Glam lam f u‖ ≤ C * (‖psi0 u‖ ^ 2 * (s + h) * S) := by
  obtain ⟨C₀, hC₀, h₀⟩ := psi0_sq_ray hϱ1 hϱ
  obtain ⟨C₁, hC₁, h₁⟩ := s1_psi0_ray hϱ1 hϱ
  refine ⟨3 * C₀ + 64 * C₁ ^ 2, by positivity, ?_⟩
  intro κ h₂ hκh s h hs hh lam f S hS hf u hu
  have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hu
  have hψ : 0 < ‖psi0 u‖ := norm_pos_iff.mpr (div_ne_zero two_ne_zero hc)
  obtain ⟨A, hA⟩ : ∃ A, A = C₁ * ‖psi0 u‖ := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ mul_pos hC₁ hψ
  obtain ⟨i1, e1⟩ := s1_integral_cube hA0 (by norm_num : (0 : ℝ) < 32)
  have i2 := integrableOn_exp_mul_Ioi (a := -(2 / 3)) (by norm_num) 0
  have e2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 / 3) * t) = 3 / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num), mul_zero, Real.exp_zero]
    norm_num
  have i3 : IntegrableOn (fun t : ℝ => (s + 2 * h) * S * (C₀ * ‖psi0 u‖ ^ 2)
      * Real.exp (-(2 / 3) * t) + h * S / 2 * (2 * A * 32 / (32 + A * t)) ^ 3) (Ioi 0) :=
    (i2.const_mul _).add (i1.const_mul _)
  refine (s1_Glam_le i3 fun t ht => ?_).trans ?_
  · -- the majorant along the ray
    have hu' : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h₂ := rayS_mem_D hϱ hu lam ht.le
    have hexp : Real.exp (-(3 / 5 * |lam| * t)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := mul_nonneg (abs_nonneg lam) ht.le
      nlinarith
    have b1 := h₀ κ h₂ hκh u hu lam t ht.le
    have b2 := h₁ κ h₂ hκh u hu lam t ht.le
    rw [← hA] at b2
    obtain ⟨-, -, b3⟩ := mWeight_psi0 (cosh_ne_zero_of_D hϱ1.le hκh.le hu')
    have b4 := hf _ hu'
    obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 (u - rayS lam * t)‖ := ⟨_, rfl⟩
    rw [s1mS_eq] at b4
    rw [← hp] at b1 b2 b3 b4
    have hp0 : 0 ≤ p := hp ▸ norm_nonneg _
    have b5 : p ^ 3 ≤ (2 * A * 32 / (32 + A * t)) ^ 3 := pow_le_pow_left₀ hp0 b2 3
    have e3 : -(2 / 3 * t) = -(2 / 3) * t := by ring
    rw [e3] at b1
    calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
        ≤ 1 * ((s * p ^ 2 + h * mWeight (u - rayS lam * t)) * S) :=
          mul_le_mul hexp b4 (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((s * p ^ 2 + h * (p ^ 2 * (2 + p / 2))) * S) := by gcongr
      _ = (s + 2 * h) * S * p ^ 2 + h * S / 2 * p ^ 3 := by ring
      _ ≤ (s + 2 * h) * S * (C₀ * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3) * t))
          + h * S / 2 * (2 * A * 32 / (32 + A * t)) ^ 3 := by gcongr
      _ = _ := by ring
  · rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      e1, e2, hA]
    have h1 : 0 ≤ s * S * ‖psi0 u‖ ^ 2 * C₀ := by positivity
    have h2 : 0 ≤ s * S * ‖psi0 u‖ ^ 2 * C₁ ^ 2 := by positivity
    have h3 : 0 ≤ h * S * ‖psi0 u‖ ^ 2 * C₀ := by positivity
    have h4 : 0 ≤ h * S * ‖psi0 u‖ ^ 2 * C₁ ^ 2 := by positivity
    calc (s + 2 * h) * S * (C₀ * ‖psi0 u‖ ^ 2) * (3 / 2)
          + h * S / 2 * (4 * (C₁ * ‖psi0 u‖) ^ 2 * 32)
        = 3 / 2 * (s * S * ‖psi0 u‖ ^ 2 * C₀) + 3 * (h * S * ‖psi0 u‖ ^ 2 * C₀)
          + 64 * (h * S * ‖psi0 u‖ ^ 2 * C₁ ^ 2) := by ring
      _ ≤ 3 * (s * S * ‖psi0 u‖ ^ 2 * C₀) + 64 * (s * S * ‖psi0 u‖ ^ 2 * C₁ ^ 2)
          + 3 * (h * S * ‖psi0 u‖ ^ 2 * C₀) + 64 * (h * S * ‖psi0 u‖ ^ 2 * C₁ ^ 2) := by linarith
      _ = _ := by ring

end Separatrix.Dynamics.Cyl
