module

public import Separatrix.Dynamics.InnerLimit
public import Separatrix.Dynamics.E1Proof

/-!
# The operators of Appendix A in the inner variable

Statement (E2). In the inner variable `u = ia + hζ` the operator `B[f]_k` of Lemma A.5
does not depend on `h`: the ray integral from `u` becomes `h` times the ray integral from `ζ`. So
if a family `f_h` has pointwise limits at `u = ia + hζ` for all `ζ` of the half-plane
`Re ζ + Im ζ < -κ` and is dominated by `h³ m(u) S`, then `B[f_h]_k` has limits as well (Lebesgue's
theorem with the bound of Lemma A.3 along the rays).

* `inP`: `u = ia + hζ`; `InnW κ`: the half-plane `Re ζ + Im ζ < -κ`; `DD κ h`: the domain
  `D^loc ∪ D^out`, `ϱ₁ = 1`, `ϱ₂ = 2`; `inP_mem`, `InnW_ray`: the rays stay in it.
* `tendsto_hpsi`, `tendsto_htanh`, `eventually_h3m`: `hψ₀ → 2/(iζ)`, `h tanh → 1/ζ` and the bound
  of `h³ m`.
* `Gray_inner`, `tendsto_Gray`, `tendsto_BopW`: the ray integral and the operator `B`.
* `tendsto_bil`: the quadratic term.
* `exists_tendsto_of_approx`: the limit of a function approximated by functions with limits.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The inner variable -/

/-- The point `u = ia + hζ`. -/
def inP (h : ℝ) (ζ : ℂ) : ℂ := I * (aSing : ℂ) + h * ζ

/-- The half-plane `Re ζ + Im ζ < -κ`. -/
def InnW (κ : ℝ) : Set ℂ := {ζ | ζ.im + ζ.re < -κ}

/-- The domain `D^loc ∪ D^out` with `ϱ₁ = 1`, `ϱ₂ = 2`. -/
abbrev DD (κ h : ℝ) : Set ℂ := Dloc 1 ∪ Dout 2 κ h

theorem inP_ray (h : ℝ) (ζ d : ℂ) (t : ℝ) :
    inP h ζ - d * ((h * t : ℝ) : ℂ) = inP h (ζ - d * t) := by
  unfold inP
  push_cast
  ring

theorem InnW_ray {κ : ℝ} {ζ : ℂ} (hζ : ζ ∈ InnW κ) (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ζ - rayDir k * t ∈ InnW κ := by
  have h1 : ζ.im + ζ.re < -κ := hζ
  change (ζ - rayDir k * t).im + (ζ - rayDir k * t).re < -κ
  have hre : (ζ - rayDir k * t).re = ζ.re - (rayDir k).re * t := by simp [Complex.mul_re]
  have him : (ζ - rayDir k * t).im = ζ.im - (rayDir k).im * t := by simp [Complex.mul_im]
  rw [hre, him]
  have h2 := (abs_le.mp (rayDir_good k)).1
  have h3 : 0 ≤ ((rayDir k).im + (rayDir k).re) * t := mul_nonneg (by linarith) ht
  linarith

theorem InnW_ne_zero {κ : ℝ} (hκ : 0 ≤ κ) {ζ : ℂ} (hζ : ζ ∈ InnW κ) : ζ ≠ 0 := by
  rintro rfl
  have h1 : (0 : ℂ).im + (0 : ℂ).re < -κ := hζ
  simp only [Complex.zero_im, Complex.zero_re, add_zero] at h1
  linarith

theorem inP_mem {κ : ℝ} {ζ : ℂ} (hζ : ζ ∈ InnW κ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ inP h ζ ∈ DD κ h := by
  have hlim : ∀ᶠ h : ℝ in 𝓝[>] 0, h * ‖ζ‖ ≤ 1 / 2 := by
    have h1 : Tendsto (fun h : ℝ => h * ‖ζ‖) (𝓝 0) (𝓝 (0 * ‖ζ‖)) := tendsto_id.mul_const _
    rw [zero_mul] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlim] with h hh hs
  have hh0 : 0 < h := hh
  refine ⟨hh0, Or.inr ?_⟩
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hre : (inP h ζ).re = h * ζ.re := by simp [inP]
  have him : (inP h ζ).im = aSing + h * ζ.im := by simp [inP]
  have h1 : ζ.im + ζ.re < -κ := hζ
  have h2 : h * |ζ.im| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm ζ) hh0.le).trans hs
  have h3 : h * |ζ.re| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ζ) hh0.le).trans hs
  have h4 : -(h * |ζ.im|) ≤ h * ζ.im := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le ζ.im) hh0.le
    linarith
  have h5 : -(h * |ζ.re|) ≤ h * ζ.re := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le ζ.re) hh0.le
    linarith
  refine ⟨?_, ?_⟩
  · rw [hre, him, abs_of_nonneg (by linarith)]
    have h6 : h * (ζ.im + ζ.re) < h * -κ := mul_lt_mul_of_pos_left h1 hh0
    linarith
  · rw [hre]
    linarith

/-! ## The limits of `ψ₀` and `tanh` -/

theorem cosh_inP (h : ℝ) (ζ : ℂ) : Complex.cosh (inP h ζ) = I * Complex.sinh (h * ζ) := by
  unfold inP
  rw [show I * (aSing : ℂ) + h * ζ = h * ζ + (aSing : ℂ) * I by ring, cosh_add_aI]

theorem sinh_inP (h : ℝ) (ζ : ℂ) : Complex.sinh (inP h ζ) = I * Complex.cosh (h * ζ) := by
  unfold inP
  rw [show I * (aSing : ℂ) + h * ζ = h * ζ + (aSing : ℂ) * I by ring, sinh_add_aI]

/-- `sinh(hζ)/h → ζ`. -/
theorem tendsto_sinh_div (ζ : ℂ) :
    Tendsto (fun h : ℝ => Complex.sinh (h * ζ) / h) (𝓝[>] 0) (𝓝 ζ) := by
  have h1 : HasDerivAt (fun s : ℂ => Complex.sinh (s * ζ)) ζ 0 := by
    have h2 := ((hasDerivAt_id (0 : ℂ)).mul_const ζ).csinh
    simpa using h2
  have h3 := h1.tendsto_slope_zero
  have h4 : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  refine (h3.comp h4).congr fun h => ?_
  simp only [Function.comp_apply, zero_add, zero_mul, Complex.sinh_zero, sub_zero, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- `h ψ₀(ia + hζ) → 2/(iζ)`. -/
theorem tendsto_hpsi {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (fun h : ℝ => (h : ℂ) * psi0 (inP h ζ)) (𝓝[>] 0) (𝓝 (2 / (I * ζ))) := by
  have h1 := (tendsto_const_nhds (x := (2 : ℂ))).div ((tendsto_sinh_div ζ).const_mul I)
    (mul_ne_zero I_ne_zero hζ)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  unfold psi0
  rw [cosh_inP, Pi.div_apply, ← mul_div_assoc, div_div_eq_mul_div]
  ring

/-- `h tanh(ia + hζ) → 1/ζ`. -/
theorem tendsto_htanh {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (fun h : ℝ => (h : ℂ) * Complex.tanh (inP h ζ)) (𝓝[>] 0) (𝓝 (1 / ζ)) := by
  have hc : Tendsto (fun h : ℝ => Complex.cosh (h * ζ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Continuous fun h : ℝ => Complex.cosh (h * ζ) := by fun_prop
    have h2 := h1.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, Complex.cosh_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine (hc.div (tendsto_sinh_div ζ) hζ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  rw [Complex.tanh_eq_sinh_div_cosh, cosh_inP, sinh_inP, mul_div_mul_left _ _ I_ne_zero,
    Pi.div_apply, div_div_eq_mul_div]
  ring

/-- `h³ m(ia + hζ)` is bounded as `h → 0`. -/
theorem eventually_h3m {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ 3 * mWeight (inP h ζ) ≤ C := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_hpsi hζ).norm.pow 2).mul (hid.add (tendsto_htanh hζ).norm)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖2 / (I * ζ)‖ ^ 2 * (0 + ‖1 / ζ‖) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  rw [← hL] at h1
  refine ⟨L + 1, by linarith, ?_⟩
  filter_upwards [h1.eventually (eventually_le_nhds (lt_add_one L)), self_mem_nhdsWithin]
    with h h2 hh
  have hh0 : 0 < h := hh
  refine le_trans (le_of_eq ?_) h2
  unfold mWeight
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  ring

/-! ## The ray integral -/

/-- The ray integral in the inner variable: `G[f]_k(ia + hζ) = h d_k ∫_0^∞ e^{-ik d_k s}
f(ia + h(ζ - d_k s)) ds`. -/
theorem Gray_inner {h : ℝ} (hh : 0 < h) (k : ℤ) (f : ℂ → ℂ) (ζ : ℂ) :
    Gray (rayDir k) (I * k * rayDir k / h) f (inP h ζ)
      = h * (rayDir k * ∫ s in Ioi (0 : ℝ),
        cexp (-(I * k * rayDir k * s / (1 : ℝ))) * f (inP h (ζ - rayDir k * s))) := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have h1 := integral_comp_mul_left_Ioi
    (fun t : ℝ => rayInt (rayDir k) (I * k * rayDir k / h) f (inP h ζ) t) (0 : ℝ) hh
  rw [mul_zero] at h1
  have h2 : ∀ s : ℝ, rayInt (rayDir k) (I * k * rayDir k / h) f (inP h ζ) (h * s)
      = cexp (-(I * k * rayDir k * s / (1 : ℝ))) * f (inP h (ζ - rayDir k * s)) := by
    intro s
    unfold rayInt
    rw [inP_ray]
    congr 2
    push_cast
    field_simp
  simp_rw [h2] at h1
  unfold Gray
  rw [h1, Complex.real_smul]
  push_cast
  field_simp

/-- A family with pointwise limits in the inner variable, dominated by `h³ m S`. -/
structure InnFam (κ S : ℝ) (f : ℝ → ℂ → ℂ) : Prop where
  nonneg : 0 ≤ S
  dom : ∀ᶠ h : ℝ in 𝓝[>] 0, DifferentiableOn ℂ (f h) (DD κ h) ∧
    ∀ v ∈ DD κ h, ‖f h v‖ ≤ h ^ 3 * mWeight v * S
  lim : ∀ ζ ∈ InnW κ, ∃ L : ℂ, Tendsto (fun h : ℝ => f h (inP h ζ)) (𝓝[>] 0) (𝓝 L)

/-- **The limit of the ray integral**: `h^{-1} G[f_h]_k(ia + hζ)` has a limit for `k ≠ 0`. -/
theorem InnFam.tendsto_Gray {κ S : ℝ} (hκ : 1 ≤ κ) {f : ℝ → ℂ → ℂ} (H : InnFam κ S f) {k : ℤ}
    (hk : k ≠ 0) {ζ : ℂ} (hζ : ζ ∈ InnW κ) :
    ∃ L : ℂ, Tendsto (fun h : ℝ => (h : ℂ)⁻¹ * Gray (rayDir k) (I * k * rayDir k / h) (f h)
      (inP h ζ)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨C₁, hC₁, hA3⟩ := lemma_A_3_weight one_pos one_lt_two
  obtain ⟨C, hC, hCb⟩ := eventually_h3m (InnW_ne_zero (by linarith) hζ)
  have hS := H.nonneg
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
    rw [← h2]
    exact_mod_cast h1
  have hray : ∀ s : ℝ, 0 < s → ζ - rayDir k * s ∈ InnW κ := fun s hs => InnW_ray hζ k hs.le
  -- the limit function along the ray
  have hlim : ∀ s : ℝ, ∃ L : ℂ, 0 < s →
      Tendsto (fun h : ℝ => f h (inP h (ζ - rayDir k * s))) (𝓝[>] 0) (𝓝 L) := by
    intro s
    by_cases hs : 0 < s
    · obtain ⟨L, hL⟩ := H.lim _ (hray s hs)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose L hL using hlim
  refine ⟨rayDir k * ∫ s in Ioi (0 : ℝ), cexp (-(I * k * rayDir k * s / (1 : ℝ))) * L s, ?_⟩
  have hconv : Tendsto (fun h : ℝ => ∫ s in Ioi (0 : ℝ),
      cexp (-(I * k * rayDir k * s / (1 : ℝ))) * f h (inP h (ζ - rayDir k * s))) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), cexp (-(I * k * rayDir k * s / (1 : ℝ))) * L s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ => C₁ * C * S * Real.exp (-(1 / (2 * Real.sqrt 2)) * s)) ?_ ?_ ?_ ?_
    · filter_upwards [inP_mem hζ, H.dom] with h h1 h2
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (by fun_prop) ?_
      refine h2.1.continuousOn.comp (by unfold inP; fun_prop) fun s hs => ?_
      have hs0 : 0 < s := hs
      rw [← inP_ray]
      exact lemma_A_2 one_lt_two h1.2 k (mul_pos h1.1 hs0).le
    · filter_upwards [inP_mem hζ, H.dom, hCb] with h h1 h2 h3
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      have hs0 : 0 < s := hs
      obtain ⟨hh, hu⟩ := h1
      have hmem : inP h (ζ - rayDir k * s) ∈ DD κ h := by
        rw [← inP_ray]
        exact lemma_A_2 one_lt_two hu k (mul_pos hh hs0).le
      have h4 := h2.2 _ hmem
      have h5 := hA3 κ h hh hκ (inP h ζ) hu k hk (h * s) (mul_pos hh hs0).le
      rw [inP_ray] at h5
      have h6 : h * s / (2 * Real.sqrt 2 * h) = 1 / (2 * Real.sqrt 2) * s := by field_simp
      rw [h6] at h5
      rw [norm_mul, norm_exp_ray hk s 1, mul_one]
      have hE : Real.exp (-(|(k : ℝ)| * s / Real.sqrt 2)) * Real.exp (1 / (2 * Real.sqrt 2) * s)
          ≤ Real.exp (-(1 / (2 * Real.sqrt 2)) * s) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have e1 : -(|(k : ℝ)| * s / Real.sqrt 2) + 1 / (2 * Real.sqrt 2) * s
            = (-|(k : ℝ)| + 1 / 2) * (s / Real.sqrt 2) := by
          field_simp
        have e2 : -(1 / (2 * Real.sqrt 2)) * s = (-1 / 2) * (s / Real.sqrt 2) := by
          field_simp
        rw [e1, e2]
        have h7 : 0 ≤ s / Real.sqrt 2 := div_nonneg hs0.le hsq.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) h7]
      have hE1 := Real.exp_pos (-(|(k : ℝ)| * s / Real.sqrt 2))
      have hh3 : 0 < h ^ 3 := by positivity
      calc Real.exp (-(|(k : ℝ)| * s / Real.sqrt 2)) * ‖f h (inP h (ζ - rayDir k * s))‖
          ≤ Real.exp (-(|(k : ℝ)| * s / Real.sqrt 2)) * (h ^ 3 * (C₁ * mWeight (inP h ζ)
              * Real.exp (1 / (2 * Real.sqrt 2) * s)) * S) := by
            refine mul_le_mul_of_nonneg_left (h4.trans ?_) hE1.le
            gcongr
        _ = C₁ * (h ^ 3 * mWeight (inP h ζ)) * S * (Real.exp (-(|(k : ℝ)| * s / Real.sqrt 2))
              * Real.exp (1 / (2 * Real.sqrt 2) * s)) := by ring
        _ ≤ C₁ * C * S * Real.exp (-(1 / (2 * Real.sqrt 2)) * s) := by gcongr
    · exact (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      exact (hL s hs).const_mul _
  refine (hconv.const_mul (rayDir k)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  rw [Gray_inner hh, inv_mul_cancel_left₀ hh0]

/-- **The limit of the operator `B`** of Lemma A.5. -/
theorem InnFam.tendsto_BopW {κ S : ℝ} (hκ : 1 ≤ κ) {f : ℝ → ℂ → ℂ} (H : InnFam κ S f) (k : ℤ)
    {ζ : ℂ} (hζ : ζ ∈ InnW κ) :
    ∃ L : ℂ, Tendsto (fun h : ℝ => BopW h k (f h) (inP h ζ)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨L₀, hL₀⟩ := H.lim ζ hζ
  by_cases hk : k = 0
  · refine ⟨L₀, hL₀.congr fun h => ?_⟩
    unfold BopW
    rw [hk]
    simp
  · obtain ⟨L₁, hL₁⟩ := H.tendsto_Gray hκ hk hζ
    refine ⟨L₀ - I * k * L₁, (hL₀.sub (hL₁.const_mul (I * k))).congr fun h => ?_⟩
    unfold BopW
    ring

/-! ## The quadratic term -/

/-- **The limit of `h² N(w_h)_k`** for a family of modes with limits of `h² w_{h,l}`, dominated by
`h³ m S_l` with a summable `S`. -/
theorem tendsto_bil {κ : ℝ} (hκ : 0 ≤ κ) {w : ℝ → ℤ → ℂ → ℂ} {S : ℤ → ℝ} (hS0 : ∀ l, 0 ≤ S l)
    (hSs : Summable S)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ l, ∀ v ∈ DD κ h,
      ‖(h : ℂ) ^ 2 * w h l v‖ ≤ h ^ 3 * mWeight v * S l)
    (hl : ∀ l, ∀ ζ ∈ InnW κ, ∃ L : ℂ,
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * w h l (inP h ζ)) (𝓝[>] 0) (𝓝 L)) (k : ℤ) {ζ : ℂ}
    (hζ : ζ ∈ InnW κ) :
    ∃ L : ℂ, Tendsto (fun h : ℝ => (h : ℂ) ^ 2
      * bil (fun v => (2 * psi0 v ^ 2)⁻¹) (w h) (w h) k (inP h ζ)) (𝓝[>] 0) (𝓝 L) := by
  have hζ0 := InnW_ne_zero hκ hζ
  obtain ⟨C, hC, hCb⟩ := eventually_h3m hζ0
  choose L hL using fun l => hl l ζ hζ
  have hSconv : Summable fun l => S l * S (k - l) := by
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (hS0 l) (hS0 (k - l))) (fun l => ?_)
      (hSs.mul_right (∑' l, S l))
    exact mul_le_mul_of_nonneg_left (hSs.le_tsum (k - l) fun i _ => hS0 i) (hS0 l)
  have h1 : Tendsto (fun h : ℝ => ∑' l, ((h : ℂ) ^ 2 * w h l (inP h ζ))
      * ((h : ℂ) ^ 2 * w h (k - l) (inP h ζ))) (𝓝[>] 0) (𝓝 (∑' l, L l * L (k - l))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun l => C ^ 2 * (S l * S (k - l)))
      (hSconv.mul_left _) (fun l => (hL l).mul (hL (k - l))) ?_
    filter_upwards [hb, inP_mem hζ, hCb] with h h2 h3 h4 l
    have hm : 0 ≤ h ^ 3 * mWeight (inP h ζ) := by
      have := h3.1
      unfold mWeight
      positivity
    rw [norm_mul]
    calc _ ≤ (h ^ 3 * mWeight (inP h ζ) * S l) * (h ^ 3 * mWeight (inP h ζ) * S (k - l)) :=
          mul_le_mul (h2 l _ h3.2) (h2 (k - l) _ h3.2) (norm_nonneg _) (mul_nonneg hm (hS0 l))
      _ ≤ (C * S l) * (C * S (k - l)) := by
          have := hS0 l
          have := hS0 (k - l)
          gcongr
      _ = C ^ 2 * (S l * S (k - l)) := by ring
  have h5 : (2 * (2 / (I * ζ)) ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero (mul_ne_zero I_ne_zero hζ0)))
  have h6 := (((tendsto_hpsi hζ0).pow 2).const_mul 2).inv₀ h5
  refine ⟨_, (h6.mul h1).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  unfold bil
  have e : ∀ l, (h : ℂ) ^ 2 * w h l (inP h ζ) * ((h : ℂ) ^ 2 * w h (k - l) (inP h ζ))
      = (h : ℂ) ^ 4 * (w h l (inP h ζ) * w h (k - l) (inP h ζ)) := fun l => by ring
  simp_rw [e]
  rw [tsum_mul_left]
  rcases eq_or_ne (psi0 (inP h ζ)) 0 with h7 | h7
  · rw [h7]
    simp
  · field_simp

/-! ## Limits by approximation -/

/-- A function that is approximated uniformly by functions with limits has a limit. -/
theorem exists_tendsto_of_approx {ι : Type*} {l : Filter ι} [NeBot l] {a : ι → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ι → ℂ, (∃ L, Tendsto b l (𝓝 L)) ∧ ∀ᶠ i in l, ‖a i - b i‖ ≤ ε) :
    ∃ L, Tendsto a l (𝓝 L) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨map_neBot, fun ε hε => ?_⟩
  obtain ⟨b, ⟨L, hL⟩, hab⟩ := h (ε / 6) (by positivity)
  have h1 : ∀ᶠ i in l, ‖b i - L‖ < ε / 6 := by
    have := (Metric.tendsto_nhds.mp hL) (ε / 6) (by positivity)
    refine this.mono fun i hi => ?_
    rwa [dist_eq_norm] at hi
  refine ⟨ball L (ε / 2), ?_, fun x hx y hy => ?_⟩
  · rw [mem_map]
    filter_upwards [hab, h1] with i h2 h3
    rw [mem_preimage, mem_ball, dist_eq_norm]
    calc ‖a i - L‖ = ‖(a i - b i) + (b i - L)‖ := by ring_nf
      _ ≤ ‖a i - b i‖ + ‖b i - L‖ := norm_add_le _ _
      _ < ε / 2 := by linarith
  · calc dist x y ≤ dist x L + dist y L := dist_triangle_right x y L
      _ < ε / 2 + ε / 2 := add_lt_add hx hy
      _ = ε := by ring

end Separatrix.Dynamics
