module

public import Separatrix.Dynamics.Polydisc
public import Separatrix.Dynamics.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma 8.1 (the structure of the difference of the generating functions)

For a mode `Ξ_k` of `Ξ = -h^{-1} ∂_β X` with `X_k' = (k/h)(1 - iW₀') X_k`
(Lemma 7.2(5) with `S = 0`):

* `lemma_8_1_item2`: **item 2**, `Ξ_k(y) = Ξ_k(0) exp[(k/h)(y - iW₀(y))]` (for any solution of
  `X' = λ (1 - iW₀') X` with `W₀(0) = 0`);
* `lemma_8_1_item4_first`: **the first claim of item 4**: if a `2π`-periodic function is invariant
  under the shift by `2π/N`, its Fourier coefficients vanish for `k` not divisible by `N`;
* `lemma_8_1_item4_sum`: **the sum over the modes in item 4**:
  `Σ_k |Ξ_k(y)| e^{|k| r} ≤ C h^{-2} c₁(ρ₂/4) e^{Nκ₀} e^{-N δ(y)/h}` for `0 ≤ y ≤ y_*`, `r ≤ ρ₂/2`;
* `lemma_8_1_item3`: **item 3**: if `|Ξ_k(y_k)| ≤ C h^{-2} e^{-ρ₂|k|}` at `y_k = y_* sgn k` and
  `(|k|/h) · 2 sup |W₀| ≤ ρ₂|k|/4`, then
  `|Ξ_k(y)| ≤ C h^{-2} e^{-3ρ₂|k|/4} exp[-(|k|/h)(y_* - y sgn k)]`.
* `lemma_8_2_item1_modes`: **the bound of Lemma 8.2, item 1, from the modes**: for
  `y = a - xh`, `κ₀ ≤ x ≤ a/h` and `|Im β| ≤ ρ₂/2`,
  `h² |Σ_k Ξ_k(y) e^{ikβ}| ≤ C c₁(ρ₂/4) e^{κ₀} e^{-x}` (item 4 with `N = 1`);
* `lemma_8_1_item4_final`: **the last step of item 4**: from `∂_u 𝒟 = ψ₀² (E^u - E^s)` and
  `|∂_u 𝒟(iy, θ)| ≤ B` it follows that `|E^u - E^s| ≤ B δ(y)²/4`, since
  `|ψ₀(iy)|² = 4/cos² y ≥ 4/δ(y)²`;
* `lemma_8_2_eq_8_9`: **formula (8.9) of the proof of Lemma 8.2**: from item 2 with `k = 1` at
  `y = a - xh` and `𝒳_h = i h² e^{a/h} Ξ₁(0)`: `h² Ξ₁(y) = -i 𝒳_h e^{-x} e^{-iW₀(y)/h}`, and
  `|W₀(y)|/h ≤ A_W/x` from `|W₀(y)| ≤ A_W h²/δ(y)`;
* `lemma_8_1_item1_algebra`: **item 1** from the identities of its proof (Lemma 7.2(5) with
  `S = 0` and `∂_y 𝔟_y = -h^{-1}(iH - W₀')`): `∂_u 𝒟 = -(1 + H) ∂_β X/h`;
* `lemma_8_1_item5_odd`, `lemma_8_1_item5_zero`, `lemma_8_1_item5_second`: **item 5**: if
  `𝒟(-u, -θ) = 𝒟(u, θ)`, then `∂_u 𝒟` is odd and `∂_u 𝒟(0, 0) = 0`; differentiating the
  transport equation `(1 + E) ∂_u 𝒟 + h^{-1} ∂_θ 𝒟 = 0` in `θ` at a point where `∂_u 𝒟 = 0`
  gives `∂²_θ 𝒟 = -h (1 + E) ∂_θ ∂_u 𝒟`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- **Lemma 8.1, item 2**: a solution of `X' = λ (1 - iW₀') X` on `[0, y]` with `W₀(0) = 0`
satisfies `X(y) = X(0) exp[λ (y - iW₀(y))]`. -/
theorem lemma_8_1_item2 {X W W' : ℝ → ℂ} {lam y : ℝ} (hW0 : W 0 = 0)
    (hX : ∀ v ∈ Set.uIcc 0 y, HasDerivAt X (lam * (1 - I * W' v) * X v) v)
    (hW : ∀ v ∈ Set.uIcc 0 y, HasDerivAt W (W' v) v) :
    X y = X 0 * cexp (lam * ((y : ℂ) - I * W y)) := by
  have ht := xk_transport (S := fun _ => 0) hW0 (fun v hv => by simpa using hX v hv) hW
    continuousOn_const
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero] at ht
  rw [ht, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The transport of a mode between two points: if `Ξ(v) = Ξ₀ exp[λ (v - iW₀(v))]` at `v = y`
and `v = y'`, then `|Ξ(y)| ≤ |Ξ(y')| exp[λ (y - y') + |λ| (|W₀(y)| + |W₀(y')|)]`. -/
theorem transport_two_points {Ξ0 Ξy Ξy' Wy Wy' : ℂ} {lam y y' : ℝ}
    (hy : Ξy = Ξ0 * cexp (lam * ((y : ℂ) - I * Wy)))
    (hy' : Ξy' = Ξ0 * cexp (lam * ((y' : ℂ) - I * Wy'))) :
    ‖Ξy‖ ≤ ‖Ξy'‖ * Real.exp (lam * (y - y') + |lam| * (‖Wy‖ + ‖Wy'‖)) := by
  have e : Ξy = Ξy' * cexp (lam * (((y - y' : ℝ) : ℂ) - I * (Wy - Wy'))) := by
    rw [hy, hy', mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp]
  gcongr
  have hre : (lam * (((y - y' : ℝ) : ℂ) - I * (Wy - Wy'))).re
      = lam * (y - y') + lam * (Wy - Wy').im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre]
  have h1 : lam * (Wy - Wy').im ≤ |lam| * (‖Wy‖ + ‖Wy'‖) := by
    calc lam * (Wy - Wy').im ≤ |lam * (Wy - Wy').im| := le_abs_self _
      _ = |lam| * |(Wy - Wy').im| := abs_mul _ _
      _ ≤ |lam| * ‖Wy - Wy'‖ := by gcongr; exact Complex.abs_im_le_norm _
      _ ≤ |lam| * (‖Wy‖ + ‖Wy'‖) := by gcongr; exact norm_sub_le _ _
  linarith

/-- **Lemma 8.1, item 3**: for a mode `Ξ_k(v) = Ξ_k(0) exp[(k/h)(v - iW₀(v))]` with
`|Ξ_k(y_k)| ≤ C h^{-2} e^{-ρ₂|k|}` at `y_k = y_* sgn k`, `|W₀| ≤ w` at `y` and `y_k` and
`(|k|/h) · 2w ≤ ρ₂ |k|/4`:
`|Ξ_k(y)| ≤ C h^{-2} e^{-3ρ₂|k|/4} exp[-(|k|/h)(y_* - y sgn k)]`. -/
theorem lemma_8_1_item3 {Ξ0 Ξy Ξk Wy Wk : ℂ} {k : ℤ} {h y yS yk ρ₂ C w : ℝ} (hh : 0 < h)
    (hy : Ξy = Ξ0 * cexp ((k / h : ℝ) * ((y : ℂ) - I * Wy)))
    (hk : Ξk = Ξ0 * cexp ((k / h : ℝ) * ((yk : ℂ) - I * Wk)))
    (hyk : (k : ℝ) * yk = |(k : ℝ)| * yS)
    (hΞk : ‖Ξk‖ ≤ C / h ^ 2 * Real.exp (-(ρ₂ * |(k : ℝ)|)))
    (hWy : ‖Wy‖ ≤ w) (hWk : ‖Wk‖ ≤ w)
    (hw : |(k : ℝ)| / h * (2 * w) ≤ ρ₂ * |(k : ℝ)| / 4) :
    ‖Ξy‖ ≤ C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
      * Real.exp (-(|(k : ℝ)| / h * (yS - SignType.sign (k : ℝ) * y))) := by
  have ht := transport_two_points hy hk
  have hlam : |((k : ℝ) / h)| = |(k : ℝ)| / h := by rw [abs_div, abs_of_pos hh]
  rw [hlam] at ht
  -- the exponent
  have hexp : (k : ℝ) / h * (y - yk) + |(k : ℝ)| / h * (‖Wy‖ + ‖Wk‖)
      ≤ -(|(k : ℝ)| / h * (yS - SignType.sign (k : ℝ) * y)) + ρ₂ * |(k : ℝ)| / 4 := by
    have hs : (k : ℝ) * y = |(k : ℝ)| * (SignType.sign (k : ℝ) * y) := by
      rw [← mul_assoc, abs_mul_sign]
    have e1 : (k : ℝ) / h * (y - yk) = -(|(k : ℝ)| / h * (yS - SignType.sign (k : ℝ) * y)) := by
      field_simp
      rw [mul_sub, hs, hyk]
      ring
    have e2 : |(k : ℝ)| / h * (‖Wy‖ + ‖Wk‖) ≤ |(k : ℝ)| / h * (2 * w) := by
      gcongr
      linarith
    linarith
  have hC0 : 0 ≤ C / h ^ 2 * Real.exp (-(ρ₂ * |(k : ℝ)|)) := (norm_nonneg _).trans hΞk
  calc ‖Ξy‖ ≤ ‖Ξk‖ * Real.exp ((k : ℝ) / h * (y - yk) + |(k : ℝ)| / h * (‖Wy‖ + ‖Wk‖)) := ht
    _ ≤ (C / h ^ 2 * Real.exp (-(ρ₂ * |(k : ℝ)|)))
        * Real.exp (-(|(k : ℝ)| / h * (yS - SignType.sign (k : ℝ) * y)) + ρ₂ * |(k : ℝ)| / 4) := by
        gcongr
    _ = C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
        * Real.exp (-(|(k : ℝ)| / h * (yS - SignType.sign (k : ℝ) * y))) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- **Lemma 8.1, item 4, the sum over the modes** (for `0 ≤ y ≤ y_* = a - κ₀ h`): if `Ξ_k = 0`
unless `N ∣ k`, `k ≠ 0`, and `|Ξ_k(y)| ≤ C h^{-2} e^{-3ρ₂|k|/4} exp[-(|k|/h)(y_* - y sgn k)]`
(item 3), then for `r ≤ ρ₂/2`
`Σ_k |Ξ_k(y)| e^{|k| r} ≤ C h^{-2} c₁(ρ₂/4) e^{N κ₀} e^{-N δ(y)/h}`, `δ(y) = a - y`. -/
theorem lemma_8_1_item4_sum {N : ℕ} (hN : 1 ≤ N) {Ξ : ℤ → ℂ} {h y a κ₀ ρ₂ C r : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ₂) (hr : r ≤ ρ₂ / 2) (hy0 : 0 ≤ y) (hyS : y ≤ a - κ₀ * h)
    (hsupp : ∀ k, Ξ k ≠ 0 → (N : ℤ) ∣ k ∧ k ≠ 0)
    (hΞ : ∀ k : ℤ, ‖Ξ k‖ ≤ C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
      * Real.exp (-(|(k : ℝ)| / h * ((a - κ₀ * h) - SignType.sign (k : ℝ) * y)))) :
    Summable (fun k : ℤ => ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)) ∧
      ∑' k : ℤ, ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
        ≤ C / h ^ 2 * cConst1 (ρ₂ / 4) * Real.exp (N * κ₀) * Real.exp (-(N * (a - y) / h)) := by
  have hC0 : 0 ≤ C / h ^ 2 := by
    have h1 := (norm_nonneg _).trans (hΞ 0)
    have h2 : 0 < Real.exp (-(3 / 4 * ρ₂ * |((0 : ℤ) : ℝ)|))
        * Real.exp (-(|((0 : ℤ) : ℝ)| / h * ((a - κ₀ * h) - SignType.sign ((0 : ℤ) : ℝ) * y))) :=
      by positivity
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  set D := (a - y) / h - κ₀ with hD
  have hD0 : 0 ≤ D := by
    rw [hD, le_sub_iff_add_le, zero_add, le_div_iff₀ hh]
    linarith
  set K := C / h ^ 2 * Real.exp (N * κ₀) * Real.exp (-(N * (a - y) / h)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ k : ℤ, ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
      ≤ K * Real.exp (-(ρ₂ / 4 * |(k : ℝ)|)) := by
    intro k
    by_cases hk : Ξ k = 0
    · rw [hk, norm_zero, zero_mul]
      positivity
    obtain ⟨hNk, hk0⟩ := hsupp k hk
    have hNabs : (N : ℝ) ≤ |(k : ℝ)| := by
      have h1 : N ∣ k.natAbs := Int.natCast_dvd.mp hNk
      have h2 : N ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) h1
      have h3 : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← h3]
      exact_mod_cast h2
    -- `y_* - y sgn k ≥ y_* - y` for `y ≥ 0`
    have hsgn : (a - κ₀ * h) - y ≤ (a - κ₀ * h) - SignType.sign (k : ℝ) * y := by
      have : SignType.sign (k : ℝ) * y ≤ y := by
        rcases lt_trichotomy (k : ℝ) 0 with hl | hl | hl
        · simp [sign_neg hl]
          linarith
        · simp [hl, hy0]
        · simp [sign_pos hl]
      linarith
    have hexp : -(3 / 4 * ρ₂ * |(k : ℝ)|) + -(|(k : ℝ)| / h * ((a - κ₀ * h)
          - SignType.sign (k : ℝ) * y)) + |(k : ℝ)| * r
        ≤ N * κ₀ + -(N * (a - y) / h) + -(ρ₂ / 4 * |(k : ℝ)|) := by
      have hk1 : 0 ≤ |(k : ℝ)| := abs_nonneg _
      have e1 : |(k : ℝ)| / h * ((a - κ₀ * h) - y) = |(k : ℝ)| * D := by
        rw [hD]
        field_simp
        ring
      have e2 : (N : ℝ) * κ₀ + -(N * (a - y) / h) = -(N * D) := by
        rw [hD]
        field_simp
        ring
      have h3 : |(k : ℝ)| / h * ((a - κ₀ * h) - y)
          ≤ |(k : ℝ)| / h * ((a - κ₀ * h) - SignType.sign (k : ℝ) * y) := by
        gcongr
      have h4 : (N : ℝ) * D ≤ |(k : ℝ)| * D := mul_le_mul_of_nonneg_right hNabs hD0
      have h5 : |(k : ℝ)| * r ≤ |(k : ℝ)| * (ρ₂ / 2) := mul_le_mul_of_nonneg_left hr hk1
      rw [e2]
      linarith
    calc ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
        ≤ (C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
          * Real.exp (-(|(k : ℝ)| / h * ((a - κ₀ * h) - SignType.sign (k : ℝ) * y))))
          * Real.exp (|(k : ℝ)| * r) := by gcongr; exact hΞ k
      _ = C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|) + -(|(k : ℝ)| / h * ((a - κ₀ * h)
          - SignType.sign (k : ℝ) * y)) + |(k : ℝ)| * r) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ C / h ^ 2 * Real.exp (N * κ₀ + -(N * (a - y) / h) + -(ρ₂ / 4 * |(k : ℝ)|)) := by
          gcongr
      _ = K * Real.exp (-(ρ₂ / 4 * |(k : ℝ)|)) := by
          rw [hK, Real.exp_add, Real.exp_add]
          ring
  have hs := summable_exp_abs_int (r := ρ₂ / 4) (by positivity)
  have hnn : ∀ k : ℤ, 0 ≤ ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r) := fun k => by positivity
  have hsum := (hs.mul_left K).of_nonneg_of_le hnn hterm
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ, ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
      ≤ ∑' k : ℤ, K * Real.exp (-(ρ₂ / 4 * |(k : ℝ)|)) := hsum.tsum_le_tsum hterm (hs.mul_left K)
    _ = K * cConst1 (ρ₂ / 4) := by rw [tsum_mul_left, cConst1]
    _ = C / h ^ 2 * cConst1 (ρ₂ / 4) * Real.exp (N * κ₀) * Real.exp (-(N * (a - y) / h)) := by
        rw [hK]
        ring

/-- **Lemma 8.1, item 1** from the identities of its proof: if `-i ∂_y X = -(1 - iW₀') ∂_β X/h`
(Lemma 7.2(5) with `S = 0`) and `∂_y 𝔟_y = -h^{-1}(iH - W₀')`, then
`∂_u 𝒟 = -i (∂_y X + ∂_β X · ∂_y 𝔟_y) = -(1 + H) ∂_β X/h`. -/
theorem lemma_8_1_item1_algebra {Xy Xb W0' H by' h : ℂ} (hh : h ≠ 0)
    (hX : -I * Xy = -(1 - I * W0') * Xb / h) (hb : by' = -(I * H - W0') / h) :
    -I * (Xy + Xb * by') = -(1 + H) * Xb / h := by
  have h1 : -I * (Xy + Xb * by') = -I * Xy + (-I) * Xb * by' := by ring
  rw [h1, hX, hb]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Lemma 8.1, item 5, the first equality**: if `𝒟(-v, -θ) = 𝒟(v, θ)` near `u`, then
`∂_u 𝒟(-u, -θ) = -∂_u 𝒟(u, θ)`, where `∂_u 𝒟(u, θ) = deriv (fun v => 𝒟 v θ) u`. -/
theorem lemma_8_1_item5_odd {D : ℂ → ℂ → ℂ} {u θ : ℂ}
    (heven : ∀ᶠ v in 𝓝 u, D (-v) (-θ) = D v θ) :
    deriv (fun v => D v (-θ)) (-u) = -deriv (fun v => D v θ) u := by
  have h1 : (fun v => D v θ) =ᶠ[𝓝 u] fun v => D (-v) (-θ) := heven.mono fun v hv => hv.symm
  rw [h1.deriv_eq, deriv_comp_neg (fun w => D w (-θ)) u, neg_neg]

/-- **Lemma 8.1, item 5**: `∂_u 𝒟(0, 0) = 0` for an even `𝒟`. -/
theorem lemma_8_1_item5_zero {D : ℂ → ℂ → ℂ} (heven : ∀ᶠ v in 𝓝 (0 : ℂ), D (-v) 0 = D v 0) :
    deriv (fun v => D v 0) 0 = 0 := by
  have h := lemma_8_1_item5_odd (D := D) (u := 0) (θ := 0) (by simpa using heven)
  simp only [neg_zero] at h
  have h2 : (2 : ℂ) * deriv (fun v => D v 0) 0 = 0 := by linear_combination h
  simpa using h2

/-- **Lemma 8.1, item 5, the second equality**: if `(1 + E) ∂_u 𝒟 + h^{-1} ∂_θ 𝒟 = 0` near
`θ = 0` on the line `u = 0` and `∂_u 𝒟(0, 0) = 0`, then `∂²_θ 𝒟(0, 0) = -h (1 + E(0, 0))
∂_θ ∂_u 𝒟(0, 0)`. Here `e`, `du`, `dθ` are `θ ↦ E(0, θ)`, `θ ↦ ∂_u 𝒟(0, θ)`, `θ ↦ ∂_θ 𝒟(0, θ)`
with derivatives `e'`, `du'`, `dθ'` at zero. -/
theorem lemma_8_1_item5_second {e du dθ : ℂ → ℂ} {h e' du' dθ' : ℂ} (hh : h ≠ 0)
    (htr : ∀ᶠ θ in 𝓝 (0 : ℂ), (1 + e θ) * du θ + h⁻¹ * dθ θ = 0)
    (he : HasDerivAt e e' 0) (hdu : HasDerivAt du du' 0) (hdθ : HasDerivAt dθ dθ' 0)
    (hdu0 : du 0 = 0) :
    dθ' = -h * (1 + e 0) * du' := by
  have hF : HasDerivAt (fun θ => (1 + e θ) * du θ + h⁻¹ * dθ θ)
      (e' * du 0 + (1 + e 0) * du' + h⁻¹ * dθ') 0 :=
    ((he.const_add 1).mul hdu).add (hdθ.const_mul h⁻¹)
  have h0 : HasDerivAt (fun θ => (1 + e θ) * du θ + h⁻¹ * dθ θ) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq htr
  have huniq := hF.unique h0
  rw [hdu0] at huniq
  have key : h⁻¹ * dθ' = -((1 + e 0) * du') := by linear_combination huniq
  calc dθ' = h * (h⁻¹ * dθ') := by rw [← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    _ = -h * (1 + e 0) * du' := by rw [key]; ring

/-- **The bound of Lemma 8.2, item 1, from the modes**: if the modes satisfy the bound of
Lemma 8.1(3) at `y = a - xh` with `κ₀ ≤ x ≤ a/h` and `Ξ_0 = 0`, then for `|Im β| ≤ ρ₂/2`
`h² |Σ_k Ξ_k e^{ikβ}| ≤ C c₁(ρ₂/4) e^{κ₀} e^{-x}`. -/
theorem lemma_8_2_item1_modes {Ξ : ℤ → ℂ} {h x a κ₀ ρ₂ C : ℝ} {β : ℂ} (hh : 0 < h)
    (hρ : 0 < ρ₂) (hx1 : κ₀ ≤ x) (hx2 : x * h ≤ a) (hβ : |β.im| ≤ ρ₂ / 2)
    (hsupp : ∀ k, Ξ k ≠ 0 → k ≠ 0)
    (hΞ : ∀ k : ℤ, ‖Ξ k‖ ≤ C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
      * Real.exp (-(|(k : ℝ)| / h * ((a - κ₀ * h) - SignType.sign (k : ℝ) * (a - x * h))))) :
    ‖(h ^ 2 : ℂ) * ∑' k : ℤ, Ξ k * cexp (I * k * β)‖
      ≤ C * cConst1 (ρ₂ / 4) * Real.exp κ₀ * Real.exp (-x) := by
  have hy0 : 0 ≤ a - x * h := by linarith
  have hyS : a - x * h ≤ a - κ₀ * h := by nlinarith
  have hsupp' : ∀ k, Ξ k ≠ 0 → ((1 : ℕ) : ℤ) ∣ k ∧ k ≠ 0 := fun k hk =>
    ⟨by simp, hsupp k hk⟩
  obtain ⟨hsum, hle⟩ := lemma_8_1_item4_sum (N := 1) le_rfl hh hρ (r := ρ₂ / 2) le_rfl hy0 hyS
    hsupp' hΞ
  have hx : (1 : ℕ) * (a - (a - x * h)) / h = x := by
    field_simp
    ring
  rw [hx, Nat.cast_one, one_mul] at hle
  have hterm : ∀ k : ℤ, ‖Ξ k * cexp (I * k * β)‖ ≤ ‖Ξ k‖ * Real.exp (|(k : ℝ)| * (ρ₂ / 2)) := by
    intro k
    rw [norm_mul, Complex.norm_exp]
    gcongr
    have hre : (I * (k : ℂ) * β).re = -((k : ℝ) * β.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    calc -((k : ℝ) * β.im) ≤ |(k : ℝ) * β.im| := neg_le_abs _
      _ = |(k : ℝ)| * |β.im| := abs_mul _ _
      _ ≤ |(k : ℝ)| * (ρ₂ / 2) := by gcongr
  have hsumc : Summable fun k : ℤ => Ξ k * cexp (I * k * β) :=
    Summable.of_norm_bounded hsum hterm
  have hS : ‖∑' k : ℤ, Ξ k * cexp (I * k * β)‖
      ≤ C / h ^ 2 * cConst1 (ρ₂ / 4) * Real.exp κ₀ * Real.exp (-x) :=
    (norm_tsum_le_tsum_norm hsumc.norm).trans
      ((Summable.tsum_le_tsum hterm hsumc.norm hsum).trans hle)
  have hh2 : (0 : ℝ) < h ^ 2 := by positivity
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
  calc h ^ 2 * ‖∑' k : ℤ, Ξ k * cexp (I * k * β)‖
      ≤ h ^ 2 * (C / h ^ 2 * cConst1 (ρ₂ / 4) * Real.exp κ₀ * Real.exp (-x)) := by gcongr
    _ = C * cConst1 (ρ₂ / 4) * Real.exp κ₀ * Real.exp (-x) := by field_simp

/-- **Lemma 8.1, item 4, the first claim**: if a `2π`-periodic function `F` is invariant under the
shift by `2π/N` on the real line, its Fourier coefficients vanish for `k` not divisible by `N`. -/
theorem lemma_8_1_item4_first {F : ℂ → ℂ} {N : ℕ} (hN : 0 < N)
    (hper : ∀ x : ℝ, F ((x : ℂ) + 2 * Real.pi) = F x)
    (hshift : ∀ x : ℝ, F ((x : ℂ) + 2 * Real.pi / N) = F x) {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) :
    fcoeff F k = 0 := by
  set g : ℝ → ℂ := fun x => F x * cexp (-(I * k * x)) with hg
  have hgper : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [hg]
    push_cast
    rw [hper x, show -(I * (k : ℂ) * ((x : ℂ) + 2 * Real.pi)) =
      -(I * k * x) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set ω := cexp (-(I * k * (2 * Real.pi / N))) with hω
  have hgshift : ∀ x : ℝ, g (x + 2 * Real.pi / N) = ω * g x := by
    intro x
    simp only [hg, hω]
    push_cast
    rw [hshift x, show -(I * (k : ℂ) * ((x : ℂ) + 2 * Real.pi / N)) =
      -(I * k * (2 * Real.pi / N)) + -(I * k * x) by ring, Complex.exp_add]
    ring
  have hI : ∫ x in (0 : ℝ)..(2 * Real.pi), g x
      = ∫ x in (0 : ℝ)..(2 * Real.pi), g (x + 2 * Real.pi / N) := by
    rw [intervalIntegral.integral_comp_add_right g (2 * Real.pi / N)]
    have h1 := hgper.intervalIntegral_add_eq (2 * Real.pi / N) 0
    rw [zero_add] at h1
    rw [zero_add, add_comm (2 * Real.pi) (2 * Real.pi / N)]
    exact h1.symm
  have hI2 : ∫ x in (0 : ℝ)..(2 * Real.pi), g (x + 2 * Real.pi / N)
      = ω * ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
    simp only [hgshift]
    exact intervalIntegral.integral_const_mul _ _
  have hω1 : ω ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    apply hk
    refine ⟨-n, ?_⟩
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h3 : -(I * k * (2 * Real.pi)) = (n : ℂ) * (2 * Real.pi * I) * N := by
      have h8 : -(I * k * (2 * Real.pi / N)) * N = (n : ℂ) * (2 * Real.pi * I) * N := by
        rw [hn]
      rw [← h8]
      field_simp
    have h4 : ((k : ℂ) + n * N) * (2 * Real.pi * I) = 0 := by linear_combination -h3
    have h5 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h6 : (k : ℂ) + n * N = 0 := (mul_eq_zero.mp h4).resolve_right h5
    have h7 : (k : ℂ) = (((N : ℤ) * (-n) : ℤ) : ℂ) := by
      push_cast
      linear_combination h6
    exact_mod_cast h7
  have hzero : ∫ x in (0 : ℝ)..(2 * Real.pi), g x = 0 := by
    have h5 : (1 - ω) * ∫ x in (0 : ℝ)..(2 * Real.pi), g x = 0 := by
      rw [sub_mul, one_mul, ← hI2, ← hI, sub_self]
    exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hω1.symm)
  have hfc : fcoeff F k = (2 * Real.pi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x := rfl
  rw [hfc, hzero, mul_zero]

/-- **Lemma 8.1, item 4, the last step**: on the segment `u = iy`, `|y| < a`, from
`∂_u 𝒟 = ψ₀² (E^u - E^s)` (formula (8.2)) and `|∂_u 𝒟| ≤ B` it follows that
`|E^u - E^s| ≤ B δ(y)²/4`, since `|ψ₀(iy)|² = 4/cos² y ≥ 4/δ(y)²`. -/
theorem lemma_8_1_item4_final {Eu Es dD : ℂ} {y B : ℝ} (hy : |y| < aSing)
    (hD : dD = psi0 (I * y) ^ 2 * (Eu - Es)) (hB : ‖dD‖ ≤ B) :
    ‖Eu - Es‖ ≤ B * dltU (I * y) ^ 2 / 4 := by
  have hpi : aSing = Real.pi / 2 := rfl
  have hy' : |y| < Real.pi / 2 := hy
  have hcos0 : 0 < Real.cos y := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [neg_abs_le y, le_abs_self y]
  have hcosh : Complex.cosh (I * y) = (Real.cos y : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hpsi : ‖psi0 (I * y)‖ = 2 / Real.cos y := by
    rw [psi0, hcosh, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hcos0.le]
  have hdlt : dltU (I * y) = Real.pi / 2 - |y| := by
    simp [dltU, hpi]
  have hcos_le : Real.cos y ≤ Real.pi / 2 - |y| := by
    rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    apply Real.sin_le
    linarith
  have hnorm : ‖dD‖ = (2 / Real.cos y) ^ 2 * ‖Eu - Es‖ := by
    rw [hD, norm_mul, norm_pow, hpsi]
  have hEq : ‖Eu - Es‖ = ‖dD‖ * Real.cos y ^ 2 / 4 := by
    rw [hnorm]
    field_simp
    norm_num
  rw [hEq, hdlt]
  have hc2 : Real.cos y ^ 2 ≤ (Real.pi / 2 - |y|) ^ 2 := by
    gcongr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  calc ‖dD‖ * Real.cos y ^ 2 / 4 ≤ B * Real.cos y ^ 2 / 4 := by gcongr
    _ ≤ B * (Real.pi / 2 - |y|) ^ 2 / 4 := by gcongr

/-- **Formula (8.9) of the proof of Lemma 8.2**: if `Ξ₁(y) = Ξ₁(0) exp[(y - iW₀(y))/h]`
(Lemma 8.1(2) with `k = 1`), `y = a - xh` and `𝒳_h = i h² e^{a/h} Ξ₁(0)`, then
`h² Ξ₁(y) = -i 𝒳_h e^{-x} e^{-iW₀(y)/h}`; if moreover `|W₀(y)| ≤ A_W h²/δ(y)` with
`δ(y) = a - y = xh`, `x > 0`, then `|W₀(y)|/h ≤ A_W/x`. -/
theorem lemma_8_2_eq_8_9 {Ξ0 Ξy Xh W : ℂ} {h a x AW : ℝ} (hh : 0 < h) (hx : 0 < x)
    (hΞ : Ξy = Ξ0 * cexp ((1 / h : ℝ) * ((((a - x * h : ℝ)) : ℂ) - I * W)))
    (hX : Xh = I * (h : ℂ) ^ 2 * (Real.exp (a / h) : ℂ) * Ξ0)
    (hW : ‖W‖ ≤ AW * h ^ 2 / (a - (a - x * h))) :
    (h : ℂ) ^ 2 * Ξy = -I * Xh * (Real.exp (-x) : ℂ) * cexp (-(I * W / h)) ∧
      ‖W‖ / h ≤ AW / x := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  constructor
  · rw [hΞ, hX]
    have e1 : ((1 / h : ℝ) : ℂ) * ((((a - x * h : ℝ)) : ℂ) - I * W)
        = ((a / h : ℝ) : ℂ) + ((-x : ℝ) : ℂ) + (-(I * W / h)) := by
      push_cast
      field_simp
      ring
    rw [e1, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have e4 : -I * (I * (h : ℂ) ^ 2 * (Real.exp (a / h) : ℂ) * Ξ0)
        = (h : ℂ) ^ 2 * (Real.exp (a / h) : ℂ) * Ξ0 := by
      ring_nf
      rw [I_sq]
      ring
    rw [show -I * (I * (h : ℂ) ^ 2 * (Real.exp (a / h) : ℂ) * Ξ0) * (Real.exp (-x) : ℂ)
        * cexp (-(I * W / h)) = (h : ℂ) ^ 2 * (Real.exp (a / h) : ℂ) * Ξ0 * (Real.exp (-x) : ℂ)
        * cexp (-(I * W / h)) by rw [e4]]
    ring
  · have hd : a - (a - x * h) = x * h := by ring
    rw [hd] at hW
    rw [div_le_div_iff₀ hh hx]
    have h1 : AW * h ^ 2 / (x * h) = AW * h / x := by
      field_simp
    rw [h1] at hW
    have h2 := mul_le_mul_of_nonneg_right hW hx.le
    calc ‖W‖ * x ≤ AW * h / x * x := h2
      _ = AW * h := by field_simp

end Separatrix.Dynamics
