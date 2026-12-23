module

public import Separatrix.Dynamics.AngleChange

/-!
# The zero mode of the straightening and the exponential factors (Lemmas 7.2, 7.3)

Self-contained estimates.

* `zero_mode_bound`: **the bound of the zero mode** in the proof of Lemma 7.2, item 3: if
  `W(0) = 0` and `|W'(v)| ≤ A (h/δ(v))²` for `|v| < a`, then `|W(y)| ≤ A h²/δ(y)`, since
  `∫_0^{|y|} dv/(a - v)² ≤ 1/δ(y)`.
* `Xk_bound`: **Lemma 7.3, item 1** from formula (7.8) with `S = 0`: if
  `X_k(0) = X_k(y) e^{-λ(y - iW₀(y))}` with `λ y = |λ| y_*`, `|W₀(y)| ≤ h` and `|X_k(y)| ≤ B`,
  then `|X_k(0)| ≤ B e^{-|λ|(y_* - h)}`.
* `hessian_tail_bound`: **the exponentially small modes (Lemma 7.3, item 3)**: if `X_k = 0`
  unless `N ∣ k₂` and `X_k` satisfies the bound (7.11), then
  `Σ_{k₂ ≠ 0} |k|² |X_k| e^{|k| c h} ≤ (C/h) e^{-Na/h}`.
* `xk_transport`: **formula (7.8) from equation (7.7)** (Lemma 7.2, item 5, the integrating
  factor); `lemma_7_3_item1_of_ode`: item 1 of Lemma 7.3 from (7.7) with `S̃ = 0`.
* `det_bound`: the last step of Lemma 7.3, item 3: from `F = (det ∂_α 𝔟₀)² det ∂²_β X`,
  `|∂²_{β₁}X| ≤ C/h`, `|∂_{β₁}∂_{β₂}X| + |∂²_{β₂}X| ≤ (C/h) e^{-Na/h}` and
  `|det ∂_α 𝔟₀| ≤ 2` it follows that `|F| ≤ 8 C² h^{-2} e^{-Na/h}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- The zero-mode bound on `[0, y]`. -/
theorem zero_mode_bound_nonneg {W W' : ℝ → ℂ} {a h A : ℝ} (hW0 : W 0 = 0)
    (hd : ∀ v, |v| < a → HasDerivAt W (W' v) v)
    (hb : ∀ v, |v| < a → ‖W' v‖ ≤ A * (h / (a - |v|)) ^ 2) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y < a) : ‖W y‖ ≤ A * h ^ 2 / (a - y) := by
  have ha : 0 < a := lt_of_le_of_lt hy0 hy
  set c := A * h ^ 2 with hc
  have hc0 : 0 ≤ c := by
    have h1 := (norm_nonneg _).trans (hb 0 (by simpa using ha))
    rw [abs_zero, sub_zero, div_pow] at h1
    have h2 : A * (h ^ 2 / a ^ 2) = c / a ^ 2 := by rw [hc]; ring
    rw [h2] at h1
    exact (div_nonneg_iff.mp h1).elim (fun h => h.1) fun h => by
      nlinarith [h.2, sq_nonneg a, pow_pos ha 2]
  have hlt : ∀ v ∈ Icc 0 y, |v| < a := fun v hv => by
    rw [abs_of_nonneg hv.1]
    exact lt_of_le_of_lt hv.2 hy
  have hne : ∀ v ∈ Icc 0 y, a - v ≠ 0 := fun v hv => by
    have := hv.2
    linarith
  -- the comparison function `B(v) = c/(a - v) - c/a`
  have hB' : ∀ v ∈ Icc 0 y, HasDerivAt (fun v => c / (a - v) - c / a) (c / (a - v) ^ 2) v :=
    fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => a - v) (-1) v := (hasDerivAt_id v).const_sub a
    have h2 := (hasDerivAt_const v c).div h1 (hne v hv)
    have h3 := h2.sub_const (c / a)
    refine h3.congr_deriv ?_
    field_simp
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := y)
    (f := W) (f' := W') (B := fun v => c / (a - v) - c / a) (B' := fun v => c / (a - v) ^ 2)
    (fun v hv => (hd v (hlt v hv)).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (hlt v (Ico_subset_Icc_self hv))).hasDerivWithinAt)
    (by simp [hW0])
    (fun v hv => (hB' v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hB' v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
    (fun v hv => by
      have hv' := Ico_subset_Icc_self hv
      have := hb v (hlt v hv')
      rw [abs_of_nonneg hv'.1, div_pow] at this
      calc ‖W' v‖ ≤ A * (h ^ 2 / (a - v) ^ 2) := this
        _ = c / (a - v) ^ 2 := by rw [hc]; ring)
    ⟨hy0, le_refl y⟩
  calc ‖W y‖ ≤ c / (a - y) - c / a := key
    _ ≤ c / (a - y) := by
        have : 0 ≤ c / a := div_nonneg hc0 ha.le
        linarith

/-- **The zero-mode bound** (proof of Lemma 7.2, item 3): if `W(0) = 0` and
`|W'(v)| ≤ A (h/δ(v))²` for `|v| < a`, `δ(v) = a - |v|`, then `|W(y)| ≤ A h²/δ(y)` for
`|y| < a`. -/
theorem zero_mode_bound {W W' : ℝ → ℂ} {a h A : ℝ} (hW0 : W 0 = 0)
    (hd : ∀ v, |v| < a → HasDerivAt W (W' v) v)
    (hb : ∀ v, |v| < a → ‖W' v‖ ≤ A * (h / (a - |v|)) ^ 2) {y : ℝ} (hy : |y| < a) :
    ‖W y‖ ≤ A * h ^ 2 / (a - |y|) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact zero_mode_bound_nonneg hW0 hd hb hy0 hy
  · rw [abs_of_neg hy0] at hy ⊢
    have hd' : ∀ v, |v| < a → HasDerivAt (fun v => W (-v)) ((-1 : ℝ) • W' (-v)) v :=
      fun v hv => by
      have h1 := hd (-v) (by rwa [abs_neg])
      exact h1.scomp v (hasDerivAt_neg v)
    have hb' : ∀ v, |v| < a → ‖(-1 : ℝ) • W' (-v)‖ ≤ A * (h / (a - |v|)) ^ 2 := fun v hv => by
      rw [norm_smul, norm_neg, norm_one, one_mul]
      have := hb (-v) (by rwa [abs_neg])
      rwa [abs_neg] at this
    have := zero_mode_bound_nonneg (W := fun v => W (-v)) (by simpa using hW0) hd' hb'
      (y := -y) (by linarith) hy
    simpa using this

/-- **Lemma 7.3, item 1** from formula (7.8) with `S = 0`: if
`X_k(0) = X_k(y) e^{-λ(y - iW₀)}` with `λ y = |λ| y_*`, `|W₀| ≤ h` and `|X_k(y)| ≤ B`, then
`|X_k(0)| ≤ B e^{-|λ|(y_* - h)}`. -/
theorem Xk_bound {X0 Xy W : ℂ} {lam y yS h B : ℝ}
    (hX : X0 = Xy * cexp (-(lam * ((y : ℂ) - I * W)))) (hy : lam * y = |lam| * yS)
    (hW : ‖W‖ ≤ h) (hXy : ‖Xy‖ ≤ B) :
    ‖X0‖ ≤ B * Real.exp (-(|lam| * (yS - h))) := by
  have hre : (-(lam * ((y : ℂ) - I * W))).re = -(lam * y) - lam * W.im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have him : -(lam * W.im) ≤ |lam| * h := by
    calc -(lam * W.im) ≤ |lam * W.im| := neg_le_abs _
      _ = |lam| * |W.im| := abs_mul _ _
      _ ≤ |lam| * h := by
          gcongr
          exact (Complex.abs_im_le_norm W).trans hW
  have hexp : ‖cexp (-(lam * ((y : ℂ) - I * W)))‖ ≤ Real.exp (-(|lam| * (yS - h))) := by
    rw [Complex.norm_exp, hre, hy]
    exact Real.exp_le_exp.mpr (by linarith)
  have hB : 0 ≤ B := (norm_nonneg _).trans hXy
  rw [hX, norm_mul]
  exact mul_le_mul hXy hexp (norm_nonneg _) hB

/-- **The last step of Lemma 7.3, item 3**: `F = (det ∂_α 𝔟₀)² det ∂²_β X` with
`|X₁₁| ≤ C/h`, `|X₁₂| + |X₂₂| ≤ (C/h) e^{-Na/h}`, `|det ∂_α 𝔟₀| ≤ 2` and `e^{-Na/h} ≤ 1` gives
`|F| ≤ 8 C² h^{-2} e^{-Na/h}`. -/
theorem det_bound {F d X11 X12 X22 : ℂ} {C h e : ℝ} (hh : 0 < h) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hF : F = d ^ 2 * (X11 * X22 - X12 ^ 2)) (hd : ‖d‖ ≤ 2) (h11 : ‖X11‖ ≤ C / h)
    (h1222 : ‖X12‖ + ‖X22‖ ≤ C / h * e) :
    ‖F‖ ≤ 8 * C ^ 2 / h ^ 2 * e := by
  have hC : 0 ≤ C / h := (norm_nonneg _).trans h11
  have h12 : ‖X12‖ ≤ C / h * e := by linarith [norm_nonneg X22]
  have h22 : ‖X22‖ ≤ C / h * e := by linarith [norm_nonneg X12]
  have hdet : ‖X11 * X22 - X12 ^ 2‖ ≤ 2 * (C / h) ^ 2 * e := by
    calc ‖X11 * X22 - X12 ^ 2‖ ≤ ‖X11‖ * ‖X22‖ + ‖X12‖ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow]
      _ ≤ (C / h) * (C / h * e) + (C / h * e) ^ 2 := by gcongr
      _ = (C / h) ^ 2 * e + (C / h) ^ 2 * e * e := by ring
      _ ≤ (C / h) ^ 2 * e + (C / h) ^ 2 * e * 1 := by gcongr
      _ = 2 * (C / h) ^ 2 * e := by ring
  rw [hF, norm_mul, norm_pow]
  calc ‖d‖ ^ 2 * ‖X11 * X22 - X12 ^ 2‖ ≤ 2 ^ 2 * (2 * (C / h) ^ 2 * e) := by gcongr
    _ = 8 * C ^ 2 / h ^ 2 * e := by
        field_simp
        ring

/-! ## The exponentially small Hessian entries (Lemma 7.3, item 3) -/

/-- `c₁(r) = Σ_{n ∈ ℤ} e^{-r|n|}`. -/
def cConst1 (r : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-(r * |(n : ℝ)|))

/-- `x² ≤ (2/ε²) e^{εx}` for `x ≥ 0`, `ε > 0`. -/
theorem sq_le_exp {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : x ^ 2 ≤ 2 / ε ^ 2 * Real.exp (ε * x) := by
  have h := Real.pow_div_factorial_le_exp (ε * x) (by positivity) 2
  norm_num [Nat.factorial] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h]

/-- **The modes with `k₂ ≠ 0` (Lemma 7.3, item 3).** Let the coefficients `X_k` vanish unless
`N ∣ k₂` and satisfy the bound (7.11)
`|X_k| ≤ (C₆/h) e^{-ρ₂|k|} exp[-|λ_k| (a - (κ₀ + 1) h)]`, `λ_k = k₁ν + k₂/h`, `|ν| ≤ ν₀ h`.
If `h ≤ a - (κ₀ + 1) h` and `ν₀ h (a - (κ₀ + 1) h) + c h ≤ ρ₂/4`, then
`Σ_{k₂ ≠ 0} |k|² |X_k| e^{|k| c h} ≤ (C/h) e^{-Na/h}` with
`C = C₆ · 32 ρ₂^{-2} e^{N(κ₀+2)} c₁(ρ₂/4) c₁(1)`. This sum bounds the Hessian entries
`∂_{β₁}∂_{β₂}X(0, β₀)` and `∂²_{β₂}X(0, β₀)` for `|Im β₀| ≤ c h`. -/
theorem hessian_tail_bound {N : ℕ} (hN : 1 ≤ N) {X : ℤ × ℤ → ℂ}
    {h ν ν₀ a κ₀ ρ₂ C₆ c : ℝ} (hh : 0 < h) (hρ : 0 < ρ₂) (hν₀ : 0 ≤ ν₀)
    (hν : |ν| ≤ ν₀ * h) (hb : h ≤ a - (κ₀ + 1) * h)
    (hr : ν₀ * h * (a - (κ₀ + 1) * h) + c * h ≤ ρ₂ / 4)
    (hsupp : ∀ k, X k ≠ 0 → (N : ℤ) ∣ k.2)
    (hX : ∀ k : ℤ × ℤ, ‖X k‖ ≤ C₆ / h * Real.exp (-(ρ₂ * kabs k))
      * Real.exp (-(|k.1 * ν + k.2 / h| * (a - (κ₀ + 1) * h)))) :
    Summable (fun k : ℤ × ℤ =>
        if k.2 = 0 then 0 else kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h))) ∧
      ∑' k : ℤ × ℤ, (if k.2 = 0 then 0 else kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h)))
        ≤ C₆ / h * (32 / ρ₂ ^ 2 * Real.exp (N * (κ₀ + 2)) * cConst1 (ρ₂ / 4) * cConst1 1)
          * Real.exp (-(N * a / h)) := by
  set b := a - (κ₀ + 1) * h with hbdef
  have hb0 : 0 < b := lt_of_lt_of_le hh hb
  have hC₆ : 0 ≤ C₆ := by
    have h1 := (norm_nonneg _).trans (hX 0)
    have h2 : 0 < Real.exp (-(ρ₂ * kabs 0)) * Real.exp (-(|((0 : ℤ × ℤ).1 : ℝ) * ν
        + ((0 : ℤ × ℤ).2 : ℝ) / h| * b)) := by positivity
    have h3 : 0 ≤ C₆ / h := by
      rw [mul_assoc] at h1
      exact nonneg_of_mul_nonneg_left h1 h2
    exact (div_nonneg_iff.mp h3).elim (fun h => h.1) fun h' => absurd h'.2 (not_le.mpr hh)
  set K : ℝ := C₆ / h * (32 / ρ₂ ^ 2 * Real.exp (N * (κ₀ + 2))) * Real.exp (-(N * a / h))
    with hKdef
  have hK0 : 0 ≤ K := by positivity
  set g : ℤ × ℤ → ℝ := fun k =>
    Real.exp (-(ρ₂ / 4 * |(k.1 : ℝ)|)) * Real.exp (-(1 * |(k.2 : ℝ)|)) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hs1 := summable_exp_abs_int (r := ρ₂ / 4) (by positivity)
  have hs2 := summable_exp_abs_int (r := 1) one_pos
  have hsg : Summable g :=
    hs1.mul_of_nonneg hs2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have htg : ∑' k, g k = cConst1 (ρ₂ / 4) * cConst1 1 := by
    rw [cConst1, cConst1, tsum_mul_tsum_of_summable_norm
      (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hs1)
      (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hs2)]
  -- the bound of a single term
  have hterm : ∀ k : ℤ × ℤ,
      (if k.2 = 0 then 0 else kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h))) ≤ K * g k := by
    intro k
    split_ifs with hk2
    · exact mul_nonneg hK0 (hg0 k)
    by_cases hXk : X k = 0
    · rw [hXk, norm_zero, mul_zero, zero_mul]
      exact mul_nonneg hK0 (hg0 k)
    -- `|k₂| ≥ N`
    have hN2 : (N : ℝ) ≤ |(k.2 : ℝ)| := by
      have h1 : N ∣ k.2.natAbs := Int.natCast_dvd.mp (hsupp k hXk)
      have h2 : N ≤ k.2.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk2) h1
      have h3 : (k.2.natAbs : ℝ) = |(k.2 : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← h3]
      exact_mod_cast h2
    -- `|λ_k| ≥ |k₂|/h - ν₀ h |k₁|`
    have hlam : |(k.2 : ℝ)| / h - ν₀ * h * |(k.1 : ℝ)| ≤ |k.1 * ν + k.2 / h| := by
      have h1 := abs_sub_abs_le_abs_sub ((k.2 : ℝ) / h) (-(k.1 * ν))
      rw [abs_neg, abs_div, abs_of_pos hh, abs_mul, sub_neg_eq_add, add_comm] at h1
      have h2 : |(k.1 : ℝ)| * |ν| ≤ ν₀ * h * |(k.1 : ℝ)| := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hν (abs_nonneg _)
      linarith
    have hk1 := abs_nonneg (k.1 : ℝ)
    have hkabs : kabs k = |(k.1 : ℝ)| + |(k.2 : ℝ)| := rfl
    have hsq := sq_le_exp (x := kabs k) (by rw [hkabs]; positivity) (ε := ρ₂ / 4)
      (by positivity)
    -- the exponents
    have hexp : Real.exp (ρ₂ / 4 * kabs k) * Real.exp (-(ρ₂ * kabs k))
        * Real.exp (-(|k.1 * ν + k.2 / h| * b)) * Real.exp (kabs k * (c * h))
        ≤ Real.exp (N * (κ₀ + 2)) * Real.exp (-(N * a / h)) * g k := by
      simp only [hg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have e1 : (|(k.2 : ℝ)| / h - ν₀ * h * |(k.1 : ℝ)|) * b ≤ |k.1 * ν + k.2 / h| * b :=
        mul_le_mul_of_nonneg_right hlam hb0.le
      have e2 : |(k.2 : ℝ)| / h * b = |(k.2 : ℝ)| * (b / h) := by ring
      have hbh : 1 ≤ b / h := by rw [le_div_iff₀ hh]; linarith
      have e3 : N * (b / h) = N * a / h - N * (κ₀ + 1) := by
        rw [hbdef]
        field_simp
      have e4 : (N : ℝ) * (b / h) + (|(k.2 : ℝ)| - N) ≤ |(k.2 : ℝ)| * (b / h) := by
        nlinarith
      have f1 : |(k.1 : ℝ)| * (ν₀ * h * b + c * h) ≤ |(k.1 : ℝ)| * (ρ₂ / 4) :=
        mul_le_mul_of_nonneg_left hr hk1
      have hch : c * h ≤ ρ₂ / 4 := by
        nlinarith [mul_nonneg (mul_nonneg hν₀ hh.le) hb0.le]
      have f2 : |(k.2 : ℝ)| * (c * h) ≤ |(k.2 : ℝ)| * (ρ₂ / 4) :=
        mul_le_mul_of_nonneg_left hch (abs_nonneg _)
      have f3 : (|(k.2 : ℝ)| / h - ν₀ * h * |(k.1 : ℝ)|) * b
          = |(k.2 : ℝ)| * (b / h) - ν₀ * h * b * |(k.1 : ℝ)| := by ring
      have g1 := mul_nonneg hρ.le hk1
      have g2 := mul_nonneg hρ.le (abs_nonneg (k.2 : ℝ))
      rw [hkabs]
      linarith [e1, f1, f2, f3, e3, e4, g1, g2]
    calc kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h))
        ≤ (2 / (ρ₂ / 4) ^ 2 * Real.exp (ρ₂ / 4 * kabs k))
          * (C₆ / h * Real.exp (-(ρ₂ * kabs k)) * Real.exp (-(|k.1 * ν + k.2 / h| * b)))
          * Real.exp (kabs k * (c * h)) := by
          gcongr
          exact hX k
      _ = 32 / ρ₂ ^ 2 * (C₆ / h) * (Real.exp (ρ₂ / 4 * kabs k) * Real.exp (-(ρ₂ * kabs k))
          * Real.exp (-(|k.1 * ν + k.2 / h| * b)) * Real.exp (kabs k * (c * h))) := by
          field_simp
          ring
      _ ≤ 32 / ρ₂ ^ 2 * (C₆ / h)
          * (Real.exp (N * (κ₀ + 2)) * Real.exp (-(N * a / h)) * g k) := by gcongr
      _ = K * g k := by rw [hKdef]; ring
  have hnn : ∀ k : ℤ × ℤ,
      0 ≤ (if k.2 = 0 then 0 else kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h))) := by
    intro k
    split_ifs
    · exact le_refl 0
    · have : 0 ≤ kabs k := by unfold kabs; positivity
      positivity
  have hsum : Summable (fun k : ℤ × ℤ =>
      if k.2 = 0 then 0 else kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h))) :=
    (hsg.mul_left K).of_nonneg_of_le hnn hterm
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ × ℤ, (if k.2 = 0 then 0 else kabs k ^ 2 * ‖X k‖ * Real.exp (kabs k * (c * h)))
      ≤ ∑' k, K * g k := hsum.tsum_le_tsum hterm (hsg.mul_left K)
    _ = K * (cConst1 (ρ₂ / 4) * cConst1 1) := by rw [tsum_mul_left, htg]
    _ = C₆ / h * (32 / ρ₂ ^ 2 * Real.exp (N * (κ₀ + 2)) * cConst1 (ρ₂ / 4) * cConst1 1)
          * Real.exp (-(N * a / h)) := by rw [hKdef]; ring

/-! ## Formula (7.8) from equation (7.7) -/

/-- **Formula (7.8) from equation (7.7)** (Lemma 7.2, item 5, the integrating factor): if
`X' = λ (1 - i W₀') X + i S̃` on `[0, y]` and `W₀(0) = 0`, then
`X(0) = X(y) e^{-λ(y - iW₀(y))} - i ∫_0^y e^{-λ(v - iW₀(v))} S̃(v) dv`. -/
theorem xk_transport {X W S W' : ℝ → ℂ} {lam y : ℝ} (hW0 : W 0 = 0)
    (hX : ∀ v ∈ Set.uIcc 0 y, HasDerivAt X (lam * (1 - I * W' v) * X v + I * S v) v)
    (hW : ∀ v ∈ Set.uIcc 0 y, HasDerivAt W (W' v) v) (hS : ContinuousOn S (Set.uIcc 0 y)) :
    X 0 = X y * cexp (-(lam * ((y : ℂ) - I * W y)))
      - I * ∫ v in (0)..y, cexp (-(lam * ((v : ℂ) - I * W v))) * S v := by
  set Φ : ℝ → ℂ := fun v => X v * cexp (-(lam * ((v : ℂ) - I * W v))) with hΦ
  have hE : ∀ v ∈ Set.uIcc 0 y, HasDerivAt (fun v : ℝ => cexp (-(lam * ((v : ℂ) - I * W v))))
      (cexp (-(lam * ((v : ℂ) - I * W v))) * (-(lam * (1 - I * W' v)))) v := fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
    have h2 : HasDerivAt (fun v : ℝ => -((lam : ℂ) * ((v : ℂ) - I * W v)))
        (-((lam : ℂ) * (1 - I * W' v))) v :=
      ((h1.sub ((hW v hv).const_mul I)).const_mul (lam : ℂ)).neg
    exact h2.cexp
  have hΦd : ∀ v ∈ Set.uIcc 0 y, HasDerivAt Φ
      (I * (cexp (-(lam * ((v : ℂ) - I * W v))) * S v)) v := fun v hv => by
    have := (hX v hv).mul (hE v hv)
    refine this.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun v : ℝ => I * (cexp (-(lam * ((v : ℂ) - I * W v))) * S v))
      (Set.uIcc 0 y) := by
    have hEc : ContinuousOn (fun v : ℝ => cexp (-(lam * ((v : ℂ) - I * W v)))) (Set.uIcc 0 y) :=
      fun v hv => (hE v hv).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hEc.mul hS)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦd (hcont.intervalIntegrable)
  have hΦ0 : Φ 0 = X 0 := by
    simp [hΦ, hW0]
  rw [intervalIntegral.integral_const_mul, hΦ0] at hFTC
  have : Φ y = X y * cexp (-(lam * ((y : ℂ) - I * W y))) := rfl
  rw [this] at hFTC
  linear_combination hFTC

/-- **Lemma 7.3, item 1 from equation (7.7)** with `S̃ = 0`: if
`X_k' = λ (1 - i W₀') X_k` on `[0, y]`, `W₀(0) = 0`, `λ y = |λ| y_*`, `|W₀(y)| ≤ h` and
`|X_k(y)| ≤ B`, then `|X_k(0)| ≤ B e^{-|λ|(y_* - h)}`. -/
theorem lemma_7_3_item1_of_ode {X W W' : ℝ → ℂ} {lam y yS h B : ℝ} (hW0 : W 0 = 0)
    (hX : ∀ v ∈ Set.uIcc 0 y, HasDerivAt X (lam * (1 - I * W' v) * X v) v)
    (hW : ∀ v ∈ Set.uIcc 0 y, HasDerivAt W (W' v) v) (hy : lam * y = |lam| * yS)
    (hWy : ‖W y‖ ≤ h) (hXy : ‖X y‖ ≤ B) :
    ‖X 0‖ ≤ B * Real.exp (-(|lam| * (yS - h))) := by
  have ht := xk_transport (S := fun _ => 0) hW0 (fun v hv => by simpa using hX v hv) hW
    continuousOn_const
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero] at ht
  exact Xk_bound ht hy hWy hXy

end Separatrix.Dynamics
