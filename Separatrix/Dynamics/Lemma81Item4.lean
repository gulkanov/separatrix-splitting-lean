module

public import Separatrix.Dynamics.Lemma81Sym

/-!
# Lemma 8.1, item 4, for the solution of (E1)

Item 4 of Lemma 8.1 for a profile `g` of period `2π/N`:

* `Xi_fcoeff_eq_zero_core`: **the first claim**: `Ξ_k = 0` unless `N ∣ k` (the constructions
  commute with the shift `θ ↦ θ + 2π/N`, `Lemma81Sym.lean`);
* `eq_tsum_fcoeff_strip`: the Fourier series of a function holomorphic, bounded and periodic
  only on a strip converges to it there;
* `item4_sum_le`: the sum `Σ_k |Ξ_k(y)| e^{|k| r} ≤ C h^{-2} c₁(ρ₂/4 - m) e^{N κ₀} e^{-N δ(y)/h}`
  for `r ≤ ρ₂/2 + m`, `0 ≤ m < ρ₂/4`, any sign of `y` (a version of `lemma_8_1_item4_sum`);
* `norm_le_of_fourier`: `|F(b)| ≤ Σ_k |F_k| e^{|k| r}` for `|Im b| ≤ r`.
* `Xi_fourier_TSol`, `partU_eq_Xi_TSol`: `Ξ(y, ·)` is the sum of its Fourier series on the strip,
  and `∂_u 𝒟(iy, θ) = (1 + H) Ξ(y, b)`, `b = 𝔟_y(0, θ)₂`, `|Im b| ≤ ρ₂/2 + ς/8`, `|H| ≤ 1/2`.
* `lemma_8_1_item4_bound_core`: the bound of `E^u - E^s` for given objects.
* `lemma_8_1_item4_TSol`: **Lemma 8.1, item 4**, for the solution of (E1).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- **Lemma 8.1, item 4, the first claim, for given objects of Lemma 7.2**: for a profile of
period `2π/N` and `H_{B,k} = 0` unless `N ∣ k`, `H₁ = 0` on the segment, the coefficients
`Ξ_k(y)` of `Ξ(y, ·) = -h⁻¹ ∂_β 𝒟(iy, 𝔞_y(0, ·))` vanish unless `N ∣ k`. -/
theorem Xi_fcoeff_eq_zero_core {N : ℕ} (hN : 0 < N) {g : TrigPoly} (hgN : g.PeriodN N)
    {h : ℝ} {z : ℂ} {yS ρ ς : ℝ} (hyS : 0 ≤ yS) (hr0 : 0 < ρ - 3 * ς)
    {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHBz : ∀ k, ¬ (N : ℤ) ∣ k → ∀ y ∈ Icc (-yS) yS, HB k y = 0)
    (hH10 : ∀ k, ∀ y ∈ Icc (-yS) yS, H1 k y = 0) {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧
      𝔞 y β - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y (𝔞 y β) = β)
    (h𝔞l : ∀ y ∈ Icc (-yS) yS, ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α
        ∈ polyStrip (ρ - 3 * ς) →
      𝔞 y (α - gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α) = α)
    (hper : ∀ y ∈ Icc (-yS) yS, ∀ β ∈ polyStrip (ρ - 3 * ς),
      ∀ m : ℤ × ℤ, 𝔞 y (β + angShift m) = 𝔞 y β + angShift m)
    {y : ℝ} (hy : y ∈ Icc (-yS) yS) {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) :
    fcoeff (fun b => -((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k
      = 0 := by
  set r := ρ - 3 * ς with hr
  have hmem : ∀ b : ℂ, |b.im| < r → ((0 : ℂ), b) ∈ polyStrip r := fun b hb =>
    ⟨by simpa using hr0, hb⟩
  have hs : (2 * (π : ℂ) / N).im = 0 := by
    rw [show (2 * (π : ℂ) / N) = ((2 * π / N : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_im _
  -- `g_y` is invariant under the shift `θ ↦ θ + 2π/N`
  have hg_y : ∀ α, gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y
      (α + ((0 : ℂ), 2 * (π : ℂ) / N))
        = gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α := by
    intro α
    unfold gAngle
    rw [evalF_add_two_pi_div hN (fun m hm => WnzFam_eq_zero_of_period hyS
      (fun l hl y' => EBmode_eq_zero hN hgN h z yS hl y') hHBz hH10 hm y) α]
  -- `𝔞_y` commutes with the shift
  have hsh : ∀ b : ℂ, |b.im| < r →
      𝔞 y ((0 : ℂ), b + 2 * (π : ℂ) / N) = 𝔞 y ((0 : ℂ), b) + ((0 : ℂ), 2 * (π : ℂ) / N) := by
    intro b hb
    have := angle_inverse_shift hs hg_y (h𝔞 y hy) (h𝔞l y hy) (hmem b hb)
    have e : ((0 : ℂ), b) + ((0 : ℂ), 2 * (π : ℂ) / N) = ((0 : ℂ), b + 2 * (π : ℂ) / N) := by
      simp
    rwa [e] at this
  -- `X(y, ·)` is invariant under both shifts on the strip
  have hX1 : ∀ w : ℂ, |w.im| < r →
      DTSol g h z y (𝔞 y (0, w + 2 * π)) = DTSol g h z y (𝔞 y (0, w)) := by
    intro w hw
    have h1 := hper y hy _ (hmem w hw) (0, 1)
    have e : ((0 : ℂ), w) + angShift (0, 1) = ((0 : ℂ), w + 2 * π) := by
      ext <;> simp [angShift]
    rw [e] at h1
    rw [h1]
    have e2 : 𝔞 y ((0 : ℂ), w) + angShift (0, 1)
        = ((𝔞 y ((0 : ℂ), w)).1, (𝔞 y ((0 : ℂ), w)).2 + 2 * π) := by
      ext <;> simp [angShift]
    rw [e2, DTSol_add_two_pi]
  have hX2 : ∀ w : ℂ, |w.im| < r →
      DTSol g h z y (𝔞 y (0, w + 2 * (π : ℂ) / N)) = DTSol g h z y (𝔞 y (0, w)) := by
    intro w hw
    rw [hsh w hw, DTSol_add_two_pi_div hN hgN]
  have hreal : ∀ x : ℝ, |(x : ℂ).im| < r := fun x => by simpa using hr0
  refine lemma_8_1_item4_first hN (fun x => ?_) (fun x => ?_) hk
  · rw [deriv_add_two_pi_strip hX1 (hreal x)]
  · rw [deriv_add_strip hX2 (hreal x)]

/-- **The Fourier series** of `F`, holomorphic, bounded and `2π`-periodic only on the strip
`|Im w| < σ`, converges to `F` on `|Im w| < σ' < σ` (`eq_tsum_fcoeff`). -/
theorem eq_tsum_fcoeff_strip {F : ℂ → ℂ} {σ M : ℝ} (hσ : 0 < σ)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ})
    (hper : ∀ w : ℂ, |w.im| < σ → F (w + 2 * π) = F w)
    (hM : ∀ w : ℂ, |w.im| < σ → ‖F w‖ ≤ M) {σ' : ℝ} (hσ' : σ' < σ) (hσ'0 : 0 < σ')
    {θ : ℂ} (hθ : |θ.im| < σ') :
    F θ = ∑' k : ℤ, fcoeff F k * cexp (k * θ * I) := by
  classical
  set G : ℂ → ℂ := fun w => if |w.im| < σ then F w else 0 with hG
  have hGF : ∀ w : ℂ, |w.im| < σ → G w = F w := fun w hw => by simp [hG, hw]
  have hGper : ∀ w, G (w + 2 * π) = G w := by
    intro w
    have him : (w + 2 * π).im = w.im := by simp
    by_cases hw : |w.im| < σ
    · rw [hGF w hw, hGF _ (by rwa [him]), hper w hw]
    · simp [hG, him, hw]
  have hGd : DifferentiableOn ℂ G {w : ℂ | |w.im| < σ} := hF.congr fun w hw => hGF w hw
  have hGM : ∀ w : ℂ, |w.im| < σ → ‖G w‖ ≤ M := fun w hw => by rw [hGF w hw]; exact hM w hw
  have hc : ∀ k, fcoeff G k = fcoeff F k := by
    intro k
    unfold fcoeff
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hGF (x : ℂ) (by simpa using hσ)]
  have := eq_tsum_fcoeff hσ hGd hGper hGM hσ' hσ'0 hθ
  rw [hGF θ (by linarith)] at this
  simp only [hc] at this
  exact this

/-- `|F(b)| ≤ Σ_k |F_k| e^{|k| r}` for the Fourier series `F(b) = Σ_k F_k e^{ikb}`, `|Im b| ≤ r`. -/
theorem norm_le_of_fourier {c : ℤ → ℂ} {r : ℝ} {b w : ℂ}
    (hb : w = ∑' k : ℤ, c k * cexp (k * b * I)) (hbr : |b.im| ≤ r)
    (hs : Summable fun k : ℤ => ‖c k‖ * Real.exp (|(k : ℝ)| * r)) :
    ‖w‖ ≤ ∑' k : ℤ, ‖c k‖ * Real.exp (|(k : ℝ)| * r) := by
  have hterm : ∀ k : ℤ, ‖c k * cexp (k * b * I)‖ ≤ ‖c k‖ * Real.exp (|(k : ℝ)| * r) := by
    intro k
    rw [norm_mul, Complex.norm_exp]
    gcongr
    have : ((k : ℂ) * b * I).re = -((k : ℝ) * b.im) := by simp [Complex.mul_re, Complex.mul_im]
    rw [this]
    calc -((k : ℝ) * b.im) ≤ |(k : ℝ) * b.im| := neg_le_abs _
      _ = |(k : ℝ)| * |b.im| := abs_mul _ _
      _ ≤ |(k : ℝ)| * r := by gcongr
  have hs' : Summable fun k : ℤ => ‖c k * cexp (k * b * I)‖ :=
    hs.of_nonneg_of_le (fun k => norm_nonneg _) hterm
  rw [hb]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hterm hs)

/-- **Lemma 8.1, item 4, the sum over the modes**, for any sign of `y` and `r ≤ ρ₂/2 + m`,
`0 ≤ m < ρ₂/4`: if `Ξ_k = 0` unless `N ∣ k`, `k ≠ 0`, and
`|Ξ_k(y)| ≤ C h^{-2} e^{-3ρ₂|k|/4} e^{-(|k| y_* - k y)/h}` (item 3), then
`Σ_k |Ξ_k(y)| e^{|k| r} ≤ C h^{-2} c₁(ρ₂/4 - m) e^{N κ₀} e^{-N (a - |y|)/h}`. -/
theorem item4_sum_le {N : ℕ} (hN : 1 ≤ N) {Ξ : ℤ → ℂ} {h y a κ₀ ρ₂ C r m : ℝ}
    (hh : 0 < h) (hmρ : m < ρ₂ / 4) (hr : r ≤ ρ₂ / 2 + m) (hyS : |y| ≤ a - κ₀ * h)
    (hsupp : ∀ k, Ξ k ≠ 0 → (N : ℤ) ∣ k ∧ k ≠ 0)
    (hΞ : ∀ k : ℤ, ‖Ξ k‖ ≤ C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
      * Real.exp (-((|(k : ℝ)| * (a - κ₀ * h) - k * y) / h))) :
    Summable (fun k : ℤ => ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)) ∧
      ∑' k : ℤ, ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
        ≤ C / h ^ 2 * cConst1 (ρ₂ / 4 - m) * Real.exp (N * κ₀)
          * Real.exp (-(N * (a - |y|) / h)) := by
  have hC0 : 0 ≤ C / h ^ 2 := by
    have h1 := (norm_nonneg _).trans (hΞ 0)
    have h2 : 0 < Real.exp (-(3 / 4 * ρ₂ * |((0 : ℤ) : ℝ)|))
        * Real.exp (-((|((0 : ℤ) : ℝ)| * (a - κ₀ * h) - ((0 : ℤ) : ℝ) * y) / h)) := by positivity
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  set D := (a - |y|) / h - κ₀ with hD
  have hD0 : 0 ≤ D := by
    rw [hD, le_sub_iff_add_le, zero_add, le_div_iff₀ hh]
    linarith
  set K := C / h ^ 2 * Real.exp (N * κ₀) * Real.exp (-(N * (a - |y|) / h)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ k : ℤ, ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
      ≤ K * Real.exp (-((ρ₂ / 4 - m) * |(k : ℝ)|)) := by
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
    have hky : (k : ℝ) * y ≤ |(k : ℝ)| * |y| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hexp : -(3 / 4 * ρ₂ * |(k : ℝ)|) + -((|(k : ℝ)| * (a - κ₀ * h) - k * y) / h)
          + |(k : ℝ)| * r
        ≤ N * κ₀ + -(N * (a - |y|) / h) + -((ρ₂ / 4 - m) * |(k : ℝ)|) := by
      have hk1 : 0 ≤ |(k : ℝ)| := abs_nonneg _
      have e1 : |(k : ℝ)| * D * h = |(k : ℝ)| * (a - κ₀ * h) - |(k : ℝ)| * |y| := by
        rw [hD]
        field_simp
        ring
      have h3 : |(k : ℝ)| * D ≤ (|(k : ℝ)| * (a - κ₀ * h) - k * y) / h := by
        rw [le_div_iff₀ hh, e1]
        linarith
      have e2 : (N : ℝ) * κ₀ + -(N * (a - |y|) / h) = -(N * D) := by
        rw [hD]
        field_simp
        ring
      have h4 : (N : ℝ) * D ≤ |(k : ℝ)| * D := mul_le_mul_of_nonneg_right hNabs hD0
      have h5 : |(k : ℝ)| * r ≤ |(k : ℝ)| * (ρ₂ / 2 + m) := mul_le_mul_of_nonneg_left hr hk1
      rw [e2]
      nlinarith
    calc ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
        ≤ (C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|))
          * Real.exp (-((|(k : ℝ)| * (a - κ₀ * h) - k * y) / h)))
          * Real.exp (|(k : ℝ)| * r) := by gcongr; exact hΞ k
      _ = C / h ^ 2 * Real.exp (-(3 / 4 * ρ₂ * |(k : ℝ)|)
          + -((|(k : ℝ)| * (a - κ₀ * h) - k * y) / h) + |(k : ℝ)| * r) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ C / h ^ 2 * Real.exp (N * κ₀ + -(N * (a - |y|) / h)
          + -((ρ₂ / 4 - m) * |(k : ℝ)|)) := by
          gcongr
      _ = K * Real.exp (-((ρ₂ / 4 - m) * |(k : ℝ)|)) := by
          rw [hK, Real.exp_add, Real.exp_add]
          ring
  have hs := summable_exp_abs_int (r := ρ₂ / 4 - m) (by linarith)
  have hnn : ∀ k : ℤ, 0 ≤ ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r) := fun k => by positivity
  have hsum := (hs.mul_left K).of_nonneg_of_le hnn hterm
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ, ‖Ξ k‖ * Real.exp (|(k : ℝ)| * r)
      ≤ ∑' k : ℤ, K * Real.exp (-((ρ₂ / 4 - m) * |(k : ℝ)|)) :=
        hsum.tsum_le_tsum hterm (hs.mul_left K)
    _ = K * cConst1 (ρ₂ / 4 - m) := by rw [tsum_mul_left, cConst1]
    _ = C / h ^ 2 * cConst1 (ρ₂ / 4 - m) * Real.exp (N * κ₀)
          * Real.exp (-(N * (a - |y|) / h)) := by
        rw [hK]
        ring

/-- **The Fourier series of `Ξ(y, ·)`** on the strip `|Im b| < ρ - 3ς`, for the objects of
Lemma 7.2 on the segment: `Ξ(y, b) = Σ_k Ξ_k(y) e^{ikb}`. -/
theorem Xi_fourier_TSol {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {ρ ς κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hκ1 : 1 ≤ κ₀) (hκa : κ₀ * h ≤ aSing) (hySlt : aSing - κ₀ * h < aSing - κ₂ * h)
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hAκ : 40 * AE ≤ κ₀) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hHBn : normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (aSing - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
        (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
          (embF HB) H1) k y = H1 k y)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    {y : ℝ} (hy : y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
      𝔞 β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 β) = β)
    (h𝔞an : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)))
    (h𝔞l : ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α)
    (hper : ∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m : ℤ × ℤ, 𝔞 (β + angShift m) = 𝔞 β + angShift m)
    {b : ℂ} (hb : |b.im| < ρ - 3 * ς) :
    -((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b
      = ∑' k : ℤ, fcoeff (fun w => -((1 / h : ℝ) : ℂ)
          * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) w) k * cexp (k * b * I) := by
  set r := ρ - 3 * ς with hr
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg _) hb
  have hmem : ∀ w : ℂ, |w.im| < r → ((0 : ℂ), w) ∈ polyStrip r := fun w hw =>
    ⟨by simpa using hr0, hw⟩
  have hdiffX : DifferentiableOn ℂ (fun b' => DTSol g h z y (𝔞 (0, b'))) {w : ℂ | |w.im| < r} :=
    fun w hw => (hasDerivAt_X_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hySlt hρσ hς hy
      (fun β hβ => (h𝔞 β hβ).1) h𝔞an hw).differentiableAt.differentiableWithinAt
  have hdiff : DifferentiableOn ℂ (fun w => -((1 / h : ℝ) : ℂ)
      * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) w) {w : ℂ | |w.im| < r} :=
    (hdiffX.deriv (isOpen_imStrip r)).const_mul _
  have hXper : ∀ w : ℂ, |w.im| < r →
      DTSol g h z y (𝔞 (0, w + 2 * π)) = DTSol g h z y (𝔞 (0, w)) := by
    intro w hw
    have h1 := hper _ (hmem w hw) (0, 1)
    have e : ((0 : ℂ), w) + angShift (0, 1) = ((0 : ℂ), w + 2 * π) := by
      ext <;> simp [angShift]
    rw [e] at h1
    rw [h1]
    have e2 : 𝔞 ((0 : ℂ), w) + angShift (0, 1)
        = ((𝔞 ((0 : ℂ), w)).1, (𝔞 ((0 : ℂ), w)).2 + 2 * π) := by
      ext <;> simp [angShift]
    rw [e2, DTSol_add_two_pi]
  have hper' : ∀ w : ℂ, |w.im| < r → -((1 / h : ℝ) : ℂ)
      * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) (w + 2 * π)
        = -((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) w := by
    intro w hw
    rw [deriv_add_two_pi_strip hXper hw]
  have hM := fun (w : ℂ) (hw : |w.im| < r) => norm_Xi_le_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hρ
    hρσ hς hκ1 hκa hySlt hEB hA hAκ hHB hHBn hH1 hfixB hfix1 hH10 hy h𝔞 h𝔞an h𝔞l hw
  exact eq_tsum_fcoeff_strip hr0 hdiff hper' hM (σ' := (|b.im| + r) / 2) (by linarith)
    (by positivity) (by linarith)

/-- **Item 1 at the points `(iy, θ)`, `|Im θ| < ρ₂/2`**: `∂_u 𝒟(iy, θ) = (1 + H) Ξ(y, b)` with
`b = 𝔟_y(0, θ)₂`, `|Im b| ≤ ρ₂/2 + ς/8` and `|H| ≤ 1/2`, `ρ₂ = ρ - 3ς`. -/
theorem partU_eq_Xi_TSol {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {ρ ς κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hκ1 : 1 ≤ κ₀) (hκa : κ₀ * h ≤ aSing) (hySlt : aSing - κ₀ * h < aSing - κ₂ * h)
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hAκ : 40 * AE ≤ κ₀) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hHBn : normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (aSing - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
        (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
          (embF HB) H1) k y = H1 k y)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    {y : ℝ} (hy : y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
      𝔞 β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 β) = β)
    (h𝔞an : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)))
    (h𝔞l : ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α)
    (hςρ : 4 * ς < ρ) (hβ : 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8)
    (hgb : ∀ α ∈ polyStrip ρ, ‖gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖
      ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h)
    {θ : ℂ} (hθ : |θ.im| < (ρ - 3 * ς) / 2) :
    ∃ b H : ℂ, |b.im| ≤ (ρ - 3 * ς) / 2 + ς / 8 ∧ ‖H‖ ≤ 1 / 2 ∧
      partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z) ((y : ℂ) * I, θ)
        = (1 + H) * (-((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b) := by
  have hκ0 : 0 < κ₀ := by linarith
  set yS := aSing - κ₀ * h with hySdef
  have hyS0 : 0 ≤ yS := by rw [hySdef]; linarith
  set r := ρ - 3 * ς with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set α : ℂ × ℂ := ((0 : ℂ), θ) with hαdef
  set G := gAngle h 0 (WnzFam h yS 0 (EBmode (TSol g h) z yS) HB 0 H1) y α with hGdef
  have hαρ : α ∈ polyStrip ρ := by
    refine ⟨?_, ?_⟩
    · change |(0 : ℂ).im| < ρ
      simp
      linarith
    · change |θ.im| < ρ
      linarith
  have hαρς : α ∈ polyStrip (ρ - ς) := by
    refine ⟨?_, ?_⟩
    · change |(0 : ℂ).im| < ρ - ς
      simp
      linarith
    · change |θ.im| < ρ - ς
      linarith
  -- `|g_y| ≤ ς/8`
  have hG : ‖G‖ ≤ ς / 8 := by
    have h1 := hgb α hαρ
    have hδ : κ₀ * h ≤ dlt aSing y := by
      unfold dlt
      have := abs_le.mpr ⟨hy.1, hy.2⟩
      linarith
    have hδpos : 0 < dlt aSing y := lt_of_lt_of_le (by positivity) hδ
    have e1 : h / dlt aSing y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ hδpos hκ0]
      linarith
    have hA0 : 0 ≤ AE := by
      have hw : ∀ y' ∈ Icc (-yS) yS, 0 ≤ (dlt aSing y' / h) ^ 1 :=
        fun y' hy' => (wpow_pos hh hκ0 hy').le
      exact (normRj_nonneg hyS0 hw hEB).trans hA
    calc ‖G‖ ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h := h1
      _ ≤ 18 * AE * (1 / κ₀) + 4 * aSing * h := by gcongr
      _ = 18 * AE / κ₀ + 4 * aSing * h := by ring
      _ ≤ ς / 8 := hβ
  have hG1 : G.1 = 0 := by simp [hGdef, gAngle]
  set b := θ - G.2 with hbdef
  have hβeq : α - G = ((0 : ℂ), b) := by
    ext
    · simp [hαdef, hG1]
    · simp [hαdef, hbdef]
  have hbim : |b.im| ≤ r / 2 + ς / 8 := by
    have h2 : |G.2.im| ≤ ‖G‖ := (Complex.abs_im_le_norm _).trans (norm_snd_le G)
    have e : b.im = θ.im - G.2.im := by simp [hbdef]
    rw [e]
    calc |θ.im - G.2.im| ≤ |θ.im| + |G.2.im| := abs_sub _ _
      _ ≤ r / 2 + ς / 8 := by linarith
  have hb : |b.im| < r := by linarith
  have hβ' : ((0 : ℂ), b) ∈ polyStrip r := ⟨by simpa using hr0, hb⟩
  have hbα : α - G ∈ polyStrip (ρ - 3 * ς) := by rw [hβeq]; exact hβ'
  have h1 := lemma_8_1_item1_core hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hρ hρσ hς hκ0 hκa hySlt
    hEB hA hAκ hHB hH1 hfixB hfix1 hy h𝔞l h𝔞an hαρς hbα
  rw [hβeq] at h1
  have hXd := hasDerivAt_X_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hySlt hρσ hς hy
    (fun β hβ'' => (h𝔞 β hβ'').1) h𝔞an hb
  have e1 : fderiv ℂ (fun β => DTSol g h z y (𝔞 β)) ((0 : ℂ), b)
      (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ))
        = ((1 / h : ℝ) : ℂ) * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b := by
    rw [hXd.deriv]
    have : (((0 : ℝ) : ℂ), ((1 / h : ℝ) : ℂ)) = ((1 / h : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_smul, smul_eq_mul]
  rw [e1] at h1
  -- `|H| ≤ 1/2`
  have hH : ‖evalF (embF HB + H1) y α‖ ≤ 1 / 2 := by
    have hev : evalF (embF HB + H1) y α = evalF (embF HB) y α := by
      unfold evalF
      congr 1
      funext m
      rw [Pi.add_apply, Pi.add_apply, hH10 m y hy, add_zero]
    rw [hev]
    have hHB0 := normRj_le_weighted hh hκ0 hκa hHB
    have hHB2 := finNorm_embF hyS0 hHB0.1
    have hn := (norm_evalF_le hHB2.1 hy (by linarith [hαρ.1] : |α.1.im| ≤ ρ)
      (by linarith [hαρ.2] : |α.2.im| ≤ ρ)).2
    rw [hHB2.2] at hn
    calc ‖evalF (embF HB) y α‖ ≤ normRj ρ aSing h 0 yS HB := hn
      _ ≤ (κ₀ ^ 1)⁻¹ * normRj ρ aSing h 1 yS HB := hHB0.2
      _ ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) := by gcongr
      _ ≤ 1 / 2 := by
          rw [pow_one, inv_mul_le_iff₀ hκ0]
          linarith
  refine ⟨b, evalF (embF HB + H1) y α, hbim, hH, ?_⟩
  rw [h1]
  ring

/-- `c_0(c F') = 0` for `F` holomorphic on a strip with `F(2π) = F(0)`. -/
theorem fcoeff_zero_const_mul_deriv {X : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hX : DifferentiableOn ℂ X {w : ℂ | |w.im| < r})
    (hper : X ((2 * π : ℝ) : ℂ) = X ((0 : ℝ) : ℂ)) (c : ℂ) :
    fcoeff (fun b => c * deriv X b) 0 = 0 := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {w : ℂ | |w.im| < r} := fun x => by simp [hr]
  rw [fcoeff_const_mul, fcoeff_deriv_of_periodic (fun x => ((hX.differentiableAt
    ((isOpen_imStrip r).mem_nhds (hreal x))).hasDerivAt).comp_ofReal)
    ((hX.deriv (isOpen_imStrip r)).continuousOn.comp_continuous continuous_ofReal hreal) hper 0]
  simp

/-- **Lemma 8.1, item 4, the bound of `E^u - E^s`, for given objects of Lemma 7.2** at one
point `y` of the segment: if `Ξ_k(y) = 0` unless `N ∣ k`, `k ≠ 0`, and the bound of item 3
holds with a constant `C`, then for `|Im θ| < ρ₂/2`, `ρ₂ = ρ - 3ς`,
`|E^u - E^s|(iy, θ) ≤ (3/8) C c₁(ρ₂/4 - ς/8) (δ²/h²) e^{N κ₀} e^{-N δ/h}`. -/
theorem lemma_8_1_item4_bound_core {R₀ σ ϱ₁ ϱ₂ κ₂ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₂ C_E h (TSol g h)) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ₂ : 0 < ϱ₂)
    (hCE : 0 ≤ C_E) (hh : 0 < h) (hκ₂h : 0 ≤ κ₂ * h) (hR₀ : 0 ≤ R₀) {z : ℂ} (hz : ‖z‖ ≤ R₀)
    {ρ ς κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hκ1 : 1 ≤ κ₀) (hκa : κ₀ * h ≤ aSing) (hySlt : aSing - κ₀ * h < aSing - κ₂ * h)
    (hEB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)))
    (hA : normRj ρ aSing h 1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) ≤ AE)
    (hAκ : 40 * AE ≤ κ₀) {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    (hHB : FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB)
    (hHBn : normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (aSing - κ₀ * h) H1)
    (hfixB : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
        - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y = HB k y)
    (hfix1 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      dUgOp ((0 : ℝ), 1 / h) (aSing - κ₀ * h)
        (rhsFull (aSing - κ₀ * h) (embF (EBmode (TSol g h) z (aSing - κ₀ * h))) 0
          (embF HB) H1) k y = H1 k y)
    (hH10 : ∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0)
    {y : ℝ} (hy : y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 β ∈ polyStrip (ρ - ς) ∧
      𝔞 β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 β) = β)
    (h𝔞an : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)))
    (h𝔞l : ∀ α ∈ polyStrip (ρ - ς),
      α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α) = α)
    (hper : ∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m : ℤ × ℤ, 𝔞 (β + angShift m) = 𝔞 β + angShift m)
    (hςρ : 4 * ς < ρ) (hβ : 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8)
    (hgb : ∀ α ∈ polyStrip ρ, ‖gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
        (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y α‖
      ≤ 18 * AE * (h / dlt aSing y) + 4 * aSing * h)
    {N : ℕ} (hN : 1 ≤ N) {C : ℝ}
    (hsupp : ∀ k, fcoeff (fun b => -((1 / h : ℝ) : ℂ)
        * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b) k ≠ 0 → (N : ℤ) ∣ k ∧ k ≠ 0)
    (hΞ3 : ∀ k : ℤ, ‖fcoeff (fun b => -((1 / h : ℝ) : ℂ)
        * deriv (fun b' => DTSol g h z y (𝔞 (0, b'))) b) k‖
      ≤ C / h ^ 2 * Real.exp (-(3 / 4 * (ρ - 3 * ς) * |(k : ℝ)|))
        * Real.exp (-((|(k : ℝ)| * (aSing - κ₀ * h) - k * y) / h)))
    {θ : ℂ} (hθ : |θ.im| < (ρ - 3 * ς) / 2) :
    ‖Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖
      ≤ 3 / 8 * C * cConst1 ((ρ - 3 * ς) / 4 - ς / 8) * (dlt aSing y ^ 2 / h ^ 2)
        * Real.exp (N * κ₀) * Real.exp (-(N * dlt aSing y / h)) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hz1 : ‖z‖ < R₀ + 1 := by linarith
  have hr0 : 0 < ρ - 3 * ς := by linarith
  obtain ⟨b, H, hbim, hH, hpe⟩ := partU_eq_Xi_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hρ hρσ hς
    hκ1 hκa hySlt hEB hA hAκ hHB hHBn hH1 hfixB hfix1 hH10 hy h𝔞 h𝔞an h𝔞l hςρ hβ hgb hθ
  have hb : |b.im| < ρ - 3 * ς := by linarith
  have hser := Xi_fourier_TSol hT hσ hϱ₁ hϱ₂ hCE hh hκ₂h hR₀ hz hρ hρσ hς hκ1 hκa hySlt hEB hA
    hAκ hHB hHBn hH1 hfixB hfix1 hH10 hy h𝔞 h𝔞an h𝔞l hper hb
  have hyabs : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
  obtain ⟨hsum, hsle⟩ := item4_sum_le hN hh (m := ς / 8) (r := (ρ - 3 * ς) / 2 + ς / 8)
    (by linarith) le_rfl hyabs hsupp hΞ3
  have hXi := norm_le_of_fourier hser hbim hsum
  have hP : ‖partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      ((y : ℂ) * I, θ)‖ ≤ 3 / 2 * (C / h ^ 2 * cConst1 ((ρ - 3 * ς) / 4 - ς / 8)
        * Real.exp (N * κ₀) * Real.exp (-(N * (aSing - |y|) / h))) := by
    rw [hpe, norm_mul]
    have h1 : ‖1 + H‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    exact mul_le_mul h1 (hXi.trans hsle) (norm_nonneg _) (by norm_num)
  have hya : |y| < aSing := by linarith [abs_nonneg y, hκa]
  have hy' : |y| < aSing - κ₂ * h := lt_of_le_of_lt hyabs hySlt
  have hθσ : θ ∈ strip σ := by
    change |θ.im| < σ
    linarith
  have e : -((y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I := by push_cast; ring
  have hu' : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₂ h := by
    rw [e]
    exact seg_mem_D hϱ₂ (by rwa [abs_neg])
  have hD := partU_D_eq_of_sol hT hϱ₁.le hκ₂h hz1 (seg_mem_D hϱ₂ hy') hu' hθσ
  have hD' : partU (fun p : ℂ × ℂ => TSol g h p.1 p.2 z + TSol g h (-p.1) (-p.2) z)
      ((y : ℂ) * I, θ) = psi0 (I * y) ^ 2
        * (Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z) := by
    rw [hD, mul_comm I (y : ℂ)]
  have hfin := lemma_8_1_item4_final hya hD' hP
  have hdU : dltU (I * y) = dlt aSing y := by simp [dltU, dlt]
  rw [hdU] at hfin
  calc ‖Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖
      ≤ 3 / 2 * (C / h ^ 2 * cConst1 ((ρ - 3 * ς) / 4 - ς / 8) * Real.exp (N * κ₀)
          * Real.exp (-(N * (aSing - |y|) / h))) * dlt aSing y ^ 2 / 4 := hfin
    _ = 3 / 8 * C * cConst1 ((ρ - 3 * ς) / 4 - ς / 8) * (dlt aSing y ^ 2 / h ^ 2)
          * Real.exp (N * κ₀) * Real.exp (-(N * dlt aSing y / h)) := by
        unfold dlt
        ring

/-- **Lemma 8.1, item 4, for the solution of (E1)** (one angle, `ν = 0`): for a profile `g` of
period `2π/N` there are `κ_S`, `h₁ > 0` and `C₇ ≥ 0` such that for `κ₀ ≥ κ_S`, `0 < h < h₁`
(with the conditions of Lemma 7.2) and `|z| ≤ R₀`, the objects `H_B`, `H₁ = 0`, `𝔞_y` of
Lemma 7.2 for `E = ½ (E^u + E^s)` on the segment satisfy: the Fourier coefficients `Ξ_k(y)` of
`Ξ(y, ·) = -h⁻¹ ∂_β 𝒟(iy, 𝔞_y(0, ·))` vanish unless `N ∣ k`, and for `|y| < y_*`,
`|Im θ| < ρ₂/2`, `ρ₂ = ρ - 3ς`,
`|E^u - E^s|(iy, θ) ≤ C₇ (δ(y)²/h²) e^{N(κ₀ + 1)} e^{-N δ(y)/h}`, `E^s(u, θ) = E^u(-u, -θ)`. -/
theorem lemma_8_1_item4_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {N : ℕ} (hN : 0 < N) (hgN : g.PeriodN N)
    {σ ϱ₁ ϱ₂ : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {ρ ς : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) :
    ∃ κS h₁ AE C₇ : ℝ, 0 < h₁ ∧ 0 ≤ AE ∧ 0 ≤ C₇ ∧ ∀ κ₀ : ℝ, κS ≤ κ₀ → ∀ h : ℝ, 0 < h →
      h < h₁ → h ≤ 1 / 4 → κ₀ * h ≤ aSing → 18 * AE / κ₀ + 4 * aSing * h ≤ ς / 8 →
      ∀ z : ℂ, ‖z‖ ≤ R₀ →
        ∃ HB : ℤ → ℝ → ℂ, ∃ H1 : ℤ × ℤ → ℝ → ℂ, ∃ 𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ,
          FinNormj ρ aSing h 1 (aSing - κ₀ * h) HB ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            dUgOp1 h (aSing - κ₀ * h) (-(EBmode (TSol g h) z (aSing - κ₀ * h))
              - convF1 (aSing - κ₀ * h) (EBmode (TSol g h) z (aSing - κ₀ * h)) HB) k y
              = HB k y) ∧
          normRj ρ aSing h 1 (aSing - κ₀ * h) HB ≤ 20 * AE ∧
          (∀ k, ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), H1 k y = 0) ∧
          (∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
            𝔞 y β ∈ polyStrip (ρ - ς) ∧
            𝔞 y β - gAngle h 0 (WnzFam h (aSing - κ₀ * h) 0
              (EBmode (TSol g h) z (aSing - κ₀ * h)) HB 0 H1) y (𝔞 y β) = β) ∧
          (∀ k : ℤ, ¬ (N : ℤ) ∣ k → ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
            fcoeff (fun b => -((1 / h : ℝ) : ℂ)
              * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k = 0) ∧
          ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ,
            |θ.im| < (ρ - 3 * ς) / 2 →
            ‖Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖
              ≤ C₇ * (dlt aSing y ^ 2 / h ^ 2) * Real.exp (N * (κ₀ + 1))
                * Real.exp (-(N * dlt aSing y / h)) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hr0 : 0 < ρ - 3 * ς := by linarith
  obtain ⟨κS₁, h₁, AE, hh₁, hAE, hmain⟩ :=
    lemma_8_1_item2_TSol hR₀ hg hσ hϱ₁ hϱ hρ hρσ hς (by linarith : 3 * ς < ρ)
  obtain ⟨κ₂, h₂, C_E, hκ₂1, hh₂, hCE, -, hsol⟩ := E1_exists hR₀ hg hσ hϱ₁ hϱ
  have hϱ₂ : 0 < ϱ₂ := by linarith
  set A0 := (C_E * R₀ / aSing ^ 3) ^ 2 / 2 with hA0
  have hc1 : 0 ≤ cConst1 ((ρ - 3 * ς) / 4 - ς / 8) :=
    tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨max (max κS₁ (κ₂ + 1)) (max (max 2 (40 * AE)) (8 * (A0 + 20 * AE ^ 2) / (ρ - 3 * ς))),
    min h₁ h₂, AE, 3 / 8 * (16 * C_E * R₀ / aSing ^ 3) * cConst1 ((ρ - 3 * ς) / 4 - ς / 8),
    lt_min hh₁ hh₂, hAE, by positivity, ?_⟩
  intro κ₀ hκ₀ h hh hlt hh4 hκa hβ z hz
  have hκA := (le_max_left _ _).trans hκ₀
  have hκB := (le_max_right _ _).trans hκ₀
  have hκ1 : κS₁ ≤ κ₀ := (le_max_left _ _).trans hκA
  have hκ2 : κ₂ + 1 ≤ κ₀ := (le_max_right _ _).trans hκA
  have hκ3 : 2 ≤ κ₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκB
  have hκ4 : 40 * AE ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκB
  have hκ5 : 8 * (A0 + 20 * AE ^ 2) / (ρ - 3 * ς) ≤ κ₀ := (le_max_right _ _).trans hκB
  have hκW : 8 * (A0 + 20 * AE ^ 2) ≤ (ρ - 3 * ς) * κ₀ := by
    rw [div_le_iff₀ hr0] at hκ5
    linarith
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : h < h₂ := hlt.trans_le (min_le_right _ _)
  have hT := hsol h hh hlt₂
  have hκ₂h : 0 ≤ κ₂ * h := mul_nonneg (by linarith) hh.le
  have hySlt : aSing - κ₀ * h < aSing - κ₂ * h := by nlinarith
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  obtain ⟨hEB, hA, HB, H1, hHB, hfixB, hbB, hH1, hfix1, hH10, hgb, 𝔞, h𝔞, h𝔞an, h𝔞l, -, hper, -,
    -, hXk⟩ := hmain κ₀ hκ1 h hh hlt₁ hh4 hκa hβ z hz
  have hmean : ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖EBmode (TSol g h) z (aSing - κ₀ * h) 0 v‖ ≤ A0 * (h / dlt aSing v) ^ 2 :=
    fun v hv => norm_EBmode_zero_le hg hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hySlt hv
  -- item 3
  have h3 := lemma_8_1_item3_core hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hρ hρσ hς
    (by linarith : 3 * ς < ρ) (by linarith : 1 ≤ κ₀) hκa hySlt hEB hA hκ4 (by positivity) hmean
    hκW hHB hbB hH1 hfixB hfix1 hH10 h𝔞 h𝔞an h𝔞l hper (fun k y hy => (hXk k y hy).2)
  -- `H_{B,k} = 0` and `Ξ_k = 0` unless `N ∣ k`
  have hHBz := HB_eq_zero_of_period hρ hh hκ3 hκa hEB hA (by linarith) hHB hfixB
    (fun k hk y => EBmode_eq_zero hN hgN h z (aSing - κ₀ * h) hk y)
  have hz0 : ∀ k : ℤ, ¬ (N : ℤ) ∣ k → ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      fcoeff (fun b => -((1 / h : ℝ) : ℂ)
        * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k = 0 :=
    fun k hk y hy => Xi_fcoeff_eq_zero_core hN hgN hyS0 hr0 hHBz hH10 h𝔞 h𝔞l hper
      (Ioo_subset_Icc_self hy) hk
  refine ⟨HB, H1, 𝔞, hHB, hfixB, hbB, hH10, h𝔞, hz0, fun y hy θ hθ => ?_⟩
  have hyI := Ioo_subset_Icc_self hy
  -- `Ξ_0 = 0`
  have hsupp : ∀ k, fcoeff (fun b => -((1 / h : ℝ) : ℂ)
      * deriv (fun b' => DTSol g h z y (𝔞 y (0, b'))) b) k ≠ 0 → (N : ℤ) ∣ k ∧ k ≠ 0 := by
    intro k hk
    refine ⟨by_contra fun h' => hk (hz0 k h' y hy), ?_⟩
    rintro rfl
    apply hk
    have hmem : ∀ w : ℂ, |w.im| < ρ - 3 * ς → ((0 : ℂ), w) ∈ polyStrip (ρ - 3 * ς) :=
      fun w hw => ⟨by simpa using hr0, hw⟩
    have hdiffX : DifferentiableOn ℂ (fun b' => DTSol g h z y (𝔞 y (0, b')))
        {w : ℂ | |w.im| < ρ - 3 * ς} :=
      fun w hw => (hasDerivAt_X_TSol hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hySlt hρσ hς hyI
        (fun β hβ' => (h𝔞 y hyI β hβ').1) (h𝔞an y hyI) hw).differentiableAt.differentiableWithinAt
    have hX2 : DTSol g h z y (𝔞 y (0, ((2 * π : ℝ) : ℂ)))
        = DTSol g h z y (𝔞 y (0, ((0 : ℝ) : ℂ))) := by
      have h1 := hper y hyI _ (hmem 0 (by simpa using hr0)) (0, 1)
      have e : ((0 : ℂ), (0 : ℂ)) + angShift (0, 1) = ((0 : ℂ), ((2 * π : ℝ) : ℂ)) := by
        ext <;> simp [angShift]
      rw [e] at h1
      simp only [Complex.ofReal_zero]
      rw [h1]
      have e2 : 𝔞 y ((0 : ℂ), (0 : ℂ)) + angShift (0, 1)
          = ((𝔞 y ((0 : ℂ), (0 : ℂ))).1, (𝔞 y ((0 : ℂ), (0 : ℂ))).2 + 2 * π) := by
        ext <;> simp [angShift]
      rw [e2, DTSol_add_two_pi]
    exact fcoeff_zero_const_mul_deriv hr0 hdiffX hX2 _
  have hb := lemma_8_1_item4_bound_core hT hσ hϱ₁ hϱ₂ hCE.le hh hκ₂h hR₀.le hz hρ hρσ hς
    (by linarith : 1 ≤ κ₀) hκa hySlt hEB hA hκ4 hHB hbB hH1 hfixB hfix1 hH10 hyI (h𝔞 y hyI)
    (h𝔞an y hyI) (h𝔞l y hyI) (hper y hyI) hςρ hβ (hgb y hyI) hN hsupp
    (fun k => h3 k y hy) hθ
  calc ‖Eu (TSol g h) ((y : ℂ) * I) θ z - Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z‖
      ≤ 3 / 8 * (16 * C_E * R₀ / aSing ^ 3) * cConst1 ((ρ - 3 * ς) / 4 - ς / 8)
          * (dlt aSing y ^ 2 / h ^ 2) * Real.exp (N * κ₀) * Real.exp (-(N * dlt aSing y / h)) :=
        hb
    _ ≤ 3 / 8 * (16 * C_E * R₀ / aSing ^ 3) * cConst1 ((ρ - 3 * ς) / 4 - ς / 8)
          * (dlt aSing y ^ 2 / h ^ 2) * Real.exp (N * (κ₀ + 1))
          * Real.exp (-(N * dlt aSing y / h)) := by
        gcongr
        linarith

end Separatrix.Dynamics
