module

public import Separatrix.Dynamics.SharpParity
public import Separatrix.Dynamics.SharpEntries

/-!
# The transport of the odd harmonics

An addition to the paper. Let the background have the period `π` in `θ`. The function
`Y(y, β) = X(y, β) - X(y, Sβ)`, `S(β₁, β₂) = (β₁, β₂ + π)`, of the straightened angles satisfies
the same transport equation as `X`, contains twice the odd harmonics of `X` and is
`O(B₁ + B ε_E)`, where `B₁` bounds the weak part of `𝒟`. Hence the odd harmonics of `X(0, ·)` are at
most `C (B₁ + B ε_E) e^{-a/h}`, and the even ones are `O(B e^{-2a/h})`.

* `fcoeff_add_pi`: the Fourier coefficients of a shifted function.
* `norm_sub_fcoeff_zero_le_parity`, `hessM_entries_parity`: the entries of the Hessian matrix.
* `fcoeff_slow_bound_shPi`, `straight_parity_bound`: the transport and the bound of `Y`.
* `entries_of_transport_parity`: **the bound of the determinant** (the proof follows
  `det_of_transport`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Laplace
open scoped Real

/-- `c_n(F(· + π)) = (-1)^n c_n(F)` for a `2π`-periodic function. -/
theorem fcoeff_add_pi {F : ℂ → ℂ} (hper : ∀ x : ℝ, F ((x : ℂ) + 2 * π) = F x) (n : ℤ) :
    fcoeff (fun w => F (w + π)) n = (-1) ^ n * fcoeff F n := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun x : ℝ => F x * cexp (-(I * n * x)) := ⟨_, rfl⟩
  have hGp : Function.Periodic G (2 * π) := fun x => by
    rw [hG]
    simp only
    have h1 := hper x
    push_cast
    rw [h1]
    have h2 : cexp (-(I * n * ((x : ℂ) + 2 * π))) = cexp (-(I * n * x)) := by
      rw [show -(I * n * ((x : ℂ) + 2 * π)) = -(I * n * x) + (-n : ℤ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2]
  have h1 : ∀ x : ℝ, F ((x : ℂ) + π) * cexp (-(I * n * x)) = (-1) ^ n * G (x + π) := fun x => by
    rw [hG]
    simp only
    have h2 : cexp (-(I * n * ((x + π : ℝ) : ℂ))) * (-1) ^ n = cexp (-(I * n * x)) := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← h2]
    push_cast
    ring
  unfold fcoeff
  have h2 : ∫ x : ℝ in (0)..(2 * π), F ((x : ℂ) + π) * cexp (-(I * n * x))
      = (-1) ^ n * ∫ x : ℝ in (0)..(2 * π), G x := by
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (f := G)]
    have h3 := hGp.intervalIntegral_add_eq π 0
    rw [zero_add] at h3
    rw [zero_add, add_comm (2 * π) π, h3]
  rw [h2, hG]
  ring

/-- **The non-constant part of the Fourier series with parity**: if `|c_n(F)| ≤ B₁ e^{-|n|L}` for
odd `n` and `|c_n(F)| ≤ B e^{-|n|L}` for all `n`, `L ≥ σ' + 1`, then for `|Im θ| < σ'`
`|F(θ) - c_0(F)| ≤ Σ_n e^{-|n|} (B₁ E + B E²)`, `E = e^{-(L - σ' - 1)}`. -/
theorem norm_sub_fcoeff_zero_le_parity {F : ℂ → ℂ} {σ M B B₁ L σ' : ℝ} (hσ : 0 < σ)
    (hF : DifferentiableOn ℂ F {w : ℂ | |w.im| < σ})
    (hper : ∀ w : ℂ, |w.im| < σ → F (w + 2 * π) = F w)
    (hM : ∀ w : ℂ, |w.im| < σ → ‖F w‖ ≤ M) (hσ' : σ' < σ) (hσ'0 : 0 < σ') (hB : 0 ≤ B)
    (hB₁ : 0 ≤ B₁)
    (hb : ∀ n : ℤ, ‖fcoeff F n‖ ≤ B * Real.exp (-(|(n : ℝ)| * L)))
    (hb₁ : ∀ n : ℤ, Odd n → ‖fcoeff F n‖ ≤ B₁ * Real.exp (-(|(n : ℝ)| * L))) (hL : σ' + 1 ≤ L)
    {θ : ℂ} (hθ : |θ.im| < σ') :
    ‖F θ - fcoeff F 0‖ ≤ sumExpInt * (B₁ * Real.exp (-(L - σ' - 1))
      + B * Real.exp (-(L - σ' - 1)) ^ 2) := by
  have hE : ∀ n : ℤ, ‖cexp (n * θ * I)‖ ≤ Real.exp (|(n : ℝ)| * σ') := fun n =>
    norm_cexp_mode_le hθ
  have hs1 := summable_exp_abs_int (r := 1) one_pos
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = B₁ * Real.exp (-(L - σ' - 1))
      + B * Real.exp (-(L - σ' - 1)) ^ 2 := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  have hterm : ∀ n : ℤ, ∀ C : ℝ, 0 ≤ C → ‖fcoeff F n‖ ≤ C * Real.exp (-(|(n : ℝ)| * L)) →
      ‖fcoeff F n * cexp (n * θ * I)‖ ≤ C * Real.exp (-(|(n : ℝ)| * (L - σ'))) :=
    fun n C hC h1 => by
    rw [norm_mul]
    calc ‖fcoeff F n‖ * ‖cexp (n * θ * I)‖
        ≤ (C * Real.exp (-(|(n : ℝ)| * L))) * Real.exp (|(n : ℝ)| * σ') :=
          mul_le_mul h1 (hE n) (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-(|(n : ℝ)| * (L - σ'))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hsum : Summable fun n : ℤ => fcoeff F n * cexp (n * θ * I) := by
    refine Summable.of_norm_bounded (hs1.mul_left B) fun n => (hterm n B hB (hb n)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ L - σ') (abs_nonneg (n : ℝ))
    linarith
  have h1 := eq_tsum_fcoeff_strip hσ hF hper hM hσ' hσ'0 hθ
  have h2 := hsum.hasSum.sub (hasSum_ite_eq (0 : ℤ) (fcoeff F 0))
  rw [← h1] at h2
  rw [← h2.tsum_eq, ← hM₀]
  have h3 : HasSum (fun n : ℤ => M₀ * Real.exp (-(1 * |(n : ℝ)|))) (M₀ * sumExpInt) :=
    hs1.hasSum.mul_left _
  refine (tsum_of_norm_bounded h3 fun n => ?_).trans (le_of_eq (by ring))
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, ite_true, sub_self, norm_zero]
    positivity
  · simp only [hn, ite_false, sub_zero]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h4 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast h4
    rcases Int.even_or_odd n with he | ho
    · have hn2 : (2 : ℝ) ≤ |(n : ℝ)| := by
        obtain ⟨m, hm⟩ := he
        have h4 : (2 : ℤ) ≤ |n| := by
          have h5 : m ≠ 0 := by
            intro h6
            rw [h6] at hm
            exact hn (by simpa using hm)
          have h6 := Int.one_le_abs h5
          rw [hm, show m + m = 2 * m by ring, abs_mul, abs_two]
          linarith
        exact_mod_cast h4
      refine (hterm n B hB (hb n)).trans ?_
      calc B * Real.exp (-(|(n : ℝ)| * (L - σ')))
          ≤ B * (Real.exp (-(L - σ' - 1)) ^ 2 * Real.exp (-(1 * |(n : ℝ)|))) := by
            refine mul_le_mul_of_nonneg_left ?_ hB
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            push_cast
            nlinarith
        _ = B * Real.exp (-(L - σ' - 1)) ^ 2 * Real.exp (-(1 * |(n : ℝ)|)) := by ring
        _ ≤ M₀ * Real.exp (-(1 * |(n : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [hM₀]
            exact le_add_of_nonneg_left (by positivity)
    · refine (hterm n B₁ hB₁ (hb₁ n ho)).trans ?_
      calc B₁ * Real.exp (-(|(n : ℝ)| * (L - σ')))
          ≤ B₁ * (Real.exp (-(L - σ' - 1)) * Real.exp (-(1 * |(n : ℝ)|))) := by
            refine mul_le_mul_of_nonneg_left ?_ hB₁
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith
        _ = B₁ * Real.exp (-(L - σ' - 1)) * Real.exp (-(1 * |(n : ℝ)|)) := by ring
        _ ≤ M₀ * Real.exp (-(1 * |(n : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [hM₀]
            exact le_add_of_nonneg_right (by positivity)

/-- **The entries of the Hessian matrix with parity**: as `hessM_entries_le`, but the Fourier
coefficients of `X₀(β₁, ·) - X₀(β₁, · + π)` have the smaller bound `B₂ e^{|n|} e^{-|n|L}`. The
entries with a derivative in the fast angle are at most
`C(r) (B₂ + B e^{2 + r/2} e^{-L}) e^{-L}`. -/
theorem hessM_entries_parity {X₀ : ℂ × ℂ → ℂ} {r B B₂ L : ℝ} (hr : 0 < r)
    (hX : AnalyticOnNhd ℂ X₀ (polyStrip r)) (hB : ∀ β ∈ polyStrip r, ‖X₀ β‖ ≤ B)
    (hper : ∀ β ∈ polyStrip r, X₀ (β.1, β.2 + 2 * π) = X₀ β) (hL : r / 2 + 2 ≤ L)
    (hc : ∀ β₁ : ℂ, |β₁.im| < r / 2 → ∀ n : ℤ, ‖fcoeff (fun b => X₀ (β₁, b)) n‖
      ≤ B * Real.exp |(n : ℝ)| * Real.exp (-(|(n : ℝ)| * L)))
    (hcY : ∀ β₁ : ℂ, |β₁.im| < r / 2 → ∀ n : ℤ,
      ‖fcoeff (fun b => X₀ (β₁, b) - X₀ (shPi (β₁, b))) n‖
        ≤ B₂ * Real.exp |(n : ℝ)| * Real.exp (-(|(n : ℝ)| * L))) (hB₂ : 0 ≤ B₂) {β : ℂ × ℂ}
    (hβ : β ∈ polyStrip (r / 8)) :
    ‖hessM X₀ β 0 1‖
        ≤ cEnt r * (B₂ + B * Real.exp (2 + r / 2) * Real.exp (-L)) * Real.exp (-L) ∧
      ‖hessM X₀ β 1 0‖
        ≤ cEnt r * (B₂ + B * Real.exp (2 + r / 2) * Real.exp (-L)) * Real.exp (-L) ∧
      ‖hessM X₀ β 1 1‖
        ≤ cEnt r * (B₂ + B * Real.exp (2 + r / 2) * Real.exp (-L)) * Real.exp (-L) := by
  have h0r : (0 : ℂ × ℂ) ∈ polyStrip r := ⟨by simpa using hr, by simpa using hr⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0r)
  have hK := sumExpInt_nonneg
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 + r / 2) * Real.exp (-L) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = sumExpInt * (B₂ * E + B * E ^ 2) := ⟨_, rfl⟩
  -- `|∂₂X₀| ≤ 8M/r` on `𝕋²_{r/4}`
  have hP : ∀ α ∈ polyStrip (r / 4), ‖dir2 (0, 1) X₀ α‖ ≤ M / (r / 4 / 2) := by
    intro α hα
    have hαr : α ∈ polyStrip r := polyStrip_mono (by linarith) hα
    have hd := (hX α hαr).differentiableAt
    have hhol : DifferentiableOn ℂ (fun b => X₀ (α.1, b)) {w : ℂ | |w.im| < r} := fun b hb =>
      (hasDerivAt_dir2_snd (hX (α.1, b) ⟨hαr.1, hb⟩).differentiableAt).differentiableAt
        |>.differentiableWithinAt
    have h1 : |α.1.im| < r / 2 := by
      have := hα.1
      linarith
    have hperb : ∀ w : ℂ, |w.im| < r → X₀ (α.1, w + 2 * π) = X₀ (α.1, w) := fun w hw =>
      hper (α.1, w) ⟨hαr.1, hw⟩
    have hreal : ∀ x : ℝ, |((x : ℂ)).im| < r := fun x => by simpa using hr
    -- the odd coefficients
    have hodd : ∀ n : ℤ, Odd n → ‖fcoeff (fun b => X₀ (α.1, b)) n‖
        ≤ B₂ * Real.exp (-(|(n : ℝ)| * (L - 1))) := by
      intro n hn
      have h2 := hcY α.1 h1 n
      have hcr : Continuous fun x : ℝ => X₀ (α.1, (x : ℂ)) :=
        continuous_iff_continuousAt.mpr fun x =>
          ((hhol.differentiableAt ((isOpen_imStrip r).mem_nhds (hreal x))).continuousAt).comp
            Complex.continuous_ofReal.continuousAt
      have hcr' : Continuous fun x : ℝ => X₀ (α.1, (x : ℂ) + π) := by
        have h3 := hcr.comp (continuous_add_const π)
        refine h3.congr fun x => ?_
        simp
      have h3 : fcoeff (fun b => X₀ (α.1, b) - X₀ (shPi (α.1, b))) n
          = 2 * fcoeff (fun b => X₀ (α.1, b)) n := by
        have h4 := fcoeff_add (F := fun b => X₀ (α.1, b)) (G := fun b => (-1) * X₀ (α.1, b + π))
          hcr (hcr'.const_mul _) n
        have h5 := fcoeff_const_mul (-1) (fun b => X₀ (α.1, b + π)) n
        have h6 := fcoeff_add_pi (F := fun b => X₀ (α.1, b)) (fun x => hperb x (hreal x)) n
        have h7 : (fun b => X₀ (α.1, b) - X₀ (shPi (α.1, b)))
            = fun w => X₀ (α.1, w) + (-1) * X₀ (α.1, w + π) := by
          funext b
          unfold shPi
          ring
        rw [h7, h4, h5, h6, hn.neg_one_zpow]
        ring
      rw [h3, norm_mul, Complex.norm_ofNat] at h2
      have h4 : B₂ * Real.exp |(n : ℝ)| * Real.exp (-(|(n : ℝ)| * L))
          = B₂ * Real.exp (-(|(n : ℝ)| * (L - 1))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [h4] at h2
      have := norm_nonneg (fcoeff (fun b => X₀ (α.1, b)) n)
      linarith
    have hsm : ∀ b : ℂ, |b.im| < r / 2 →
        ‖X₀ (α.1, b) - fcoeff (fun b => X₀ (α.1, b)) 0‖ ≤ M := by
      intro b hb
      have h2 := norm_sub_fcoeff_zero_le_parity (F := fun b => X₀ (α.1, b)) (L := L - 1) (B := B)
        (B₁ := B₂) hr hhol hperb (fun w hw => hB (α.1, w) ⟨hαr.1, hw⟩)
        (by linarith : r / 2 < r) (by positivity) hB0 hB₂ (fun n => by
          refine (hc α.1 h1 n).trans (le_of_eq ?_)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring) hodd (by linarith) hb
      refine h2.trans (le_of_eq ?_)
      have e : Real.exp (-(L - 1 - r / 2 - 1)) = E := by
        rw [hE, ← Real.exp_add]
        congr 1
        ring
      rw [hM, e]
    rw [← (hasDerivAt_dir2_snd (f := X₀) (x := α.1) (θ := α.2) hd).deriv]
    have h3 : deriv (fun b => X₀ (α.1, b)) α.2
        = deriv (fun b => X₀ (α.1, b) - fcoeff (fun b => X₀ (α.1, b)) 0) α.2 := by
      rw [deriv_sub_const]
    rw [h3]
    refine norm_deriv_le_strip (ρ := r / 2) (by positivity) ?_ hsm (by
      have := hα.2
      linarith)
    exact (hhol.mono fun w hw =>
      lt_of_lt_of_le (show |w.im| < r / 2 from hw) (by linarith)).sub_const _
  -- the entries of the Hessian matrix
  have hβ4 : β ∈ polyStrip (r / 4 - r / 8) := polyStrip_mono (by linarith) hβ
  have hβr : β ∈ polyStrip r := polyStrip_mono (by linarith) hβ
  have hX2 : AnalyticOnNhd ℂ (dir2 (0, 1) X₀) (polyStrip (r / 4)) := fun α hα =>
    analyticAt_dir2 (hX α (polyStrip_mono (by linarith) hα)) _
  obtain ⟨h01, h11⟩ := norm_dir2_le (by positivity : 0 < r / 8) hX2 hP hβ4
  have e0 : e2 0 = (1, 0) := rfl
  have e1 : e2 1 = (0, 1) := rfl
  have hA := hX β hβr
  have e3 : M / (r / 4 / 2) / (r / 8 / 2)
      = cEnt r * (B₂ + B * Real.exp (2 + r / 2) * Real.exp (-L)) * Real.exp (-L) := by
    rw [hM, hE]
    unfold cEnt
    field_simp
    ring
  rw [e3] at h01 h11
  rw [hessM_eq_dir2 hA, hessM_eq_dir2 hA, hessM_eq_dir2 hA, e0, e1, dir2_comm hA (0, 1) (1, 0)]
  exact ⟨h01, h01, h11⟩

/-- **The transport of the odd harmonics**: as `fcoeff_slow_bound`, for the difference
`X(y, β) - X(y, Sβ)` with its own bound `B₂`. -/
theorem fcoeff_slow_bound_shPi {X : ℝ → ℂ × ℂ → ℂ} {H₀ W₀ : ℝ → ℂ} {r yS h ν B₂ MH : ℝ}
    (hr : 0 < r) (hyS : 0 < yS) (hh : 0 < h)
    (hYB : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, ‖X y β - X y (shPi β)‖ ≤ B₂)
    (hper : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, X y (β.1, β.2 + 2 * π) = X y β)
    (hpde : ∀ y ∈ Ioo (-yS) yS, ∀ β ∈ polyStrip r, ∃ Xy : ℂ, ∃ DX : ℂ × ℂ →L[ℂ] ℂ,
      HasDerivAt (fun y' => X y' β) Xy y ∧ HasFDerivAt (X y) DX β ∧
        -I * Xy + (1 + H₀ y) * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0)
    (hW0 : W₀ 0 = 0) (hWd : ∀ y ∈ Ioo (-yS) yS, HasDerivAt W₀ (I * H₀ y) y)
    (hWb : ∀ y ∈ Ioo (-yS) yS, ‖W₀ y‖ ≤ h) (hHb : ∀ y ∈ Ioo (-yS) yS, ‖H₀ y‖ ≤ MH)
    (hν : |ν| * (yS + h) ≤ r / 2) {β₁ : ℂ} (hβ₁ : |β₁.im| < r / 2) (n : ℤ) :
    ‖fcoeff (fun b => X 0 (β₁, b) - X 0 (shPi (β₁, b))) n‖
      ≤ B₂ * Real.exp |(n : ℝ)| * Real.exp (-(|(n : ℝ)| * yS / h)) := by
  refine fcoeff_slow_bound (X := fun y β => X y β - X y (shPi β)) (H₀ := H₀) (W₀ := W₀) hr hyS hh
    hYB (fun y hy β hβ => ?_) (fun y hy β hβ => ?_) hW0 hWd hWb hHb hν hβ₁ n
  · have e1 : shPi (β.1, β.2 + 2 * π) = ((shPi β).1, (shPi β).2 + 2 * π) := by
      ext
      · rfl
      · simp only [shPi]
        ring
    rw [e1]
    exact congrArg₂ (· - ·) (hper y hy β hβ) (hper y hy _ (shPi_mem hβ))
  · obtain ⟨Xy, DX, h1, h2, h3⟩ := hpde y hy β hβ
    obtain ⟨Xy', DX', h1', h2', h3'⟩ := hpde y hy (shPi β) (shPi_mem hβ)
    have h4 : HasFDerivAt (fun β : ℂ × ℂ => shPi β) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) β := by
      have h5 : (fun β : ℂ × ℂ => shPi β) = fun β => β + (0, (π : ℂ)) := funext shPi_eq
      rw [h5]
      exact (hasFDerivAt_id β).add_const _
    have h6 : HasFDerivAt (fun β' => X y (shPi β')) DX' β := by
      have h7 := HasFDerivAt.comp β (g := X y) h2' h4
      rwa [ContinuousLinearMap.comp_id] at h7
    refine ⟨Xy - Xy', DX - DX', h1.sub h1', h2.sub h6, ?_⟩
    rw [sub_apply]
    linear_combination h3 - h3'

/-- The family of the modes of `W - W₀` in Lemma 7.2 has a finite norm. -/
theorem finNorm_wnzFam {ρ a h κ₀ : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a)
    (ν : ℝ) {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hE1 : FinNorm ρ (a - κ₀ * h) E1)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hH1 : FinNorm ρ (a - κ₀ * h) H1) :
    FinNorm ρ (a - κ₀ * h) (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hHB0 := normRj_le_weighted hh hκ hyS hHB
  have hrBc := FinNormj.sub hyS0 hw (FinNormj.neg hEB).1
    (prod_weighted hρ hh hκ hyS hEB hHB0.1).1
  have hrBe := (finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hrBc).1).1
  have hEB2 := finNorm_embF hyS0 (normRj_le_weighted hh hκ hyS hEB).1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  have hrFc : FinNorm ρ (a - κ₀ * h) (rhsFull (a - κ₀ * h) (embF EB) E1 (embF HB) H1) := by
    obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS0
    have hB' := (FinNorm.add hyS0 (FinNorm.add hyS0 hone hHB2.1).1 hH1).1
    exact FinNorm.sub hyS0 (FinNorm.neg (lemma_7_1_prod hρ hyS0 hEB2.1 hH1).1).1
      (lemma_7_1_prod hρ hyS0 hE1 hB').1
  exact (gOp2_nz_facts hyS0 (ν, 1 / h) hrBe hrFc (wnzFam_eq h (a - κ₀ * h) ν EB HB E1 H1)).1

/-- **The bound of `Y(y, β) = 𝒟(y, 𝔞_y(β)) - 𝒟(y, 𝔞_y(Sβ))`** for the change of angles of
Lemma 7.2, if `𝒟 = 𝒟_B + O(B₁)`, `|𝒟_B| ≤ B` and `𝒟_B(y, Sα) = 𝒟_B(y, α)`:
`|Y| ≤ 2B₁ + 96 B ε_E/ς`. -/
theorem straight_parity_bound {ρ a h κ₀ ν AE εE ς B B₁ η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) (ha2 : a ≤ 2) (hν : |ν| ≤ 1 / h) (hς : 0 < ς)
    (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8)
    (hres : ∀ x : ℝ, 1 / (2 * h) < x * |ν| → 2 * Real.exp (-(ς * x)) ≤ h)
    {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (a - κ₀ * h) H1) (hH1n : normR ρ (a - κ₀ * h) H1 ≤ 4 * εE)
    (hEBo : ∀ k₂ : ℤ, Odd k₂ → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), EB k₂ y = 0)
    (hfix : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp (ν, 1 / h) (a - κ₀ * h)
          (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) k y
        = (embF HB + H1) k y) {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h𝔞 : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), (∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 y β ∈ polyStrip (ρ - ς) ∧
        𝔞 y β - gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y (𝔞 y β) = β) ∧
      ∀ β ∈ polyStrip (ρ - 3 * ς), ‖𝔞 y β - β‖ ≤ 2 * (18 * AE / κ₀ + 4 * a * η))
    (hgb : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      ‖gAngle h ν (WnzFam h (a - κ₀ * h) ν EB HB E1 H1) y α‖
        ≤ 18 * AE * (h / dlt a y) + 4 * a * η)
    {𝒟 𝒟B : ℝ → ℂ × ℂ → ℂ}
    (hBd : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), AnalyticOnNhd ℂ (𝒟B y) (polyStrip (ρ - ς)))
    (hBb : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟B y α‖ ≤ B)
    (hBs : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      𝒟B y (shPi α) = 𝒟B y α)
    (hB1 : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      ‖𝒟 y α - 𝒟B y α‖ ≤ B₁) :
    ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip (ρ - 3 * ς),
      ‖𝒟 y (𝔞 y β) - 𝒟 y (𝔞 y (shPi β))‖ ≤ 2 * B₁ + 96 * B * εE / ς := by
  intro y hy β hβ'
  have hyI := Ioo_subset_Icc_self hy
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hAE0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  obtain ⟨X, hX⟩ : ∃ X, X = WnzFam h (a - κ₀ * h) ν EB HB E1 H1 := ⟨_, rfl⟩
  -- the family `X` has a finite norm
  have hXn : FinNorm ρ (a - κ₀ * h) X := by
    rw [hX]
    exact finNorm_wnzFam hρ hh hκ hyS ν hEB hE1 hHB hH1
  have hsep := gAngle_sep (h := h) (ν := ν) hXn hyI
  have hmono : polyStrip (ρ - ς) ⊆ polyStrip ρ := fun α hα =>
    ⟨lt_of_lt_of_le hα.1 (by linarith), lt_of_lt_of_le hα.2 (by linarith)⟩
  -- the bound of `g_y`
  have hgε : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X y α‖ ≤ 18 * AE / κ₀ + 4 * a * η := by
    intro α hα
    rw [hX]
    refine (hgb y hyI α hα).trans ?_
    have hδ : κ₀ * h ≤ dlt a y := dlt_pos_of_mem hyI
    have hδpos : 0 < dlt a y := lt_of_lt_of_le (by positivity) hδ
    have e1 : h / dlt a y ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ hδpos hκ]
      linarith
    have e2 : 18 * AE * (h / dlt a y) ≤ 18 * AE * (1 / κ₀) :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    have e3 : 18 * AE * (1 / κ₀) = 18 * AE / κ₀ := by ring
    linarith
  -- the shift and the inverse
  have hinv := inverse_shPi (g := gAngle h ν X y) (go := gAngle h ν (oddF X) y) (𝔞 := 𝔞 y)
    (P := polyStrip (ρ - ς)) (Q := polyStrip (ρ - 3 * ς)) (e := 6 * εE)
    (fun α hα α' hα' => by
      refine (lipschitz_polyStrip hς hsep.1 hsep.2 hgε hα hα').trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ hς]
      linarith)
    (fun α hα => shPi_mem hα) (fun β hβ => shPi_mem hβ)
    (fun α hα => gAngle_shPi hyS0 h ν hXn hyI (hmono hα))
    (fun α hα => by
      rw [hX]
      exact gAngle_oddF_le hρ hh hκ hyS ha2 (by linarith : ρ - ς ≤ ρ) hν (by
        intro x hx
        have := hres x hx
        rwa [show ρ - (ρ - ς) = ς by ring]) hEB hA hE1 hε hAκ hsmall hHB hHBn hH1 hH1n hEBo hfix
        hyI hα)
    (by rw [hX]; exact (h𝔞 y hyI).1) hβ'
  -- the points lie in `𝕋²_{ρ - 2ς}`
  have hin : ∀ β ∈ polyStrip (ρ - 3 * ς), 𝔞 y β ∈ polyStrip (ρ - ς - ς) := by
    intro β hβ
    have h1 := (h𝔞 y hyI).2 β hβ
    have h2 : ‖𝔞 y β - β‖ ≤ ς / 4 := by linarith
    have h3 := (Complex.abs_im_le_norm _).trans ((norm_fst_le _).trans h2)
    have h4 := (Complex.abs_im_le_norm _).trans ((norm_snd_le _).trans h2)
    rw [Prod.fst_sub, Complex.sub_im] at h3
    rw [Prod.snd_sub, Complex.sub_im] at h4
    have h5 := hβ.1
    have h6 := hβ.2
    rw [abs_lt] at h5 h6
    rw [abs_le] at h3 h4
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hβS := shPi_mem hβ'
  have a1 := hin β hβ'
  have a2 := hin _ hβS
  have b1 := (h𝔞 y hyI).1 β hβ'
  have b2 := (h𝔞 y hyI).1 _ hβS
  -- `𝒟_B` is Lipschitz
  have hd := hBd y hy
  have hLipB := lipschitz_polyStrip (g := 𝒟B y) (ρ := ρ - ς) (ε := B) hς
    (fun α₂ h2 w hw => (hasDerivAt_dir2_fst (hd (w, α₂) ⟨hw, h2⟩).differentiableAt).differentiableAt
      |>.differentiableWithinAt)
    (fun α₁ h1 w hw => (hasDerivAt_dir2_snd (hd (α₁, w) ⟨h1, hw⟩).differentiableAt).differentiableAt
      |>.differentiableWithinAt)
    (hBb y hy) (shPi_mem a1) a2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBb y hy _ b1.1)
  have c1 := hB1 y hy _ b1.1
  have c2 := hB1 y hy _ b2.1
  have c3 : ‖𝒟B y (𝔞 y β) - 𝒟B y (𝔞 y (shPi β))‖ ≤ 96 * B * εE / ς := by
    rw [← hBs y hy _ b1.1]
    refine hLipB.trans ?_
    rw [← norm_neg, neg_sub] at hinv
    calc 4 * B / ς * ‖shPi (𝔞 y β) - 𝔞 y (shPi β)‖ ≤ 4 * B / ς * (4 * (6 * εE)) := by gcongr
      _ = 96 * B * εE / ς := by ring
  have e : 𝒟 y (𝔞 y β) - 𝒟 y (𝔞 y (shPi β))
      = (𝒟 y (𝔞 y β) - 𝒟B y (𝔞 y β)) + (𝒟B y (𝔞 y β) - 𝒟B y (𝔞 y (shPi β)))
        - (𝒟 y (𝔞 y (shPi β)) - 𝒟B y (𝔞 y (shPi β))) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (𝒟 y (𝔞 y β) - 𝒟B y (𝔞 y β)) (𝒟B y (𝔞 y β) - 𝒟B y (𝔞 y (shPi β)))
  linarith

/-- **The bound of the determinant with parity.** The hypotheses are those of `det_of_transport`;
moreover `E_B` contains only even harmonics of the fast angle and `𝒟 = 𝒟_B + O(B₁)` with a function
`𝒟_B` of period `π` in the fast angle, `|𝒟_B| ≤ B`. Then `A = ∂²_α 𝒟(0, 0)` satisfies
`|det A| ≤ 25 |A₁₁| e + 50 e²`, where `A₁₁ = ∂²_x 𝒟(0, 0)` and `e` is of order
`(B₁ + B ε_E) e^{-y_*/h} + B e^{-2y_*/h}`. -/
theorem entries_of_transport_parity {ρ a h κ₀ ν AE A0 εE ς B B₁ η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hη4 : η ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h < a) {EB : ℤ → ℝ → ℂ}
    {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ η * h)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8) (hρς : 4 * ς < ρ)
    (hA0 : 0 ≤ A0)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    (hκW : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) (h8a : 8 * a * η ≤ 1)
    (hν' : |ν| * (a + h) ≤ (ρ - 3 * ς) / 2)
    (hε₀ : 18 * AE * (h / a) + 4 * a * η ≤ (ρ - 3 * ς) / 16)
    (hL : (ρ - 3 * ς) / 2 + 2 ≤ (a - κ₀ * h) / h)
    {𝒟 : ℝ → ℂ × ℂ → ℂ} {L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ}
    {Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ}
    (hpde : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
      HasFDerivAt (𝒟 y) (Dα y α) α ∧
      (1 + evalF (embF EB + E1) y α) * (-I * L y α (1, 0))
        + Dα y α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0)
    (hB : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟 y α‖ ≤ B)
    (hper : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      𝒟 y (α.1, α.2 + 2 * π) = 𝒟 y α)
    (hcrit : fderiv ℂ (𝒟 0) 0 = 0) (ha2 : a ≤ 2)
    (hEBo : ∀ k₂ : ℤ, Odd k₂ → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), EB k₂ y = 0)
    (hres : ∀ x : ℝ, 1 / (2 * h) < x * |ν| → 2 * Real.exp (-(ς * x)) ≤ h)
    {𝒟B : ℝ → ℂ × ℂ → ℂ}
    (hBd : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), AnalyticOnNhd ℂ (𝒟B y) (polyStrip (ρ - ς)))
    (hBb : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟B y α‖ ≤ B)
    (hBs : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      𝒟B y (shPi α) = 𝒟B y α)
    (hB1 : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      ‖𝒟 y α - 𝒟B y α‖ ≤ B₁) {e : ℝ}
    (he : cEnt (ρ - 3 * ς) * (2 * B₁ + 96 * B * εE / ς
      + B * Real.exp (2 + (ρ - 3 * ς) / 2) * Real.exp (-((a - κ₀ * h) / h)))
        * Real.exp (-((a - κ₀ * h) / h)) ≤ e) :
    ‖(hessM (𝒟 0) 0).det‖ ≤ 25 * ‖hessM (𝒟 0) 0 0 0‖ * e + 50 * e ^ 2 := by
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hgb, 𝔞, h𝔞, h𝔞per, hitem⟩ :=
    lemma_7_2_item_5_pde_eta (ν := ν) hρ hh hh4 hη4 hκ hyS.le hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  have hW0le := fun (y : ℝ) (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) =>
    norm_W0_full_le (ν := ν) hρ hh hh4 hκ hyS.le hEB hA hE1 hε hAκ (hεh.trans (by nlinarith))
      hHB hbB hH1 hb1 hA0 hmean hy
  obtain ⟨r, hr⟩ : ∃ r, r = ρ - 3 * ς := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  rw [← hr] at hν' hε₀ hL he
  have hySp : 0 < a - κ₀ * h := by linarith
  have h0I : (0 : ℝ) ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hySp⟩
  have h0Ic := Ioo_subset_Icc_self h0I
  have ha0 : 0 < a := by nlinarith
  have hAE0 : 0 ≤ AE := by
    have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
      fun y hy => (wpow_pos hh hκ0 hy).le
    exact (normRj_nonneg hySp.le hw hEB).trans hA
  -- `X(y, β) = 𝒟(y, 𝔞_y(β))`
  have hpdeX := hitem 𝒟 (fun _ _ => 0) L Dα hpde
  have h𝔞m : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      𝔞 y β ∈ polyStrip (ρ - ς) := fun y hy β hβ' =>
    ((h𝔞 y (Ioo_subset_Icc_self hy)).1 β (hr ▸ hβ')).1
  have hXper : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      𝒟 y (𝔞 y (β.1, β.2 + 2 * π)) = 𝒟 y (𝔞 y β) := by
    intro y hy β hβ'
    have h1 := h𝔞per y (Ioo_subset_Icc_self hy) β (hr ▸ hβ') (0, 1)
    have e : β + angShift (0, 1) = (β.1, β.2 + 2 * π) := by ext <;> simp [angShift]
    have e' : 𝔞 y β + angShift (0, 1) = ((𝔞 y β).1, (𝔞 y β).2 + 2 * π) := by
      ext <;> simp [angShift]
    rw [e, e'] at h1
    rw [h1]
    exact hper y hy _ (h𝔞m y hy β hβ')
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -(a - κ₀ * h))
    (b := a - κ₀ * h)).exists_bound_of_continuousOn (f := fun y => (embF HB + H1) 0 y) (by
      have h1 : Continuous fun y => (embF HB + H1) 0 y := by
        have h2 : (fun y => (embF HB + H1) 0 y) = fun y => HB 0 y + H1 0 y := by
          funext y
          simp [embF]
        rw [h2]
        exact (hHB.cont 0).add (hH1.cont 0)
      exact h1.continuousOn)
  have h00r : (0 : ℂ × ℂ) ∈ polyStrip r := ⟨by simpa using hr0, by simpa using hr0⟩
  have hW0b : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ‖gOp (ν, 1 / h) (a - κ₀ * h)
      (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y‖ ≤ h := by
    intro y hy
    refine (hW0le y (Ioo_subset_Icc_self hy)).trans ?_
    have h1 : (A0 + 20 * AE ^ 2) * h / κ₀ ≤ h / 2 := by
      rw [div_le_iff₀ hκ0]
      nlinarith
    have h2 : 4 * a * εE ≤ h / 2 := by
      calc 4 * a * εE ≤ 4 * a * (η * h) := by gcongr
        _ = (8 * a * η) * h / 2 := by ring
        _ ≤ 1 * h / 2 := by gcongr
        _ = h / 2 := by ring
    linarith
  have hνr : |ν| * (a - κ₀ * h + h) ≤ r / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ν)).trans hν'
    have : 0 ≤ κ₀ * h := by positivity
    linarith
  have hpdeX' : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r, ∃ Xy : ℂ,
      ∃ DX : ℂ × ℂ →L[ℂ] ℂ, HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧
        HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DX β ∧
        -I * Xy + (1 + (embF HB + H1) 0 y) * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0 := by
    intro y hy β hβ'
    obtain ⟨-, Xy, DX, h1, h2, h3⟩ := hpdeX y hy β (hr ▸ hβ')
    refine ⟨Xy, DX, h1, h2, ?_⟩
    rw [zero_div] at h3
    rw [← h3]
    linear_combination ((embF HB + H1) 0 y * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ))) * I_mul_I
  -- the Fourier coefficients of `X(0, β₁, ·)`
  have hfc := fun (β₁ : ℂ) (hβ₁ : |β₁.im| < r / 2) (n : ℤ) =>
    fcoeff_slow_bound (X := fun y β => 𝒟 y (𝔞 y β)) (H₀ := fun y => (embF HB + H1) 0 y)
      (W₀ := fun y => gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y)
      (yS := a - κ₀ * h) (ν := ν) (B := B) (MH := MH) hr0 hySp hh
      (fun y hy β hβ' => hB y hy _ (h𝔞m y hy β hβ')) hXper
      hpdeX'
      (by simp [gOp, gMode, lamK, gStart])
      (fun y hy => (hpdeX y hy 0 (hr ▸ h00r)).1)
      hW0b
      (fun y hy => hMH y (Ioo_subset_Icc_self hy))
      hνr hβ₁ n
  -- the difference `Y(y, β) = X(y, β) - X(y, Sβ)`
  have hfix := lemma_7_2_item_1 hρ hh hκ0 hyS.le hEB hHB hE1 hH1 hfixB hfix1
  have hYb := straight_parity_bound hρ hh hκ0 hyS.le ha2 hν hς hβ hres hEB hA hE1 hε hAκ hsmall hHB
    hbB hH1 hb1 hEBo hfix (fun y hy => ⟨fun β hβ' => (h𝔞 y hy).1 β hβ', (h𝔞 y hy).2.2.2⟩) hgb hBd
    hBb hBs hB1
  rw [← hr] at hYb
  have hfcY := fun (β₁ : ℂ) (hβ₁ : |β₁.im| < r / 2) (n : ℤ) =>
    fcoeff_slow_bound_shPi (X := fun y β => 𝒟 y (𝔞 y β)) (H₀ := fun y => (embF HB + H1) 0 y)
      (W₀ := fun y => gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y)
      (yS := a - κ₀ * h) (ν := ν) (B₂ := 2 * B₁ + 96 * B * εE / ς) (MH := MH) hr0 hySp hh
      hYb hXper hpdeX' (by simp [gOp, gMode, lamK, gStart])
      (fun y hy => (hpdeX y hy 0 (hr ▸ h00r)).1) hW0b
      (fun y hy => hMH y (Ioo_subset_Icc_self hy)) hνr hβ₁ n
  -- `𝒟(0, ·)` and `X(0, ·)` are analytic
  have h𝒟an : AnalyticOnNhd ℂ (𝒟 0) (polyStrip (ρ - ς)) := by
    refine osgood2 (isOpen_polyStrip _) (fun α hα =>
      (hpde 0 h0I α hα).2.1.continuousAt.continuousWithinAt) (fun α hα => ?_) (fun α hα => ?_)
    · exact (hasDerivAt_dir2_fst (hpde 0 h0I α hα).2.1.differentiableAt).differentiableAt
    · exact (hasDerivAt_dir2_snd (hpde 0 h0I α hα).2.1.differentiableAt).differentiableAt
  have h𝔞0an : AnalyticOnNhd ℂ (𝔞 0) (polyStrip r) := hr ▸ (h𝔞 0 h0Ic).2.1
  have hXan : AnalyticOnNhd ℂ (fun β => 𝒟 0 (𝔞 0 β)) (polyStrip r) := fun β hβ' =>
    (h𝒟an _ (h𝔞m 0 h0I β hβ')).comp (h𝔞0an β hβ')
  -- item 2: `det ∂²𝒟₀(0) = (det ∂𝔟₀)² det ∂²X(β₀)`
  have hdlt : dlt a 0 = a := by simp [dlt]
  obtain ⟨X, hXdef⟩ : ∃ X, X = WnzFam h (a - κ₀ * h) ν EB HB E1 H1 := ⟨_, rfl⟩
  have hb0 : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X 0 α‖ ≤ 18 * AE * (h / a) + 4 * a * η := by
    intro α hα
    have := hgb 0 h0Ic α hα
    rwa [hdlt, ← hXdef] at this
  have hε₀8 : 18 * AE * (h / a) + 4 * a * η ≤ ς / 8 := by
    have e1 : h / a ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ ha0 hκ0]
      linarith
    have e2 : 18 * AE * (h / a) ≤ 18 * AE / κ₀ := by
      rw [div_eq_mul_one_div (18 * AE) κ₀]
      exact mul_le_mul_of_nonneg_left e1 (by linarith)
    linarith
  have hsep : (∀ α₂ : ℂ, |α₂.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X 0 (w, α₂)) {w : ℂ | |w.im| < ρ}) ∧
      ∀ α₁ : ℂ, |α₁.im| < ρ →
        DifferentiableOn ℂ (fun w => gAngle h ν X 0 (α₁, w)) {w : ℂ | |w.im| < ρ} := by
    rw [hXdef]
    exact gAngle_sep (h := h) (ν := ν) (finNorm_wnzFam hρ hh hκ0 hyS.le ν hEB hE1 hHB hH1) h0Ic
  have h0ρ : (0 : ℂ × ℂ) ∈ polyStrip (ρ - ς) := by
    have : 0 < ρ - ς := by linarith
    exact ⟨by simpa using this, by simpa using this⟩
  obtain ⟨-, hdet, hn0, hfd⟩ := lemma_7_3_item2_matrix hς hε₀8 hρς hsep.1 hsep.2 hb0
    (𝔞 := 𝔞 0) (fun α hα h1 => by
      rw [hXdef] at h1 ⊢
      exact (h𝔞 0 h0Ic).2.2.1 α hα h1) (h𝔞 0 h0Ic).2.1 (h𝒟an 0 h0ρ) hcrit
  -- `β₀ ∈ 𝕋²_{r/8}`
  have hβ₀ : (0 : ℂ × ℂ) - gAngle h ν X 0 0 ∈ polyStrip (r / 8) := by
    have h1 := (norm_fst_le _).trans (hn0.trans hε₀)
    have h2 := (norm_snd_le _).trans (hn0.trans hε₀)
    exact ⟨lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h1) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h2) (by linarith)⟩
  obtain ⟨he01, he10, he11⟩ := hessM_entries_parity (X₀ := fun β => 𝒟 0 (𝔞 0 β))
    (L := (a - κ₀ * h) / h) (B := B) (B₂ := 2 * B₁ + 96 * B * εE / ς) hr0 hXan
    (fun β hβ' => hB 0 h0I _ (h𝔞m 0 h0I β hβ')) (fun β hβ' => hXper 0 h0I β hβ') hL
    (fun β₁ hβ₁ n => by
      refine (hfc β₁ hβ₁ n).trans (le_of_eq ?_)
      rw [mul_div_assoc])
    (fun β₁ hβ₁ n => by
      refine (hfcY β₁ hβ₁ n).trans (le_of_eq ?_)
      rw [mul_div_assoc |(n : ℝ)|])
    ((norm_nonneg _).trans (hYb 0 h0I 0 h00r)) hβ₀
  have hg0 : DifferentiableAt ℂ (gAngle h ν X 0) 0 :=
    (angle_analyticOnNhd hς hε₀8 hsep.1 hsep.2 hb0 0 h0ρ).differentiableAt
  have hjac := jacM_entries_le hg0 (hfd.trans (by
    rw [div_le_iff₀ hς]
    linarith))
  exact (det_le_of_conj hdet hjac (he01.trans he) (he10.trans he) (he11.trans he)).1

end Separatrix.Dynamics
