module

public import Separatrix.Dynamics.CylSlow
public import Separatrix.Dynamics.CylFrozenD

/-!
# S2. The comparison with the profile frozen at `x = 0`

The solution for the profile `cSF` (`μM(θ) + τ·(slow part of f) + z·(fast part of f)`) is compared
near `x = 0` with the solution for the frozen profile `cFr`. Both solutions have the same
frequencies `(ν, 1/h)`, `|ν| ≤ ν₀h`, and the bounds `SlowModes` of S1. If `f̄₀ = 0`, the profiles
coincide at `x = 0`.

* `s2_series_compare`: the difference of two series in `(x, θ)` through their difference at `x = 0`.
* `s2_near_zero`: **two solutions whose profiles coincide at `x = 0` differ by `O(|x| + h)`** in the
  weights `m_s = |ψ₀|²(s + h(1 + |tanh u|))` for `∂_uT` and `|ψ₀|²(s + h)` for `T`.
* `frozen_compare`: **the frozen comparison**.

The proof (parts a-d): the sums over `k₁` at `x = 0` satisfy the mode equations with one angle, up
to the term `-ν∂_xT = O(h)`; the quadratic terms are small for small `s₀` and `1/κ`; the decaying
solution of `y' + iλy = g` is unique; the dependence on `x` follows from the bounds of the modes.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The difference of two series in `(x, θ)`**: if `|F_k| ≤ m S_k`, `|F'_k| ≤ m S'_k` and the
sums over `k₁` differ by at most `m Z_ℓ`, then for `|x| ≤ 1/2`, `|Im θ| < 1` the series differ by at
most `m (|x|(‖S‖₂ + ‖S'‖₂) + ‖Z‖₁)`. -/
theorem s2_series_compare {S S' : ℤ × ℤ → ℝ} {F F' : ℤ × ℤ → ℂ} {m : ℝ} (hm : 0 ≤ m)
    (hS0 : ∀ k, 0 ≤ S k) (hSs : Summable fun k => Two.wtS 2 k * S k)
    (hS0' : ∀ k, 0 ≤ S' k) (hSs' : Summable fun k => Two.wtS 2 k * S' k)
    (hF : ∀ k, ‖F k‖ ≤ m * S k) (hF' : ∀ k, ‖F' k‖ ≤ m * S' k) {Z : ℤ → ℝ}
    (hZs : Summable fun ℓ => wtS 1 ℓ * Z ℓ)
    (hb : ∀ ℓ : ℤ, ‖(∑' j : ℤ, F (j, ℓ)) - ∑' j : ℤ, F' (j, ℓ)‖ ≤ m * Z ℓ) {x θ : ℂ}
    (hx : ‖x‖ ≤ 1 / 2) (hθ : θ ∈ strip 1) :
    ‖(∑' k, F k * Two.eK k (x, θ)) - ∑' k, F' k * Two.eK k (x, θ)‖
      ≤ m * (‖x‖ * (Two.nrmS 2 S + Two.nrmS 2 S') + nrmS 1 Z) := by
  have h0 : ((0, θ) : ℂ × ℂ) ∈ polyStrip 1 := s2_mem_polyStrip (by simp) hθ
  have h1 := s2_series_x hS0 hSs hm hF hx hθ
  have h2 := s2_series_x hS0' hSs' hm hF' hx hθ
  have h3 := s2_series_zero hθ (s2_series_summable hS0 hSs hm hF h0)
    (s2_series_summable hS0' hSs' hm hF' h0) hZs hb
  obtain ⟨A, hA⟩ : ∃ A, A = ∑' k, F k * Two.eK k (x, θ) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = ∑' k, F' k * Two.eK k (x, θ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑' k, F k * Two.eK k (0, θ) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = ∑' k, F' k * Two.eK k (0, θ) := ⟨_, rfl⟩
  rw [← hA, ← hB] at h1
  rw [← hA', ← hB'] at h2
  rw [← hB, ← hB'] at h3
  rw [← hA, ← hA']
  have e : A - A' = (A - B) + (B - B') - (A' - B') := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h4 := norm_add_le (A - B) (B - B')
  linarith

/-- **Two solutions whose profiles coincide at `x = 0`** differ by `O(|x| + h)` near `x = 0`, in the
weights `m_s` for `∂_uT` and `|ψ₀|²(s + h)` for `T`. -/
theorem s2_near_zero : ∃ CB CM C₃ : ℝ, 1 ≤ CB ∧ 0 ≤ CM ∧ 0 < C₃ ∧
    ∀ C κ h s s₀ ν ν₀ : ℝ, 0 ≤ C → 0 < κ → 0 < h → κ * h ≤ 1 → 0 ≤ s → s ≤ s₀ →
      0 ≤ ν₀ → |ν| ≤ ν₀ * h → 2 * CB * C * (s₀ + C₃ / κ) ≤ 1 →
      ∀ c c' : ℤ × ℤ → ℂ, Summable c → Summable c' →
        (∀ ℓ : ℤ, ∑' j : ℤ, c (j, ℓ) = ∑' j : ℤ, c' (j, ℓ)) →
        SlowModes C κ h s (ν, 1 / h) c → SlowModes C κ h 0 (ν, 1 / h) c' →
        ∀ u ∈ Two.Drho (κ * h), ∀ x θ : ℂ, ‖x‖ ≤ 1 / 2 → θ ∈ strip 1 →
          ‖Two.wF c (ν, 1 / h) (u, x, θ) - Two.wF c' (ν, 1 / h) (u, x, θ)‖
            ≤ s2Wt s h u * (2 * C * ‖x‖ + 4 * CB * C * ν₀ * h) ∧
          ‖Two.TF c (ν, 1 / h) (u, x, θ) - Two.TF c' (ν, 1 / h) (u, x, θ)‖
            ≤ ‖psi0 u‖ ^ 2 * (s + h) * (2 * C * ‖x‖ + 4 * CM * C * ν₀ * h) := by
  obtain ⟨CB, CM, C₃, hCB, hCM, hC₃, hcmp⟩ := s2_red_compare
  refine ⟨CB, CM, C₃, hCB, hCM, hC₃, ?_⟩
  intro C κ h s s₀ ν ν₀ hC hκ hh hκh1 hs hs0 hν₀ hν hsm c c' hc hc' hcc H H' u hu x θ hx hθ
  have hκh : 0 < κ * h := mul_pos hκ hh
  obtain ⟨σ, R⟩ := s2_red_of_slow hs hh hκh hc H
  obtain ⟨σ', R'⟩ := s2_red_of_slow le_rfl hh hκh hc' H'
  have e : (fun ℓ : ℤ => ∑' j : ℤ, c' (j, ℓ)) = fun ℓ => ∑' j : ℤ, c (j, ℓ) :=
    funext fun ℓ => (hcc ℓ).symm
  rw [e] at R'
  obtain ⟨Z, hZ0, hZs, hZn, hZW, hZT⟩ := hcmp C κ h s 0 s₀ ν ν₀ hC hκ hh hκh1 le_rfl hs hs0 hν₀ hν
    hsm _ _ _ _ _ _ _ σ σ' R R'
  obtain ⟨-, S, hS0, hSs, hSn, hbW, -, hbT⟩ := H
  obtain ⟨-, S', hS0', hSs', hSn', hbW', -, hbT'⟩ := H'
  have hZs' : ∀ a : ℝ, Summable fun ℓ => wtS 1 ℓ * (a * Z ℓ) := fun a =>
    (hZs.mul_left a).congr fun ℓ => by ring
  have hbr : ∀ a : ℝ, 0 ≤ a → ‖x‖ * (Two.nrmS 2 S + Two.nrmS 2 S') + nrmS 1 (fun ℓ => a * Z ℓ)
      ≤ 2 * C * ‖x‖ + 4 * a * C * ν₀ * h := fun a ha => by
    rw [nrmS_smul]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hSn hSn') (norm_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left hZn ha
    linarith
  constructor
  · have hm0 := s2Wt_nonneg hs hh.le u
    have h1 := s2_series_compare hm0 hS0 hSs hS0' hSs' (F := fun k => Two.WT c (ν, 1 / h) k u)
      (F' := fun k => Two.WT c' (ν, 1 / h) k u) (fun k => hbW k u hu)
      (fun k => (hbW' k u hu).trans (mul_le_mul_of_nonneg_right (by
        unfold s2Wt
        gcongr) (hS0' k))) (hZs' CB) (fun ℓ => hZW ℓ u hu) hx hθ
    unfold Two.wF
    rw [add_sub_add_left_eq_sub]
    exact h1.trans (mul_le_mul_of_nonneg_left (hbr CB (by linarith)) hm0)
  · have hm0 : 0 ≤ ‖psi0 u‖ ^ 2 * (s + h) := by positivity
    have h1 := s2_series_compare hm0 hS0 hSs hS0' hSs' (F := fun k => Two.T1T c (ν, 1 / h) k u)
      (F' := fun k => Two.T1T c' (ν, 1 / h) k u) (fun k => hbT k u hu)
      (fun k => (hbT' k u hu).trans (mul_le_mul_of_nonneg_right (by gcongr) (hS0' k)))
      (hZs' CM) (fun ℓ => (hZT ℓ u hu).trans (le_of_eq (by ring))) hx hθ
    unfold Two.TF
    rw [add_sub_add_left_eq_sub]
    exact h1.trans (mul_le_mul_of_nonneg_left (hbr CM hCM) hm0)

/-- **The frozen comparison.** If the mean of the slow part at `x = 0` vanishes (`f.f0 = 0`), then
near `x = 0` the solution for `cSF` differs from the solution for the frozen profile `cFr` by
`O(|x| + h)` in the natural weights. -/
theorem frozen_compare {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) (hf0 : f.f0 = 0)
    {R₀ ν₀ : ℝ} (hR₀ : 0 ≤ R₀) (hν₀ : 0 ≤ ν₀) :
    ∃ C κ₀ s₀ : ℝ, 0 < C ∧ 1 ≤ κ₀ ∧ 0 < s₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ∀ μ τ z : ℂ, ‖μ‖ ≤ R₀ → ‖τ‖ ≤ s₀ → ‖z‖ ≤ 1 →
          ∀ u ∈ Two.Drho (κ * h), ∀ x θ : ℂ, ‖x‖ ≤ 1 / 2 → θ ∈ strip 1 →
            ‖Two.wF (cSF M f μ τ z) (ν, 1 / h) (u, x, θ)
                - Two.wF (cFr M f μ z) (ν, 1 / h) (u, x, θ)‖
              ≤ C * (‖x‖ + h) * (‖psi0 u‖ ^ 2 * (‖τ‖ + h * (1 + ‖Complex.tanh u‖))) ∧
            ‖FS M f h ν μ τ z (u, x, θ) - FF M f h ν μ z (u, x, θ)‖
              ≤ C * (‖x‖ + h) * (‖psi0 u‖ ^ 2 * (‖τ‖ + h)) := by
  obtain ⟨C, κ₁, s₁, hC, hκ₁, hs₁, hslow⟩ := exists_slowModes hM f hR₀ hν₀
  obtain ⟨CB, CM, C₃, hCB, hCM, hC₃, hnear⟩ := s2_near_zero
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * CB * C := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨2 * C + 4 * CB * C * ν₀ + 4 * CM * C * ν₀, max κ₁ (2 * K * C₃), min s₁ (1 / (2 * K)),
    by positivity, hκ₁.trans (le_max_left _ _), lt_min hs₁ (by positivity), fun κ hκ => ?_⟩
  have hκ1 : κ₁ ≤ κ := (le_max_left _ _).trans hκ
  have hκ2 : 2 * K * C₃ ≤ κ := (le_max_right _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h₁, hh₁, hmodes⟩ := hslow κ hκ1
  refine ⟨min h₁ (1 / κ), lt_min hh₁ (by positivity), fun h hh hlt ν hν μ τ z hμ hτ hz u hu x θ
    hx hθ => ?_⟩
  obtain ⟨HS, HF⟩ := (hmodes h hh (hlt.trans_le (min_le_left _ _)) ν hν).1 μ τ z hμ
    (hτ.trans (min_le_left _ _)) hz
  have hκh1 : κ * h ≤ 1 := by
    have h1 := (hlt.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hκ0] at h1
    linarith
  have hsm : 2 * CB * C * (1 / (2 * K) + C₃ / κ) ≤ 1 := by
    rw [← hK]
    have h1 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
    have h2 : K * (C₃ / κ) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hκ0]
      linarith
    rw [mul_add]
    linarith
  obtain ⟨b1, b2⟩ := hnear C κ h ‖τ‖ (1 / (2 * K)) ν ν₀ hC.le hκ0 hh hκh1 (norm_nonneg τ)
    (hτ.trans (min_le_right _ _)) hν₀ hν hsm (cSF M f μ τ z) (cFr M f μ z)
    (s2_cSF_summable M f μ τ z) (s2_cFr_summable M f μ z) (s2_cSF_sum hM f hf0 μ τ z) HS HF u hu x θ
    hx hθ
  have hx0 := norm_nonneg x
  have hp1 : 0 ≤ 4 * CB * C * ν₀ := by positivity
  have hp2 : 0 ≤ 4 * CM * C * ν₀ := by positivity
  refine ⟨b1.trans ?_, b2.trans ?_⟩
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (s2Wt_nonneg (norm_nonneg τ) hh.le u)
    nlinarith [mul_nonneg hp1 hx0, mul_nonneg hp2 hx0, mul_nonneg hp2 hh.le, mul_pos hC hh]
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg hp1 hx0, mul_nonneg hp2 hx0, mul_nonneg hp1 hh.le, mul_pos hC hh]

end Separatrix.Dynamics.Cyl
