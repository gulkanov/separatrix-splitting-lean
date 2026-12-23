module

public import Separatrix.Dynamics.AppendixAG

/-!
# Appendix A.7: the right-hand side `w₀ = G[∂_u A]` and the equations for `T₁`

Two pieces of the end of the direct proof of (E1), mode by mode.

* `hasDerivAt_psi0_sq`, `norm_psi0_sq_tanh_le`: `(ψ₀²)' = -2ψ₀² tanh u` and
  `|ψ₀² tanh u| ≤ m(u)`; hence for `A = ½ z g(θ) ψ₀²` the coefficient
  `(∂_u A)_k = -z g_k ψ₀² tanh u` satisfies `|(∂_u A)_k| ≤ |z| |g_k| m` (proof of Lemma A.5).
* `lemma_A_5_w0_mode`: **`|G[∂_u A]_k(u)| ≤ C_P (h/|k|) m(u) |z| |g_k|`** for `k ≠ 0`, so that
  `‖w₀‖ ≤ C_P ‖g‖_* |z| h` with `‖g‖_* = Σ_{k≠0} e^{|k|σ}|g_k|/|k|`.
* `E1_mode_equations`: **with `T₁ = G[A] - G[N]` mode by mode**: if items 2 and 3 of Lemma A.4
  hold for the modes `A_k`, `N_k`, then `∂_u T₁,k = G[∂_u A]_k - B[N]_k` and
  `∂_u T₁,k + (ik/h) T₁,k = A_k - N_k`; with `w = w₀ - B[N(w)]` (Lemma A.5) this is
  `∂_u T₁ = w` and `L T₁ = A - N(∂_u T₁)`, equation (A.13).
* `integrableOn_weight_ray`, `G0_bound`: for the mode `k = 0` the functional `f ↦ G[f]_0(u)` is
  bounded: `∫_0^∞ m(u - t) dt < ∞` and `|G[f]_0(u)| ≤ S ∫_0^∞ m(u - t) dt` if `|f| ≤ S m` on `D`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology

/-- `(ψ₀²)' = -2ψ₀² tanh u` where `cosh u ≠ 0`. -/
theorem hasDerivAt_psi0_sq {u : ℂ} (hu : Complex.cosh u ≠ 0) :
    HasDerivAt (fun v => psi0 v ^ 2) (-(2 * psi0 u ^ 2 * Complex.tanh u)) u := by
  have h1 : HasDerivAt psi0 ((0 * Complex.cosh u - 2 * Complex.sinh u) / Complex.cosh u ^ 2) u :=
    (hasDerivAt_const u (2 : ℂ)).div (Complex.hasDerivAt_cosh u) hu
  have h2 := h1.pow 2
  convert h2 using 1
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, zero_mul, zero_sub, Nat.cast_ofNat]
  rw [psi0, Complex.tanh]
  field_simp

/-- `|ψ₀² tanh u| ≤ m(u)`. -/
theorem norm_psi0_sq_tanh_le (u : ℂ) : ‖psi0 u ^ 2 * Complex.tanh u‖ ≤ mWeight u := by
  unfold mWeight
  rw [norm_mul, norm_pow]
  have h := norm_nonneg (psi0 u)
  nlinarith [sq_nonneg ‖psi0 u‖]

/-- **The modes of `w₀ = G[∂_u A]`** (proof of Lemma A.5): there is `C_P`, depending only on
`ϱ₁, ϱ₂`, such that for `k ≠ 0` the mode `G[∂_u A]_k` with `(∂_u A)_k = -z g_k ψ₀² tanh u`
satisfies `|G[∂_u A]_k(u)| ≤ C_P (h/|k|) m(u) |z| |g_k|` on `D`. Summed with the weights
`e^{|k|σ}`, this is `‖w₀‖ ≤ C_P ‖g‖_* |z| h`. -/
theorem lemma_A_5_w0_mode {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ κ h : ℝ, 0 < h → 1 ≤ κ → ∀ (z gk : ℂ) (k : ℤ), k ≠ 0 →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        ‖Gray (rayDir k) (I * k * rayDir k / h)
            (fun s => -(z * gk * (psi0 s ^ 2 * Complex.tanh s))) u‖
          ≤ CP * (h / |(k : ℝ)|) * mWeight u * (‖z‖ * ‖gk‖) := by
  obtain ⟨CP, hCP, hA4⟩ := lemma_A_4_item1_weight hϱ1 hϱ
  refine ⟨CP, hCP, ?_⟩
  intro κ h hh hκ z gk k hk u hu
  rw [Gray_rayDir]
  refine hA4 κ h hh hκ u hu k hk (fun s => -(z * gk * (psi0 s ^ 2 * Complex.tanh s)))
    (‖z‖ * ‖gk‖) (by positivity) ?_
  intro t _
  rw [norm_neg, norm_mul, norm_mul]
  have := norm_psi0_sq_tanh_le (u - rayDir k * t)
  have h0 : 0 ≤ ‖z‖ * ‖gk‖ := by positivity
  calc ‖z‖ * ‖gk‖ * ‖psi0 (u - rayDir k * t) ^ 2 * Complex.tanh (u - rayDir k * t)‖
      ≤ ‖z‖ * ‖gk‖ * mWeight (u - rayDir k * t) := mul_le_mul_of_nonneg_left this h0

/-- **The equations for `T₁` mode by mode** (end of the proof of (E1)): let `G_A = G[A_k]`,
`G_N = G[N_k]` satisfy item 2 of Lemma A.4 (`G' = f - (ik/h) G`), and let `G_A' = G[∂_u A_k]`
(item 3). Then `T₁,k = G_A - G_N` satisfies `∂_u T₁,k = G[∂_u A_k] - B[N]_k` with
`B[N]_k = N_k - (ik/h) G_N`, and `∂_u T₁,k + (ik/h) T₁,k = A_k - N_k`. -/
theorem E1_mode_equations {GA GN : ℂ → ℂ} {A N GdA c : ℂ} {u : ℂ}
    (hA2 : HasDerivAt GA (A - c * GA u) u) (hA3 : HasDerivAt GA GdA u)
    (hN2 : HasDerivAt GN (N - c * GN u) u) :
    HasDerivAt (fun v => GA v - GN v) (GdA - (N - c * GN u)) u ∧
      (GdA - (N - c * GN u)) + c * (GA u - GN u) = A - N := by
  have hdA : GdA = A - c * GA u := hA3.unique hA2
  refine ⟨hA3.sub hN2, ?_⟩
  rw [hdA]
  ring


/-- The weight is integrable along the horizontal ray from a point of `D`. -/
theorem integrableOn_weight_ray {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hκh : 0 ≤ κ * h) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    IntegrableOn (fun t : ℝ => mWeight (u - 1 * t)) (Ioi 0) := by
  obtain ⟨r, hr, -, C, hb⟩ := rayInt_bound_weight_zero hϱ1 hϱ hκh (f := fun s => (mWeight s : ℂ))
    (S := 1) zero_le_one (fun s _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by unfold mWeight; positivity), one_mul]) hu
  have hcont : ContinuousOn (fun t : ℝ => mWeight (u - 1 * t)) (Ioi 0) := by
    intro t ht
    have hs := ray_mem_D_one hϱ hu (le_of_lt ht)
    have h1 := mWeight_continuousAt (cosh_ne_zero_of_D hϱ1.le hκh hs)
    have h2 : ContinuousAt (fun t : ℝ => u - 1 * (t : ℂ)) t := by fun_prop
    exact (ContinuousAt.comp (g := mWeight) (f := fun t : ℝ => u - 1 * (t : ℂ)) h1
      h2).continuousWithinAt
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul C)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t ht => ?_
  have h1 := hb u (Metric.mem_ball_self hr) t ht
  unfold rayInt at h1
  have h2 : 0 ≤ mWeight (u - 1 * t) := by unfold mWeight; positivity
  have h3 : 0 ≤ mWeight (u - t) := by unfold mWeight; positivity
  simp only [zero_mul, neg_zero, Complex.exp_zero, one_mul, Complex.norm_real] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg h3] at h1
  rw [Real.norm_of_nonneg h2]
  simpa using h1

/-- **The mode `k = 0` of `G` is a bounded functional** (end of the proof of (E1)): if `|f| ≤ S m`
on `D`, then `|G[f]_0(u)| ≤ S ∫_0^∞ m(u - t) dt`, and the integral is finite
(`integrableOn_weight_ray`). -/
theorem G0_bound {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ} (hκh : 0 ≤ κ * h)
    {f : ℂ → ℂ} {S : ℝ} (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    ‖Gray 1 0 f u‖ ≤ S * ∫ t in Ioi (0 : ℝ), mWeight (u - 1 * t) := by
  unfold Gray rayInt
  rw [one_mul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrableOn_weight_ray hϱ1 hϱ hκh hu).const_mul S)
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t ht => ?_
  simp only [zero_mul, neg_zero, Complex.exp_zero, one_mul]
  have hs := ray_mem_D_one hϱ hu (le_of_lt ht)
  rw [one_mul] at hs
  exact hfb _ hs

end Separatrix.Dynamics
