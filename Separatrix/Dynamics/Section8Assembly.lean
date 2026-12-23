module

public import Separatrix.Dynamics.Prop86
public import Separatrix.Dynamics.Lemma92Item3

/-!
# Lemma 8.2(4), Proposition 8.6 and Corollary 9.4 assembled

* `lemma_8_2_item4_limit`: **the consequences in Lemma 8.2(4)**: if `𝒳_h → χ` locally uniformly
  on `|z| < R₀` (item 3) and `|U_h(zg) - 𝒳_h(z)| ≤ C h`, then `U_h(zg) → χ[zg]` locally uniformly
  and all Taylor coefficients at zero converge.
* `prop_8_6`: **Proposition 8.6** `[z¹] χ[zg] = 4π ĝ₁` from the first-variation formula
  (`[z¹] U_h(zg) = -∂²_θ I_h(0)/(2 L_h)`) and Lemma 8.2(3)–(4).
* `cor_9_4_of_prop_8_6`: **Corollary 9.4** `G_{M,p}(0) = 4π p̂₁` under `H2`, from
  Proposition 8.6 for the profiles `M + tp`: by (9.10) `G(0) = [t¹][z¹] χ[z(M + tp)]`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Nat

/-- **Lemma 8.2(4), the consequences**: if `𝒳_h → χ` locally uniformly on `|z| < R₀`, the
functions `U_h` are holomorphic there for small `h` and `|U_h - 𝒳_h| ≤ C h`, then
`U_h → χ` locally uniformly and `[z^k] U_h → [z^k] χ` for every `k`. -/
theorem lemma_8_2_item4_limit {U X : ℝ → ℂ → ℂ} {χ : ℂ → ℂ} {R₀ C : ℝ} (hR₀ : 0 < R₀)
    (hX : TendstoLocallyUniformlyOn X χ (𝓝[>] 0) (ball 0 R₀))
    (hUd : ∀ᶠ h in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (U h) (ball 0 R₀))
    (hUX : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ ball (0 : ℂ) R₀, ‖U h z - X h z‖ ≤ C * h) :
    TendstoLocallyUniformlyOn U χ (𝓝[>] 0) (ball 0 R₀) ∧
      ∀ k : ℕ, Tendsto (fun h => iteratedDeriv k (U h) 0 / (k ! : ℂ)) (𝓝[>] 0)
        (𝓝 (iteratedDeriv k χ 0 / (k ! : ℂ))) := by
  -- `U_h - 𝒳_h → 0` uniformly
  have hD : TendstoUniformlyOn (fun h z => U h z - X h z) (fun _ => 0) (𝓝[>] 0) (ball 0 R₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hCh : Tendsto (fun h : ℝ => |C| * h) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id
      simpa using h0.const_mul |C|
    filter_upwards [hUX, hCh.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with h hh hlt hpos
    intro z hz
    rw [dist_comm, dist_eq_norm, sub_zero]
    have hpos' : 0 < h := hpos
    calc ‖U h z - X h z‖ ≤ C * h := hh z hz
      _ ≤ |C| * h := by gcongr; exact le_abs_self C
      _ < ε := hlt
  have hsum := hX.add hD.tendstoLocallyUniformlyOn
  have hU : TendstoLocallyUniformlyOn U χ (𝓝[>] 0) (ball 0 R₀) := by
    have e1 : (fun h => X h + fun z => U h z - X h z) = U := by
      funext h z
      simp only [Pi.add_apply]
      ring
    have e2 : (χ + fun _ => (0 : ℂ)) = χ := by
      funext z
      simp only [Pi.add_apply, add_zero]
    rw [show (X + fun h z => U h z - X h z) = U from e1, e2] at hsum
    exact hsum
  refine ⟨hU, fun k => ?_⟩
  have hit := (tendstoLocallyUniformlyOn_iteratedDeriv hU hUd isOpen_ball k).1.tendsto_at
    (mem_ball_self hR₀)
  exact hit.div_const _

/-- **Proposition 8.6** `[z¹] χ[zg] = 4π ĝ₁`: let `U_h(zg) = -∂²_θ 𝒟(0, 0; z)/(2 L_h)` be
holomorphic on `|z| < R₀` for small `h` and converge to `χ[zg]` locally uniformly (Lemma 8.2(4)),
and let `[z¹] U_h(zg) = -∂²_θ I_h(0)/(2 L_h)` (the first-variation formula for zero background).
Then `χ'(0) = 4π ĝ₁`. -/
theorem prop_8_6 {g : TrigPoly} (hg : g.MeanZero) {U : ℝ → ℂ → ℂ} {χ : ℂ → ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hU : TendstoLocallyUniformlyOn U χ (𝓝[>] 0) (ball 0 R₀))
    (hUd : ∀ᶠ h in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (U h) (ball 0 R₀))
    (hfv : ∀ h : ℝ, 0 < h → deriv (U h) 0 = -deriv (deriv (firstVar0 g h)) 0 / (2 * Lh h)) :
    deriv χ 0 = ((4 * Real.pi * g.coeff 1 : ℝ) : ℂ) := by
  have hit := (tendstoLocallyUniformlyOn_iteratedDeriv hU hUd isOpen_ball 1).1.tendsto_at
    (mem_ball_self hR₀)
  simp only [iteratedDeriv_one] at hit
  exact prop_8_6_of_first_variation hg hfv hit

/-- **Corollary 9.4** `G_{M,p}(0) = 4π p̂₁` under `H2`: if Proposition 8.6 holds for the
profiles `M + tp`, `[z¹] χ[z(M + tp)] = 4π (M̂₁ + t p̂₁)` for real `t`, then by (9.10)
`G(0) = [t¹][z¹] χ[z(M + tp)] = 4π p̂₁`. -/
theorem cor_9_4_of_prop_8_6 {M p : TrigPoly}
    {H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ)} (h2 : H2 H)
    (h86 : ∀ t : ℝ, coeffZ (H t).rc 1 (H t).χ
      = 4 * Real.pi * ((M.coeff 1 : ℂ) + t * (p.coeff 1 : ℂ))) :
    h2.G 0 = 4 * Real.pi * (p.coeff 1 : ℂ) := by
  have h := h2.taylor 0 (Polynomial.C (4 * Real.pi * (M.coeff 1 : ℂ))
    + Polynomial.C (4 * Real.pi * (p.coeff 1 : ℂ)) * Polynomial.X) (fun t => by
      rw [h86 t]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      ring)
  rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [h]
  simp [Polynomial.coeff_C]

end Separatrix.Dynamics
