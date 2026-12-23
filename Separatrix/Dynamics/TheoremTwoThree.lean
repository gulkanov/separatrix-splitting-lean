module

public import Separatrix.Dynamics.TheoremOne

/-!
# Theorems 2 and 3 for the trajectories of Gallavotti's Hamiltonian, given (E2)

Section 1.2. The two readings of Gallavotti's example, `f = cos α₁ + cos α₂` with the
strong term `ε' cos 4α₂ (cos φ - 1)` (Theorem 2) and `ε' cos 2α₂ (cos φ - 1)` (Theorem 3).

* `RelClaim`: the relative asymptotics `Δ = (8|ω̄₂|/g³) G(μ) η^{2c-1/2} exp[-π|ω̄₂|/(2g√η)]
  (1 + o(1))` and `Δ > 0` for small `η`; `relClaim_of_splitClaim`: it follows from formula (1.7) if
  `-A_f G_{M, p_f} ≥ G₀ > 0` on the real axis.
* `theorem_2`, `theorem_3`: **Theorems 2 and 3 of the paper, given (E2)**, for `c > 4`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The relative asymptotics (1.14) and the positivity of the splitting**: for the families of
trajectories of the unstable and stable manifolds with given angles on the section `φ = π`,
`Δ(η^c, ε', η) = (8|ω̄₂|/g³) G(μ) η^{2c-1/2} exp[-π|ω̄₂|/(2g√η)] (1 + o(1))` uniformly in
`|ε'| ≤ K`, `μ = ε'/(Jg²)`, the difference `A^u - A^s` being a differentiable function of the
angles, and `Δ > 0` for small `η`. -/
def RelClaim (f : TrigPoly2) (m : TrigPoly) (G : ℝ → ℝ) (J g ω₁ ω₂ c K : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α) (Is α)) →
    Differentiable ℝ (fun α =>
      actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)) ∧
    |splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
        - 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
          * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
      ≤ ε * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
          * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η)))))) ∧
  ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
    (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α) (Is α)) →
    0 < splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs

theorem relClaim_of_splitClaim {f : TrigPoly2} {m : TrigPoly} {G : ℝ → ℝ}
    {J g ω₁ ω₂ c K G₀ : ℝ} (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hG₀ : 0 < G₀) (hG : ∀ μ, G₀ ≤ G μ)
    (hAf : ∀ μ, -(f.Af * Gfun (dilate2 m) f.pf μ) = G μ) (h : SplitClaim f m J g ω₁ ω₂ c K) :
    RelClaim f m G J g ω₁ ω₂ c K := by
  have hω : 0 < |ω₂| := abs_pos.mpr hω₂
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
      (∀ α, IsWuTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
        (Iu α)) →
      (∀ α, IsWsTraj J g (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)
        (Is α)) →
      0 < 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
          * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η)))) ∧
      Differentiable ℝ (fun α =>
        actU (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α)
          - actS (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α)) ∧
      |splitDet (Vpert (η ^ c) ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
          - 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
            * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
        ≤ ε * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))
            * (η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
    intro ε hε
    filter_upwards [h (ε * (8 * |ω₂| / g ^ 3 * G₀)) (by positivity), self_mem_nhdsWithin]
      with η hη hη0 ε' hε' φu Iu φs Is hu hs
    have hη0' : 0 < η := hη0
    obtain ⟨h0, h1⟩ := hη ε' hε' φu Iu φs Is hu hs
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = η ^ (2 * c - 1 / 2) * Real.exp (-(π * |ω₂| / (2 * g * √η))) :=
      ⟨_, rfl⟩
    have hX0 : 0 < X := by rw [hX]; positivity
    rw [← hX] at h1 ⊢
    have hGμ := hG (ε' / (J * g ^ 2))
    have hGpos : 0 < G (ε' / (J * g ^ 2)) := lt_of_lt_of_le hG₀ hGμ
    refine ⟨by positivity, h0, ?_⟩
    have e : -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) * X
        = 8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2)) * X := by
      rw [← hAf]
      ring
    rw [e] at h1
    refine h1.trans ?_
    calc ε * (8 * |ω₂| / g ^ 3 * G₀) * X
        ≤ ε * (8 * |ω₂| / g ^ 3 * G (ε' / (J * g ^ 2))) * X := by gcongr
      _ = _ := by ring
  refine ⟨fun ε hε => ?_, ?_⟩
  · filter_upwards [key ε hε] with η hη ε' hε' φu Iu φs Is hu hs
    exact (hη ε' hε' φu Iu φs Is hu hs).2
  · filter_upwards [key (1 / 2) (by norm_num)] with η hη ε' hε' φu Iu φs Is hu hs
    obtain ⟨h1, -, h2⟩ := hη ε' hε' φu Iu φs Is hu hs
    have h3 := (abs_le.mp h2).1
    linarith

/-- `f = cos α₁ + cos α₂` as a function. -/
theorem trigR2_fEx (α : ℝ × ℝ) : trigR2 fEx α = Real.cos α.1 + Real.cos α.2 := by
  unfold trigR2
  rw [Icc_fEx]
  simp only [Finset.sum_insert (show (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) by decide),
    Finset.sum_insert (show (0 : ℤ) ∉ ({1} : Finset ℤ) by decide), Finset.sum_singleton, fEx]
  norm_num
  ring

/-- `m = cos nθ` as a function. -/
theorem trigR_cos (n : ℕ) (hn : 0 < n) (θ : ℝ) : trigR (TrigPoly.cos n) θ = Real.cos (n * θ) := by
  unfold trigR
  have hdeg : (TrigPoly.cos n).deg = n := rfl
  have hmem : ∀ k : ℤ, k = n ∨ k = -n → k ∈ Finset.Icc (-((TrigPoly.cos n).deg : ℤ))
      (TrigPoly.cos n).deg := by
    intro k hk
    rw [hdeg, Finset.mem_Icc]
    omega
  have hne : (n : ℤ) ≠ -n := by omega
  have hsub : ({(n : ℤ), -(n : ℤ)} : Finset ℤ) ⊆ Finset.Icc (-((TrigPoly.cos n).deg : ℤ))
      (TrigPoly.cos n).deg := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hmem k hk
  rw [← Finset.sum_subset hsub (fun k _ hk => ?_), Finset.sum_pair hne]
  · simp only [TrigPoly.cos, hne, hne.symm, ite_true, ite_false]
    push_cast
    rw [neg_mul, Real.cos_neg]
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [TrigPoly.cos]
    rw [ite_eq_right hk.1, ite_eq_right hk.2]
    simp

/-- **Theorem 2 of the paper, given (E2)**: for `f = cos α₁ + cos α₂` and `m(θ) = cos 2θ` (the
strong term `ε' cos 4α₂ (cos φ - 1)`) one has `A_f = -1`, `p_f = cos θ`, `M = cos 4θ`, and for
`c > 4` the splitting satisfies (1.14) with `G = G_{cos 4θ, cos θ}`,
`G(μ) = 2π(1 + Σ_{j ≥ 1} T_j μ^{2j}) ≥ 2π(1 + T₁μ²) ≥ 2π`, `T_j ≥ 0`, uniformly in `|ε'| ≤ K`; the
trajectories exist and are unique, and `Δ > 0` for small `η`. -/
theorem theorem_2 (hE2 : E2Statement) {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g)
    (hω₂ : ω₂ ≠ 0) (hc : 4 < c) (hK : 0 < K) :
    (∀ α : ℝ × ℝ, trigR2 fEx α = Real.cos α.1 + Real.cos α.2) ∧
      (∀ θ : ℝ, trigR (TrigPoly.cos 2) θ = Real.cos (2 * θ)) ∧
      fEx.Af = -1 ∧ fEx.pf = TrigPoly.cos 1 ∧ dilate2 (TrigPoly.cos 2) = TrigPoly.cos 4 ∧
      (∀ μ : ℝ, Summable (fun j : ℕ => Tex (j + 1) * μ ^ (2 * (j + 1))) ∧
        Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ
          = 2 * π * (1 + ∑' j : ℕ, Tex (j + 1) * μ ^ (2 * (j + 1))) ∧
        2 * π * (1 + Tex 1 * μ ^ 2) ≤ Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ) ∧
      (∀ j, 0 ≤ Tex j) ∧
      TrajClaim fEx (TrigPoly.cos 2) J g ω₁ ω₂ c K ∧
      RelClaim fEx (TrigPoly.cos 2) (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1)) J g ω₁ ω₂ c K := by
  have hm : (TrigPoly.cos 2).MeanZero := by
    change (TrigPoly.cos 2).coeff 0 = 0
    simp [TrigPoly.cos]
  obtain ⟨hsum, htraj, -, hsplit⟩ := theorem_1 hE2 fEx (TrigPoly.cos 2) hm J g ω₁ ω₂ c K hJ hg hω₂
    hc hK
  rw [pf_fEx, dilate2_cos_two] at hsum
  refine ⟨trigR2_fEx, fun θ => ?_, Af_fEx, pf_fEx, dilate2_cos_two, fun μ => ?_,
    (theorem_2_G (hsum 0)).2.2.1, htraj, ?_⟩
  · have := trigR_cos 2 two_pos θ
    push_cast at this
    exact this
  · obtain ⟨h1, h2, -, h4, -⟩ := theorem_2_G (hsum μ)
    exact ⟨h1, h2, h4⟩
  · refine relClaim_of_splitClaim (G₀ := 2 * π) hg hω₂ (by positivity)
      (fun μ => (theorem_2_G (hsum μ)).2.2.2.2) (fun μ => ?_) hsplit
    rw [Af_fEx, pf_fEx, dilate2_cos_two]
    ring

/-- **Theorem 3 of the paper, given (E2)**: for `f = cos α₁ + cos α₂` and `m(θ) = cos θ` (the
strong term `ε' cos 2α₂ (cos φ - 1)`) one has `M = cos 2θ`, and for `c > 4` the splitting satisfies
(1.14) with `G_B = G_{cos 2θ, cos θ}` in place of `G`, uniformly in `|ε'| ≤ K`; `G_B` satisfies the
bounds (1.17), the trajectories exist and are unique, and `Δ > 0` for small `η`. -/
theorem theorem_3 (hE2 : E2Statement) {J g ω₁ ω₂ c K : ℝ} (hJ : 0 < J) (hg : 0 < g)
    (hω₂ : ω₂ ≠ 0) (hc : 4 < c) (hK : 0 < K) :
    (∀ θ : ℝ, trigR (TrigPoly.cos 1) θ = Real.cos θ) ∧
      dilate2 (TrigPoly.cos 1) = TrigPoly.cos 2 ∧
      (∀ μ : ℝ, 0 ≤ μ → 2 * π ≤ GB μ) ∧
      (∀ μ : ℝ, μ < 0 →
        Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8)) ≤ GB μ) ∧
      TrajClaim fEx (TrigPoly.cos 1) J g ω₁ ω₂ c K ∧
      RelClaim fEx (TrigPoly.cos 1) GB J g ω₁ ω₂ c K := by
  have hm : (TrigPoly.cos 1).MeanZero := by
    change (TrigPoly.cos 1).coeff 0 = 0
    simp [TrigPoly.cos]
  obtain ⟨-, htraj, -, hsplit⟩ := theorem_1 hE2 fEx (TrigPoly.cos 1) hm J g ω₁ ω₂ c K hJ hg hω₂
    hc hK
  have hk0 : 0 < Certificate.kappa0 := by norm_num [Certificate.kappa0]
  refine ⟨fun θ => ?_, dilate2_cos_one, theorem_3_bounds.2.1, theorem_3_bounds.2.2.1, htraj, ?_⟩
  · have := trigR_cos 1 one_pos θ
    simpa using this
  · refine relClaim_of_splitClaim (G₀ := Certificate.kappa0 * (2 * π)) hg hω₂ (by positivity) GB_ge
      (fun μ => ?_) hsplit
    rw [Af_fEx, pf_fEx, dilate2_cos_one, GB]
    ring

end Separatrix.Dynamics
