module

public import Separatrix.Dynamics.PaperGenFun
public import Separatrix.Dynamics.Uniqueness

/-!
# Lemma 5.3: the function `p^u` is unique

In the paper the function `p^u` of Lemma 5.3, item 2, is obtained by inverting the map from the
label `u₀` of a perturbed solution to the label of its endpoint. Here `p^u` is defined through the
solution `F` of the Hamilton–Jacobi equation (6.4), `pU = ∂_u F/ψ₀`. This file shows that nothing is
lost: **every** perturbed solution with a label `u₀ ∈ 𝒰^{1/8}_κ` that ends at `q(0) = q⁰(u)` has
`p(0) = p^u(u, α)`, if `|ε| ≤ c₃ δ(u₀)²`. This range contains those of items 1-3 of Lemma 5.3 (with
a smaller constant there), so the properties of items 2 and 3 determine the function `p^u`, and `pU`
is the function of the paper.

* `exists_label_over`: over the background label trajectory `U` with `U(0) = u₀` there is the label
  trajectory `X` of `F` with `X(-t_*) = U(-t_*)`, `|X - U| ≤ δ(u₀)/32` (the lemma
  `exists_two_labels` with the roles of the background and the perturbed problem exchanged).
* `lemma_5_3_unique`: **the uniqueness of `p^u`**. The perturbed solution over `U` and the solution
  `(q⁰(X), p^u(X, α + ωt))` on the graph of `F` have the same initial values at `t = -t_*`, so they
  coincide, and `q⁰` is injective in the strip `|Im u| < π/2`.
* `lemma_5_3_unique_item2`, `lemma_5_3_unique_item3`: the same in the ranges of items 2 and 3.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

section

variable {ι : Type*} [Fintype ι]

/-- Over the background label trajectory `U` with `U(0) = u₀` there is the label trajectory `X` of
the solution `F` of (6.4) with `X(-t_*) = U(-t_*)`, and `|X - U| ≤ δ(u₀)/32` on `[-t_*, 0]`. -/
theorem exists_label_over {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K h₁ : ℝ, 0 < K ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ε : ι → ℂ, epsN ε ≤ r →
        (h * R₀ * gNorm M 1 ≤ 1 / 450 ∧ CVw f 1 * epsN ε ≤ 1 / 200) ∧
        (∃ B B' : ℝ, Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε)) ∧
        Two.HJfar (KzV M f z ε) (ν, 1 / h) 1 (FW M f h ν z ε) ∧
        ∀ α ∈ polyStrip 1, ∀ u₀ : ℂ, 2 * ρ ≤ dltU u₀ → |u₀.re| ≤ 1 / 8 * dltU u₀ →
          ∃ U X : ℝ → ℂ, U 0 = u₀ ∧ X (-tStar) = U (-tStar) ∧ ∀ t ∈ Icc (-tStar) 0,
            (HasDerivAt U (1 + Eu (TSol M h) (U t) (α.2 + t / h) z) t ∧
              ‖U t - u₀ - t‖ ≤ |t| / 32 ∧ ‖U t - u₀ - t‖ ≤ 1 / 20) ∧
            HasDerivAt X (1 + Two.Efun (FW M f h ν z ε) (X t, Two.shiftA α (ν, 1 / h) t)) t ∧
              ‖X t - U t‖ ≤ dltU u₀ / 32 ∧ X t ∈ Two.Drho ρ ∧
                ((X t).re < 0 ∨ |(X t).im| < π / 2) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  obtain ⟨K₁, h₁, hK₁, hh₁, hzero⟩ := Efun_zero_eq_TSol hM f hR₀
  have hT := tStar_pos
  have hCT := Two.CT_pos hT.le
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hg0 : 0 ≤ gNorm M 1 := gNorm_nonneg M 1
  have hV0 : 0 ≤ CVw f 1 := CVw_nonneg f 1
  -- the constants
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = Two.CT tStar * C := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTd]; positivity
  have a1 : 0 ≤ 2 * K₀ := by linarith
  have a3 : 0 ≤ 40 * T * (1 + tStar) := by positivity
  have a4 : 0 ≤ 1536 * T * (2 + tStar) := by positivity
  have a5 : 0 ≤ 200 * CVw f 1 := by positivity
  have a6 : 0 ≤ 450 * (R₀ * gNorm M 1) := by positivity
  have a7 : 0 ≤ 10 * (2 + 1 / Real.sinh 1) * C := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * K₀ + K₁ + 40 * T * (1 + tStar) + 1536 * T * (2 + tStar)
      + 200 * CVw f 1 + 450 * (R₀ * gNorm M 1) + 10 * (2 + 1 / Real.sinh 1) * C := ⟨_, rfl⟩
  refine ⟨K, h₁, by linarith, hh₁, ?_⟩
  rintro ρ h r ⟨hh, hr, hρ, hρ4, hKρ, hKr⟩ hlt ν z hz ε hε
  have hhr : 0 < h + r := by linarith
  have key : ∀ x : ℝ, x ≤ K → x * (h + r) ≤ ρ := fun x hx =>
    (mul_le_mul_of_nonneg_right hx hhr.le).trans hKρ
  have k1 := key (2 * K₀) (by linarith)
  have k2 := key K₁ (by linarith)
  have k3 := key (40 * T * (1 + tStar)) (by linarith)
  have k5 := key (200 * CVw f 1) (by linarith)
  have k6 := key (450 * (R₀ * gNorm M 1)) (by linarith)
  have k7 := key (10 * (2 + 1 / Real.sinh 1) * C) (by linarith)
  have hh1 : h ≤ 1 := by nlinarith
  -- the solution, the background and their difference
  obtain ⟨hmax1, hmax2⟩ : h ≤ max h r ∧ r ≤ max h r := ⟨le_max_left _ _, le_max_right _ _⟩
  have hmax3 : max h r ≤ h + r := max_le (by linarith) (by linarith)
  have hF := (hsol ρ h r hh hh1 hρ (by linarith) hr.le (by nlinarith) ν).1 z hz ε hε
  have hF₀ := (hsol ρ h 0 hh hh1 hρ (by linarith) le_rfl (by nlinarith) ν).1 z hz (0 : ι → ℂ)
    (by simp [epsN])
  have hdiff : ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1, ‖Two.Efun (FW M f h ν z ε) p
      - Two.Efun (FW M f h ν z 0) p‖ ≤ (1 + ‖Complex.tanh p.1‖) * (8 * C * r) := by
    intro p hp
    rw [norm_sub_rev]
    refine ((hsol ρ h (max h r) hh hh1 hρ (by linarith) (by linarith) (by nlinarith) ν).2.1 hmax1 z
      hz ε (hε.trans hmax2) p hp).trans ?_
    gcongr
  have hDsub : Dloc 1 ⊆ Two.Drho ρ := subset_union_left
  have hfar : Two.HJfar (KzV M f z ε) (ν, 1 / h) 1 (FW M f h ν z ε) := by
    refine hF.far hDsub (by positivity) ?_
    calc (2 + 1 / Real.sinh 1) * (C * (h + r))
        = 10 * (2 + 1 / Real.sinh 1) * C * (h + r) / 10 := by ring
      _ ≤ 1 / 10 := by linarith
  refine ⟨⟨by nlinarith, ?_⟩, ⟨_, _, hF⟩, hfar, fun α hα u hδρ hre8 => ?_⟩
  · have : CVw f 1 * epsN ε ≤ CVw f 1 * r := by gcongr
    nlinarith
  have ha2 := aSing_lt_two
  have hδa : dltU u ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u.im]
  have hδ : 0 < dltU u := by linarith
  -- the background label trajectory with `U(0) = u`
  have e1 : Two.CT tStar * (C * (h + r)) = T * (h + r) := by rw [hTd]; ring
  have e0 : Two.CT tStar * (C * (h + 0)) ≤ T * (h + r) := by
    rw [hTd, add_zero, ← mul_assoc]
    gcongr
    linarith
  have hTh : 0 ≤ T * (h + r) := by positivity
  have hTt : 0 ≤ T * (h + r) * tStar := by positivity
  have k3' : 40 * (T * (h + r)) + 40 * (T * (h + r) * tStar) ≤ ρ := by
    calc _ = 40 * T * (1 + tStar) * (h + r) := by ring
      _ ≤ ρ := k3
  obtain ⟨U, hU0, hU⟩ := hF₀.exists_label hρ.le (by positivity) hT.le hδ hδρ hre8 hα
    (by linarith) (by
      have h1 := mul_le_mul_of_nonneg_right e0 hT.le
      linarith)
  -- the label trajectory of `F` with the same point at `t = -t_*`
  have k4 : 1536 * T * (2 + tStar) * r ≤ ρ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) hr.le).trans hKr
  have hρδ : ρ ^ 2 ≤ dltU u ^ 2 := pow_le_pow_left₀ hρ.le (by linarith) 2
  obtain ⟨X, hX0, hX⟩ := Two.forward_label hF hρ.le (by positivity)
    (by positivity : 0 < 8 * C * r) hdiff hT.le hδ hδρ hre8 hα
    (by rw [e1]; linarith)
    (by
      calc 192 * (Two.CT tStar * (8 * C * r)) * (dltU u + tStar)
          = 1536 * T * (dltU u + tStar) * r := by rw [hTd]; ring
        _ ≤ 1536 * T * (2 + tStar) * r := by gcongr; linarith
        _ ≤ dltU u ^ 2 := k4.trans hρδ)
    (fun t ht => ⟨(hU t ht).1, (hU t ht).2.2.2⟩)
  have hUmem : ∀ t ∈ Icc (-tStar) 0, U t ∈ Two.Drho ρ := by
    intro t ht
    refine (Two.tube_mem hδ hδρ hre8 ht.2 ht.1 ?_).1
    have h1 := (hU t ht).2.2.2
    rw [← sub_sub]
    linarith [abs_nonneg t]
  have hXmem : ∀ t ∈ Icc (-tStar) 0, X t ∈ Two.Drho ρ ∧ ((X t).re < 0 ∨ |(X t).im| < π / 2) := by
    intro t ht
    refine Two.tube_mem hδ hδρ hre8 ht.2 ht.1 ?_
    have h1 := (hU t ht).2.2.2
    have h2 := (hX t ht).2
    have e : X t - (u + t) = (X t - U t) + (U t - u - t) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [abs_nonneg t]
  have hshift : ∀ t : ℝ, (Two.shiftA α (ν, 1 / h) t).2 = α.2 + t / h := fun t => by
    unfold Two.shiftA
    push_cast
    ring
  refine ⟨U, X, hU0, hX0, fun t ht => ⟨⟨(hU t ht).1.congr_deriv ?_, (hU t ht).2.2.2,
    (hU t ht).2.2.1.trans (min_le_right _ _)⟩, (hX t ht).1, (hX t ht).2, hXmem t ht⟩⟩
  rw [hzero ρ h hh hlt (by nlinarith) hρ4 z hz ν (U t) (hUmem t ht) _
    (Two.shiftA_mem hα _ t), hshift]

/-- **The function `p^u` of Lemma 5.3 is unique**: there are `κ_*, c₃, h₄ > 0` such that for every
`κ ≥ κ_*`, `0 < h < h₄`, every `ν`, `|z| ≤ R₀`, `α ∈ 𝕋²_σ` (`σ = 1`), `u₀ ∈ 𝒰^{1/8}_κ` and
`|ε| ≤ c₃ δ(u₀)²`: if a perturbed solution `(q, v)` with the label `u₀` and the phases `α` ends at
`q(0) = q⁰(u)`, `|Im u| < π/2`, then `p(0) = v(0) + ϖ(0) sin q(0)` is `p^u(u, α)`.

The condition on `ε` contains the ranges of the three items of Lemma 5.3, with a smaller constant
there: `|ε| ≤ c₃'δ(u₀)^Λ` in item 1, because `δ(u₀) ≤ π/2`; item 2 is `lemma_5_3_unique_item2`, and
item 3 is `lemma_5_3_unique_item3`. -/
theorem lemma_5_3_unique {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ κS c₃ h₄ : ℝ, 0 < κS ∧ 0 < c₃ ∧ 0 < h₄ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₄ →
      ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ α ∈ polyStrip 1, ∀ u₀ ∈ Uset (1 / 8) κ h, ∀ ε : ι → ℂ,
        epsN ε ≤ c₃ * dltU u₀ ^ 2 → ∀ q v : ℝ → ℂ, IsPerturbed M f h ν z ε α u₀ q v →
          ∀ u : ℂ, |u.im| < π / 2 → q 0 = q0C u →
            v 0 + varpi M h z α.2 0 * Complex.sin (q0C u) = pU M f h ν u α z ε := by
  obtain ⟨K, h₁, hK, hh₁, hover⟩ := exists_label_over hM f hR₀
  obtain ⟨κ₁, κ₂, h₂, C₁, hh₂, hC₁, hlab⟩ := lemma_5_1_label_TSol hR₀ hM (σ := 1) (ϱ₁ := 1)
    (tS := tStar) one_pos one_pos (by linarith [tStar_ge, two_le_rho1']) tStar_pos.le
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = min (1 / (64 * K)) (1 / 4) := ⟨_, rfl⟩
  have hc0 : 0 < c₃ := by rw [hc₃]; positivity
  have hcK : 64 * (c₃ * K) ≤ 1 := by
    have h1 : c₃ ≤ 1 / (64 * K) := hc₃ ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hc4 : c₃ ≤ 1 / 4 := hc₃ ▸ min_le_right _ _
  refine ⟨max (16 * K) κ₂, c₃, min h₁ h₂, lt_max_of_lt_left (by positivity), hc0, by positivity,
    fun κ hκ h hh hlt ν z hz α hα u₀ hu₀ ε hε q v hpert u hu hq0 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have hκ2 : κ₂ ≤ κ := (le_max_right _ _).trans hκ
  -- `δ = δ(u₀)`, `ρ = δ/8` and `r = c₃ δ²`
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = dltU u₀ := ⟨_, rfl⟩
  have hKh : 16 * K * h ≤ δ := by
    rw [hδd]
    exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hκ) hh.le).trans hu₀.1
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hKh
  have hδ2 : δ ≤ 2 := by
    have := aSing_lt_two
    rw [hδd]
    unfold dltU
    linarith [abs_nonneg u₀.im]
  obtain ⟨r, hr⟩ : ∃ r, r = c₃ * δ ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by
    calc r ≤ 1 / 4 * 2 ^ 2 := by rw [hr]; gcongr
      _ = 1 := by norm_num
  have hKr : K * r ≤ (δ / 8) ^ 2 := by
    calc K * r = c₃ * K * δ ^ 2 := by rw [hr]; ring
      _ ≤ 1 / 64 * δ ^ 2 := by gcongr; linarith
      _ = (δ / 8) ^ 2 := by ring
  have hpar : ParOK K (δ / 8) h r := by
    refine ⟨hh, hr0, by positivity, by linarith, ?_, hKr⟩
    have h1 : (δ / 8) ^ 2 ≤ δ / 32 := by nlinarith
    linarith
  rw [← hδd, ← hr] at hε
  obtain ⟨⟨hϖ, hεV⟩, ⟨B, B', hF⟩, hfar, hlabels⟩ := hover (δ / 8) h r hpar l1 ν z hz ε hε
  have hδ : 0 < dltU u₀ := hδd ▸ hδ0
  obtain ⟨U, X, hU0, hX0, hUX⟩ := hlabels α hα u₀ (by rw [← hδd]; linarith) hu₀.2
  obtain ⟨U', ⟨hU'0, hU'd⟩, hq, hv, hqv⟩ := hpert
  have hT := tStar_pos
  have hm0 : (0 : ℝ) ∈ Icc (-tStar) 0 := ⟨by linarith, le_rfl⟩
  have hmT : -tStar ∈ Icc (-tStar) 0 := ⟨le_rfl, by linarith⟩
  -- the background label trajectory is unique
  have hUU : ∀ t ∈ Icc (-tStar) 0, U' t = U t := by
    obtain ⟨W, -, huniq, -⟩ := hlab κ hκ2 h hh l2 u₀ hu₀ α.2 hα.2 z hz
    intro t ht
    rw [huniq U' hU'0 (fun s hs => (hU'd s hs).1) (fun s hs => (hU'd s hs).2) t ht,
      huniq U hU0 (fun s hs => (hUX s hs).1.1)
        (fun s hs => (hUX s hs).1.2.1.trans (by linarith [abs_nonneg s])) t ht]
  rw [hUU _ hmT] at hq hv
  -- the two solutions of equation (A)
  have hK := norm_KzV_le M f hz (ε := ε) (hε.trans hr1)
  obtain ⟨y₁, hy₁⟩ : ∃ y : ℝ → ℂ × ℂ, y = fun t =>
      (q t, v t + varpi M h z α.2 t * Complex.sin (q t)) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : ℝ → ℂ × ℂ, y = fun t =>
      (q0C (X t), pU M f h ν (X t) (Two.shiftA α (ν, 1 / h) t) z ε) := ⟨_, rfl⟩
  have hshift : ∀ t : ℝ, (Two.shiftA α (ν, 1 / h) t).2 = α.2 + t / h := fun t => by
    unfold Two.shiftA
    push_cast
    ring
  have hd₁ : ∀ t ∈ Icc (-tStar) 0, HasDerivAt y₁
      ((y₁ t).2, KzV M f z ε (Two.shiftA α (ν, 1 / h) t) * Complex.sin (y₁ t).1) t := by
    intro t ht
    obtain ⟨h5, h6⟩ := hqv t ht
    have h7 := hasDerivAt_varpi hM hh.ne' z α.2 t
    have h8 := (Complex.hasDerivAt_sin (q t)).comp t h5
    rw [hy₁]
    refine h5.prodMk ((h6.add (h7.mul h8)).congr_deriv ?_)
    unfold KzV
    rw [hshift]
    simp only [Function.comp_apply]
    ring
  have hd₂ : ∀ t ∈ Icc (-tStar) 0, HasDerivAt y₂
      ((y₂ t).2, KzV M f z ε (Two.shiftA α (ν, 1 / h) t) * Complex.sin (y₂ t).1) t := by
    intro t ht
    obtain ⟨-, h5, -, h6, h7⟩ := hUX t ht
    obtain ⟨h8, h9⟩ := hF.hasDerivAt_graph (by positivity) hα h6 h7 h5
    rw [hy₂]
    exact h8.prodMk h9
  have hc₁ : ContinuousOn y₁ (Icc (-tStar) 0) := fun t ht =>
    (hd₁ t ht).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn y₂ (Icc (-tStar) 0) := fun t ht =>
    (hd₂ t ht).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  -- the initial values
  have hstart : y₁ (-tStar) = y₂ (-tStar) := by
    have h5 : (U (-tStar)).re ≤ -rho1' 1 (1 / 10) := by
      have h6 := (Complex.abs_re_le_norm _).trans (hUX _ hmT).1.2.2
      have h7 : (U (-tStar) - u₀ - ((-tStar : ℝ) : ℂ)).re = (U (-tStar)).re - u₀.re + tStar := by
        simp
      rw [h7] at h6
      have h8 := abs_le.mp h6
      have h9 := abs_le.mp hu₀.2
      have h10 : dltU u₀ ≤ 2 := by
        have := aSing_lt_two
        unfold dltU
        linarith [abs_nonneg u₀.im]
      linarith [tStar_ge]
    obtain ⟨-, h6⟩ := graph_far_eq_Gam hM f hh hz (by positivity) hF hfar hϖ hεV
      (Two.shiftA_mem hα (ν, 1 / h) (-tStar)) h5
    rw [hy₁, hy₂]
    simp only [hq, hv, hX0]
    unfold pU
    rw [h6, varpi_shift, add_zero]
  have heq := pendulum_unique (K := fun t => KzV M f z ε (Two.shiftA α (ν, 1 / h) t))
    (a := -tStar) (b := 0) (R := max R₁ R₂) (κ := CKb M f R₀)
    (fun t => hK _ (Two.shiftA_mem hα _ t)) hc₁ hc₂
    (fun t ht => (hd₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hd₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hR₁ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
    (fun t ht => (hR₂ t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)) hstart hm0
  -- the end points
  rw [hy₁, hy₂] at heq
  simp only [Prod.mk.injEq, Two.shiftA_zero] at heq
  obtain ⟨h5, h6⟩ := heq
  have hXu : X 0 = u := by
    refine q0C_injOn_strip ?_ hu (h5.symm.trans hq0)
    have h7 := (Complex.abs_im_le_norm _).trans (hUX 0 hm0).2.2.1
    rw [hU0, Complex.sub_im] at h7
    have h8 : |(X 0).im| ≤ |u₀.im| + |(X 0).im - u₀.im| := by
      have := abs_add_le u₀.im ((X 0).im - u₀.im)
      rwa [add_sub_cancel] at this
    change |(X 0).im| < π / 2
    have h9 : dltU u₀ = aSing - |u₀.im| := rfl
    have h10 : aSing = π / 2 := rfl
    linarith
  rw [← hq0, h6, hXu]

/-- The uniqueness of `p^u` in the range of Lemma 5.3, item 2: `u₀ ∈ 𝒰^{1/8}_κ`,
`|ε| ≤ c₃(κh)^{Λ+2}`. -/
theorem lemma_5_3_unique_item2 {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ κS : ℝ, 0 < κS ∧ ∀ κ : ℝ, κS ≤ κ → ∃ c₃ h₄ : ℝ, 0 < c₃ ∧ 0 < h₄ ∧
      ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ,
        epsN ε ≤ c₃ * (κ * h) ^ (LamP + 2) → ∀ α ∈ polyStrip 1, ∀ u₀ ∈ Uset (1 / 8) κ h,
          ∀ q v : ℝ → ℂ, IsPerturbed M f h ν z ε α u₀ q v → ∀ u : ℂ, |u.im| < π / 2 →
            q 0 = q0C u → v 0 + varpi M h z α.2 0 * Complex.sin (q0C u) = pU M f h ν u α z ε := by
  obtain ⟨κS, c₃, h₄, hκS, hc₃, hh₄, H⟩ := lemma_5_3_unique hM f hR₀
  refine ⟨κS, hκS, fun κ hκ => ⟨c₃, min h₄ (1 / κ), hc₃, ?_,
    fun h hh hlt ν z hz ε hε α hα u₀ hu₀ => H κ hκ h hh (hlt.trans_le (min_le_left _ _)) ν z hz α hα
      u₀ hu₀ ε (hε.trans ?_)⟩⟩
  · have : 0 < κ := hκS.trans_le hκ
    positivity
  have hκ0 : 0 < κ := hκS.trans_le hκ
  have h1 : κ * h ≤ 1 := by
    have h2 := (hlt.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hκ0] at h2
    linarith
  have h3 : (κ * h) ^ (LamP + 2) ≤ (κ * h) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) h1 (by unfold LamP; norm_num)
  have h4 : (κ * h) ^ 2 ≤ dltU u₀ ^ 2 := pow_le_pow_left₀ (by positivity) hu₀.1 2
  gcongr
  exact h3.trans h4

/-- The uniqueness of `p^u` near the real labels, in the range of Lemma 5.3, item 3: `|u₀| ≤ a/16`
and `|ε| ≤ e₂`, where `e₂` does not depend on `h`. (The labels of `lemma_5_3_item3` satisfy
`|u₀| ≤ |u| + a/32 ≤ 3a/64`.) -/
theorem lemma_5_3_unique_item3 {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ e₂ h₄ : ℝ, 0 < e₂ ∧ 0 < h₄ ∧ ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ε : ι → ℂ, epsN ε ≤ e₂ → ∀ α ∈ polyStrip 1, ∀ u₀ : ℂ, ‖u₀‖ ≤ aSing / 16 →
        ∀ q v : ℝ → ℂ, IsPerturbed M f h ν z ε α u₀ q v → ∀ u : ℂ, |u.im| < π / 2 →
          q 0 = q0C u → v 0 + varpi M h z α.2 0 * Complex.sin (q0C u) = pU M f h ν u α z ε := by
  obtain ⟨κS, c₃, h₄, hκS, hc₃, hh₄, H⟩ := lemma_5_3_unique hM f hR₀
  refine ⟨c₃, min h₄ (1 / κS), hc₃, by positivity, fun h hh hlt ν z hz ε hε α hα u₀ hu₀ => ?_⟩
  have h1 : κS * h ≤ 1 := by
    have h2 := (hlt.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hκS] at h2
    linarith
  have ha := three_half_lt_aSing
  have h3 : 15 / 16 * aSing ≤ dltU u₀ := by
    have := (Complex.abs_im_le_norm u₀).trans hu₀
    unfold dltU
    linarith
  have h4 : 1 ≤ dltU u₀ := by linarith
  refine H κS le_rfl h hh (hlt.trans_le (min_le_left _ _)) ν z hz α hα u₀
    ⟨h1.trans h4, ((Complex.abs_re_le_norm u₀).trans hu₀).trans (by linarith)⟩ ε (hε.trans ?_)
  exact le_mul_of_one_le_right hc₃.le (one_le_pow₀ h4)

end

end Separatrix.Dynamics
