module

public import Separatrix.Dynamics.PaperFar
public import Separatrix.Dynamics.OsgoodProd

/-!
# Lemma 5.3, items 2 and 3, in the form of the paper

Section 5.3. The background is `zM`, the weak perturbation `V = Σ_i ε_i f_i`.

* `tStar`: the time `t_* = (8/7)(ϱ₁' + 2)`; `IsBgLabel`: the background label trajectory `U`,
  `U(0) = u₀`; `IsPerturbed`: **the perturbed solution** `(q, v)` with the label `u₀` and the phases
  `α`: on `[-t_*, 0]` it solves system (5.6), and at `t = -t_*` it starts on the local manifold over
  the point `U(-t_*)` (formula (5.14)).
* `pU`: the function `p^u(u, α; z, ε) = ∂_u F/ψ₀` for the solution `F` of the Hamilton–Jacobi
  equation (6.4).
* `exists_perturbed`: **the point `(q⁰(u), p^u(u, α))` is the endpoint of a perturbed solution.**
* `pU_props`: the analyticity in `(u, α, z, ε)` and the bound of `p^u - p^u_B`.
* `lemma_5_3_item2`, `lemma_5_3_item3`: **Lemma 5.3, items 2 and 3**.

The proof differs from the paper: there `p^u` is obtained by inverting the map from the label `u₀`
to the label of the endpoint, here it is given by the solution of (6.4), and for every `u` the
label `u₀` is found by following the graph of `F` back to `t = -t_*` and then the background
trajectory forward to `t = 0`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

/-- `t_* = (8/7)(ϱ₁' + 2)`, `ϱ₁' = rho1' 1 (1/10)` (the threshold of Lemma 5.2, item 4). -/
def tStar : ℝ := 8 / 7 * (rho1' 1 (1 / 10) + 2)

theorem two_le_rho1' : (2 : ℝ) ≤ rho1' 1 (1 / 10) := (le_max_right _ _).trans (le_max_left _ _)

theorem tStar_ge : rho1' 1 (1 / 10) + 2 ≤ tStar := by
  have := two_le_rho1'
  unfold tStar
  linarith

theorem tStar_pos : 0 < tStar := by linarith [two_le_rho1', tStar_ge]

section

variable {ι : Type*} [Fintype ι]

/-- **The background label trajectory** of Lemma 5.1 with `U(0) = u₀`: `U' = 1 + E^u(U, θ + t/h)` on
`[-t_*, 0]`, in the tube `|U - u₀ - t| ≤ d(t)/8`, `d(t) = δ(u₀) + |t|`. -/
def IsBgLabel (M : TrigPoly) (h : ℝ) (z θ u₀ : ℂ) (U : ℝ → ℂ) : Prop :=
  U 0 = u₀ ∧ ∀ t ∈ Icc (-tStar) 0, HasDerivAt U (1 + Eu (TSol M h) (U t) (θ + t / h) z) t ∧
    ‖U t - u₀ - t‖ ≤ (dltU u₀ + |t|) / 8

/-- `(q, v)` is the perturbed solution over the background label trajectory `U`: it solves system
(5.6) on `[-t_*, 0]`, `q(-t_*) = q⁰(U(-t_*))` and `v(-t_*) = Γ(q(-t_*), α - ωt_*; z, ε)`
(formula (5.14)). -/
def IsPerturbedOver (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (α : ℂ × ℂ)
    (U q v : ℝ → ℂ) : Prop :=
  q (-tStar) = q0C (U (-tStar)) ∧
  v (-tStar) = Gam M f h ν (q0C (U (-tStar))) (Two.shiftA α (ν, 1 / h) (-tStar)) z ε ∧
  ∀ t ∈ Icc (-tStar) 0, HasDerivAt q (v t + varpi M h z α.2 t * Complex.sin (q t)) t ∧
    HasDerivAt v ((1 + Vweak f ε (Two.shiftA α (ν, 1 / h) t)) * Complex.sin (q t)
      - varpi M h z α.2 t * Complex.cos (q t) * (v t + varpi M h z α.2 t * Complex.sin (q t))) t

/-- **The perturbed solution** of Section 5.3 with the label `u₀` and the phases `α`. For
`t ≤ -t_*` it is continued by the solution of Lemma 5.2. -/
def IsPerturbed (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (α : ℂ × ℂ)
    (u₀ : ℂ) (q v : ℝ → ℂ) : Prop :=
  ∃ U : ℝ → ℂ, IsBgLabel M h z α.2 u₀ U ∧ IsPerturbedOver M f h ν z ε α U q v

/-- **The function `p^u(u, α; z, ε)`** of Lemma 5.3. -/
def pU (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (u : ℂ) (α : ℂ × ℂ) (z : ℂ) (ε : ι → ℂ) : ℂ :=
  Two.Pgr (FW M f h ν z ε) (u, α)

/-- The parameters for which the constructions apply: `K(h + r) ≤ ρ ≤ 1/4`, `K r ≤ ρ²`. -/
def ParOK (K ρ h r : ℝ) : Prop :=
  0 < h ∧ 0 < r ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ K * (h + r) ≤ ρ ∧ K * r ≤ ρ ^ 2

/-- The trajectories used in Lemma 5.3: `U` is the label trajectory of `F` with `U(0) = u`, and `X`
is the background label trajectory with `X(-t_*) = U(-t_*)`; it stays at a distance at most
`δ(u)/32` from `U`. -/
theorem exists_two_labels {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K h₁ : ℝ, 0 < K ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ε : ι → ℂ, epsN ε ≤ r →
        (h * R₀ * gNorm M 1 ≤ 1 / 450 ∧ CVw f 1 * epsN ε ≤ 1 / 200) ∧
        (∃ B B' : ℝ, Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε)) ∧
        Two.HJfar (KzV M f z ε) (ν, 1 / h) 1 (FW M f h ν z ε) ∧
        ∀ α ∈ polyStrip 1, ∀ u : ℂ, 2 * ρ ≤ dltU u → |u.re| ≤ 1 / 32 * dltU u →
          ∃ U X : ℝ → ℂ, U 0 = u ∧ X (-tStar) = U (-tStar) ∧ ∀ t ∈ Icc (-tStar) 0,
            (HasDerivAt U (1 + Two.Efun (FW M f h ν z ε) (U t, Two.shiftA α (ν, 1 / h) t)) t ∧
              ‖U t - u - t‖ ≤ min ((dltU u + |t|) / 16) (1 / 20) ∧ ‖U t - u - t‖ ≤ |t| / 32 ∧
              U t ∈ Two.Drho ρ ∧ ((U t).re < 0 ∨ |(U t).im| < π / 2)) ∧
            HasDerivAt X (1 + Eu (TSol M h) (X t) (α.2 + t / h) z) t ∧
              ‖X t - U t‖ ≤ dltU u / 32 := by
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
  have hdiff : ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1, ‖Two.Efun (FW M f h ν z 0) p
      - Two.Efun (FW M f h ν z ε) p‖ ≤ (1 + ‖Complex.tanh p.1‖) * (8 * C * r) := by
    intro p hp
    refine ((hsol ρ h (max h r) hh hh1 hρ (by linarith) (by linarith) (by nlinarith) ν).2.1 hmax1 z
      hz ε (hε.trans hmax2) p hp).trans ?_
    gcongr
  have hDsub : Dloc 1 ⊆ Two.Drho ρ := subset_union_left
  have hfar : Two.HJfar (KzV M f z ε) (ν, 1 / h) 1 (FW M f h ν z ε) := by
    refine hF.far hDsub (by positivity) ?_
    calc (2 + 1 / Real.sinh 1) * (C * (h + r))
        = 10 * (2 + 1 / Real.sinh 1) * C * (h + r) / 10 := by ring
      _ ≤ 1 / 10 := by linarith
  refine ⟨⟨by nlinarith, ?_⟩, ⟨_, _, hF⟩, hfar, fun α hα u hδρ hre => ?_⟩
  · have : CVw f 1 * epsN ε ≤ CVw f 1 * r := by gcongr
    nlinarith
  have ha2 := aSing_lt_two
  have hδa : dltU u ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u.im]
  have hδ : 0 < dltU u := by linarith
  -- the label trajectory of `F` with `U(0) = u`
  have hre8 : |u.re| ≤ 1 / 8 * dltU u := by linarith
  have e1 : Two.CT tStar * (C * (h + r)) = T * (h + r) := by rw [hTd]; ring
  have hTh : 0 ≤ T * (h + r) := by positivity
  have hTt : 0 ≤ T * (h + r) * tStar := by positivity
  have k3' : 40 * (T * (h + r)) + 40 * (T * (h + r) * tStar) ≤ ρ := by
    calc _ = 40 * T * (1 + tStar) * (h + r) := by ring
      _ ≤ ρ := k3
  obtain ⟨U, hU0, hU⟩ := hF.exists_label hρ.le (by positivity) hT.le hδ hδρ hre8 hα
    (by rw [e1]; linarith) (by rw [e1]; linarith)
  -- the background trajectory with the same point at `t = -t_*`
  have k4 : 1536 * T * (2 + tStar) * r ≤ ρ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) hr.le).trans hKr
  have hρδ : ρ ^ 2 ≤ dltU u ^ 2 := pow_le_pow_left₀ hρ.le (by linarith) 2
  obtain ⟨X, hX0, hX⟩ := Two.forward_label hF₀ hρ.le (by positivity)
    (by positivity : 0 < 8 * C * r) hdiff hT.le hδ hδρ hre8 hα
    (by
      have h1 : Two.CT tStar * (C * (h + 0)) ≤ T * (h + r) := by
        rw [hTd, add_zero, ← mul_assoc]
        gcongr
        linarith
      linarith)
    (by
      calc 192 * (Two.CT tStar * (8 * C * r)) * (dltU u + tStar)
          = 1536 * T * (dltU u + tStar) * r := by rw [hTd]; ring
        _ ≤ 1536 * T * (2 + tStar) * r := by gcongr; linarith
        _ ≤ dltU u ^ 2 := k4.trans hρδ)
    (fun t ht => ⟨(hU t ht).1, (hU t ht).2.2.2⟩)
  have hUmem : ∀ t ∈ Icc (-tStar) 0, U t ∈ Two.Drho ρ ∧ ((U t).re < 0 ∨ |(U t).im| < π / 2) := by
    intro t ht
    refine Two.tube_mem hδ hδρ hre8 ht.2 ht.1 ?_
    have h1 := (hU t ht).2.2.2
    rw [← sub_sub]
    linarith [abs_nonneg t]
  have hXmem : ∀ t ∈ Icc (-tStar) 0, X t ∈ Two.Drho ρ := by
    intro t ht
    refine (Two.tube_mem hδ hδρ hre8 ht.2 ht.1 ?_).1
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
  refine ⟨U, X, hU0, hX0, fun t ht => ⟨⟨(hU t ht).1, (hU t ht).2.2.1, (hU t ht).2.2.2,
    hUmem t ht⟩, (hX t ht).1.congr_deriv ?_, (hX t ht).2⟩⟩
  rw [hzero ρ h hh hlt (by nlinarith) hρ4 z hz ν (X t) (hXmem t ht) _
    (Two.shiftA_mem hα _ t), hshift]

/-- **The point `(q⁰(u), p^u(u, α))` is the endpoint of a perturbed solution** with the phases `α`:
there is `K` depending only on `M`, `f`, `R₀` such that for `ParOK K ρ h r`, `|z| ≤ R₀`, `|ε| ≤ r`,
`α ∈ 𝕋²₁` and labels `u` with `δ(u) ≥ 2ρ`, `|Re u| ≤ δ(u)/32` there is a label `u₀`,
`|u₀ - u| ≤ δ(u)/32`, whose perturbed solution ends at `q = q⁰(u)`, `p = v + ϖ sin q = p^u`. -/
theorem exists_perturbed {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K h₁ : ℝ, 0 < K ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ε : ι → ℂ, epsN ε ≤ r → ∀ α ∈ polyStrip 1, ∀ u : ℂ, 2 * ρ ≤ dltU u →
        |u.re| ≤ 1 / 32 * dltU u → ∃ u₀ : ℂ, ‖u₀ - u‖ ≤ dltU u / 32 ∧ ∃ q v : ℝ → ℂ,
          IsPerturbed M f h ν z ε α u₀ q v ∧ q 0 = q0C u ∧
            v 0 + varpi M h z α.2 0 * Complex.sin (q0C u) = pU M f h ν u α z ε := by
  obtain ⟨K, h₁, hK, hh₁, hmain⟩ := exists_two_labels hM f hR₀
  refine ⟨K, h₁, hK, hh₁, fun ρ h r hpar hlt ν z hz ε hε α hα u hδρ hre => ?_⟩
  obtain ⟨⟨hϖ, hεV⟩, ⟨B, B', hF⟩, hfar, hlab⟩ := hmain ρ h r hpar hlt ν z hz ε hε
  obtain ⟨U, X, hU0, hX0, hUX⟩ := hlab α hα u hδρ hre
  obtain ⟨hh, hr, hρ, hρ4, -, -⟩ := hpar
  have hT := tStar_pos
  have hδ : 0 < dltU u := by linarith
  have ha2 := aSing_lt_two
  have hδa : dltU u ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u.im]
  have hm0 : (0 : ℝ) ∈ Icc (-tStar) 0 := ⟨by linarith, le_rfl⟩
  have hmT : -tStar ∈ Icc (-tStar) 0 := ⟨le_rfl, by linarith⟩
  have hu₀ : ‖X 0 - u‖ ≤ dltU u / 32 := by
    have h1 := (hUX 0 hm0).2.2
    rwa [hU0] at h1
  have hδ₀ : 31 / 32 * dltU u ≤ dltU (X 0) := by
    have h1 := (Complex.abs_im_le_norm (X 0 - u)).trans hu₀
    rw [Complex.sub_im] at h1
    have h2 : |(X 0).im| ≤ |u.im| + |(X 0).im - u.im| := by
      have := abs_add_le u.im ((X 0).im - u.im)
      rwa [add_sub_cancel] at this
    unfold dltU at h1 ⊢
    linarith
  have hshift : ∀ t : ℝ, (Two.shiftA α (ν, 1 / h) t).2 = α.2 + t / h := fun t => by
    unfold Two.shiftA
    push_cast
    ring
  -- the solution on the graph of `F`
  have hmot : ∀ t ∈ Icc (-tStar) 0,
      HasDerivAt (fun s => q0C (U s)) (pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z ε) t ∧
      HasDerivAt (fun s => pU M f h ν (U s) (Two.shiftA α (ν, 1 / h) s) z ε)
        ((1 + z * M.evalC (α.2 + t / h) + Vweak f ε (Two.shiftA α (ν, 1 / h) t))
          * Complex.sin (q0C (U t))) t := by
    intro t ht
    obtain ⟨⟨h3, -, -, h4, h5⟩, -⟩ := hUX t ht
    obtain ⟨h1, h2⟩ := hF.hasDerivAt_graph hρ.le hα h4 h5 h3
    refine ⟨h1, h2.congr_deriv ?_⟩
    unfold KzV
    rw [hshift]
  refine ⟨X 0, hu₀, fun t => q0C (U t), fun t => pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z ε
    - varpi M h z α.2 t * Complex.sin (q0C (U t)), ⟨X, ⟨rfl, fun t ht => ⟨(hUX t ht).2.1, ?_⟩⟩,
      ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · -- the tube
    have h1 := (hUX t ht).1.2.2.1
    have h2 := (hUX t ht).2.2
    have e : X t - X 0 - t = (X t - U t) + (U t - u - t) + (u - X 0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_sub_rev u (X 0)]
    linarith [abs_nonneg t]
  · -- `q(-t_*)`
    simp only [hX0]
  · -- `v(-t_*)`
    have h1 := (hUX _ hmT).1.2.1
    have h2 : (U (-tStar)).re ≤ -rho1' 1 (1 / 10) := by
      have h3 := (Complex.abs_re_le_norm _).trans (h1.trans (min_le_right _ _))
      have h4 : (U (-tStar) - u - ((-tStar : ℝ) : ℂ)).re = (U (-tStar)).re - u.re + tStar := by
        simp
      rw [h4] at h3
      have h5 := abs_le.mp h3
      have h6 := abs_le.mp hre
      linarith [tStar_ge]
    obtain ⟨-, h3⟩ := graph_far_eq_Gam hM f hh hz hρ.le hF hfar hϖ hεV
      (Two.shiftA_mem hα (ν, 1 / h) (-tStar)) h2
    simp only [hX0]
    unfold pU
    rw [h3, varpi_shift, add_zero]
    ring
  · -- the first equation of (5.6)
    refine (hmot t ht).1.congr_deriv ?_
    ring
  · -- the second equation of (5.6)
    obtain ⟨h1, h2⟩ := hmot t ht
    have h3 := hasDerivAt_varpi hM hh.ne' z α.2 t
    have h4 := (Complex.hasDerivAt_sin (q0C (U t))).comp t h1
    refine (h2.sub (h3.mul h4)).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  · simp only [hU0]
  · simp only [hU0, Two.shiftA_zero]
    ring

/-! ## The analyticity and the bound of `p^u - p^u_B` -/

/-- **`p^u` is analytic in `(u, α, z, ε)`** on `D_ρ × 𝕋²₁ × {|z| < R₀, |ε| < r}`,
`K₀(h + r) ≤ ρ ≤ 1`, and `|p^u - p^u_B| ≤ C|ε| |ψ₀|(1 + |tanh u|)`, `p^u_B = ψ₀(1 + E^u)`. -/
theorem pU_props {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ K C h₁ : ℝ, 0 < K ∧ 0 < C ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → ∀ ν : ℝ,
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => pU M f h ν p.1.1 p.1.2 p.2.1 p.2.2)
        ((Two.Drho ρ ×ˢ polyStrip 1) ×ˢ {q | ‖q.1‖ < R₀ ∧ epsN q.2 < r}) ∧
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ r → ∀ α ∈ polyStrip 1, ∀ u ∈ Two.Drho ρ,
        ‖pU M f h ν u α z ε - psi0 u * (1 + Eu (TSol M h) u α.2 z)‖
          ≤ C * epsN ε * (‖psi0 u‖ * (1 + ‖Complex.tanh u‖)) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  obtain ⟨K₁, h₁, hK₁, hh₁, hzero⟩ := Efun_zero_eq_TSol hM f hR₀
  refine ⟨2 * K₀ + K₁, 8 * C, h₁, by linarith, by positivity, hh₁, ?_⟩
  rintro ρ h r ⟨hh, hr, hρ, hρ4, hKρ, -⟩ hlt ν
  have hh1 : h ≤ 1 := by nlinarith
  obtain ⟨hs1, -, hs3⟩ := hsol ρ h r hh hh1 hρ (by linarith) hr.le (by nlinarith) ν
  have hmax1 : h ≤ max h r := le_max_left _ _
  have hmax3 : max h r ≤ h + r := max_le (by linarith) (by linarith)
  obtain ⟨-, hs2, -⟩ := hsol ρ h (max h r) hh hh1 hρ (by linarith) (by linarith) (by nlinarith) ν
  refine ⟨?_, fun z hz ε hε α hα u hu => ?_⟩
  · -- Osgood's lemma for the product of the spaces of `(u, α)` and of `(z, ε)`
    have hO1 : IsOpen (Two.Drho ρ ×ˢ polyStrip 1) :=
      (Two.isOpen_Drho ρ).prod (isOpen_polyStrip 1)
    have hO2 : IsOpen {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < r} := by
      have h1 : IsOpen {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀} :=
        isOpen_lt continuous_fst.norm continuous_const
      have h2 : IsOpen {q : ℂ × (ι → ℂ) | epsN q.2 < r} :=
        isOpen_lt (continuous_epsN.comp continuous_snd) continuous_const
      exact h1.inter h2
    refine osgood_prod (hO1.prod hO2) ?_ ?_ ?_
    · -- the local bound
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      have hψ : ContinuousAt psi0 p.1 :=
        (hasDerivAt_psi0 (Two.cosh_ne_zero_Drho hρ.le hp.1)).continuousAt
      have hth : ContinuousAt Complex.tanh p.1 := by
        have h1 := Two.cosh_ne_zero_Drho hρ.le hp.1
        have e : Complex.tanh = fun w => Complex.sinh w / Complex.cosh w :=
          funext fun w => Complex.tanh_eq_sinh_div_cosh w
        rw [e]
        exact Complex.continuous_sinh.continuousAt.div Complex.continuous_cosh.continuousAt h1
      have hc : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) =>
          ‖psi0 x.1.1‖ * (1 + (1 + ‖Complex.tanh x.1.1‖) * (C * (h + r)))) (p, q) := by
        have h2 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => x.1.1) (p, q) :=
          (continuous_fst.comp continuous_fst).continuousAt
        have h3 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => psi0 x.1.1) (p, q) :=
          ContinuousAt.comp (g := psi0) (f := fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => x.1.1) hψ h2
        have h4 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => Complex.tanh x.1.1) (p, q) :=
          ContinuousAt.comp (g := Complex.tanh)
            (f := fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => x.1.1) hth h2
        exact h3.norm.mul (continuousAt_const.add ((continuousAt_const.add h4.norm).mul
          continuousAt_const))
      refine ⟨‖psi0 p.1‖ * (1 + (1 + ‖Complex.tanh p.1‖) * (C * (h + r))) + 1, ?_⟩
      filter_upwards [hc.eventually (eventually_lt_nhds (lt_add_one _)),
        (hO1.prod hO2).mem_nhds ⟨hp, hq⟩] with x hx hxD
      have hIs := hs1 x.2.1 hxD.2.1.le x.2.2 hxD.2.2.le
      have h2 := Two.Pgr_eq' (F := FW M f h ν x.2.1 x.2.2) hρ.le (p := (x.1.1, x.1.2)) hxD.1.1
      have h3 := hIs.norm_Efun_le hρ.le (p := (x.1.1, x.1.2)) hxD.1
      refine le_trans ?_ hx.le
      unfold pU
      rw [h2, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one]
      linarith
    · -- the lines in `(u, α)`
      rintro ⟨p, q⟩ ⟨hp, hq⟩ v
      have hIs := hs1 q.1 hq.1.le q.2 hq.2.le
      have h1 := (hIs.analyticAt_Pgr hρ.le hp).differentiableAt
      refine DifferentiableAt.comp (g := Two.Pgr (FW M f h ν q.1 q.2))
        (f := fun ζ : ℂ => p + ζ • v) 0 ?_ (by fun_prop)
      rw [zero_smul, add_zero]
      exact h1
    · -- the lines in `(z, ε)`
      rintro ⟨p, q⟩ ⟨hp, hq⟩ v
      have hcont : Continuous fun ζ : ℂ => q + ζ • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hZ : IsOpen {ζ : ℂ | q + ζ • v ∈ {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < r}} :=
        hO2.preimage hcont
      have h1 := (hs3 _ hZ (fun ζ => (q + ζ • v).1) (fun ζ => (q + ζ • v).2)
        (Differentiable.differentiableOn (by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          fun_prop))
        (fun i => Differentiable.differentiableOn (by
          simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop)) (fun ζ hζ => ⟨hζ.1.le, hζ.2.le⟩) p hp).2
      have h0 : (0 : ℂ) ∈ {ζ : ℂ | q + ζ • v ∈ {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < r}} := by
        simpa using hq
      have h2 := (h1.differentiableAt (hZ.mem_nhds h0)).div_const (psi0 p.1)
      exact h2
  · -- the bound
    have hp : ((u, α) : ℂ × ℂ × ℂ) ∈ Two.Drho ρ ×ˢ polyStrip 1 := ⟨hu, hα⟩
    have h1 := hs2 hmax1 z hz ε (hε.trans (le_max_right _ _)) _ hp
    have h2 := hzero ρ h hh hlt (by nlinarith) hρ4 z hz ν u hu α hα
    have h3 := Two.Pgr_eq' (F := FW M f h ν z ε) hρ.le (p := (u, α)) hu
    unfold pU
    rw [h3, ← h2]
    have e : psi0 u * (1 + Two.Efun (FW M f h ν z ε) (u, α))
        - psi0 u * (1 + Two.Efun (FW M f h ν z 0) (u, α))
        = -(psi0 u * (Two.Efun (FW M f h ν z 0) (u, α) - Two.Efun (FW M f h ν z ε) (u, α))) := by
      ring
    simp only [e, norm_neg, norm_mul]
    calc ‖psi0 u‖ * ‖Two.Efun (FW M f h ν z 0) (u, α) - Two.Efun (FW M f h ν z ε) (u, α)‖
        ≤ ‖psi0 u‖ * ((1 + ‖Complex.tanh u‖) * (8 * C * epsN ε)) := by gcongr
      _ = _ := by ring

/-- `|ψ₀(u)|(1 + |tanh u|) ≤ C/δ(u)²` for `|Re u| ≤ δ(u)/8`. -/
theorem exists_psi_tanh_bound : ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, 0 < dltU u → |u.re| ≤ 1 / 8 * dltU u →
    ‖psi0 u‖ * (1 + ‖Complex.tanh u‖) ≤ C / dltU u ^ 2 := by
  have ha := aSing_pos
  have hCT := Two.CT_pos le_rfl
  refine ⟨(6 + 8 * aSing) * Two.CT 0, by positivity, fun u hδ hre => ?_⟩
  have hu₀ : u ∈ Uset (1 / 8) (dltU u) 1 := ⟨by rw [mul_one], hre⟩
  have e : u + ((0 : ℝ) : ℂ) + 0 = u := by simp
  have h1 := Two.one_add_tanh_tube (ξ := 0) (t := 0) (tS := 0) hδ hre le_rfl (by simp)
    (by rw [norm_zero]; positivity)
  rw [e, abs_zero, add_zero] at h1
  have h2 : ‖psi0 u‖ ≤ (6 + 8 * aSing) / dltU u := by
    rcases le_or_gt (dltU u) 1 with h3 | h3
    · have h4 := (lemma_5_1_item4_point' (ξ := 0) (t := 0) hu₀ (by linarith) le_rfl
        (by rw [norm_zero]; positivity) (by simpa using hδ) (by simpa using h3)).1
      rw [e, abs_zero, add_zero] at h4
      refine h4.trans ?_
      gcongr
      linarith
    · have h4 := (lemma_5_1_item4_far' (ξ := 0) (t := 0) (tS := 0) hu₀ (by linarith) le_rfl
        (by simp) (by rw [norm_zero]; positivity) (by simpa using h3)).1
      rw [e, abs_zero, add_zero, add_zero] at h4
      refine h4.trans ?_
      gcongr
      linarith
  calc ‖psi0 u‖ * (1 + ‖Complex.tanh u‖) ≤ (6 + 8 * aSing) / dltU u * (Two.CT 0 / dltU u) := by
        gcongr
    _ = _ := by ring

theorem ParOK.mono {K K' ρ h r : ℝ} (hK : K ≤ K') (H : ParOK K' ρ h r) : ParOK K ρ h r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨h1, h2, h3, h4, (mul_le_mul_of_nonneg_right hK (by linarith)).trans h5,
    (mul_le_mul_of_nonneg_right hK h2.le).trans h6⟩

/-! ## Lemma 5.3, items 2 and 3 -/

/-- The exponent `Λ = 2C_S + 1 = 93` of Lemma 5.3 (`C_S = 46`). -/
def LamP : ℕ := 93

/-- **Lemma 5.3, item 2**: there is `κ_*` such that for every `κ ≥ κ_*` there are `C₄, c₃, h₄ > 0`
such that for `0 < h < h₄` and every `ν` the function `p^u(u, α; z, ε)` is analytic in all arguments
on `𝒰^{1/32}_{4κ} × 𝕋²_σ` for `|z| < R₀`, `|ε| < c₃(κh)^{Λ+2}`, and for `|z| ≤ R₀`,
`|ε| ≤ c₃(κh)^{Λ+2}`:
* the point `(q⁰(u), p^u(u, α))` is the endpoint of a perturbed solution with the phases `α` and a
  label `u₀ ∈ 𝒰^{1/8}_κ`, `|u₀ - u| ≤ δ(u)/32`;
* `|p^u - p^u_B| ≤ C₄|ε|δ(u)^{-Λ-2}`, `p^u_B = ψ₀(1 + E^u)` (formula (5.16)).
Here `σ = 1`. -/
theorem lemma_5_3_item2 {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ κS : ℝ, 0 < κS ∧ ∀ κ : ℝ, κS ≤ κ → ∃ C₄ c₃ h₄ : ℝ, 0 < C₄ ∧ 0 < c₃ ∧ 0 < h₄ ∧
      ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ,
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => pU M f h ν p.1.1 p.1.2 p.2.1 p.2.2)
          ((Uset (1 / 32) (4 * κ) h ×ˢ polyStrip 1) ×ˢ
            {q | ‖q.1‖ < R₀ ∧ epsN q.2 < c₃ * (κ * h) ^ (LamP + 2)}) ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ c₃ * (κ * h) ^ (LamP + 2) → ∀ α ∈ polyStrip 1,
          ∀ u ∈ Uset (1 / 32) (4 * κ) h,
            (∃ u₀ ∈ Uset (1 / 8) κ h, ‖u₀ - u‖ ≤ dltU u / 32 ∧
              ∃ q v : ℝ → ℂ, IsPerturbed M f h ν z ε α u₀ q v ∧
              q 0 = q0C u ∧ v 0 + varpi M h z α.2 0 * Complex.sin (q0C u) = pU M f h ν u α z ε) ∧
            ‖pU M f h ν u α z ε - psi0 u * (1 + Eu (TSol M h) u α.2 z)‖
              ≤ C₄ * epsN ε * (1 / dltU u) ^ (LamP + 2) := by
  obtain ⟨K₁, h₁, hK₁, hh₁, hend⟩ := exists_perturbed hM f hR₀
  obtain ⟨K₂, C, h₂, hK₂, hC, hh₂, hprop⟩ := pU_props hM f hR₀
  obtain ⟨CP, hCP, hψt⟩ := exists_psi_tanh_bound
  obtain ⟨K, hK⟩ : ∃ K, K = max K₁ K₂ := ⟨_, rfl⟩
  have hK1 : K₁ ≤ K := hK ▸ le_max_left _ _
  have hK2 : K₂ ≤ K := hK ▸ le_max_right _ _
  have hK0 : 0 < K := hK₁.trans_le hK1
  refine ⟨2 * K, by positivity, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := by linarith
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = min (1 / K) (1 / κ) := ⟨_, rfl⟩
  have hc0 : 0 < c₃ := by rw [hc₃]; positivity
  have hcK : c₃ * K ≤ 1 := by
    have h1 : c₃ ≤ 1 / K := hc₃ ▸ min_le_left _ _
    rwa [le_div_iff₀ hK0] at h1
  have hcκ : c₃ * κ ≤ 1 := by
    have h1 : c₃ ≤ 1 / κ := hc₃ ▸ min_le_right _ _
    rwa [le_div_iff₀ hκ0] at h1
  refine ⟨C * CP * 2 ^ LamP, c₃, min (min h₁ h₂) (1 / (4 * κ)), by positivity, hc0,
    by positivity, fun h hh hlt ν => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hκh : 0 < κ * h := by positivity
  have hκh4 : κ * h ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at l3
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = c₃ * (κ * h) ^ (LamP + 2) := ⟨_, rfl⟩
  have hpar : ParOK K (κ * h) h r := by
    have h1 : (κ * h) ^ (LamP + 2) ≤ (κ * h) ^ 2 :=
      pow_le_pow_of_le_one hκh.le (by linarith) (by unfold LamP; norm_num)
    have h2 : (κ * h) ^ 2 ≤ κ * h := by nlinarith
    have hrh : r ≤ h := by
      calc r ≤ c₃ * (κ * h) := by rw [hr]; gcongr; exact h1.trans h2
        _ = c₃ * κ * h := by ring
        _ ≤ 1 * h := by gcongr
        _ = h := one_mul h
    refine ⟨hh, by rw [hr]; positivity, hκh, hκh4, ?_, ?_⟩
    · calc K * (h + r) ≤ K * (h + h) := by gcongr
        _ = 2 * K * h := by ring
        _ ≤ κ * h := by gcongr
    · calc K * r = c₃ * K * (κ * h) ^ (LamP + 2) := by rw [hr]; ring
        _ ≤ 1 * (κ * h) ^ 2 := by gcongr
        _ = (κ * h) ^ 2 := one_mul _
  have hU : ∀ u ∈ Uset (1 / 32) (4 * κ) h, 0 < dltU u ∧ 2 * (κ * h) ≤ dltU u ∧
      |u.re| ≤ 1 / 8 * dltU u ∧ u ∈ Two.Drho (κ * h) := by
    rintro u ⟨h1, h2⟩
    have h3 : 0 < dltU u := by nlinarith
    have h4 : |u.re| ≤ 1 / 8 * dltU u := by linarith
    refine ⟨h3, by nlinarith, h4, ?_⟩
    exact (Two.tube_mem (t := 0) (tS := 0) (x := u) h3 (by nlinarith) h4 le_rfl (by simp)
      (by simp only [Complex.ofReal_zero, add_zero, sub_self, norm_zero]; positivity)).1
  obtain ⟨han, hbd⟩ := hprop (κ * h) h r (hpar.mono hK2) l2 ν
  rw [← hr]
  refine ⟨han.mono (prod_mono (prod_mono (fun u hu => (hU u hu).2.2.2) subset_rfl) subset_rfl),
    fun z hz ε hε α hα u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨h3, h4, -, -⟩ := hU u hu
    obtain ⟨u₀, hu₀, q, v, hqv⟩ := hend (κ * h) h r (hpar.mono hK1) l1 ν z hz ε hε α hα u h4 hu.2
    refine ⟨u₀, ⟨?_, ?_⟩, hu₀, q, v, hqv⟩
    · have h5 := (Complex.abs_im_le_norm (u₀ - u)).trans hu₀
      rw [Complex.sub_im] at h5
      have h6 : |u₀.im| ≤ |u.im| + |u₀.im - u.im| := by
        have := abs_add_le u.im (u₀.im - u.im)
        rwa [add_sub_cancel] at this
      unfold dltU at h3 h4 h5 ⊢
      linarith
    · have h5 := (Complex.abs_im_le_norm (u₀ - u)).trans hu₀
      rw [Complex.sub_im] at h5
      have h6 : |u₀.im| ≤ |u.im| + |u₀.im - u.im| := by
        have := abs_add_le u.im (u₀.im - u.im)
        rwa [add_sub_cancel] at this
      have h7 := (Complex.abs_re_le_norm (u₀ - u)).trans hu₀
      rw [Complex.sub_re] at h7
      have h8 : |u₀.re| ≤ |u.re| + |u₀.re - u.re| := by
        have := abs_add_le u.re (u₀.re - u.re)
        rwa [add_sub_cancel] at this
      have h9 := hu.2
      unfold dltU at h3 h4 h5 h7 h9 ⊢
      linarith
  · obtain ⟨h3, -, h5, h6⟩ := hU u hu
    have h7 := hψt u h3 h5
    have hδ2 : dltU u ≤ 2 := by
      have := aSing_lt_two
      unfold dltU
      linarith [abs_nonneg u.im]
    have hone : 1 ≤ 2 * (1 / dltU u) := by
      rw [mul_one_div, le_div_iff₀ h3]
      linarith
    have hε0 := epsN_nonneg ε
    calc _ ≤ C * epsN ε * (‖psi0 u‖ * (1 + ‖Complex.tanh u‖)) := hbd z hz ε hε α hα u h6
      _ ≤ C * epsN ε * (CP / dltU u ^ 2) := by gcongr
      _ = C * CP * epsN ε * (1 / dltU u) ^ 2 * 1 ^ LamP := by
          rw [one_pow]
          field_simp
      _ ≤ C * CP * epsN ε * (1 / dltU u) ^ 2 * (2 * (1 / dltU u)) ^ LamP := by gcongr
      _ = _ := by
          rw [mul_pow]
          ring

/-- **Lemma 5.3, item 3**: near the real labels there is no loss: there are `e₂, h₄, C₄ > 0`,
independent of `h`, such that for `|u| ≤ a/64` and `|ε| ≤ e₂` the function `p^u` is defined and
analytic in all arguments, `(q⁰(u), p^u(u, α))` is the endpoint of a perturbed solution, and
`|p^u - p^u_B| ≤ C₄|ε|`. -/
theorem lemma_5_3_item3 {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ e₂ h₄ C₄ : ℝ, 0 < e₂ ∧ 0 < h₄ ∧ 0 < C₄ ∧ ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ,
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => pU M f h ν p.1.1 p.1.2 p.2.1 p.2.2)
        ((closedBall 0 (aSing / 64) ×ˢ polyStrip 1) ×ˢ {q | ‖q.1‖ < R₀ ∧ epsN q.2 < e₂}) ∧
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ e₂ → ∀ α ∈ polyStrip 1, ∀ u : ℂ,
        ‖u‖ ≤ aSing / 64 →
          (∃ u₀ : ℂ, ‖u₀ - u‖ ≤ aSing / 32 ∧ ∃ q v : ℝ → ℂ, IsPerturbed M f h ν z ε α u₀ q v ∧
            q 0 = q0C u ∧ v 0 + varpi M h z α.2 0 * Complex.sin (q0C u) = pU M f h ν u α z ε) ∧
          ‖pU M f h ν u α z ε - psi0 u * (1 + Eu (TSol M h) u α.2 z)‖ ≤ C₄ * epsN ε := by
  obtain ⟨K₁, h₁, hK₁, hh₁, hend⟩ := exists_perturbed hM f hR₀
  obtain ⟨K₂, C, h₂, hK₂, hC, hh₂, hprop⟩ := pU_props hM f hR₀
  obtain ⟨CP, hCP, hψt⟩ := exists_psi_tanh_bound
  obtain ⟨K, hK⟩ : ∃ K, K = max K₁ K₂ := ⟨_, rfl⟩
  have hK1 : K₁ ≤ K := hK ▸ le_max_left _ _
  have hK2 : K₂ ≤ K := hK ▸ le_max_right _ _
  have hK0 : 0 < K := hK₁.trans_le hK1
  refine ⟨1 / (16 * K), min (min h₁ h₂) (1 / (16 * K)), C * CP, by positivity, by positivity,
    by positivity, fun h hh hlt ν => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hKr : K * (1 / (16 * K)) = 1 / 16 := by field_simp
  have hKh : K * h ≤ 1 / 16 := by
    calc K * h ≤ K * (1 / (16 * K)) := by gcongr
      _ = 1 / 16 := hKr
  have hpar : ParOK K (1 / 4) h (1 / (16 * K)) :=
    ⟨hh, by positivity, by norm_num, le_rfl, by rw [mul_add, hKr]; linarith,
      by rw [hKr]; norm_num⟩
  have ha := three_half_lt_aSing
  have ha2 := aSing_lt_two
  have hU : ∀ u : ℂ, ‖u‖ ≤ aSing / 64 → 1 ≤ dltU u ∧ |u.re| ≤ 1 / 32 * dltU u ∧
      u ∈ Two.Drho (1 / 4) := by
    intro u hu
    have h1 := (Complex.abs_im_le_norm u).trans hu
    have h2 := (Complex.abs_re_le_norm u).trans hu
    have h3 : 63 / 64 * aSing ≤ dltU u := by
      unfold dltU
      linarith
    have h4 : |u.re| ≤ 1 / 32 * dltU u := by linarith
    refine ⟨by linarith, h4, ?_⟩
    exact (Two.tube_mem (t := 0) (tS := 0) (x := u) (by linarith) (by linarith) (by linarith)
      le_rfl (by simp)
      (by simp only [Complex.ofReal_zero, add_zero, sub_self, norm_zero, abs_zero]; linarith)).1
  obtain ⟨han, hbd⟩ := hprop (1 / 4) h (1 / (16 * K)) (hpar.mono hK2) l2 ν
  refine ⟨han.mono (prod_mono (prod_mono (fun u hu => (hU u (by simpa using hu)).2.2) subset_rfl)
    subset_rfl), fun z hz ε hε α hα u hu => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hU u hu
  constructor
  · obtain ⟨u₀, hu₀, hqv⟩ := hend (1 / 4) h (1 / (16 * K)) (hpar.mono hK1) l1 ν z hz ε hε α hα u
      (by linarith) h4
    refine ⟨u₀, hu₀.trans ?_, hqv⟩
    have : dltU u ≤ aSing := by
      unfold dltU
      linarith [abs_nonneg u.im]
    linarith
  · have h7 := hψt u (by linarith) (by linarith)
    have hε0 := epsN_nonneg ε
    have h8 : CP / dltU u ^ 2 ≤ CP := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [one_le_pow₀ h3 (n := 2)]
    calc _ ≤ C * epsN ε * (‖psi0 u‖ * (1 + ‖Complex.tanh u‖)) := hbd z hz ε hε α hα u h5
      _ ≤ C * epsN ε * CP := by
          gcongr
          exact h7.trans h8
      _ = _ := by ring

/-- **The stable graph** `p^s(u, α) = p^u(-u, -α)` (the text after the proof of Lemma 5.3): with the
constants of item 2 it satisfies estimate (5.16) with `p^s_B(u, θ) = ψ₀(u)(1 + E^s(u, θ))`,
`E^s(u, θ) = E^u(-u, -θ)`. -/
theorem lemma_5_3_stable {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ κS : ℝ, 0 < κS ∧ ∀ κ : ℝ, κS ≤ κ → ∃ C₄ c₃ h₄ : ℝ, 0 < C₄ ∧ 0 < c₃ ∧ 0 < h₄ ∧
      ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ,
        epsN ε ≤ c₃ * (κ * h) ^ (LamP + 2) → ∀ α ∈ polyStrip 1, ∀ u ∈ Uset (1 / 32) (4 * κ) h,
          ‖pU M f h ν (-u) (-α) z ε - psi0 u * (1 + Eu (TSol M h) (-u) (-α.2) z)‖
            ≤ C₄ * epsN ε * (1 / dltU u) ^ (LamP + 2) := by
  obtain ⟨κS, hκS, H⟩ := lemma_5_3_item2 hM f hR₀
  refine ⟨κS, hκS, fun κ hκ => ?_⟩
  obtain ⟨C₄, c₃, h₄, hC₄, hc₃, hh₄, H'⟩ := H κ hκ
  refine ⟨C₄, c₃, h₄, hC₄, hc₃, hh₄, fun h hh hlt ν z hz ε hε α hα u hu => ?_⟩
  have hd : dltU (-u) = dltU u := by simp [dltU]
  have hu' : -u ∈ Uset (1 / 32) (4 * κ) h := by
    obtain ⟨h1, h2⟩ := hu
    refine ⟨by rwa [hd], ?_⟩
    rw [hd, Complex.neg_re, abs_neg]
    exact h2
  have hα' : -α ∈ polyStrip 1 := ⟨by simpa using hα.1, by simpa using hα.2⟩
  have h1 := ((H' h hh hlt ν).2 z hz ε hε (-α) hα' (-u) hu').2
  have hψ : psi0 (-u) = psi0 u := by
    unfold psi0
    rw [Complex.cosh_neg]
  rwa [hd, hψ] at h1

end

end Separatrix.Dynamics
