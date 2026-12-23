module

public import Separatrix.Dynamics.TwoUnique
public import Separatrix.Dynamics.TwoVar
public import Separatrix.Dynamics.Lemma51Sym

/-!
# The unstable manifold as a graph for real parameters

The problem with the weak term, Sections 5 and 6.1. For small `h` and `|τ| ≤ h` the
solution `F` of the Hamilton–Jacobi equation (6.4) satisfies `∂_u F = ψ₀² (1 + E)` with
`|E| ≤ 1/10` on the whole domain `Dreal × 𝕋²₁`.

* `SmallSol`, `exists_small_sol`: this solution.
* `starF`, `SmallSol.conj_symm`: **reality**: `∂_u F(ū, ᾱ) = conj (∂_u F(u, α))` for a real `K`, by
  the uniqueness of the solution (`unique_on`).
* `Efun`, `Pgr`: `E` and the momentum `p = ψ₀ (1 + E)` on the graph; `hasDerivAt_Pgr`: the
  derivative of `Pgr` along a curve `(U(t), α + ωt)`; for `U' = 1 + E` it is `K sin q⁰(U)`, that is,
  the graph is invariant.
* `Acoef`, `SmallSol.Acoef_bounds`: the coefficient of the linear equation for the distance to the
  graph.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

namespace Two

/-! ## The solution with a small `E` -/

/-- A solution of (6.4) on `Dreal × 𝕋²₁` with `|∂_u F - ψ₀²| ≤ |ψ₀|²/10`. -/
structure SmallSol (K : ℂ × ℂ → ℂ) (ω : ℝ × ℝ) (F : ℂ × ℂ × ℂ → ℂ) : Prop where
  sol : ∃ B B' : ℝ, IsSol K ω Dreal 1 B B' F
  small : ∀ p ∈ Dreal ×ˢ polyStrip 1,
    ‖dirD (1, 0, 0) F p - psi0 p.1 ^ 2‖ ≤ ‖psi0 p.1‖ ^ 2 / 10

/-- **For small `h` and `|τ| ≤ h` the function `E` is small on the whole domain.** -/
theorem exists_small_sol {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ z τ : ℂ, ‖z‖ ≤ R₀ → ‖τ‖ ≤ h →
      SmallSol (KMf M f z τ) (ν, 1 / h) (TF (cMf M f z τ) (ν, 1 / h)) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol hM f (R₀ := R₀) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 2)
    hR₀ zero_le_one one_pos one_lt_two
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨h₁, hh₁, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    ((eventually_mul_le (8 * K₀) one_pos).and (eventually_mul_le (80 * C₃ * C) one_pos)))
  refine ⟨h₁, hh₁, fun h hh hlt ν z τ hz hτ => ?_⟩
  obtain ⟨s1, s2, s3⟩ := hsm h hh hlt
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', hnS, -, hone, -, -⟩ := hsol (1 / (4 * h)) h h hh (by linarith)
    (by rw [e]; norm_num) (by rw [e]; norm_num) hh.le (by rw [e]; linarith) ν
  obtain ⟨-, hIs, -⟩ := hone z τ hz hτ
  rw [Dreal_eq hh.ne'] at hIs
  refine ⟨⟨_, _, hIs⟩, fun p hp => (hIs.bound_w p hp).trans ?_⟩
  have hD : p.1 ∈ Dloc 1 ∪ Dout 2 (1 / (4 * 1)) 1 := by
    rw [Dreal_eq one_ne_zero]
    exact hp.1
  have h1 := hm3 (1 / (4 * 1)) 1 (by norm_num) (by norm_num) _ hD
  have h2 : C₃ / (1 / (4 * 1) * 1) = 4 * C₃ := by ring
  rw [h2] at h1
  unfold mWeight
  have h3 : (1 + ‖Complex.tanh p.1‖) * nrmS 1 S ≤ 1 / 10 := by
    calc (1 + ‖Complex.tanh p.1‖) * nrmS 1 S ≤ (1 + ‖Complex.tanh p.1‖) * (C * (h + h)) := by
          gcongr
      _ ≤ 4 * C₃ * (C * (h + h)) := by gcongr
      _ = 80 * C₃ * C * h / 10 := by ring
      _ ≤ 1 / 10 := by linarith
  calc ‖psi0 p.1‖ ^ 2 * (1 + ‖Complex.tanh p.1‖) * nrmS 1 S
      = ‖psi0 p.1‖ ^ 2 * ((1 + ‖Complex.tanh p.1‖) * nrmS 1 S) := by ring
    _ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) := by gcongr
    _ = ‖psi0 p.1‖ ^ 2 / 10 := by ring

section

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ}

theorem SmallSol.analytic (H : SmallSol K ω F) : AnalyticOnNhd ℂ F (Dreal ×ˢ polyStrip 1) := by
  obtain ⟨B, B', h⟩ := H.sol
  exact h.analytic

theorem SmallSol.hj (H : SmallSol K ω F) : ∀ p ∈ Dreal ×ˢ polyStrip 1,
    dirD (0, ω.1, ω.2) F p + dirD (1, 0, 0) F p ^ 2 / (2 * psi0 p.1 ^ 2)
      - K p.2 * psi0 p.1 ^ 2 / 2 = 0 := by
  obtain ⟨B, B', h⟩ := H.sol
  exact h.hj

theorem SmallSol.far (H : SmallSol K ω F) : HJfar K ω 1 F := by
  have hs : Dloc 1 ×ˢ polyStrip 1 ⊆ Dreal ×ˢ polyStrip 1 := prod_mono Dloc_subset_Dreal subset_rfl
  exact ⟨H.analytic.mono hs, fun p hp => H.hj p (hs hp), fun p hp => H.small p (hs hp)⟩

/-! ## Reality -/

/-- `(ū, x̄, θ̄)`. -/
def cj3 (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (conj p.1, conj p.2.1, conj p.2.2)

/-- `F*(p) = conj F(p̄)`. -/
def starF (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := conj (F (cj3 p))

theorem conj_mem_Dreal {u : ℂ} (hu : u ∈ Dreal) : conj u ∈ Dreal := by
  rcases hu with h | h
  · left
    change (conj u).re < -1
    rw [Complex.conj_re]
    exact h
  · right
    refine ⟨?_, ?_⟩
    · rw [Complex.conj_im, abs_neg, Complex.conj_re]
      exact h.1
    · rw [Complex.conj_re]
      exact h.2

theorem conj_mem_polyStrip {α : ℂ × ℂ} {σ : ℝ} (hα : α ∈ polyStrip σ) :
    ((conj α.1, conj α.2) : ℂ × ℂ) ∈ polyStrip σ := by
  refine ⟨?_, ?_⟩
  · change |(conj α.1).im| < σ
    rw [Complex.conj_im, abs_neg]
    exact hα.1
  · change |(conj α.2).im| < σ
    rw [Complex.conj_im, abs_neg]
    exact hα.2

theorem cj3_mem {p : ℂ × ℂ × ℂ} (hp : p ∈ Dreal ×ˢ polyStrip 1) :
    cj3 p ∈ Dreal ×ˢ polyStrip 1 :=
  ⟨conj_mem_Dreal hp.1, conj_mem_polyStrip hp.2⟩

/-- The partial derivatives of `F*`. -/
theorem hasDerivAt_starF {p : ℂ × ℂ × ℂ} (hd : DifferentiableAt ℂ F (cj3 p)) :
    HasDerivAt (fun u => starF F (u, p.2.1, p.2.2)) (conj (dirD (1, 0, 0) F (cj3 p))) p.1 ∧
      HasDerivAt (fun x => starF F (p.1, x, p.2.2)) (conj (dirD (0, 1, 0) F (cj3 p))) p.2.1 ∧
      HasDerivAt (fun θ => starF F (p.1, p.2.1, θ)) (conj (dirD (0, 0, 1) F (cj3 p))) p.2.2 := by
  have h1 := (hasDerivAt_dirU (F := F) (u := conj p.1) (θ := conj p.2.1) (z := conj p.2.2)
    hd).conj_conj
  have h2 := (hasDerivAt_dirTh (F := F) (u := conj p.1) (θ := conj p.2.1) (z := conj p.2.2)
    hd).conj_conj
  have h3 := (hasDerivAt_dirZ (F := F) (u := conj p.1) (θ := conj p.2.1) (z := conj p.2.2)
    hd).conj_conj
  rw [Complex.conj_conj] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **`F*` is a solution of the same equation** if `K` is real. -/
theorem SmallSol.star (H : SmallSol K ω F)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) :
    AnalyticOnNhd ℂ (starF F) (Dreal ×ˢ polyStrip 1) ∧ HJfar K ω 1 (starF F) ∧
      ∀ p ∈ Dreal ×ˢ polyStrip 1,
        dirD (1, 0, 0) (starF F) p = conj (dirD (1, 0, 0) F (cj3 p)) := by
  have hpart : ∀ p ∈ Dreal ×ˢ polyStrip 1, _ := fun p hp =>
    hasDerivAt_starF (F := F) (p := p) (H.analytic _ (cj3_mem hp)).differentiableAt
  -- `F` is bounded on the domain
  obtain ⟨B, B', hIs⟩ := H.sol
  obtain ⟨M₂, hM₂, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₂ * max 1 ((Real.sqrt 2 / (1 / (4 * 1) * 1)) ^ 3) := ⟨_, rfl⟩
  have hbd : ∀ p ∈ Dreal ×ˢ polyStrip 1,
      ‖starF F p‖ ≤ 4 * (C₃ / (1 / (4 * 1) * 1)) + Mb * |B'| := by
    intro p hp
    have hq := cj3_mem hp
    have hD : (cj3 p).1 ∈ Dloc 1 ∪ Dout 2 (1 / (4 * 1)) 1 := by
      rw [Dreal_eq one_ne_zero]
      exact hq.1
    have h1 := hIs.bound_T _ hq
    have h2 := hm3 (1 / (4 * 1)) 1 (by norm_num) (by norm_num) _ hD
    have h3 := hmbd (1 / (4 * 1)) 1 (by norm_num) _ hD
    rw [← hMb] at h3
    have h4 := mWeight_nonneg (cj3 p).1
    unfold starF
    rw [RCLike.norm_conj]
    have e : F (cj3 p) = 4 * Complex.tanh (cj3 p).1 + (F (cj3 p) - 4 * Complex.tanh (cj3 p).1) := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h1.trans ?_))
    · rw [norm_mul, Complex.norm_ofNat]
      have := norm_nonneg (Complex.tanh (cj3 p).1)
      linarith
    · calc mWeight (cj3 p).1 * B' ≤ mWeight (cj3 p).1 * |B'| := by gcongr; exact le_abs_self _
        _ ≤ Mb * |B'| := by gcongr
  have han : AnalyticOnNhd ℂ (starF F) (Dreal ×ˢ polyStrip 1) :=
    osgood3_of_bounded (isOpen_Dreal.prod (isOpen_polyStrip 1)) hbd
      (fun p hp => (hpart p hp).1.differentiableAt) (fun p hp => (hpart p hp).2.1.differentiableAt)
      (fun p hp => (hpart p hp).2.2.differentiableAt)
  have d1 : ∀ p ∈ Dreal ×ˢ polyStrip 1,
      dirD (1, 0, 0) (starF F) p = conj (dirD (1, 0, 0) F (cj3 p)) := fun p hp =>
    (hasDerivAt_dirU (F := starF F) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (han p hp).differentiableAt).unique (hpart p hp).1
  have d2 : ∀ p ∈ Dreal ×ˢ polyStrip 1,
      dirD (0, 1, 0) (starF F) p = conj (dirD (0, 1, 0) F (cj3 p)) := fun p hp =>
    (hasDerivAt_dirTh (F := starF F) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (han p hp).differentiableAt).unique (hpart p hp).2.1
  have d3 : ∀ p ∈ Dreal ×ˢ polyStrip 1,
      dirD (0, 0, 1) (starF F) p = conj (dirD (0, 0, 1) F (cj3 p)) := fun p hp =>
    (hasDerivAt_dirZ (F := starF F) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (han p hp).differentiableAt).unique (hpart p hp).2.2
  have hs : Dloc 1 ×ˢ polyStrip 1 ⊆ Dreal ×ˢ polyStrip 1 := prod_mono Dloc_subset_Dreal subset_rfl
  refine ⟨han, ⟨han.mono hs, fun p hp => ?_, fun p hp => ?_⟩, d1⟩
  · have hp' := hs hp
    have h1 := H.hj _ (cj3_mem hp')
    rw [dirD_angles] at h1 ⊢
    rw [d1 p hp', d2 p hp', d3 p hp']
    have h2 := congrArg conj h1
    have h3 : conj (psi0 (cj3 p).1) = psi0 p.1 := by
      change conj (psi0 (conj p.1)) = psi0 p.1
      rw [psi0_conj, Complex.conj_conj]
    have h4 : conj (K (cj3 p).2) = K p.2 := hK p.2 hp'.2
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_zero, Complex.conj_ofReal,
      Complex.conj_ofNat, h3, h4] at h2
    exact h2
  · have hp' := hs hp
    have h1 := H.small _ (cj3_mem hp')
    rw [d1 p hp']
    have h3 : psi0 p.1 = conj (psi0 (cj3 p).1) := by
      change psi0 p.1 = conj (psi0 (conj p.1))
      rw [psi0_conj, Complex.conj_conj]
    rw [h3, ← map_pow, ← map_sub, RCLike.norm_conj, RCLike.norm_conj]
    exact h1

/-- **Reality of `∂_u F`**: `∂_u F(ū, ᾱ) = conj ∂_u F(u, α)`. -/
theorem SmallSol.conj_symm (H : SmallSol K ω F)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {u : ℂ} (hu : u ∈ Dreal)
    {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    conj (dirD (1, 0, 0) F (conj u, conj α.1, conj α.2)) = dirD (1, 0, 0) F (u, α) := by
  obtain ⟨han, hfar, hd⟩ := H.star hK
  have h1 := unique_on hfar H.far isPreconnected_Dreal Dloc_subset_Dreal han H.analytic hα hu
  rw [hd _ ⟨hu, hα⟩] at h1
  exact h1

/-! ## The functions `E` and `p = ψ₀ (1 + E)` -/

/-- `E = ∂_u F/ψ₀² - 1`. -/
def Efun (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := dirD (1, 0, 0) F p / psi0 p.1 ^ 2 - 1

/-- The momentum on the graph: `p = ∂_u F/ψ₀`. -/
def Pgr (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := dirD (1, 0, 0) F p / psi0 p.1

theorem psi0_ne_zero_Dreal {u : ℂ} (hu : u ∈ Dreal) : psi0 u ≠ 0 :=
  div_ne_zero two_ne_zero (cosh_ne_zero_Dreal hu)

theorem Pgr_eq {p : ℂ × ℂ × ℂ} (hp : p.1 ∈ Dreal) : Pgr F p = psi0 p.1 * (1 + Efun F p) := by
  have h1 := psi0_ne_zero_Dreal hp
  unfold Pgr Efun
  field_simp
  ring

theorem SmallSol.norm_Efun_le (H : SmallSol K ω F) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Dreal ×ˢ polyStrip 1) : ‖Efun F p‖ ≤ 1 / 10 := by
  have h1 := psi0_ne_zero_Dreal hp.1
  have h2 : Efun F p = (dirD (1, 0, 0) F p - psi0 p.1 ^ 2) / psi0 p.1 ^ 2 := by
    unfold Efun
    field_simp
  have h3 : 0 < ‖psi0 p.1‖ ^ 2 := by positivity
  rw [h2, norm_div, norm_pow, div_le_iff₀ h3]
  linarith [H.small p hp]

theorem analyticAt_psi0_fst {p : ℂ × ℂ × ℂ} (hp : p.1 ∈ Dreal) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => psi0 q.1) p := by
  have h1 : AnalyticAt ℂ psi0 p.1 := by
    have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
    rw [e]
    exact analyticAt_const.div (Complex.differentiable_cosh.analyticAt _) (cosh_ne_zero_Dreal hp)
  exact AnalyticAt.comp (g := psi0) (f := fun q : ℂ × ℂ × ℂ => q.1) (x := p) h1 analyticAt_fst

theorem SmallSol.analyticAt_Efun (H : SmallSol K ω F) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Dreal ×ˢ polyStrip 1) : AnalyticAt ℂ (Efun F) p :=
  ((analyticAt_dirD (H.analytic p hp) (1, 0, 0)).div ((analyticAt_psi0_fst hp.1).pow 2)
    (pow_ne_zero 2 (psi0_ne_zero_Dreal hp.1))).sub analyticAt_const

theorem SmallSol.analyticAt_Pgr (H : SmallSol K ω F) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Dreal ×ˢ polyStrip 1) : AnalyticAt ℂ (Pgr F) p :=
  (analyticAt_dirD (H.analytic p hp) (1, 0, 0)).div (analyticAt_psi0_fst hp.1)
    (psi0_ne_zero_Dreal hp.1)

/-- **`E` is real at real points.** -/
theorem SmallSol.Efun_real (H : SmallSol K ω F)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {u x θ : ℝ}
    (hu : (u : ℂ) ∈ Dreal) : conj (Efun F (u, x, θ)) = Efun F (u, x, θ) := by
  have hα : (((x : ℂ), (θ : ℂ)) : ℂ × ℂ) ∈ polyStrip 1 := by simp [polyStrip]
  have h1 := H.conj_symm hK hu hα
  simp only [Complex.conj_ofReal] at h1
  unfold Efun
  rw [map_sub, map_div₀, map_pow, map_one, ← psi0_conj, Complex.conj_ofReal, h1]

/-! ## The motion on the graph -/

/-- A real curve `(U(t), α + ωt)` and the derivative of an analytic function along it. -/
theorem hasDerivAt_curve {G : ℂ × ℂ × ℂ → ℂ} {U : ℝ → ℂ} {U' : ℂ} {α : ℂ × ℂ} {ω : ℝ × ℝ} {t : ℝ}
    (hG : DifferentiableAt ℂ G (U t, shiftA α ω t)) (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s : ℝ => G (U s, shiftA α ω s))
      (U' * dirD (1, 0, 0) G (U t, shiftA α ω t) + dirD (0, ω.1, ω.2) G (U t, shiftA α ω t)) t := by
  have hc : HasDerivAt (fun s : ℝ => ((U s, shiftA α ω s) : ℂ × ℂ × ℂ))
      (U', (ω.1 : ℂ), (ω.2 : ℂ)) t := by
    refine hU.prodMk (HasDerivAt.prodMk ?_ ?_)
    · have := ((hasDerivAt_id t).ofReal_comp.mul_const (ω.1 : ℂ)).const_add α.1
      simpa using this
    · have := ((hasDerivAt_id t).ofReal_comp.mul_const (ω.2 : ℂ)).const_add α.2
      simpa using this
  have h1 := (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hc
  refine h1.congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars']
  have e : ((U', (ω.1 : ℂ), (ω.2 : ℂ)) : ℂ × ℂ × ℂ)
      = U' • ((1, 0, 0) : ℂ × ℂ × ℂ) + ((0, (ω.1 : ℂ), (ω.2 : ℂ)) : ℂ × ℂ × ℂ) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]
  rfl

/-- The derivatives of a quotient `G/ψ₀(u)`. -/
theorem dirD_div_psi0 {G : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} (hGa : AnalyticAt ℂ G p)
    (hp : p.1 ∈ Dreal) :
    dirD (1, 0, 0) (fun q => G q / psi0 q.1) p
        = dirD (1, 0, 0) G p / psi0 p.1 - G p * sinq0 p.1 / psi0 p.1 ^ 2 ∧
      ∀ a b : ℂ, dirD (0, a, b) (fun q => G q / psi0 q.1) p = dirD (0, a, b) G p / psi0 p.1 := by
  have hψ := psi0_ne_zero_Dreal hp
  have hG := hGa.differentiableAt
  have hd : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ => G q / psi0 q.1) p :=
    (hGa.fun_div (analyticAt_psi0_fst hp) hψ).differentiableAt
  constructor
  · refine (hasDerivAt_dirU (F := fun q => G q / psi0 q.1) (u := p.1) (θ := p.2.1) (z := p.2.2)
      hd).unique ?_
    refine ((hasDerivAt_dirU (F := G) (u := p.1) (θ := p.2.1) (z := p.2.2) hG).fun_div
      (hasDerivAt_psi0 (cosh_ne_zero_Dreal hp)) hψ).congr_deriv ?_
    field_simp
  · intro a b
    have h2 := (hasDerivAt_dirTh (F := fun q => G q / psi0 q.1) (u := p.1) (θ := p.2.1)
      (z := p.2.2) hd).unique ((hasDerivAt_dirTh (F := G) (u := p.1) (θ := p.2.1) (z := p.2.2)
        hG).div_const (psi0 p.1))
    have h3 := (hasDerivAt_dirZ (F := fun q => G q / psi0 q.1) (u := p.1) (θ := p.2.1)
      (z := p.2.2) hd).unique ((hasDerivAt_dirZ (F := G) (u := p.1) (θ := p.2.1) (z := p.2.2)
        hG).div_const (psi0 p.1))
    have h2' : dirD (0, 1, 0) (fun q => G q / psi0 q.1) p = dirD (0, 1, 0) G p / psi0 p.1 := h2
    have h3' : dirD (0, 0, 1) (fun q => G q / psi0 q.1) p = dirD (0, 0, 1) G p / psi0 p.1 := h3
    rw [dirD_angles (fun q => G q / psi0 q.1) p a b, dirD_angles G p a b, h2', h3']
    ring

/-- **The equation of the graph**: `D_ω P = K ψ₀' - (P/ψ₀) ∂_u P`. -/
theorem SmallSol.dir_Pgr (H : SmallSol K ω F) {p : ℂ × ℂ × ℂ} (hp : p ∈ Dreal ×ˢ polyStrip 1) :
    dirD (0, ω.1, ω.2) (Pgr F) p
      = K p.2 * sinq0 p.1 - Pgr F p / psi0 p.1 * dirD (1, 0, 0) (Pgr F) p := by
  have hψ := psi0_ne_zero_Dreal hp.1
  have hF := H.analytic p hp
  have hW := analyticAt_dirD hF (1, 0, 0)
  obtain ⟨e1, e2⟩ := dirD_div_psi0 (G := dirD (1, 0, 0) F) hW hp.1
  have e3 : dirD (0, ω.1, ω.2) (Pgr F) p
      = dirD (1, 0, 0) (dirD (0, ω.1, ω.2) F) p / psi0 p.1 := by
    rw [dirD_comm hF (1, 0, 0) (0, ω.1, ω.2)]
    exact e2 _ _
  -- the derivative of the equation in `u`
  have hline : HasDerivAt (fun u => dirD (0, ω.1, ω.2) F (u, p.2)
      + dirD (1, 0, 0) F (u, p.2) ^ 2 / (2 * psi0 u ^ 2) - K p.2 * psi0 u ^ 2 / 2) _ p.1 :=
    ((hasDerivAt_dirU (F := dirD (0, ω.1, ω.2) F) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (analyticAt_dirD hF _).differentiableAt).add
      (((hasDerivAt_dirU (F := dirD (1, 0, 0) F) (u := p.1) (θ := p.2.1) (z := p.2.2)
        hW.differentiableAt).pow 2).div
        (((hasDerivAt_psi0 (cosh_ne_zero_Dreal hp.1)).pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hψ)))).sub
      ((((hasDerivAt_psi0 (cosh_ne_zero_Dreal hp.1)).pow 2).const_mul (K p.2)).div_const 2)
  have hzero : (fun u => dirD (0, ω.1, ω.2) F (u, p.2)
      + dirD (1, 0, 0) F (u, p.2) ^ 2 / (2 * psi0 u ^ 2) - K p.2 * psi0 u ^ 2 / 2)
      =ᶠ[𝓝 p.1] fun _ => 0 := by
    filter_upwards [isOpen_Dreal.mem_nhds hp.1] with u hu
    exact H.hj (u, p.2) ⟨hu, hp.2⟩
  have h0 := hline.unique ((hasDerivAt_const p.1 (0 : ℂ)).congr_of_eventuallyEq hzero)
  rw [e3]
  change _ = K p.2 * sinq0 p.1 - dirD (1, 0, 0) F p / psi0 p.1 / psi0 p.1
    * dirD (1, 0, 0) (fun q => dirD (1, 0, 0) F q / psi0 q.1) p
  rw [e1]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h0
  field_simp at h0 ⊢
  linear_combination h0

/-- **The derivative of `p = ψ₀(U)(1 + E(U, α + ωt))` along an arbitrary curve `U(t)`**; for
`U' = 1 + E` it is `K(α + ωt) sin q⁰(U)`. -/
theorem SmallSol.hasDerivAt_Pgr (H : SmallSol K ω F) {U : ℝ → ℂ} {U' : ℂ} {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {t : ℝ} (hUD : U t ∈ Dreal) (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s : ℝ => Pgr F (U s, shiftA α ω s))
      (K (shiftA α ω t) * sinq0 (U t) + dirD (1, 0, 0) (Pgr F) (U t, shiftA α ω t)
        * (U' - Pgr F (U t, shiftA α ω t) / psi0 (U t))) t := by
  have hp : ((U t, shiftA α ω t) : ℂ × ℂ × ℂ) ∈ Dreal ×ˢ polyStrip 1 := ⟨hUD, shiftA_mem hα ω t⟩
  refine (hasDerivAt_curve (H.analyticAt_Pgr hp).differentiableAt hU).congr_deriv ?_
  rw [H.dir_Pgr hp]
  ring

/-! ## The coefficient of the linear equation for the distance to the graph -/

/-- `∂_u P/ψ₀ = -tanh u (1 + E) + ∂_u E`. -/
def Acoef (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := dirD (1, 0, 0) (Pgr F) p / psi0 p.1

theorem sinq0_eq_tanh {u : ℂ} (hu : u ∈ Dreal) : sinq0 u = -(Complex.tanh u * psi0 u) := by
  have hc := cosh_ne_zero_Dreal hu
  unfold sinq0 psi0
  rw [Complex.tanh_eq_sinh_div_cosh]
  field_simp

theorem SmallSol.Acoef_eq (H : SmallSol K ω F) {p : ℂ × ℂ × ℂ} (hp : p ∈ Dreal ×ˢ polyStrip 1) :
    Acoef F p = -(Complex.tanh p.1 * (1 + Efun F p)) + dirD (1, 0, 0) (Efun F) p := by
  have hψ := psi0_ne_zero_Dreal hp.1
  have h1 : HasDerivAt (fun u => psi0 u * (1 + Efun F (u, p.2))) _ p.1 :=
    (hasDerivAt_psi0 (cosh_ne_zero_Dreal hp.1)).mul
      ((hasDerivAt_dirU (F := Efun F) (u := p.1) (θ := p.2.1) (z := p.2.2)
        (H.analyticAt_Efun hp).differentiableAt).const_add 1)
  have h2 : (fun u => Pgr F (u, p.2)) =ᶠ[𝓝 p.1] fun u => psi0 u * (1 + Efun F (u, p.2)) := by
    filter_upwards [isOpen_Dreal.mem_nhds hp.1] with u hu
    exact Pgr_eq hu
  have h3 := (h1.congr_of_eventuallyEq h2).unique (hasDerivAt_dirU (F := Pgr F) (u := p.1)
    (θ := p.2.1) (z := p.2.2) (H.analyticAt_Pgr hp).differentiableAt)
  unfold Acoef
  have h4 : dirD (1, 0, 0) (Pgr F) p = sinq0 p.1 * (1 + Efun F p)
      + psi0 p.1 * dirD (1, 0, 0) (Efun F) p := h3.symm
  rw [h4, sinq0_eq_tanh hp.1]
  field_simp

/-- The derivative `∂_u E` is at most `1/5` where the disc of radius `1/2` lies in `Dreal`. -/
theorem SmallSol.norm_dirU_Efun_le (H : SmallSol K ω F) {u : ℂ} {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) (hu : closedBall u (1 / 2) ⊆ Dreal) :
    ‖dirD (1, 0, 0) (Efun F) (u, α)‖ ≤ 1 / 5 := by
  have hu0 : u ∈ Dreal := hu (mem_closedBall_self (by norm_num))
  have hd : DifferentiableOn ℂ (fun v => Efun F (v, α)) (closedBall u (1 / 2)) := by
    intro v hv
    exact (hasDerivAt_dirU (F := Efun F) (u := v) (θ := α.1) (z := α.2)
      (H.analyticAt_Efun ⟨hu hv, hα⟩).differentiableAt).differentiableAt.differentiableWithinAt
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (c := u) (R := 1 / 2) (C := 1 / 10)
    (by norm_num) (hd.diffContOnCl_ball subset_rfl)
    (fun v hv => H.norm_Efun_le ⟨hu (sphere_subset_closedBall hv), hα⟩)
  rw [(hasDerivAt_dirU (F := Efun F) (u := u) (θ := α.1) (z := α.2)
    (H.analyticAt_Efun ⟨hu0, hα⟩).differentiableAt).deriv] at h1
  refine h1.trans (by norm_num)

/-- For real `u ≤ 0` the closed disc of radius `1/2` lies in `Dreal`. -/
theorem closedBall_real_subset {u : ℝ} (hu : u ≤ 0) : closedBall (u : ℂ) (1 / 2) ⊆ Dreal := by
  intro v hv
  rw [mem_closedBall_iff_norm] at hv
  have h1 := (Complex.abs_re_le_norm _).trans hv
  have h2 := (Complex.abs_im_le_norm _).trans hv
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  rcases lt_or_ge v.re (-1) with h5 | h5
  · exact Or.inl h5
  · right
    exact ⟨by linarith [three_half_lt_aSing], by linarith⟩

theorem real_mem_Dreal {u : ℝ} (hu : u ≤ 0) : (u : ℂ) ∈ Dreal :=
  closedBall_real_subset hu (mem_closedBall_self (by norm_num))

/-- **The coefficient of the linear equation**: for real `u ≤ -2`, `Re A ≥ 1/2`, and for all real
`u ≤ 0`, `|A| ≤ 2`. -/
theorem SmallSol.Acoef_bounds (H : SmallSol K ω F) {u : ℝ} (hu : u ≤ 0) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) :
    ‖Acoef F ((u : ℂ), α)‖ ≤ 2 ∧ (u ≤ -2 → 1 / 2 ≤ (Acoef F ((u : ℂ), α)).re) := by
  have hp : (((u : ℂ), α) : ℂ × ℂ × ℂ) ∈ Dreal ×ˢ polyStrip 1 := ⟨real_mem_Dreal hu, hα⟩
  have h1 := H.norm_Efun_le hp
  have h2 := H.norm_dirU_Efun_le hα (closedBall_real_subset hu)
  have h3 : Complex.tanh (u : ℂ) = ((Real.tanh u : ℝ) : ℂ) := (Complex.ofReal_tanh u).symm
  have h4 : |Real.tanh u| ≤ 1 := (Real.abs_tanh_lt_one u).le
  rw [H.Acoef_eq hp]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    have h5 : ‖Complex.tanh (u : ℂ)‖ ≤ 1 := by
      rw [h3, Complex.norm_real, Real.norm_eq_abs]
      exact h4
    have h6 : ‖1 + Efun F ((u : ℂ), α)‖ ≤ 11 / 10 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith
    have h7 : ‖Complex.tanh (u : ℂ)‖ * ‖1 + Efun F ((u : ℂ), α)‖ ≤ 1 * (11 / 10) :=
      mul_le_mul h5 h6 (norm_nonneg _) zero_le_one
    linarith
  · intro hu2
    have h5 : Real.tanh u ≤ -(9 / 10) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h7 : 5 ≤ Real.exp (-u) := by
        have h8 := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
        have h9 : Real.exp 2 ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have h8 : Real.exp u ≤ 1 / 5 := by
        rw [← neg_neg u, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) h7
      have h9 : 0 < Real.exp u := Real.exp_pos _
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h8 := (Complex.abs_re_le_norm (Efun F ((u : ℂ), α))).trans h1
    have h9 := (Complex.abs_re_le_norm (dirD (1, 0, 0) (Efun F) ((u : ℂ), α))).trans h2
    obtain ⟨a1, a2⟩ := abs_le.mp h8
    obtain ⟨b1, b2⟩ := abs_le.mp h9
    rw [Complex.add_re, Complex.neg_re, h3, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    nlinarith

end

end Two

end Separatrix.Dynamics
