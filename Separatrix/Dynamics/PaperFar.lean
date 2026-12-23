module

public import Separatrix.Dynamics.PaperGraph

/-!
# The graph of `F` near the torus and for `ε = 0`

Sections 5.2, 5.3. `F = FW` is the solution of (6.4) for `K = 1 + zM + Σ_i ε_i f_i`.

* `Efun_zero_eq_TSol`: for `ε = 0`, `E = ∂_u F/ψ₀² - 1` is the function `E^u` of the solution of
  (E1), on the whole domain `D_ρ`, `ρ ≥ κ₁h`.
* `HJfar.exists_label_far`: the label trajectory of `F` for `Re u₀ ≤ -2` on `(-∞, 0]`.
* `graph_far_eq_Gam`: for `Re u ≤ -ϱ₁'` **the graph of `F` is the local manifold** of Lemma 5.2:
  `|q⁰(u)| ≤ q₁/4` and `ψ₀(u)(1 + E(u, α)) = Γ(q⁰(u), α; z, ε) + ϖ(0) sin q⁰(u)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

section

variable {ι : Type*} [Fintype ι]

theorem cW_zero (M : TrigPoly) (f : ι → TrigPoly2) (g : TrigPoly2) (z : ℂ) :
    cW M f z 0 = Two.cMf M g z 0 := by
  funext k
  unfold cW Two.cMf
  simp

/-- **For `ε = 0` the solution is the solution of (E1)** on the domain `D_ρ`, `κ₁h ≤ ρ`. -/
theorem Efun_zero_eq_TSol {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K₁ h₁ : ℝ, 0 < K₁ ∧ 0 < h₁ ∧ ∀ ρ h : ℝ, 0 < h → h < h₁ → K₁ * h ≤ ρ → ρ ≤ 1 / 4 →
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, ∀ u ∈ Two.Drho ρ, ∀ α ∈ polyStrip 1,
        Two.Efun (FW M f h ν z 0) (u, α) = Eu (TSol M h) u α.2 z := by
  obtain ⟨g⟩ : Nonempty TrigPoly2 := ⟨⟨fun _ => 0, 0, fun _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨h₂, hh₂, heq⟩ := Two.dirU_zero_eq_TSol hM g hR₀
  obtain ⟨κ₁, h₁, C_E, hκ₁, hh₁, hCE, -, hE1⟩ :=
    E1_exists hR₀ hM one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  refine ⟨max κ₁ K₀, min (min h₁ h₂) 1, lt_max_of_lt_right (by linarith), by positivity,
    fun ρ h hh hlt hKρ hρ4 z hz ν u hu α hα => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hκρ : κ₁ * h ≤ ρ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans hKρ
  have hK₀ρ : K₀ * (h + 0) ≤ ρ := by
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le).trans hKρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity : 0 < K₀ * h) (by simpa using hK₀ρ)
  have hIs := (hsol ρ h 0 hh l3.le hρ0 (by linarith) le_rfl hK₀ρ ν).1 z hz (0 : ι → ℂ)
    (by simp [epsN])
  have hT := hE1 h hh l1
  have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  -- both functions are analytic on the connected domain and coincide on `Dreal`
  have hsub1 : Two.Dreal ⊆ Two.Drho ρ := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨by linarith [hx.1], hx.2⟩
  have hsub2 : Two.Drho ρ ⊆ Dloc 1 ∪ Dout 2 κ₁ h := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨by linarith [hx.1], hx.2⟩
  have hconn : IsPreconnected (Two.Drho ρ) := by
    have h1 := isPreconnected_D (ϱ₁ := 1) (ϱ₂ := 2) (κ := ρ) (h := 1) one_lt_two (by
      rw [mul_one]
      linarith [one_le_aSing])
    rwa [Two.Drho_eq, mul_one] at h1
  have ha1 : AnalyticOnNhd ℂ (fun x => Two.Efun (FW M f h ν z 0) (x, α)) (Two.Drho ρ) :=
    fun x hx => (hIs.differentiableOn_Efun hρ0.le hα).analyticAt ((Two.isOpen_Drho ρ).mem_nhds hx)
  have ha2 : AnalyticOnNhd ℂ (fun x => Eu (TSol M h) x α.2 z) (Two.Drho ρ) := by
    intro x hx
    have h1 : AnalyticAt ℂ (fun x => TSol M h x α.2 z) x :=
      AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => TSol M h q.1 q.2.1 q.2.2)
        (f := fun x : ℂ => ((x, α.2, z) : ℂ × ℂ × ℂ)) (x := x)
        (hT.analytic (x, α.2, z) ⟨hsub2 hx, hα.2, hzb⟩)
        (analyticAt_id.prod analyticAt_const)
    have h2 : AnalyticAt ℂ psi0 x := by
      have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
      rw [e]
      exact analyticAt_const.div (Complex.differentiable_cosh.analyticAt _)
        (Two.cosh_ne_zero_Drho hρ0.le hx)
    unfold Eu
    exact (h1.deriv.div (h2.pow 2) (pow_ne_zero 2 (Two.psi0_ne_zero_Drho hρ0.le hx))).sub
      analyticAt_const
  have h0 : (0 : ℂ) ∈ Two.Drho ρ := hsub1 Two.zero_mem_Dreal
  refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hconn h0 ?_ hu
  filter_upwards [Two.isOpen_Dreal.mem_nhds Two.zero_mem_Dreal] with x hx
  have h1 := heq h hh l2 z hz ν x hx α hα
  unfold Two.Efun FW
  rw [cW_zero M f g z, h1, mul_div_cancel_left₀ _
    (pow_ne_zero 2 (Two.psi0_ne_zero_Drho hρ0.le (hsub1 hx)))]
  ring

end

namespace Two

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ}

/-- **The label trajectory for `Re u₀ ≤ -2`** exists on `(-∞, 0]` and `Re U(t) ≤ Re u₀ + 0.9t`. -/
theorem HJfar.exists_label_far (hF : HJfar K ω 1 F) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) {u₀ : ℂ}
    (hu₀ : u₀.re ≤ -2) : ∃ U : ℝ → ℂ, U 0 = u₀ ∧ ContinuousOn U (Iic 0) ∧
      (∀ t < 0, HasDerivAt U (1 + Efun F (U t, shiftA α ω t)) t) ∧
      ∀ t ≤ 0, (U t).re ≤ u₀.re + 9 / 10 * t := by
  have hloc : ∀ x : ℂ, x.re ≤ -2 → x ∈ Dloc 1 := fun x hx => by
    change x.re < -1
    linarith
  have hψa : ∀ x ∈ Dloc 1, AnalyticAt ℂ psi0 x := fun x hx => by
    have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
    rw [e]
    exact analyticAt_const.div (Complex.differentiable_cosh.analyticAt _)
      (cosh_ne_zero_Drho le_rfl (Or.inl hx))
  have hEa : ∀ x ∈ Dloc 1, ∀ β ∈ polyStrip 1, AnalyticAt ℂ (Efun F) (x, β) := by
    intro x hx β hβ
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => psi0 q.1) (x, β) :=
      AnalyticAt.comp (g := psi0) (f := fun q : ℂ × ℂ × ℂ => q.1) (x := (x, β)) (hψa x hx)
        analyticAt_fst
    exact ((analyticAt_dirD (hF.analytic (x, β) ⟨hx, hβ⟩) (1, 0, 0)).div (h1.pow 2)
      (pow_ne_zero 2 (psi0_ne_zero_Dloc hx))).sub analyticAt_const
  have hEb : ∀ x ∈ Dloc 1, ∀ β ∈ polyStrip 1, ‖Efun F (x, β)‖ ≤ 1 / 10 := by
    intro x hx β hβ
    have hψ := psi0_ne_zero_Dloc hx
    have h2 : Efun F (x, β) = (dirD (1, 0, 0) F (x, β) - psi0 x ^ 2) / psi0 x ^ 2 := by
      unfold Efun
      field_simp
    have h3 : 0 < ‖psi0 x‖ ^ 2 := by
      have := norm_pos_iff.mpr hψ
      positivity
    rw [h2, norm_div, norm_pow, div_le_iff₀ h3]
    linarith [hF.bound (x, β) ⟨hx, hβ⟩]
  refine exists_backward_label (F := fun t x => Efun F (x, shiftA α ω t)) (c := -2) (K := 1 / 5)
    (fun x hx => ?_) (fun t => lipschitz_half_plane (fun x hx => ?_)
      fun x hx => hEb x hx _ (shiftA_mem hα ω t))
    (fun t x hx => hEb x (hloc x hx) _ (shiftA_mem hα ω t)) hu₀
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (g := Efun F) (f := fun t : ℝ => ((x, shiftA α ω t) : ℂ × ℂ × ℂ))
      (hEa x (hloc x hx) _ (shiftA_mem hα ω t)).continuousAt
      ((continuous_const.prodMk (continuous_shiftA α ω)).continuousAt)
  · exact (DifferentiableAt.comp (g := Efun F)
      (f := fun x : ℂ => ((x, shiftA α ω t) : ℂ × ℂ × ℂ)) x
      (hEa x hx _ (shiftA_mem hα ω t)).differentiableAt
      (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt

theorem HJfar.norm_Efun_le (hF : HJfar K ω 1 F) {x : ℂ} (hx : x ∈ Dloc 1) {β : ℂ × ℂ}
    (hβ : β ∈ polyStrip 1) : ‖Efun F (x, β)‖ ≤ 1 / 10 := by
  have hψ := psi0_ne_zero_Dloc hx
  have h2 : Efun F (x, β) = (dirD (1, 0, 0) F (x, β) - psi0 x ^ 2) / psi0 x ^ 2 := by
    unfold Efun
    field_simp
  have h3 : 0 < ‖psi0 x‖ ^ 2 := by
    have := norm_pos_iff.mpr hψ
    positivity
  rw [h2, norm_div, norm_pow, div_le_iff₀ h3]
  linarith [hF.bound (x, β) ⟨hx, hβ⟩]

end Two

section

variable {ι : Type*} [Fintype ι]

/-- **The graph of `F` for `Re u ≤ -ϱ₁'` is the local manifold of Lemma 5.2**: `|q⁰(u)| ≤ q₁/4` and
`ψ₀(u)(1 + E(u, α)) = Γ(q⁰(u), α; z, ε) + ϖ(0) sin q⁰(u)`, `ϱ₁' = rho1' 1 (1/10)`, `q₁ = 1/20`. -/
theorem graph_far_eq_Gam {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {h ν R₀ ρ B B' : ℝ}
    {z : ℂ} {ε : ι → ℂ} (hh : 0 < h) (hz : ‖z‖ ≤ R₀) (hρ : 0 ≤ ρ)
    (hIs : Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 B B' (FW M f h ν z ε))
    (hfar : Two.HJfar (KzV M f z ε) (ν, 1 / h) 1 (FW M f h ν z ε))
    (hϖ : h * R₀ * gNorm M 1 ≤ 1 / 450) (hε : CVw f 1 * epsN ε ≤ 1 / 200) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip 1) {u : ℂ} (hu : u.re ≤ -rho1' 1 (1 / 10)) :
    ‖q0C u‖ ≤ 1 / 20 / 4 ∧ Two.Pgr (FW M f h ν z ε) (u, α)
      = Gam M f h ν (q0C u) α z ε + varpi M h z α.2 0 * Complex.sin (q0C u) := by
  obtain ⟨F, hFd⟩ : ∃ F, F = FW M f h ν z ε := ⟨_, rfl⟩
  rw [← hFd] at hIs hfar ⊢
  have hρ1 : (2 : ℝ) ≤ rho1' 1 (1 / 10) := (le_max_right _ _).trans (le_max_left _ _)
  have hexp := exp_neg_rho1'_le (ϱ₁ := 1) (r := 1 / 10) (by norm_num)
  obtain ⟨U, hU0, hUc, hUd, hUre⟩ := hfar.exists_label_far hα (u₀ := u) (by linarith)
  have hUre' : ∀ t ≤ 0, (U t).re ≤ -rho1' 1 (1 / 10) + 9 / 10 * t := fun t ht => by
    linarith [hUre t ht]
  have hUneg : ∀ t ≤ 0, (U t).re ≤ -2 := fun t ht => by linarith [hUre' t ht]
  have hUloc : ∀ t ≤ 0, U t ∈ Dloc 1 := fun t ht => by
    change (U t).re < -1
    linarith [hUneg t ht]
  have hUD : ∀ t ≤ 0, U t ∈ Two.Drho ρ := fun t ht => Or.inl (hUloc t ht)
  -- the solution of equation (A) on the graph
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℂ, q = fun s => q0C (U s) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = fun s => Two.Pgr F (U s, Two.shiftA α (ν, 1 / h) s) :=
    ⟨_, rfl⟩
  have hshift : ∀ t : ℝ, (Two.shiftA α (ν, 1 / h) t).2 = α.2 + t / h := fun t => by
    unfold Two.shiftA
    push_cast
    ring
  have hmot : ∀ t < 0, HasDerivAt q (p t) t ∧ HasDerivAt p ((1 + z * M.evalC (α.2 + t / h)
      + Vweak f ε (Two.shiftA α (ν, 1 / h) t)) * Complex.sin (q t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hIs.hasDerivAt_graph hρ hα (hUD t ht.le)
      (Or.inl (by linarith [hUneg t ht.le])) (hUd t ht)
    rw [hq, hp]
    refine ⟨h1, h2.congr_deriv ?_⟩
    unfold KzV
    rw [hshift]
  have hqc : ContinuousOn q (Iic 0) := by
    rw [hq]
    intro t ht
    exact ((hasDerivAt_q0C (by linarith [hUneg t ht])).continuousAt).comp_continuousWithinAt
      (hUc t ht)
  have hpc : ContinuousOn p (Iic 0) := by
    rw [hp]
    intro t ht
    have h1 := (hIs.analyticAt_Pgr hρ (p := (U t, Two.shiftA α (ν, 1 / h) t))
      ⟨hUD t ht, Two.shiftA_mem hα _ t⟩).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := Two.Pgr F)
      (f := fun s : ℝ => ((U s, Two.shiftA α (ν, 1 / h) s) : ℂ × ℂ × ℂ)) h1
      ((hUc t ht).prodMk (continuous_shiftA α _).continuousAt.continuousWithinAt)
  have hϖb := norm_varpi_le M hh.le hz hα.2
  have hVb : ∀ t, ‖Vweak f ε (Two.shiftA α (ν, 1 / h) t)‖ ≤ 1 / 200 := fun t =>
    (norm_Vweak_le f ε (Two.shiftA_mem hα _ t)).trans hε
  have hexpU : ∀ t ≤ 0, Real.exp (U t).re ≤ 1 / 10 / 144 * Real.exp (t / 2) := by
    intro t ht
    calc Real.exp (U t).re ≤ Real.exp (-rho1' 1 (1 / 10) + t / 2) :=
          Real.exp_le_exp.mpr (by linarith [hUre' t ht])
      _ = Real.exp (-rho1' 1 (1 / 10)) * Real.exp (t / 2) := Real.exp_add _ _
      _ ≤ 1 / 10 / 144 * Real.exp (t / 2) := by gcongr
  have hqb : ∀ t ≤ 0, ‖q t‖ ≤ 41 / 10 * Real.exp (U t).re := fun t ht => by
    rw [hq]
    exact norm_q0C_le (hUneg t ht)
  have hpb : ∀ t ≤ 0, ‖p t‖ ≤ 41 / 10 * Real.exp (U t).re * (11 / 10) := by
    intro t ht
    have h1 := Two.Pgr_eq' (F := F) hρ (p := (U t, Two.shiftA α (ν, 1 / h) t)) (hUD t ht)
    have h2 := hfar.norm_Efun_le (hUloc t ht) (Two.shiftA_mem hα (ν, 1 / h) t)
    rw [hp]
    simp only [h1, norm_mul]
    refine mul_le_mul (norm_psi0_le (hUneg t ht)) ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      (by positivity)
    rw [norm_one]
    linarith
  have hq0 : ‖q 0‖ ≤ 1 / 80 := by
    have h1 := (hqb 0 le_rfl).trans (mul_le_mul_of_nonneg_left (hexpU 0 le_rfl) (by norm_num))
    rw [zero_div, Real.exp_zero] at h1
    linarith
  have hG := pendulum_eq_Gamma (q := q) (p := p) (ϖ := varpi M h z α.2)
    (m := fun t => z * M.evalC (α.2 + t / h))
    (Vf := fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) (ϖ₀ := h * R₀ * gNorm M 1)
    (v₀ := 1 / 200) (r := 1 / 10) (by norm_num) (by norm_num) (continuous_varpi hM h z α.2)
    ((continuous_Vweak f ε).comp (continuous_shiftA α _)) hϖb hVb (by linarith) (by linarith)
    hqc hpc (fun t ht => ⟨(hmot t ht).1, (hmot t ht).2, hasDerivAt_varpi hM hh.ne' z α.2 t⟩)
    (fun t ht => norm_wQP_le_of_decay (by norm_num) ht (hqb t ht) (hpb t ht)
      ((hϖb t).trans (by linarith)) (hexpU t ht) (Real.exp_pos _)) (by linarith)
  have hq00 : q 0 = q0C u := by simp only [hq, hU0]
  have hp00 : p 0 = Two.Pgr F (u, α) := by simp only [hp, hU0, Two.shiftA_zero]
  rw [hq00, hp00] at hG
  rw [hq00] at hq0
  refine ⟨by linarith, ?_⟩
  unfold Gam
  rw [← hG]
  ring

end

end Separatrix.Dynamics
