module

public import Separatrix.Dynamics.Main

/-!
# Remarks 1.3 and 2.4: other ranges of the weak amplitudes, in the original variables

Sections 1.3 and 2.2. Theorem 1 is stated for `ε = η^c`. Proposition 2.1 gives formula
(1.7) uniformly for all `ε` with `e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ h^{3P+2}`, `h = g√η/|ω̄₂|` (Remark 1.3),
and Proposition 2.2 gives the splitting for the weak perturbation `ε₁ cos α₁ + ε₂ cos α₂` with
independent amplitudes (Remark 2.4). Here `P = 2` (the paper has `P = 98`).

* `SplitAt J g V ω D E`: for the Hamiltonian system (1.1) the trajectories of `W^u`, `W^s` with
  given angles on the section `φ = π` exist and are unique, and the splitting (1.4) is `D` with an
  error of at most `E`.
* `splitAt_of_dimless`: the passage from the dimensionless variables; `SplitAt.of_reflect`: the
  reduction to `ω̄₂ > 0`.
* `Main.remark_1_3`: **Remark 1.3**; `Main.remark_2_4`: **Remark 2.4**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-- For the Hamiltonian system (1.1) with the perturbation `V` and the frequencies `ω`: for all
angles `α` there is exactly one trajectory of the unstable and exactly one trajectory of the stable
manifold with the angles `α` on the section `φ = π`, and the action integrals (1.3) along them
converge; for the families of these trajectories `A^u - A^s` is a differentiable function of `α`,
and the splitting (1.4) differs from `D` by at most `E`. -/
def SplitAt (J g : ℝ) (V : ℝ × ℝ → ℝ) (ω : ℝ × ℝ) (D E : ℝ) : Prop :=
  (∀ α : ℝ × ℝ,
    (∃ φ I : ℝ → ℝ, IsWuTraj J g V ω α φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWuTraj J g V ω α φ' I' → ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Iic 0)) ∧
    ∃ φ I : ℝ → ℝ, IsWsTraj J g V ω α φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWsTraj J g V ω α φ' I' → ∀ t : ℝ, 0 ≤ t → φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (α + t • ω) w * (1 - Real.cos (φ t))) (Ioi 0)) ∧
  ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ, (∀ α, IsWuTraj J g V ω α (φu α) (Iu α)) →
    (∀ α, IsWsTraj J g V ω α (φs α) (Is α)) →
      Differentiable ℝ (fun α => actU V ω α (φu α) - actS V ω α (φs α)) ∧
        |splitDet V ω φu φs - D| ≤ E

/-- **The passage from the dimensionless variables**: `V = Jg² Ṽ`, `ω = g ω̃`, `Δ = (Jg)² F`
(formulas (2.1), (2.6)). -/
theorem splitAt_of_dimless {J g : ℝ} (hJ : 0 < J) (hg : 0 < g) {V Vt : ℝ × ℝ → ℝ} {ω ωt : ℝ × ℝ}
    (hV : V = (J * g ^ 2) • Vt) (hω : ω = g • ωt) (hVe : ∀ β, V (-β) = V β) {D E : ℝ}
    (h : SplitAtDim Vt ωt D E) : SplitAt J g V ω ((J * g) ^ 2 * D) ((J * g) ^ 2 * E) := by
  have hWu : ∀ β : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWuTraj J g V ω β φ I ∧
      (∀ φ' I' : ℝ → ℝ, IsWuTraj J g V ω β φ' I' → ∀ t ≤ 0, φ' t = φ t ∧ I' t = I t) ∧
      ∀ w : ℝ × ℝ, IntegrableOn
        (fun t : ℝ => fderiv ℝ V (β + t • ω) w * (1 - Real.cos (φ t))) (Iic 0) := by
    intro β
    obtain ⟨q, p, hqp, huniq, hint⟩ := (h.1 β).1
    refine ⟨_, _, hqp.toWu hJ hg hV hω, fun φ' I' h' t ht => ?_, fun w => ?_⟩
    · have h1 := huniq _ _ (h'.dimless hJ hg hV hω) (g * t)
        (mul_nonpos_of_nonneg_of_nonpos hg.le ht)
      have e : g * t / g = t := by field_simp
      rw [e] at h1
      refine ⟨h1.1, ?_⟩
      rw [← h1.2]
      field_simp
    · have h2 := integrableOn_comp_mul (hint w) hg
      refine Integrable.congr (h2.const_mul (J * g ^ 2)) (Eventually.of_forall fun t => ?_)
      simp only
      rw [hV, hω, fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, smul_smul, mul_comm t g]
      ring
  refine ⟨fun α => ⟨hWu α, ?_⟩, fun φu Iu φs Is hu hs => ?_⟩
  · obtain ⟨φ, I, h1, h2, h3⟩ := hWu (-α)
    refine ⟨fun t => 2 * π - φ (-t), fun t => I (-t), ?_, fun φ' I' h' t ht => ?_, fun w => ?_⟩
    · have := h1.reflect hVe
      rwa [neg_neg] at this
    · have h4 := h2 _ _ (h'.reflect hVe) (-t) (by linarith)
      simp only [neg_neg] at h4
      exact ⟨by linarith [h4.1], h4.2⟩
    · refine Integrable.congr (integrableOn_comp_neg (h3 w)).neg (Eventually.of_forall fun t => ?_)
      have e : α + t • ω = -(-α + -t • ω) := by rw [neg_smul, neg_add, neg_neg, neg_neg]
      simp only [Pi.neg_apply]
      rw [e, fderiv_even hVe, Real.cos_two_pi_sub]
      simp
  · obtain ⟨hdiff, hF⟩ := h.2 (fun α s => φu α (s / g)) (fun α s => Iu α (s / g) / (J * g))
      (fun α s => φs α (s / g)) (fun α s => Is α (s / g) / (J * g))
      (fun α => (hu α).dimless hJ hg hV hω) (fun α => (hs α).dimless hJ hg hV hω)
    have et : ∀ t : ℝ, g * t / g = t := fun t => by field_simp
    have eu : ∀ (α : ℝ × ℝ) (t : ℝ), φu α t = (fun α s => φu α (s / g)) α (g * t) := fun α t => by
      simp only [et]
    have es : ∀ (α : ℝ × ℝ) (t : ℝ), φs α t = (fun α s => φs α (s / g)) α (g * t) := fun α t => by
      simp only [et]
    constructor
    · have h1 : (fun α => actU V ω α (φu α) - actS V ω α (φs α))
          = fun α => (J * g ^ 2 / g) • (actU Vt ωt α (fun s => φu α (s / g))
            - actS Vt ωt α (fun s => φs α (s / g))) := by
        funext α
        rw [actU_rescale (q := fun s => φu α (s / g)) hg hV hω (eu α),
          actS_rescale (q := fun s => φs α (s / g)) hg hV hω (es α), smul_sub]
      rw [h1]
      exact hdiff.const_smul (J * g ^ 2 / g)
    · rw [splitDet_rescale (qu := fun α s => φu α (s / g)) (qs := fun α s => φs α (s / g))
        hg hV hω eu es]
      have hk : (J * g ^ 2 / g) ^ 2 = (J * g) ^ 2 := by field_simp
      rw [hk, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (J * g) ^ 2)]
      exact mul_le_mul_of_nonneg_left hF (by positivity)

/-- **The reduction to `ω̄₂ > 0`** by the change `(α₂, A₂) ↦ (-α₂, -A₂)`. -/
theorem SplitAt.of_reflect {J g : ℝ} {V : ℝ × ℝ → ℝ} {ω : ℝ × ℝ} {D E : ℝ}
    (h : SplitAt J g (V ∘ reflE) (reflE ω) D E) : SplitAt J g V ω D E := by
  have eV : (V ∘ reflE) ∘ reflE = V := by
    funext β
    simp only [Function.comp_apply, reflE_reflE]
  have hfd : ∀ (α : ℝ × ℝ) (t : ℝ) (w : ℝ × ℝ),
      fderiv ℝ (V ∘ reflE) (reflE α + t • reflE ω) (reflE w) = fderiv ℝ V (α + t • ω) w := by
    intro α t w
    rw [reflE.comp_right_fderiv, ContinuousLinearMap.comp_apply, reflE_add_smul, reflE_reflE]
    congr 1
    exact reflE_reflE w
  refine ⟨fun α => ?_, fun φu Iu φs Is hu hs => ?_⟩
  · obtain ⟨⟨φ, I, h1, h2, h3⟩, φ', I', h1', h2', h3'⟩ := h.1 (reflE α)
    refine ⟨⟨φ, I, ?_, fun ψ Y hψ => h2 ψ Y hψ.refl, fun w => ?_⟩, φ', I', ?_,
      fun ψ Y hψ => h2' ψ Y hψ.refl, fun w => ?_⟩
    · have := h1.refl
      rwa [eV, reflE_reflE, reflE_reflE] at this
    · have := h3 (reflE w)
      simp only [hfd] at this
      exact this
    · have := h1'.refl
      rwa [eV, reflE_reflE, reflE_reflE] at this
    · have := h3' (reflE w)
      simp only [hfd] at this
      exact this
  · obtain ⟨h2, h3⟩ := h.2 (fun α => φu (reflE α)) (fun α => Iu (reflE α))
      (fun α => φs (reflE α)) (fun α => Is (reflE α)) (fun α => by
      have := (hu (reflE α)).refl
      rwa [reflE_reflE] at this) (fun α => by
      have := (hs (reflE α)).refl
      rwa [reflE_reflE] at this)
    constructor
    · have h4 := (reflE.differentiable.comp h2).comp reflE.differentiable
      have e : (fun α => actU V ω α (φu α) - actS V ω α (φs α))
          = (reflE ∘ fun α => actU (V ∘ reflE) (reflE ω) α (φu (reflE α))
            - actS (V ∘ reflE) (reflE ω) α (φs (reflE α))) ∘ reflE := by
        funext α
        simp only [Function.comp_apply]
        rw [actU_reflect, actS_reflect, ← map_sub, reflE_reflE, reflE_reflE]
      rw [e]
      exact h4
    · rw [splitDet_reflect] at h3
      exact h3

/-- `(Jg)² s r L_h = (ω̄₂/g³) ε₁ ε₂ η^{-1/2} exp[-πω̄₂/(2g√η)]` for `s = ε₁/(Jg²)`,
`r = ε₂/(Jg²)`, `h = g√η/ω̄₂`. -/
theorem Lh_original {J g ω₂ η : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hη : 0 < η)
    (ε₁ ε₂ : ℝ) :
    (J * g) ^ 2 * (ε₁ / (J * g ^ 2) * (ε₂ / (J * g ^ 2)) * Lh (g * √η / ω₂))
      = ω₂ / g ^ 3 * (ε₁ * ε₂ / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
  have hs : 0 < √η := Real.sqrt_pos.mpr hη
  have e3 : aSing / (g * √η / ω₂) = π * ω₂ / (2 * g * √η) := by
    rw [aSing]
    field_simp
  rw [Lh, e3]
  field_simp

/-- For small `η` the parameters (2.1) are in the range of Propositions 2.1 and 2.2. -/
theorem eventually_params' {g ω₁ ω₂ h₁ : ℝ} (hg : 0 < g) (hω₂ : 0 < ω₂) (hh₁ : 0 < h₁) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ 0 < g * √η / ω₂ ∧ g * √η / ω₂ < h₁ ∧
      |ω₁ * √η / g| ≤ (|ω₁| * ω₂ / g ^ 2 + 1) * (g * √η / ω₂) := by
  have hcont : Tendsto (fun η : ℝ => g * √η / ω₂) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun η : ℝ => g * √η / ω₂ := by fun_prop
    have := hc'.tendsto (0 : ℝ)
    simpa using this
  filter_upwards [self_mem_nhdsWithin,
    (hcont.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hh₁)] with η hη h1
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  refine ⟨hη0, by positivity, h1, ?_⟩
  rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hg]
  have e : (|ω₁| * ω₂ / g ^ 2 + 1) * (g * √η / ω₂) = |ω₁| * √η / g + g * √η / ω₂ := by
    field_simp
  rw [e]
  have : 0 ≤ g * √η / ω₂ := by positivity
  linarith

theorem V21_dilate2 (m : TrigPoly) (f : TrigPoly2) (μ τ : ℝ) :
    V21 (dilate2 m) f μ τ = Vpert τ μ (trigR2 f) (trigR m) := by
  funext β
  have h1 : (trigR (dilate2 m) β.2 : ℂ) = (trigR m (2 * β.2) : ℂ) := by
    rw [trigR_cast, trigR_cast, evalC_dilate2]
    push_cast
    rfl
  have h2 : trigR (dilate2 m) β.2 = trigR m (2 * β.2) := by exact_mod_cast h1
  unfold V21 Vpert
  rw [h2]
  ring

/-- Remark 1.3 for `ω̄₂ > 0`. -/
theorem remark_1_3_pos (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / ω₂)))) ≤ |ε| / (J * g ^ 2) →
      |ε| / (J * g ^ 2) ≤ (g * √η / ω₂) ^ 8 →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * ω₂ / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨h₀, hh₀, hmain⟩ := prop_2_1_splitDet (dilate2_meanZero hm) (dilate2_periodPi m) f
    (R₀ := K / (J * g ^ 2) + 1) (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (ε := δ * g ^ 3 / ω₂)
    (by positivity) (by positivity) (by positivity)
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ hh₀] with η hη ε' hε' ε h1 h2
  obtain ⟨hη0, hh0, hlt, hν⟩ := hη
  have eτ : |ε / (J * g ^ 2)| = |ε| / (J * g ^ 2) := by rw [abs_div, abs_of_pos hJg]
  have ea : aSing / (2 * (g * √η / ω₂)) = π / (4 * (g * √η / ω₂)) := by
    rw [aSing]
    field_simp
    norm_num
  have h0dim := hmain (g * √η / ω₂) hh0 hlt (ε' / (J * g ^ 2)) (mu_mem hJ hg hε')
    (ω₁ * √η / g) hν (ε / (J * g ^ 2)) (by rw [eτ, ea]; exact h1) (by rw [eτ]; exact h2)
  rw [V21_dilate2] at h0dim
  have h3 := splitAt_of_dimless hJ hg (Vpert_scale (ε := ε) (ε' := ε') hJ hg (trigR2 f) (trigR m))
    (omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne') (Two.Vpert_neg f m ε ε') h0dim
  have hL := Lh_original hJ hg hω₂ hη0 ε ε
  have e1 : (J * g) ^ 2 * (-8 * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
        * (ε / (J * g ^ 2)) ^ 2 * Lh (g * √η / ω₂))
      = -(8 * ω₂ / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
        * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    calc _ = -8 * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2)) * ((J * g) ^ 2
          * (ε / (J * g ^ 2) * (ε / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [hL]
          ring
  have e2 : (J * g) ^ 2 * (δ * g ^ 3 / ω₂ * (ε / (J * g ^ 2)) ^ 2 * Lh (g * √η / ω₂))
      = δ * (ε ^ 2 / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    calc _ = δ * g ^ 3 / ω₂ * ((J * g) ^ 2
          * (ε / (J * g ^ 2) * (ε / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [hL]
          field_simp
  rw [e1, e2] at h3
  exact h3

theorem V22_scale {J g : ℝ} (hJ : 0 < J) (hg : 0 < g) (ε' ε₁ ε₂ : ℝ) :
    V22 ε' ε₁ ε₂
      = (J * g ^ 2) • V22 (ε' / (J * g ^ 2)) (ε₁ / (J * g ^ 2)) (ε₂ / (J * g ^ 2)) := by
  funext α
  simp only [V22, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem V22_neg (ε' ε₁ ε₂ : ℝ) (β : ℝ × ℝ) : V22 ε' ε₁ ε₂ (-β) = V22 ε' ε₁ ε₂ β := by
  unfold V22
  rw [Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.cos_neg, mul_neg, Real.cos_neg]

theorem V22_reflect (ε' ε₁ ε₂ : ℝ) : V22 ε' ε₁ ε₂ ∘ reflE = V22 ε' ε₁ ε₂ := by
  funext β
  simp only [V22, Function.comp_apply, reflE_apply, mul_neg, Real.cos_neg]

/-- Remark 2.4 for `ω̄₂ > 0`. -/
theorem remark_2_4_pos {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (ε' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ (g * √η / ω₂) ^ 8 → |ε₂| / (J * g ^ 2) ≤ (g * √η / ω₂) ^ 8 →
      Real.exp (-(π / (g * √η / ω₂))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (V22 ε' ε₁ ε₂) (omegaH ω₁ ω₂ η)
          (8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))))
          (δ * (|ε₁| * |ε₂| / √η * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  have hJg : 0 < J * g ^ 2 := by positivity
  obtain ⟨h₀, hh₀, hmain⟩ := prop_2_2_splitDet (ε' / (J * g ^ 2))
    (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (ε := δ * g ^ 3 / ω₂) (by positivity) (by positivity)
  filter_upwards [eventually_params' (ω₁ := ω₁) hg hω₂ hh₀] with η hη ε₁ ε₂ h0 h1 h2 h2'
  obtain ⟨hη0, hh0, hlt, hν⟩ := hη
  have e₁ : |ε₁ / (J * g ^ 2)| = |ε₁| / (J * g ^ 2) := by rw [abs_div, abs_of_pos hJg]
  have e₂ : |ε₂ / (J * g ^ 2)| = |ε₂| / (J * g ^ 2) := by rw [abs_div, abs_of_pos hJg]
  have ea : 2 * aSing / (g * √η / ω₂) = π / (g * √η / ω₂) := by
    rw [aSing]
    congr 1
    ring
  have h0dim := hmain (g * √η / ω₂) hh0 hlt (ω₁ * √η / g) hν (ε₁ / (J * g ^ 2))
    (ε₂ / (J * g ^ 2)) (div_ne_zero h0 hJg.ne') (by rw [e₁]; exact h1) (by rw [e₂]; exact h2)
    (by rw [e₂, ea]; exact h2')
  have h3 := splitAt_of_dimless hJ hg (V22_scale hJ hg ε' ε₁ ε₂)
    (omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne') (V22_neg ε' ε₁ ε₂) h0dim
  have e4 : (J * g) ^ 2 * (8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
        * (ε₁ / (J * g ^ 2)) * (ε₂ / (J * g ^ 2)) * Lh (g * √η / ω₂))
      = 8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
        * (ε₁ * ε₂ / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    calc _ = 8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) * ((J * g) ^ 2
          * (ε₁ / (J * g ^ 2) * (ε₂ / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [Lh_original hJ hg hω₂ hη0 ε₁ ε₂]
          ring
  have e5 : (J * g) ^ 2 * (δ * g ^ 3 / ω₂ * |ε₁ / (J * g ^ 2)| * |ε₂ / (J * g ^ 2)|
        * Lh (g * √η / ω₂))
      = δ * (|ε₁| * |ε₂| / √η * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
    rw [e₁, e₂]
    calc _ = δ * g ^ 3 / ω₂ * ((J * g) ^ 2
          * (|ε₁| / (J * g ^ 2) * (|ε₂| / (J * g ^ 2)) * Lh (g * √η / ω₂))) := by ring
      _ = _ := by
          rw [Lh_original hJ hg hω₂ hη0 |ε₁| |ε₂|]
          field_simp
  rw [e4, e5] at h3
  exact h3

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Remark 1.3 (range of the weak amplitude).** In the setting of Theorem 1, as `η → 0+`,
`Δ = [-(8|ω̄₂|/g³) A_f G_{M, p_f}(μ) + o(1)] ε² η^{-1/2} exp[-π|ω̄₂|/(2g√η)]`
uniformly in `|ε'| ≤ K` and in all real `ε` with `e^{-π/(4h)} ≤ |ε|/(Jg²) ≤ h^{3P+2}`,
`h = g√η/|ω̄₂|`, with `P = 2`; the trajectories exist and are unique (`SplitAt`). -/
theorem remark_1_3 (f : TrigPoly2) {m : TrigPoly} (hm : m.MeanZero) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, ∀ ε : ℝ,
      Real.exp (-(π / (4 * (g * √η / |ω₂|)))) ≤ |ε| / (J * g ^ 2) →
      |ε| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ (3 * 2 + 2) →
        SplitAt J g (Vpert ε ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
          (-(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (ε' / (J * g ^ 2))
            * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (ε ^ 2 / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
  rcases lt_or_gt_of_ne hω₂ with h | h
  · filter_upwards [remark_1_3_pos (reflTP f) hm (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) hK hδ]
      with η hη ε' hε' ε h1 h2
    rw [abs_of_neg h] at h1 h2 ⊢
    have h3 := hη ε' hε' ε h1 h2
    rw [Vpert_reflTP, omegaH_reflect, Af_reflTP, pf_reflTP] at h3
    exact h3.of_reflect
  · rw [abs_of_pos h]
    exact remark_1_3_pos f hm hJ hg h hK hδ

/-- **Remark 2.4 (Proposition 2.2 in the original variables).** For the strong term `ε' cos 4α₂`
and the weak perturbation `ε₁ cos α₁ + ε₂ cos α₂` with independent amplitudes, for a fixed `ε'`, as
`η → 0+`,
`Δ = (8|ω̄₂|/g³) G(μ) ε₁ ε₂ η^{-1/2} exp[-π|ω̄₂|/(2g√η)] (1 + o(1))`, `μ = ε'/(Jg²)`,
`G = G_{cos 4θ, cos θ}`, uniformly in `ε₁ ≠ 0`, `ε₂` for which `s = ε₁/(Jg²)`, `r = ε₂/(Jg²)`
satisfy conditions (2.12): `|s|, |r| ≤ h^{3P+2}`, `|r| ≥ e^{-2a/h}`, with `P = 2`,
`h = g√η/|ω̄₂|`, `2a = π`. -/
theorem remark_2_4 {J g ω₁ ω₂ : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (ε' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ (3 * 2 + 2) →
      |ε₂| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ (3 * 2 + 2) →
      Real.exp (-(π / (g * √η / |ω₂|))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (fun α => ε₁ * Real.cos α.1 + ε₂ * Real.cos α.2 + ε' * Real.cos (4 * α.2))
          (omegaH ω₁ ω₂ η)
          (8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * |8 * |ω₂| / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
            * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))|) := by
  have hω0 : 0 < |ω₂| := abs_pos.mpr hω₂
  obtain ⟨-, -, hG, ⟨-, hT, -⟩, -⟩ := theorem_2 (ω₁ := ω₁) hJ hg hω₂ (c := 5) (by norm_num) one_pos
  obtain ⟨G, hGdef⟩ : ∃ G, G = Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) :=
    ⟨_, rfl⟩
  have hG0 : 0 < G := by
    have h1 := (hG (ε' / (J * g ^ 2))).2.2
    rw [← hGdef] at h1
    have h2 : 0 ≤ Tex 1 * (ε' / (J * g ^ 2)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 := Real.pi_pos
    nlinarith
  have hc : 0 < 8 * |ω₂| / g ^ 3 * G := by positivity
  have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε₁ ε₂ : ℝ, ε₁ ≠ 0 →
      |ε₁| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ 8 → |ε₂| / (J * g ^ 2) ≤ (g * √η / |ω₂|) ^ 8 →
      Real.exp (-(π / (g * √η / |ω₂|))) ≤ |ε₂| / (J * g ^ 2) →
        SplitAt J g (V22 ε' ε₁ ε₂) (omegaH ω₁ ω₂ η)
          (8 * |ω₂| / g ^ 3 * G * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))))
          (δ * (8 * |ω₂| / g ^ 3 * G)
            * (|ε₁| * |ε₂| / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))) := by
    rw [hGdef] at hc ⊢
    rcases lt_or_gt_of_ne hω₂ with h | h
    · rw [abs_of_neg h] at hc ⊢
      filter_upwards [remark_2_4_pos (ω₁ := ω₁) (ω₂ := -ω₂) hJ hg (by linarith) ε'
        (mul_pos hδ hc)] with η hη ε₁ ε₂ h0 h1 h2 h3
      have h4 := hη ε₁ ε₂ h0 h1 h2 h3
      rw [omegaH_reflect, ← V22_reflect] at h4
      exact h4.of_reflect
    · rw [abs_of_pos h] at hc ⊢
      exact remark_2_4_pos hJ hg h ε' (mul_pos hδ hc)
  rw [← hGdef]
  filter_upwards [key, self_mem_nhdsWithin] with η hη hη0 ε₁ ε₂ h0 h1 h2 h3
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have h4 := hη ε₁ ε₂ h0 h1 h2 h3
  have e : |8 * |ω₂| / g ^ 3 * G * (ε₁ * ε₂ / √η * Real.exp (-(π * |ω₂| / (2 * g * √η))))|
      = 8 * |ω₂| / g ^ 3 * G
        * (|ε₁| * |ε₂| / √η * Real.exp (-(π * |ω₂| / (2 * g * √η)))) := by
    rw [abs_mul, abs_of_pos hc, abs_mul, abs_div, abs_mul, abs_of_pos hs,
      abs_of_pos (Real.exp_pos _)]
  rw [e]
  rw [mul_assoc δ] at h4
  exact h4

end Separatrix.Main
