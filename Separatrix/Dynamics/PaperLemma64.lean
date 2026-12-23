module

public import Separatrix.Dynamics.PaperLemma61
public import Separatrix.Dynamics.TheoremOne

/-!
# The splitting determinant and the independence of the decomposition

Sections 6.2, 6.3.

* `lemma_6_1_item5_real`: for real amplitudes `∂_α 𝒟(0, α) = Ã^u(α) - Ã^s(α)` (Lemma 6.1, item 5).
* `FdetW`: **Definition 6.3**, `F = det ∂²_α 𝒟(0, 0)`; for real amplitudes it is the splitting
  determinant (2.5) of the actions (`lemma_6_1_item5_real`).
* `lemma_6_4`: **Lemma 6.4**: if `1 + z₁M₁ + V₁ = 1 + z₂M₂ + V₂`, then the functions `p^u`, `T^u`,
  `𝒟` and the determinant `F` of the two constructions coincide for `|u| ≤ a/64`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal ComplexConjugate

namespace Two

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {F : ℂ × ℂ × ℂ → ℂ}

/-- **The gradient of `𝒟(0, α)` is the difference of the actions** (Lemma 6.1, item 5) for the
trajectories of the unstable and stable manifolds with the first arrival at `q = π`. -/
theorem SmallSol.grad_Dsym (H : SmallSol K ω F) (hKan : AnalyticOnNhd ℂ K (polyStrip 1))
    {CK : ℝ} (hKb : ∀ α ∈ polyStrip 1, ‖K α‖ ≤ CK)
    (hK : ∀ α ∈ polyStrip 1, conj (K (conj α.1, conj α.2)) = K α) {V : ℝ × ℝ → ℝ}
    (hKV : ∀ β, K (toC β) = ((1 + V β : ℝ) : ℂ)) (hV : ∀ β, V (-β) = V β) {a : ℝ × ℝ}
    {qu pu qs ps : ℝ → ℝ} (hu : IsUnstableTraj (fun t => 1 + V (a + t • ω)) qu pu)
    (hs : IsStableTraj (fun t => 1 + V (a + t • ω)) qs ps) :
    dir2 (1, 0) (Dsym F 0) (toC a) = (((actU V ω a qu - actS V ω a qs).1 : ℝ) : ℂ) ∧
      dir2 (0, 1) (Dsym F 0) (toC a) = (((actU V ω a qu - actS V ω a qs).2 : ℝ) : ℂ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℂ × ℂ → ℂ, T = fun β => F (0, β) := ⟨_, rfl⟩
  have hTan : AnalyticOnNhd ℂ T (polyStrip 1) := by
    intro β hβ
    rw [hT]
    exact AnalyticAt.comp (g := F) (f := fun β : ℂ × ℂ => ((0, β) : ℂ × ℂ × ℂ)) (x := β)
      (H.analytic _ ⟨zero_mem_Dreal, hβ⟩) (analyticAt_const.prod analyticAt_id)
  have hD : Dsym F 0 = fun β => T β + T (-β) := by
    funext β
    rw [hT]
    unfold Dsym
    rw [neg_zero]
  have hdD : ∀ v β : ℂ × ℂ, β ∈ polyStrip 1 →
      dir2 v (Dsym F 0) β = dir2 v T β - dir2 v T (-β) := by
    intro v β hβ
    have h1 := (hTan β hβ).differentiableAt
    have h2 : DifferentiableAt ℂ (fun β => T (-β)) β :=
      DifferentiableAt.comp (g := T) (f := fun β : ℂ × ℂ => -β) β
        (hTan (-β) (neg_mem_polyStrip hβ)).differentiableAt differentiableAt_id.neg
    unfold dir2
    rw [hD, fderiv_fun_add h1 h2, fderiv_neg_arg]
    simp [sub_eq_add_neg]
  obtain ⟨-, b1, b2⟩ := H.actU_eq hKan hKb hK hKV hu
  have hs' : IsUnstableTraj (fun t => 1 + V (-a + t • ω)) (fun t => 2 * π - qs (-t))
      fun t => ps (-t) := by
    have h1 := hs.reflect
    have e : (fun t : ℝ => 1 + V (a + -t • ω)) = fun t => 1 + V (-a + t • ω) := by
      funext t
      have e1 : a + -t • ω = -(-a + t • ω) := by rw [neg_smul, neg_add, neg_neg]
      rw [e1, hV]
    rw [e] at h1
    exact h1
  obtain ⟨-, c1, c2⟩ := H.actU_eq hKan hKb hK hKV hs'
  rw [← actS_eq_actU hV, toC_neg] at c1 c2
  rw [hdD _ _ (toC_mem a one_pos), hdD _ _ (toC_mem a one_pos), hT, ← b1, ← b2, ← c1, ← c2]
  simp

end Two

section

variable {ι : Type*} [Fintype ι]

/-- `V(α) = μM(θ) + Σ_i ε_i f_i(α)` for real amplitudes, so that `K = 1 + V` in equation (A). -/
def VrW (M : TrigPoly) (f : ι → TrigPoly2) (μ : ℝ) (ε : ι → ℝ) (β : ℝ × ℝ) : ℝ :=
  μ * trigR M β.2 + ∑ i, ε i * trigR2 (f i) β

/-- The real amplitudes as complex ones. -/
def epsC (ε : ι → ℝ) (i : ι) : ℂ := (ε i : ℂ)

theorem KzV_toC (M : TrigPoly) (f : ι → TrigPoly2) (μ : ℝ) (ε : ι → ℝ) (β : ℝ × ℝ) :
    KzV M f μ (epsC ε) (Two.toC β) = ((1 + VrW M f μ ε β : ℝ) : ℂ) := by
  unfold KzV Vweak VrW epsC
  push_cast
  have e : (Two.toC β).2 = (β.2 : ℂ) := rfl
  rw [e, trigR_cast, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [trigR2_cast]

theorem VrW_neg (M : TrigPoly) (f : ι → TrigPoly2) (μ : ℝ) (ε : ι → ℝ) (β : ℝ × ℝ) :
    VrW M f μ ε (-β) = VrW M f μ ε β := by
  unfold VrW
  rw [Prod.snd_neg, trigR_neg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [trigR2_neg]

theorem conj_KzV (M : TrigPoly) (f : ι → TrigPoly2) (μ : ℝ) (ε : ι → ℝ) (α : ℂ × ℂ) :
    conj (KzV M f μ (epsC ε) (conj α.1, conj α.2)) = KzV M f μ (epsC ε) α := by
  have h1 : ∀ g : TrigPoly2, conj (g.evalC (conj α.1, conj α.2)) = g.evalC α := by
    intro g
    have h2 := Two.conj_KMf M g 0 1 α
    unfold Two.KMf at h2
    simpa using h2
  have h2 : conj (M.evalC (conj α.2)) = M.evalC α.2 := by
    obtain ⟨g⟩ : Nonempty TrigPoly2 := ⟨⟨fun _ => 0, 0, fun _ => rfl, fun _ _ => rfl⟩⟩
    have h3 := Two.conj_KMf M g 1 0 α
    unfold Two.KMf at h3
    simpa using h3
  unfold KzV Vweak epsC
  rw [map_add, map_add, map_one, map_mul, Complex.conj_ofReal, h2, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, h1]

/-- **The solution near the real labels is small** in the sense of `SmallSol` for `h < h₁`,
`|ε| ≤ e₂` with `e₂` independent of `h`. -/
theorem exists_smallW {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ e₂ h₁ : ℝ, 0 < e₂ ∧ 0 < h₁ ∧ e₂ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ∀ ε : ι → ℂ, epsN ε ≤ e₂ →
        Two.SmallSol (KzV M f z ε) (ν, 1 / h) (FW M f h ν z ε) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min (1 / (8 * K₀)) (1 / (80 * C₃ * C)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : K₀ * e ≤ 1 / 8 := by
    have h1 : e ≤ 1 / (8 * K₀) := he ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have he2 : 80 * C₃ * C * e ≤ 1 := by
    have h1 : e ≤ 1 / (80 * C₃ * C) := he ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have he3 : e ≤ 1 := by nlinarith
  refine ⟨e, e, he0, he0, he3, fun h hh hlt ν z hz ε hε => ?_⟩
  have hKh : K₀ * h ≤ K₀ * e := by gcongr
  have hIs := (hsol (1 / 4) h e hh (by linarith) (by norm_num) (by norm_num) he0.le
    (by rw [mul_add]; linarith) ν).1 z hz ε hε
  refine ⟨⟨_, _, hIs⟩, fun p hp => (hIs.bound_w p hp).trans ?_⟩
  have hD : p.1 ∈ Dloc 1 ∪ Dout 2 (1 / 4) 1 := by
    have h1 : p.1 ∈ Two.Drho (1 / 4) := hp.1
    rw [Two.Drho_eq, mul_one]
    exact h1
  have h1 := hm3 (1 / 4) 1 (by norm_num) (by norm_num) _ hD
  have h2 : C₃ / (1 / 4 * 1) = 4 * C₃ := by ring
  rw [h2] at h1
  unfold mWeight
  have h3 : (1 + ‖Complex.tanh p.1‖) * (C * (h + e)) ≤ 1 / 10 := by
    calc (1 + ‖Complex.tanh p.1‖) * (C * (h + e)) ≤ 4 * C₃ * (C * (e + e)) := by gcongr
      _ = 80 * C₃ * C * e / 10 := by ring
      _ ≤ 1 / 10 := by linarith
  calc ‖psi0 p.1‖ ^ 2 * (1 + ‖Complex.tanh p.1‖) * (C * (h + e))
      = ‖psi0 p.1‖ ^ 2 * ((1 + ‖Complex.tanh p.1‖) * (C * (h + e))) := by ring
    _ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) := by gcongr
    _ = ‖psi0 p.1‖ ^ 2 / 10 := by ring

/-- `𝒟(0, α) = Dsym F 0 α + 8`. -/
theorem DW_zero_eq (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (α : ℂ × ℂ) :
    DW M f h ν z ε (0, α) = Two.Dsym (FW M f h ν z ε) 0 α + 8 := by
  rw [(DW_zero M f h ν z ε α).1]
  unfold TuW Two.Dsym
  rw [neg_zero]
  ring

/-- **Definition 6.3**: the splitting determinant `F = det ∂²_α 𝒟(0, 0)` of equation (A). -/
def FdetW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) : ℂ :=
  (hessM (fun α => DW M f h ν z ε (0, α)) 0).det

theorem FdetW_eq (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) :
    FdetW M f h ν z ε = (hessM (Two.Dsym (FW M f h ν z ε) 0) 0).det := by
  unfold FdetW hessM
  have h1 : (fun α => DW M f h ν z ε (0, α)) = fun α => Two.Dsym (FW M f h ν z ε) 0 α + 8 :=
    funext fun α => DW_zero_eq M f h ν z ε α
  have h2 : fderiv ℂ (fun α => DW M f h ν z ε (0, α)) = fderiv ℂ (Two.Dsym (FW M f h ν z ε) 0) := by
    funext x
    rw [h1, fderiv_add_const]
  rw [h2]

/-- **Lemma 6.1, item 5, for real amplitudes, and Definition 6.3**: there are `e₂, h₁ > 0` such
that for `0 < h < h₁`, every `ν`, `|μ| ≤ R₀`, real `ε` with `|ε| ≤ e₂` and all families of
trajectories of the unstable and stable manifolds with the first arrival at `q = π`:
`∂_α 𝒟(0, α) = Ã^u(α) - Ã^s(α)`, and `F = det ∂²_α 𝒟(0, 0)` is the determinant (2.5) of the
differentiable function `Ã^u - Ã^s` at `α = 0`. -/
theorem lemma_6_1_item5_real {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ e₂ h₁ : ℝ, 0 < e₂ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν μ : ℝ, |μ| ≤ R₀ →
      ∀ ε : ι → ℝ, epsN (epsC ε) ≤ e₂ → ∀ qu pu qs ps : ℝ × ℝ → ℝ → ℝ,
        (∀ a, IsUnstableTraj (fun t => 1 + VrW M f μ ε (a + t • ((ν, 1 / h) : ℝ × ℝ))) (qu a)
          (pu a)) →
        (∀ a, IsStableTraj (fun t => 1 + VrW M f μ ε (a + t • ((ν, 1 / h) : ℝ × ℝ))) (qs a)
          (ps a)) →
        (∀ a : ℝ × ℝ,
          dir2 (1, 0) (fun β => DW M f h ν μ (epsC ε) (0, β)) (Two.toC a)
            = (((actU (VrW M f μ ε) (ν, 1 / h) a (qu a)
              - actS (VrW M f μ ε) (ν, 1 / h) a (qs a)).1 : ℝ) : ℂ) ∧
          dir2 (0, 1) (fun β => DW M f h ν μ (epsC ε) (0, β)) (Two.toC a)
            = (((actU (VrW M f μ ε) (ν, 1 / h) a (qu a)
              - actS (VrW M f μ ε) (ν, 1 / h) a (qs a)).2 : ℝ) : ℂ)) ∧
        Differentiable ℝ (fun a => actU (VrW M f μ ε) (ν, 1 / h) a (qu a)
          - actS (VrW M f μ ε) (ν, 1 / h) a (qs a)) ∧
        ((splitDet (VrW M f μ ε) (ν, 1 / h) qu qs : ℝ) : ℂ) = FdetW M f h ν μ (epsC ε) := by
  obtain ⟨e₂, h₁, he₂, hh₁, he1, hsm⟩ := exists_smallW hM f hR₀
  refine ⟨e₂, h₁, he₂, hh₁, fun h hh hlt ν μ hμ ε hε qu pu qs ps hu hs => ?_⟩
  have hz : ‖(μ : ℂ)‖ ≤ R₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hμ
  have H := hsm h hh hlt ν μ hz (epsC ε) hε
  have hKan := analyticOnNhd_KzV M f μ (epsC ε) (polyStrip 1)
  have hKb := norm_KzV_le M f hz (hε.trans he1)
  have hK : ∀ α ∈ polyStrip 1, conj (KzV M f μ (epsC ε) (conj α.1, conj α.2))
      = KzV M f μ (epsC ε) α := fun α _ => conj_KzV M f μ ε α
  have hKV := KzV_toC M f μ ε
  have hV := VrW_neg M f μ ε
  have hD : ∀ v x, dir2 v (fun β => DW M f h ν μ (epsC ε) (0, β)) x
      = dir2 v (Two.Dsym (FW M f h ν μ (epsC ε)) 0) x := by
    intro v x
    unfold dir2
    rw [show (fun β => DW M f h ν μ (epsC ε) (0, β))
      = fun β => Two.Dsym (FW M f h ν μ (epsC ε)) 0 β + 8 from
        funext fun β => DW_zero_eq M f h ν μ (epsC ε) β, fderiv_add_const]
  obtain ⟨h1, h2⟩ := H.splitDet_eq hKan hKb hK hKV hV hu hs
  refine ⟨fun a => ?_, h1, by rw [h2, FdetW_eq]⟩
  rw [hD, hD]
  exact H.grad_Dsym hKan hKb hK hKV hV (hu a) (hs a)

end

/-! ## Lemma 6.4 -/

/-- **Lemma 6.4 (independence of the decomposition).** Let `M₁, M₂` have zero mean (a zero
background is allowed) and let `f₁`, `f₂` be two finite collections of weak terms. There are
`e₃, h₄ > 0` such that if `0 < h < h₄`, `|z_i| ≤ R₀`, `|ε_i| ≤ e₃` and
`z₁M₁ + V₁ = z₂M₂ + V₂` as functions of the angles, then for `|u| ≤ a/64`, `α ∈ 𝕋²_σ` (`σ = 1`) the
functions `p^u`, `T^u`, `𝒟` of the two constructions coincide, and so does the determinant `F`. -/
theorem lemma_6_4 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {M₁ M₂ : TrigPoly} (hM₁ : M₁.MeanZero)
    (hM₂ : M₂.MeanZero) (f₁ : ι₁ → TrigPoly2) (f₂ : ι₂ → TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ e₃ h₄ : ℝ, 0 < e₃ ∧ 0 < h₄ ∧ ∀ h : ℝ, 0 < h → h < h₄ → ∀ ν : ℝ, ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ R₀ →
      ‖z₂‖ ≤ R₀ → ∀ (ε₁ : ι₁ → ℂ) (ε₂ : ι₂ → ℂ), epsN ε₁ ≤ e₃ → epsN ε₂ ≤ e₃ →
        KzV M₁ f₁ z₁ ε₁ = KzV M₂ f₂ z₂ ε₂ →
          (∀ u : ℂ, ‖u‖ ≤ aSing / 64 → ∀ α ∈ polyStrip 1,
            pU M₁ f₁ h ν u α z₁ ε₁ = pU M₂ f₂ h ν u α z₂ ε₂ ∧
            TuW M₁ f₁ h ν z₁ ε₁ (u, α) = TuW M₂ f₂ h ν z₂ ε₂ (u, α) ∧
            DW M₁ f₁ h ν z₁ ε₁ (u, α) = DW M₂ f₂ h ν z₂ ε₂ (u, α)) ∧
          FdetW M₁ f₁ h ν z₁ ε₁ = FdetW M₂ f₂ h ν z₂ ε₂ := by
  obtain ⟨e₁, h₁, he₁, hh₁, he1, hsm₁⟩ := exists_smallW hM₁ f₁ hR₀
  obtain ⟨e₂, h₂, he₂, hh₂, he2, hsm₂⟩ := exists_smallW hM₂ f₂ hR₀
  obtain ⟨K, C, h₃, hK, hC, hh₃, hset⟩ := exists_setting hM₁ f₁ hR₀
  refine ⟨min (min e₁ e₂) (1 / (16 * K)), min (min h₁ h₂) (min h₃ (1 / (16 * K))), by positivity,
    by positivity, fun h hh hlt ν z₁ z₂ hz₁ hz₂ ε₁ ε₂ hε₁ hε₂ hKK => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  rw [le_min_iff, le_min_iff] at hε₁ hε₂
  have H₁ := hsm₁ h hh l1 ν z₁ hz₁ ε₁ hε₁.1.1
  have H₂ := hsm₂ h hh l2 ν z₂ hz₂ ε₂ hε₂.1.2
  rw [← hKK] at H₂
  -- the uniqueness of the solution of the Hamilton–Jacobi equation
  have hdir : ∀ x ∈ Two.Dreal, ∀ β ∈ polyStrip 1, dirD (1, 0, 0) (FW M₁ f₁ h ν z₁ ε₁) (x, β)
      = dirD (1, 0, 0) (FW M₂ f₂ h ν z₂ ε₂) (x, β) := fun x hx β hβ =>
    Two.unique_on H₁.far H₂.far Two.isPreconnected_Dreal Two.Dloc_subset_Dreal H₁.analytic
      H₂.analytic hβ hx
  obtain ⟨-, hset'⟩ := hset (1 / 4) h (1 / (16 * K)) (parOK_real hK hh l4) l3
  obtain ⟨hF₁, hlab⟩ := hset' ν z₁ hz₁ ε₁ hε₁.2
  obtain ⟨B₂, B₂', hF₂⟩ := H₂.sol
  have hF₂' : Two.IsSol (KzV M₁ f₁ z₁ ε₁) (ν, 1 / h) (Two.Drho (1 / 4)) 1 (max B₂ 0) B₂'
      (FW M₂ f₂ h ν z₂ ε₂) :=
    ⟨hF₂.analytic, hF₂.hj, fun p hp => (hF₂.bound_w p hp).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Two.mWeight_nonneg _)), hF₂.bound_T⟩
  have ha := three_half_lt_aSing
  have ha2 := aSing_lt_two
  have hUs : ∀ u : ℂ, ‖u‖ ≤ aSing / 64 → 1 ≤ dltU u ∧ |u.re| ≤ 1 / 32 * dltU u := by
    intro u hu
    have h1 := (Complex.abs_im_le_norm u).trans hu
    have h2 := (Complex.abs_re_le_norm u).trans hu
    have h3 : 63 / 64 * aSing ≤ dltU u := by
      unfold dltU
      linarith
    exact ⟨by linarith, by linarith⟩
  have hT : ∀ u : ℂ, ‖u‖ ≤ aSing / 64 → ∀ α ∈ polyStrip 1,
      pU M₁ f₁ h ν u α z₁ ε₁ = pU M₂ f₂ h ν u α z₂ ε₂ ∧
      TuW M₁ f₁ h ν z₁ ε₁ (u, α) = TuW M₂ f₂ h ν z₂ ε₂ (u, α) := by
    intro u hu α hα
    obtain ⟨h3, h4⟩ := hUs u hu
    obtain ⟨U, HU, hE⟩ := hlab α hα u (by linarith) h4
    -- the same trajectory for the second solution
    have HU₂ : IsHalfLabel (FW M₂ f₂ h ν z₂ ε₂) (ν, 1 / h) (1 / 4) α u U := by
      refine ⟨HU.zero, fun t ht => (HU.deriv t ht).congr_deriv ?_, HU.mem, HU.strip, HU.near,
        HU.far⟩
      unfold Two.Efun
      rw [hdir _ (HU.mem t ht) _ (Two.shiftA_mem hα _ t)]
    have hKc := (analyticOnNhd_KzV M₁ f₁ z₁ ε₁ (polyStrip 1)).continuousOn
    have hKb := norm_KzV_le M₁ f₁ hz₁ (hε₁.1.1.trans he1)
    obtain ⟨-, a1⟩ := HU.action hF₁ (by norm_num) hα hKc hKb (by positivity) (by linarith) h4
    obtain ⟨-, a2⟩ := HU₂.action hF₂' (by norm_num) hα hKc hKb (le_max_right _ _) (by linarith) h4
    have hP : ∀ t ≤ 0, Two.Pgr (FW M₁ f₁ h ν z₁ ε₁) (U t, Two.shiftA α (ν, 1 / h) t)
        = Two.Pgr (FW M₂ f₂ h ν z₂ ε₂) (U t, Two.shiftA α (ν, 1 / h) t) := fun t ht => by
      unfold Two.Pgr
      rw [hdir _ (HU.mem t ht) _ (Two.shiftA_mem hα _ t)]
    constructor
    · have h5 := hP 0 le_rfl
      rw [HU.zero, Two.shiftA_zero] at h5
      exact h5
    · unfold TuW
      rw [← a1, ← a2]
      refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
      simp only [hP t ht]
  have hDW : ∀ u : ℂ, ‖u‖ ≤ aSing / 64 → ∀ α ∈ polyStrip 1,
      DW M₁ f₁ h ν z₁ ε₁ (u, α) = DW M₂ f₂ h ν z₂ ε₂ (u, α) := by
    intro u hu α hα
    have h1 := (hT u hu α hα).2
    have h2 := (hT (-u) (by rw [norm_neg]; exact hu) (-α) (Two.neg_mem_polyStrip hα)).2
    unfold DW TsW
    rw [h1]
    congr 2
  refine ⟨fun u hu α hα => ⟨(hT u hu α hα).1, (hT u hu α hα).2, hDW u hu α hα⟩, ?_⟩
  unfold FdetW
  rw [hessM_congr]
  filter_upwards [(isOpen_polyStrip 1).mem_nhds (Two.zero_mem_polyStrip one_pos)] with α hα
  exact hDW 0 (by rw [norm_zero]; positivity) α hα

end Separatrix.Dynamics
