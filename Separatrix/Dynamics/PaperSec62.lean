module

public import Separatrix.Dynamics.PaperLemma64

/-!
# Section 6.2: the splitting determinant is analytic in the amplitudes

The paper, Section 6.2: "the matrix `∂²_α 𝒟(0, 0)` and the determinant `F` are analytic in the
amplitudes `(z, ε)` for `|z| < R₀`, `|ε| ≤ e₂`, and by Cauchy's inequality they are bounded there
uniformly in `h`."

* `dirE`: the derivative along a vector in a normed space; `analyticAt_dirE`.
* `FdetW_analytic`: this statement for every finite collection of weak terms.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative of `f` along the vector `v`. -/
def dirE (v : E) (f : E → ℂ) (x : E) : ℂ := fderiv ℂ f x v

theorem analyticAt_dirE {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (dirE v f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

end

variable {ι : Type*} [Fintype ι]

/-- The derivative in `α` of a slice of a function of `(q, α)`. -/
theorem dir2_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : E × (ℂ × ℂ) → ℂ} {q : E} {α : ℂ × ℂ} (h : DifferentiableAt ℂ Φ (q, α)) (v : ℂ × ℂ) :
    dir2 v (fun β => Φ (q, β)) α = dirE ((0 : E), v) Φ (q, α) := by
  have h1 : HasFDerivAt (fun β : ℂ × ℂ => ((q, β) : E × (ℂ × ℂ)))
      ((0 : (ℂ × ℂ) →L[ℂ] E).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ))) α :=
    (hasFDerivAt_const q α).prodMk (hasFDerivAt_id α)
  have h2 := (h.hasFDerivAt.comp α h1).fderiv
  unfold dir2 dirE
  change fderiv ℂ (Φ ∘ fun β => (q, β)) α v = _
  rw [h2]
  rfl

/-- The second derivatives in `α` at `α = 0` of an analytic function of `(q, α)` are analytic in
`q`. -/
theorem second_slice_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : E × (ℂ × ℂ) → ℂ} {O : Set E} (hO : IsOpen O)
    (hΦ : AnalyticOnNhd ℂ Φ (O ×ˢ polyStrip 1)) (v w : ℂ × ℂ) :
    AnalyticOnNhd ℂ (fun q => dir2 v (dir2 w fun α => Φ (q, α)) 0) O := by
  have h00 : (0 : ℂ × ℂ) ∈ polyStrip 1 := Two.zero_mem_polyStrip one_pos
  have key : ∀ q ∈ O, dir2 v (dir2 w fun α => Φ (q, α)) 0
      = dirE ((0 : E), v) (dirE ((0 : E), w) Φ) (q, 0) := by
    intro q hq
    have h1 : dir2 w (fun α => Φ (q, α)) =ᶠ[𝓝 0] fun α => dirE ((0 : E), w) Φ (q, α) := by
      filter_upwards [(isOpen_polyStrip 1).mem_nhds h00] with α hα
      exact dir2_slice (hΦ (q, α) ⟨hq, hα⟩).differentiableAt w
    have h2 := dir2_slice (Φ := dirE ((0 : E), w) Φ) (q := q) (α := 0)
      (analyticAt_dirE (hΦ (q, 0) ⟨hq, h00⟩) _).differentiableAt v
    rw [← h2]
    unfold dir2 at h1 ⊢
    rw [h1.fderiv_eq]
  intro q hq
  have h1 : AnalyticAt ℂ (fun q : E => dirE ((0 : E), v) (dirE ((0 : E), w) Φ) (q, 0)) q :=
    AnalyticAt.comp (g := dirE ((0 : E), v) (dirE ((0 : E), w) Φ))
      (f := fun q : E => (q, (0 : ℂ × ℂ))) (x := q)
      (analyticAt_dirE (analyticAt_dirE (hΦ (q, 0) ⟨hq, h00⟩) _) _)
      (analyticAt_id.prod analyticAt_const)
  refine h1.congr ?_
  filter_upwards [hO.mem_nhds hq] with q' hq'
  exact (key q' hq').symm

/-- **The determinant of the Hessian of a family** `Φ(q, ·)` at `α = 0`: if `Φ` is analytic on
`O × 𝕋²₁` and `|Φ| ≤ B` there, then the determinant is analytic in `q` and it and the entries of the
Hessian are bounded by `8B + 80B²`. -/
theorem hessian_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : E × (ℂ × ℂ) → ℂ} {O : Set E} (hO : IsOpen O)
    (hΦ : AnalyticOnNhd ℂ Φ (O ×ˢ polyStrip 1)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ q ∈ O, ∀ α ∈ polyStrip 1, ‖Φ (q, α)‖ ≤ B) :
    AnalyticOnNhd ℂ (fun q => (hessM (fun α => Φ (q, α)) 0).det) O ∧
      ∀ q ∈ O, ‖dir2 (1, 0) (dir2 (1, 0) fun α => Φ (q, α)) 0‖ ≤ 8 * B + 80 * B ^ 2 ∧
        ‖dir2 (0, 1) (dir2 (1, 0) fun α => Φ (q, α)) 0‖ ≤ 8 * B + 80 * B ^ 2 ∧
        ‖dir2 (0, 1) (dir2 (0, 1) fun α => Φ (q, α)) 0‖ ≤ 8 * B + 80 * B ^ 2 ∧
        ‖(hessM (fun α => Φ (q, α)) 0).det‖ ≤ 8 * B + 80 * B ^ 2 := by
  have h00 : (0 : ℂ × ℂ) ∈ polyStrip 1 := Two.zero_mem_polyStrip one_pos
  have hda := second_slice_analytic hO hΦ
  have hslice : ∀ q ∈ O, ∀ α ∈ polyStrip 1, AnalyticAt ℂ (fun α => Φ (q, α)) α :=
    fun q hq α hα => AnalyticAt.comp (g := Φ) (f := fun α : ℂ × ℂ => (q, α)) (x := α)
      (hΦ (q, α) ⟨hq, hα⟩) (analyticAt_const.prod analyticAt_id)
  have hdet : ∀ q ∈ O, (hessM (fun α => Φ (q, α)) 0).det
      = dir2 (1, 0) (dir2 (1, 0) fun α => Φ (q, α)) 0
        * dir2 (0, 1) (dir2 (0, 1) fun α => Φ (q, α)) 0
        - dir2 (0, 1) (dir2 (1, 0) fun α => Φ (q, α)) 0 ^ 2 := by
    intro q hq
    have h1 := hslice q hq 0 h00
    obtain ⟨e1, e2, e3⟩ := Two.hes_eq_dir2 h1
    rw [Two.det_hessM_eq h1, e1, e2, e3]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have h1 := ((hda (1, 0) (1, 0) q hq).mul (hda (0, 1) (0, 1) q hq)).sub
      ((hda (0, 1) (1, 0) q hq).pow 2)
    refine h1.congr ?_
    filter_upwards [hO.mem_nhds hq] with q' hq'
    exact (hdet q' hq').symm
  · have hmem : ∀ x θ : ℂ, ‖x‖ ≤ 1 / 2 → ‖θ‖ ≤ 1 / 2 → ((x, θ) : ℂ × ℂ) ∈ polyStrip 1 :=
      fun x θ hx hθ => ⟨lt_of_le_of_lt ((Complex.abs_im_le_norm x).trans hx) (by norm_num),
        lt_of_le_of_lt ((Complex.abs_im_le_norm θ).trans hθ) (by norm_num)⟩
    obtain ⟨b1, b2, b3⟩ := hessian_cauchy_bidisc (G := fun α => Φ (q, α))
      (r := 1 / 2) (B := B) (by norm_num) (fun α hα =>
        hslice q hq α (hmem α.1 α.2 (by simpa using hα.1) (by simpa using hα.2)))
      (fun x θ hx hθ => hB q hq _ (hmem x θ hx hθ))
    obtain ⟨e1, e2, e3⟩ := Two.hes_eq_dir2 (hslice q hq 0 h00)
    rw [e1] at b1
    rw [e2] at b2
    rw [e3] at b3
    have c1 : 2 * B / (1 / 2 : ℝ) ^ 2 = 8 * B := by ring
    have c2 : B / (1 / 2 : ℝ) ^ 2 = 4 * B := by ring
    rw [c1] at b1 b3
    rw [c2] at b2
    have hB2 : 0 ≤ 80 * B ^ 2 := by positivity
    refine ⟨b1.trans (by linarith), b2.trans (by linarith), b3.trans (by linarith), ?_⟩
    rw [hdet q hq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    calc _ ≤ 8 * B * (8 * B) + (4 * B) ^ 2 := by gcongr
      _ = 80 * B ^ 2 := by ring
      _ ≤ 8 * B + 80 * B ^ 2 := by linarith

/-- `𝒟(0, α)` as a function of the amplitudes and the angles. -/
theorem DW_zero_analytic {M : TrigPoly} {f : ι → TrigPoly2} {h ν : ℝ} {O : Set (ℂ × (ι → ℂ))}
    (hTa : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => TuW M f h ν p.2.1 p.2.2 p.1)
      ((Two.Drho (1 / 4) ×ˢ polyStrip 1) ×ˢ O)) :
    AnalyticOnNhd ℂ (fun p : (ℂ × (ι → ℂ)) × (ℂ × ℂ) => DW M f h ν p.1.1 p.1.2 (0, p.2))
      (O ×ˢ polyStrip 1) := by
  obtain ⟨T, hT⟩ : ∃ T : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) → ℂ,
      T = fun p => TuW M f h ν p.2.1 p.2.2 p.1 := ⟨_, rfl⟩
  rw [← hT] at hTa
  have h0D : (0 : ℂ) ∈ Two.Drho (1 / 4) := Two.zero_mem_Dreal
  have e : (fun p : (ℂ × (ι → ℂ)) × (ℂ × ℂ) => DW M f h ν p.1.1 p.1.2 (0, p.2))
      = fun p => T (((0 : ℂ), p.2), p.1) + T (((0 : ℂ), -p.2), p.1) := by
    funext p
    rw [hT]
    exact (DW_zero M f h ν p.1.1 p.1.2 p.2).1
  rw [e]
  intro p hp
  have a1 : AnalyticAt ℂ (fun p : (ℂ × (ι → ℂ)) × (ℂ × ℂ) => (((0 : ℂ), p.2), p.1)) p :=
    (analyticAt_const.prod analyticAt_snd).prod analyticAt_fst
  have a2 : AnalyticAt ℂ (fun p : (ℂ × (ι → ℂ)) × (ℂ × ℂ) => (((0 : ℂ), -p.2), p.1)) p :=
    (analyticAt_const.prod analyticAt_snd.neg).prod analyticAt_fst
  have b1 := hTa (((0 : ℂ), p.2), p.1) ⟨⟨h0D, hp.2⟩, hp.1⟩
  have b2 := hTa (((0 : ℂ), -p.2), p.1) ⟨⟨h0D, Two.neg_mem_polyStrip hp.2⟩, hp.1⟩
  exact (AnalyticAt.comp (g := T)
    (f := fun p : (ℂ × (ι → ℂ)) × (ℂ × ℂ) => (((0 : ℂ), p.2), p.1)) (x := p) b1 a1).add
    (AnalyticAt.comp (g := T)
      (f := fun p : (ℂ × (ι → ℂ)) × (ℂ × ℂ) => (((0 : ℂ), -p.2), p.1)) (x := p) b2 a2)

/-- **Section 6.2**: there are `e₂, h₁, C > 0` such that for `0 < h < h₁` and every `ν` the entries
of the matrix `∂²_α 𝒟(0, 0)` and the splitting determinant `F` (Definition 6.3) are analytic in the
amplitudes `(z, ε)` for `|z| < R₀`, `|ε| < e₂` and bounded there by `C`; the constants do not depend
on `h` and `ν`. -/
theorem FdetW_analytic {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ e₂ h₁ C : ℝ, 0 < e₂ ∧ 0 < h₁ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      (∀ v w : ℂ × ℂ, AnalyticOnNhd ℂ
        (fun q : ℂ × (ι → ℂ) => dir2 v (dir2 w fun α => DW M f h ν q.1 q.2 (0, α)) 0)
        {q | ‖q.1‖ < R₀ ∧ epsN q.2 < e₂}) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (ι → ℂ) => FdetW M f h ν q.1 q.2)
        {q | ‖q.1‖ < R₀ ∧ epsN q.2 < e₂} ∧
      ∀ z : ℂ, ‖z‖ < R₀ → ∀ ε : ι → ℂ, epsN ε < e₂ →
        ‖dir2 (1, 0) (dir2 (1, 0) fun α => DW M f h ν z ε (0, α)) 0‖ ≤ C ∧
        ‖dir2 (0, 1) (dir2 (1, 0) fun α => DW M f h ν z ε (0, α)) 0‖ ≤ C ∧
        ‖dir2 (0, 1) (dir2 (0, 1) fun α => DW M f h ν z ε (0, α)) 0‖ ≤ C ∧
        ‖FdetW M f h ν z ε‖ ≤ C := by
  classical
  obtain ⟨K, C₅, h₁, hK, hC₅, hh₁, hmain⟩ := lemma_6_1 hM f hR₀
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * C₅ / (2 * (1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨1 / (16 * K), min h₁ (1 / (16 * K)), 8 * B + 80 * B ^ 2, by positivity, by positivity,
    by positivity, fun h hh hlt ν => ?_⟩
  rw [lt_min_iff] at hlt
  obtain ⟨hTa, hpt⟩ := hmain (1 / 4) h (1 / (16 * K)) (parOK_real hK hh hlt.2) hlt.1 ν
  have hΦa := DW_zero_analytic hTa
  have hO := isOpen_zε (ι := ι) R₀ (1 / (16 * K))
  have hδ : dltU 0 = aSing := by simp [dltU]
  have hbd : ∀ q ∈ {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < 1 / (16 * K)}, ∀ α ∈ polyStrip 1,
      ‖DW M f h ν q.1 q.2 (0, α)‖ ≤ B := by
    intro q hq α hα
    have h1 := (hpt q.1 hq.1.le q.2 hq.2 α hα 0 (by rw [hδ]; linarith [one_le_aSing])
      (by rw [hδ]; simp only [Complex.zero_re, abs_zero]; linarith [one_le_aSing])).1.2
    rw [hδ] at h1
    rw [hB]
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith [one_le_aSing]))
  obtain ⟨h2, h3⟩ := hessian_family hO hΦa hB0.le hbd
  exact ⟨second_slice_analytic hO hΦa, h2, fun z hz ε hε => h3 (z, ε) ⟨hz, hε⟩⟩

end Separatrix.Dynamics
