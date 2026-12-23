module

public import Separatrix.Dynamics.TwoReal
public import Separatrix.Dynamics.TwoEntries

/-!
# The algebra of the splitting matrix in the straightened angles

An addition to the paper. In the straightened angles only the entry `∂²_{β₁} X` of the Hessian
matrix is not exponentially small, and this entry is bounded by `|∂²_x 𝒟(0, 0)|` up to exponentially
small terms. Hence `|det ∂²_α 𝒟(0, 0)| ≤ 25 |∂²_x 𝒟(0, 0)| e + 50 e²`, if the other entries are at
most `e`. The bounds of `e` are in `Dynamics/SharpTransport.lean`, `Dynamics/SharpHalf.lean`.

* `jacM_entries_le`, `det_le_of_conj`: the algebra of `A = Jᵀ H J` with `J` close to the identity.
* `lemma_7_3_item2_matrix`: item 2 of Lemma 7.3 for the matrices instead of the determinants.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Laplace Separatrix.Borel
open scoped Real

/-- The constant of `hessM_entries_parity`. -/
def cEnt (r : ℝ) : ℝ := 128 * sumExpInt * Real.exp (2 + r / 2) / r ^ 2

theorem cEnt_nonneg (r : ℝ) : 0 ≤ cEnt r := by
  have := sumExpInt_nonneg
  unfold cEnt
  positivity

/-! ## The algebra of `A = Jᵀ H J` -/

/-- The entries of the Jacobian matrix of `𝔟 = id - g`, `‖g'(x)‖ ≤ 1/2`, differ from those of the
identity by at most `1/2`. -/
theorem jacM_entries_le {g : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ} (hg : DifferentiableAt ℂ g x)
    (hb : ‖fderiv ℂ g x‖ ≤ 1 / 2) :
    ‖jacM (fun α => α - g α) x 0 0 - 1‖ ≤ 1 / 2 ∧ ‖jacM (fun α => α - g α) x 0 1‖ ≤ 1 / 2 ∧
      ‖jacM (fun α => α - g α) x 1 0‖ ≤ 1 / 2 ∧ ‖jacM (fun α => α - g α) x 1 1 - 1‖ ≤ 1 / 2 := by
  have hf : fderiv ℂ (fun α => α - g α) x = ContinuousLinearMap.id ℂ (ℂ × ℂ) - fderiv ℂ g x :=
    ((hasFDerivAt_id x).sub hg.hasFDerivAt).fderiv
  have hen : ∀ j : Fin 2, ‖e2 j‖ = 1 := by
    intro j
    fin_cases j <;> simp [e2, Prod.norm_def]
  have hv : ∀ j : Fin 2, ‖fderiv ℂ g x (e2 j)‖ ≤ 1 / 2 := fun j => by
    have := (fderiv ℂ g x).le_opNorm (e2 j)
    rw [hen j, mul_one] at this
    exact this.trans hb
  have h1 := fun j => (norm_fst_le _).trans (hv j)
  have h2 := fun j => (norm_snd_le _).trans (hv j)
  have e00 : jacM (fun α => α - g α) x 0 0 - 1 = -(fderiv ℂ g x (e2 0)).1 := by
    unfold jacM
    rw [hf]
    simp [e2]
  have e01 : jacM (fun α => α - g α) x 0 1 = -(fderiv ℂ g x (e2 1)).1 := by
    unfold jacM
    rw [hf]
    simp [e2]
  have e10 : jacM (fun α => α - g α) x 1 0 = -(fderiv ℂ g x (e2 0)).2 := by
    unfold jacM
    rw [hf]
    simp [e2]
  have e11 : jacM (fun α => α - g α) x 1 1 - 1 = -(fderiv ℂ g x (e2 1)).2 := by
    unfold jacM
    rw [hf]
    simp [e2]
  rw [e00, e01, e10, e11, norm_neg, norm_neg, norm_neg, norm_neg]
  exact ⟨h1 0, h1 1, h2 0, h2 1⟩

/-- **The algebra**: let `A = Jᵀ H J`, where the entries of `J` differ from those of the identity by
at most `1/2` and all entries of `H` but `H₀₀` are at most `e`. Then
`|det A| ≤ 25 |A₀₀| e + 50 e²` and `|A₁₁| ≤ |A₀₀| + 6e`. -/
theorem det_le_of_conj {A J H : Matrix (Fin 2) (Fin 2) ℂ} {e : ℝ} (hA : A = J.transpose * H * J)
    (hJ : ‖J 0 0 - 1‖ ≤ 1 / 2 ∧ ‖J 0 1‖ ≤ 1 / 2 ∧ ‖J 1 0‖ ≤ 1 / 2 ∧ ‖J 1 1 - 1‖ ≤ 1 / 2)
    (h01 : ‖H 0 1‖ ≤ e) (h10 : ‖H 1 0‖ ≤ e) (h11 : ‖H 1 1‖ ≤ e) :
    ‖A.det‖ ≤ 25 * ‖A 0 0‖ * e + 50 * e ^ 2 ∧ ‖A 1 1‖ ≤ ‖A 0 0‖ + 6 * e := by
  obtain ⟨j00, j01, j10, j11⟩ := hJ
  have he : 0 ≤ e := (norm_nonneg _).trans h11
  have u00 : ‖J 0 0‖ ≤ 3 / 2 := by
    calc ‖J 0 0‖ = ‖(J 0 0 - 1) + 1‖ := by ring_nf
      _ ≤ ‖J 0 0 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have u11 : ‖J 1 1‖ ≤ 3 / 2 := by
    calc ‖J 1 1‖ = ‖(J 1 1 - 1) + 1‖ := by ring_nf
      _ ≤ ‖J 1 1 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have l00 : 1 / 2 ≤ ‖J 0 0‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖J 0 0‖ + ‖J 0 0 - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖J 0 0 - (J 0 0 - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_one] at h1
    linarith
  have a00 : A 0 0 = J 0 0 ^ 2 * H 0 0
      + (J 0 0 * J 1 0 * H 0 1 + J 0 0 * J 1 0 * H 1 0 + J 1 0 ^ 2 * H 1 1) := by
    rw [hA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Fin.isValue]
    ring
  have a11 : A 1 1 = J 0 1 ^ 2 * H 0 0
      + (J 0 1 * J 1 1 * H 0 1 + J 0 1 * J 1 1 * H 1 0 + J 1 1 ^ 2 * H 1 1) := by
    rw [hA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Fin.isValue]
    ring
  -- the entry `H₀₀`
  have r00 : ‖J 0 0 * J 1 0 * H 0 1 + J 0 0 * J 1 0 * H 1 0 + J 1 0 ^ 2 * H 1 1‖
      ≤ 7 / 4 * e := by
    calc _ ≤ ‖J 0 0‖ * ‖J 1 0‖ * ‖H 0 1‖ + ‖J 0 0‖ * ‖J 1 0‖ * ‖H 1 0‖
          + ‖J 1 0‖ ^ 2 * ‖H 1 1‖ := by
          refine (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_mul, norm_mul]
          · rw [norm_mul, norm_mul]
          · rw [norm_mul, norm_pow]
      _ ≤ 3 / 2 * (1 / 2) * e + 3 / 2 * (1 / 2) * e + (1 / 2) ^ 2 * e := by gcongr
      _ = 7 / 4 * e := by ring
  have hH : ‖H 0 0‖ ≤ 4 * ‖A 0 0‖ + 7 * e := by
    have h1 : ‖J 0 0‖ ^ 2 * ‖H 0 0‖ ≤ ‖A 0 0‖ + 7 / 4 * e := by
      calc ‖J 0 0‖ ^ 2 * ‖H 0 0‖ = ‖A 0 0
            - (J 0 0 * J 1 0 * H 0 1 + J 0 0 * J 1 0 * H 1 0 + J 1 0 ^ 2 * H 1 1)‖ := by
            rw [a00, add_sub_cancel_right, norm_mul, norm_pow]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    have h2 : (1 / 2 : ℝ) ^ 2 * ‖H 0 0‖ ≤ ‖J 0 0‖ ^ 2 * ‖H 0 0‖ := by gcongr
    linarith
  constructor
  · have hdJ : ‖J.det‖ ≤ 5 / 2 := by
      rw [Matrix.det_fin_two]
      calc _ ≤ ‖J 0 0‖ * ‖J 1 1‖ + ‖J 0 1‖ * ‖J 1 0‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ 3 / 2 * (3 / 2) + 1 / 2 * (1 / 2) := by gcongr
        _ = 5 / 2 := by norm_num
    have hdH : ‖H.det‖ ≤ (4 * ‖A 0 0‖ + 7 * e) * e + e * e := by
      rw [Matrix.det_fin_two]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have := norm_nonneg (A 0 0)
      gcongr
    have hdA : A.det = J.det ^ 2 * H.det := by
      rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [hdA, norm_mul, norm_pow]
    calc ‖J.det‖ ^ 2 * ‖H.det‖ ≤ (5 / 2) ^ 2 * ((4 * ‖A 0 0‖ + 7 * e) * e + e * e) := by gcongr
      _ = 25 * ‖A 0 0‖ * e + 50 * e ^ 2 := by ring
  · have r11 : ‖J 0 1 * J 1 1 * H 0 1 + J 0 1 * J 1 1 * H 1 0 + J 1 1 ^ 2 * H 1 1‖
        ≤ 15 / 4 * e := by
      calc _ ≤ ‖J 0 1‖ * ‖J 1 1‖ * ‖H 0 1‖ + ‖J 0 1‖ * ‖J 1 1‖ * ‖H 1 0‖
            + ‖J 1 1‖ ^ 2 * ‖H 1 1‖ := by
            refine (norm_add_le _ _).trans
              (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · rw [norm_mul, norm_mul]
            · rw [norm_mul, norm_mul]
            · rw [norm_mul, norm_pow]
        _ ≤ 1 / 2 * (3 / 2) * e + 1 / 2 * (3 / 2) * e + (3 / 2) ^ 2 * e := by gcongr
        _ = 15 / 4 * e := by ring
    rw [a11]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have h2 : ‖J 0 1‖ ^ 2 * ‖H 0 0‖ ≤ (1 / 2) ^ 2 * (4 * ‖A 0 0‖ + 7 * e) := by gcongr
    linarith

/-- The diagonal entries of the Hessian matrix at `0`. -/
theorem hessM_diag {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    hessM F 0 0 0 = hes11 F ∧ hessM F 0 1 1 = hes22 F := by
  obtain ⟨h1, -, h3⟩ := Two.hes_eq_dir2 hF
  rw [hessM_eq_dir2 hF, hessM_eq_dir2 hF, h1, h3]
  exact ⟨rfl, rfl⟩

/-- **Lemma 7.3, item 2, for the matrices**: `∂²𝒟₀(0) = (∂𝔟₀)ᵀ ∂²X(β₀) ∂𝔟₀` for `X = 𝒟₀ ∘ 𝔞₀`,
`β₀ = 𝔟₀(0)`, at a critical point (the proof is that of `lemma_7_3_item2`). -/
theorem lemma_7_3_item2_matrix {g : ℂ × ℂ → ℂ × ℂ} {ρ ς ε : ℝ} (hς : 0 < ς) (hε : ε ≤ ς / 8)
    (hρς : 4 * ς < ρ)
    (hg1 : ∀ α₂ : ℂ, |α₂.im| < ρ → DifferentiableOn ℂ (fun w => g (w, α₂)) {w : ℂ | |w.im| < ρ})
    (hg2 : ∀ α₁ : ℂ, |α₁.im| < ρ → DifferentiableOn ℂ (fun w => g (α₁, w)) {w : ℂ | |w.im| < ρ})
    (hb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ ε) {𝔞 : ℂ × ℂ → ℂ × ℂ}
    (h𝔞2 : ∀ α ∈ polyStrip (ρ - ς), α - g α ∈ polyStrip (ρ - 3 * ς) → 𝔞 (α - g α) = α)
    (h𝔞3 : AnalyticOnNhd ℂ 𝔞 (polyStrip (ρ - 3 * ς)))
    {D : ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hcrit : fderiv ℂ D 0 = 0) :
    fderiv ℂ (D ∘ 𝔞) (0 - g 0) = 0 ∧
    hessM D 0 = (jacM (fun α => α - g α) 0).transpose * hessM (D ∘ 𝔞) (0 - g 0)
      * jacM (fun α => α - g α) 0 ∧
    ‖(0 : ℂ × ℂ) - g 0‖ ≤ ε ∧ ‖fderiv ℂ g 0‖ ≤ 4 * ε / ς := by
  have hρ1 : 0 < ρ - ς := by linarith
  have h0 : (0 : ℂ × ℂ) ∈ polyStrip (ρ - ς) := ⟨by simpa using hρ1, by simpa using hρ1⟩
  have h0ρ : (0 : ℂ × ℂ) ∈ polyStrip ρ :=
    ⟨by simp only [Prod.fst_zero, zero_im, abs_zero]; linarith,
      by simp only [Prod.snd_zero, zero_im, abs_zero]; linarith⟩
  have hb0 := hb 0 h0ρ
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hb0
  have hn : ‖(0 : ℂ × ℂ) - g 0‖ ≤ ε := by rw [zero_sub, norm_neg]; exact hb0
  -- `β₀ = 𝔟(0) ∈ 𝕋²_{ρ-3ς}`
  have hβ0 : (0 : ℂ × ℂ) - g 0 ∈ polyStrip (ρ - 3 * ς) := by
    have e1 : |((0 : ℂ × ℂ) - g 0).1.im| ≤ ε :=
      (abs_im_le_norm _).trans ((norm_fst_le _).trans hn)
    have e2 : |((0 : ℂ × ℂ) - g 0).2.im| ≤ ε :=
      (abs_im_le_norm _).trans ((norm_snd_le _).trans hn)
    exact ⟨by linarith, by linarith⟩
  have h𝔞0 : 𝔞 (0 - g 0) = 0 := h𝔞2 0 h0 hβ0
  have hgA := angle_analyticOnNhd hς hε hg1 hg2 hb
  -- `𝒟₀ = (𝒟₀ ∘ 𝔞) ∘ 𝔟` near `0`
  have hbA : AnalyticAt ℂ (fun α => α - g α) 0 := analyticAt_id.sub (hgA 0 h0)
  have hev : D =ᶠ[𝓝 0] (D ∘ 𝔞) ∘ (fun α => α - g α) := by
    have h1 : polyStrip (ρ - ς) ∈ 𝓝 (0 : ℂ × ℂ) := (isOpen_polyStrip _).mem_nhds h0
    have h2 : ∀ᶠ α in 𝓝 (0 : ℂ × ℂ), α - g α ∈ polyStrip (ρ - 3 * ς) :=
      hbA.continuousAt.preimage_mem_nhds ((isOpen_polyStrip _).mem_nhds hβ0)
    filter_upwards [h1, h2] with α hα hα'
    simp only [Function.comp_apply, h𝔞2 α hα hα']
  -- `X = 𝒟₀ ∘ 𝔞` is analytic at `β₀` and critical there
  have hD' : AnalyticAt ℂ D (𝔞 (0 - g 0)) := by rw [h𝔞0]; exact hD
  have hXa : AnalyticAt ℂ (D ∘ 𝔞) (0 - g 0) := hD'.comp (h𝔞3 _ hβ0)
  have hcritX : fderiv ℂ (D ∘ 𝔞) (0 - g 0) = 0 := by
    rw [fderiv_comp _ hD'.differentiableAt (h𝔞3 _ hβ0).differentiableAt, h𝔞0, hcrit,
      ContinuousLinearMap.zero_comp]
  refine ⟨hcritX, ?_, hn, ?_⟩
  · rw [hessM_congr hev]
    exact hessM_comp_critical hXa.contDiffAt hbA.contDiffAt hcritX
  · -- Cauchy's inequality: `g` is `4ε/ς`-Lipschitz on `𝕋²_{ρ-ς}`
    have hc : 0 ≤ 4 * ε / ς := div_nonneg (by linarith) hς.le
    have hLip : LipschitzOnWith (Real.toNNReal (4 * ε / ς)) g (polyStrip (ρ - ς)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hc]
      exact lipschitz_polyStrip hς hg1 hg2 hb hx hy
    have := (hgA 0 h0).differentiableAt.hasFDerivAt.le_of_lipschitzOn
      ((isOpen_polyStrip _).mem_nhds h0) hLip
    rwa [Real.coe_toNNReal _ hc] at this

end Separatrix.Dynamics
