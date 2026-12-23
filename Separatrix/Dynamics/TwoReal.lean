module

public import Separatrix.Dynamics.TwoBound
public import Separatrix.Dynamics.FirstVarR

/-!
# The solution near the real labels and Lemma 7.3 for a period `2π/N`

The problem with the weak term.

* `Dreal`: the domain `D^loc ∪ D^out` with `κh = 1/4`, at a distance from the singularities that
  does not depend on `h`; it contains a neighborhood of `u = 0`.
* `exists_real_sol`: **near the real labels the weak amplitude need not be small with `h`**
  (Lemma 5.3, item 3, and Section 6.2): for `|z| ≤ R₀`, `|τ| ≤ e₂`, `h < h₁` and every real `ν` the
  solution exists on `Dreal × 𝕋²₁` with bounds independent of `h`, and depends holomorphically
  on `τ`.
* `Dsym_analyticAt`: `𝒟(0, ·)` is analytic.
* `det_bound_N`: **Lemma 7.3 for functions of period `2π/N` in the fast angle**:
  `|det ∂²_α 𝒟(0, 0)| ≤ C h^{-2} e^{-Na/h}` (by the change `θ ↦ Nθ`, `h ↦ h/N`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-- The domain `D^loc ∪ D^out`, `ϱ₁ = 1`, `ϱ₂ = 2`, `κh = 1/4`. -/
def Dreal : Set ℂ := Dloc 1 ∪ {u | |u.im| < aSing - 1 / 4 - u.re ∧ -2 < u.re}

theorem Dreal_eq {h : ℝ} (hh : h ≠ 0) : Dloc 1 ∪ Dout 2 (1 / (4 * h)) h = Dreal := by
  unfold Dreal Dout
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  rw [e]

theorem isOpen_Dreal : IsOpen Dreal := by
  rw [← Dreal_eq one_ne_zero]
  exact isOpen_D

theorem ball_subset_Dreal : ball (0 : ℂ) (1 / 2) ⊆ Dreal := by
  intro u hu
  rw [mem_ball_zero_iff] at hu
  have h1 := (Complex.abs_re_le_norm u).trans hu.le
  have h2 := (Complex.abs_im_le_norm u).trans hu.le
  have h3 := abs_le.mp h1
  right
  exact ⟨by linarith [three_half_lt_aSing], by linarith⟩

theorem zero_mem_Dreal : (0 : ℂ) ∈ Dreal := ball_subset_Dreal (mem_ball_self (by norm_num))

theorem cosh_ne_zero_Dreal {u : ℂ} (hu : u ∈ Dreal) : Complex.cosh u ≠ 0 := by
  rw [← Dreal_eq one_ne_zero] at hu
  exact cosh_ne_zero_of_D zero_le_one (by norm_num) hu

/-- **The solution near the real labels**: for `|z| ≤ R₀`, `|τ| ≤ e₂`, `0 < h < h₁` and every
`ν ∈ ℝ`, with constants independent of `h`, `ν`. -/
theorem exists_real_sol {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) :
    ∃ e₂ h₁ C : ℝ, 0 < e₂ ∧ 0 < h₁ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      ∃ S S' : ℤ × ℤ → ℝ, nrmS 1 S ≤ C ∧ nrmS 1 S' ≤ C ∧
        (∀ z τ : ℂ, ‖z‖ ≤ R₀ → ‖τ‖ ≤ e₂ →
          Modes (cMf M f z τ) (ν, 1 / h) Dreal 1 S S' ∧
          IsSol (KMf M f z τ) (ν, 1 / h) Dreal 1 (nrmS 1 S) (nrmS 1 S')
            (TF (cMf M f z τ) (ν, 1 / h)) ∧
          ∀ p ∈ Dreal ×ˢ polyStrip 1,
            dirD (1, 0, 0) (TF (cMf M f z τ) (ν, 1 / h)) p = wF (cMf M f z τ) (ν, 1 / h) p) ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ k, ∀ u ∈ Dreal,
          DifferentiableOn ℂ (fun τ => WT (cMf M f z τ) (ν, 1 / h) k u) (ball 0 e₂) ∧
          DifferentiableOn ℂ (fun τ => T1T (cMf M f z τ) (ν, 1 / h) k u) (ball 0 e₂) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol hM f (R₀ := R₀) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 2)
    hR₀ zero_le_one one_pos one_lt_two
  have hK0 : 0 < K₀ := by linarith
  refine ⟨1 / (8 * K₀), 1 / (8 * K₀), C, by positivity, by positivity, hC, ?_⟩
  intro h hh hlt ν
  have hs : K₀ * h ≤ 1 / 8 := by
    have := hlt.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hh1 : h ≤ 1 := by nlinarith
  have hr1 : 1 / (8 * K₀) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', hnS, hnS', hone, -, hpar⟩ := hsol (1 / (4 * h)) h (1 / (8 * K₀)) hh hh1
    (by rw [e]; norm_num) (by rw [e]; norm_num) (by positivity) (by
      rw [e, mul_add]
      have : K₀ * (1 / (8 * K₀)) = 1 / 8 := by field_simp
      linarith) ν
  rw [Dreal_eq hh.ne'] at hone hpar
  have h2 : h + 1 / (8 * K₀) ≤ 1 := by
    have h3 : 1 / (8 * K₀) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  refine ⟨S, S', hnS.trans ?_, hnS', hone, hpar⟩
  calc C * (h + 1 / (8 * K₀)) ≤ C * 1 := mul_le_mul_of_nonneg_left h2 hC.le
    _ = C := mul_one C

/-- `𝒟(u, ·)` is analytic on `𝕋²_σ`. -/
theorem Dsym_analyticAt {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ B B' : ℝ}
    {F : ℂ × ℂ × ℂ → ℂ} (hF : IsSol K ω D σ B B' F) {u : ℂ} (hu : u ∈ D) (hu' : -u ∈ D) :
    AnalyticOnNhd ℂ (Dsym F u) (polyStrip σ) := by
  intro α hα
  have h1 : AnalyticAt ℂ (fun α' : ℂ × ℂ => F (u, α')) α :=
    AnalyticAt.comp (g := F) (f := fun α' : ℂ × ℂ => ((u, α') : ℂ × ℂ × ℂ)) (x := α)
      (hF.analytic _ ⟨hu, hα⟩) (analyticAt_const.prod analyticAt_id)
  have h2 : AnalyticAt ℂ (fun α' : ℂ × ℂ => F (-u, -α')) α :=
    AnalyticAt.comp (g := F) (f := fun α' : ℂ × ℂ => ((-u, -α') : ℂ × ℂ × ℂ)) (x := α)
      (hF.analytic _ ⟨hu', neg_mem_polyStrip hα⟩) (analyticAt_const.prod analyticAt_id.neg)
  exact h1.add h2

theorem zero_mem_polyStrip {σ : ℝ} (hσ : 0 < σ) : (0 : ℂ × ℂ) ∈ polyStrip σ :=
  ⟨by simpa using hσ, by simpa using hσ⟩

/-- The linear map `(x, θ) ↦ (x, Nθ)`. -/
def scaleL (N : ℕ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((N : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem scaleL_apply (N : ℕ) (α : ℂ × ℂ) : scaleL N α = (α.1, (N : ℂ) * α.2) := by
  simp [scaleL]

/-- The Hessian determinant after the change `θ ↦ Nθ`. -/
theorem det_hessM_scale {G : ℂ × ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hcrit : fderiv ℂ G 0 = 0)
    (N : ℕ) : (hessM (G ∘ scaleL N) 0).det = (N : ℂ) ^ 2 * (hessM G 0).det := by
  have h0 : scaleL N 0 = 0 := map_zero _
  have h1 := det_hessM_comp_critical (X := G) (b := scaleL N) (x := 0) (by
    rw [h0]
    exact hG.contDiffAt) (scaleL N).contDiff.contDiffAt (by rw [h0]; exact hcrit)
  rw [h1, h0]
  congr 2
  rw [Matrix.det_fin_two]
  unfold jacM
  rw [(scaleL N).hasFDerivAt.fderiv]
  simp [scaleL_apply, e2]

/-- **Lemma 7.3 for functions of period `2π/N` in the fast angle**: if the harmonics of `M` and `f`
in `θ` are divisible by `N`, then for `|z| ≤ R₀`, `|τ| ≤ A h²`, `|ν| ≤ ν₀ h` and small `h`
`|det ∂²_α 𝒟(0, 0)| ≤ C h^{-2} e^{-Na/h}`. -/
theorem det_bound_N {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {N : ℕ} (hN : 0 < N)
    (hMN : ∀ k : ℤ, ¬(N : ℤ) ∣ k → M.coeff k = 0)
    (hfN : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → f.coeff k = 0) {R₀ ν₀ A : ℝ} (hR₀ : 0 ≤ R₀)
    (hA : 0 ≤ A) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ A * h ^ 2 → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C / h ^ 2 * Real.exp (-(N * aSing / h)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM' : (scaleM M N hN).MeanZero := by
    change M.coeff ((N : ℤ) * 0) = 0
    rw [mul_zero]
    exact hM
  obtain ⟨C, h₁, hC, hh₁, hb⟩ := det_bound_one hM' (scaleF f N hN) (R₀ := R₀) (ν₀ := ν₀ * N)
    (A := A * N ^ 2) hR₀ (by positivity)
  obtain ⟨e₂, h₂, C', he₂, hh₂, -, hreal⟩ := exists_real_sol hM' (scaleF f N hN) (R₀ := R₀) hR₀
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le A he₂))
  refine ⟨N ^ 4 * C, min h₃ (min (N * h₁) (N * h₂)), by positivity, by positivity, ?_⟩
  intro h hh hlt z τ hz hτ ν hν
  obtain ⟨hs1, hs2⟩ := hsm h hh (hlt.trans_le (min_le_left _ _))
  have hlt₁ : h / N < h₁ := by
    rw [div_lt_iff₀ hN0]
    linarith [hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hlt₂ : h / N < h₂ := by
    rw [div_lt_iff₀ hN0]
    linarith [hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hhN : 0 < h / N := by positivity
  have h1 := hb (h / N) hhN hlt₁ z τ hz (hτ.trans (le_of_eq (by field_simp))) ν
    (hν.trans (le_of_eq (by field_simp)))
  have hτ2 : ‖τ‖ ≤ e₂ := by
    refine hτ.trans ?_
    have h3 : h ^ 2 ≤ h := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 hA).trans hs2
  obtain ⟨S, S', -, -, hone, -⟩ := hreal (h / N) hhN hlt₂ ν
  obtain ⟨-, hIs, -⟩ := hone z τ hz hτ2
  have hG := Dsym_analyticAt hIs zero_mem_Dreal (by rw [neg_zero]; exact zero_mem_Dreal) 0
    (zero_mem_polyStrip one_pos)
  have e : Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0
      = Dsym (TF (cMf (scaleM M N hN) (scaleF f N hN) z τ) (ν, 1 / (h / N))) 0 ∘ scaleL N := by
    funext α
    obtain ⟨x, θ⟩ := α
    simp only [Function.comp_apply, scaleL_apply]
    unfold Dsym
    have h2 := TF_scaleMf hN hMN hfN z τ ν h 0 x θ
    have h3 := TF_scaleMf hN hMN hfN z τ ν h (-0) (-x) (-θ)
    have e1 : (-(x, θ) : ℂ × ℂ) = (-x, -θ) := rfl
    have e2 : (-(x, (N : ℂ) * θ) : ℂ × ℂ) = (-x, (N : ℂ) * -θ) := by
      ext
      · rfl
      · simp
    rw [e1, e2, h2, h3]
  rw [e, det_hessM_scale hG (fderiv_even_zero (Dsym_zero_neg _)) N, norm_mul, norm_pow,
    Complex.norm_natCast]
  calc (N : ℝ) ^ 2 * ‖(hessM (Dsym (TF (cMf (scaleM M N hN) (scaleF f N hN) z τ)
        (ν, 1 / (h / N))) 0) 0).det‖
      ≤ (N : ℝ) ^ 2 * (C / (h / N) ^ 2 * Real.exp (-(aSing / (h / N)))) := by gcongr
    _ = N ^ 4 * C / h ^ 2 * Real.exp (-(N * aSing / h)) := by
        have e3 : aSing / (h / N) = N * aSing / h := by field_simp
        rw [e3]
        field_simp

end Two

end Separatrix.Dynamics
