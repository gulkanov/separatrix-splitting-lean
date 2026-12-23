module

public import Separatrix.Dynamics.FirstVarR
public import Separatrix.Dynamics.TaylorLine
public import Separatrix.Dynamics.H1FromE2

/-!
# Lemma 9.2, items 2 and 3, and hypothesis H2 for the solution of (E1), given (E2)

`M` is a real even trigonometric polynomial with zero mean and period `π`,
`p` one with odd harmonics.

* `Ucal`: `𝒰_h(z, r) = U_h(zM + rp) = -∂²_θ T(0, 0)/L_h` for the profile `zM + rp`;
  `Uh_line_eq`: `U_h(z(M + tp)) = 𝒰_h(z, tz)`.
* `Gh92`: `G_h(z) = ∂_r 𝒰_h(z, 0)`; `Gh92_eq`: **Lemma 9.2, item 2**: it is the function `G_h` of
  (9.8), `-∂²_θ R_p(0, 0; z)/(2 L_h)`.
* `formula_9_9`: **formula (9.9)**: `[z^{k+1}] U_h(z(M + tp))` is a polynomial in `t` of degree at
  most `k + 1`, whose coefficient of `t` is `[z^k] G_h`.
* `lemma_9_2_TSol`: **Lemma 9.2, item 3**: `G_h` converges locally uniformly on `ℂ` to an entire
  function `G_{M,p}` with the Taylor coefficients (9.10).
* `exists_H2_TSol`: **hypothesis H2 from (E2)**, and the consequences:
  `theorem_4_item_1_TSol` (the series (1.12) converges for all `μ`) and `cor_9_4_TSol`
  (`G_{M,p}(0) = 4π p̂₁`).

The proof of item 3 differs from the paper: instead of the decomposition (III) with zero
background and Lemma 6.4, the solution itself is constructed for the complex profiles `zM + rp`
(`Dynamics/ProfileC.lean`), so all the functions are values of one function `𝒰_h(z, r)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The function `𝒰_h(z, r)` -/

/-- `𝒰_h(z, r) = -∂²_θ T(0, 0)/L_h` for the solution `T` with the profile `zM + rp`. -/
def Ucal (M p : TrigPoly) (h : ℝ) (z r : ℂ) : ℂ :=
  -deriv (deriv fun θ => TC (cfam M p z r) h 0 θ) 0 / (Lh h : ℂ)

/-- `G_h(z) = ∂_r 𝒰_h(z, 0)`. -/
def Gh92 (M p : TrigPoly) (h : ℝ) (z : ℂ) : ℂ := deriv (fun r => Ucal M p h z r) 0

/-- The profile `z(M + tp)` has the coefficients `z M̂_k + (tz) p̂_k`. -/
theorem prof_line (M p : TrigPoly) (t : ℝ) (z : ℂ) :
    prof (M.line p t) z = cfam M p z (t * z) := by
  funext k
  change z * ((M.coeff k + t * p.coeff k : ℝ) : ℂ) = z * M.coeff k + t * z * p.coeff k
  push_cast
  ring

/-- `∂²_θ 𝒟(0, 0) = 2 ∂²_θ T(0, 0)`, `𝒟(u, θ) = T(u, θ) + T(-u, -θ)`. -/
theorem d2theta_DS_eq {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} {g : TrigPoly}
    (hT : E1Sol g R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol g h)) (hϱ₂ : 0 < ϱ₂) (hκa : κ₁ * h < aSing)
    (hσ : 0 < σ) {z : ℂ} (hz1 : ‖z‖ < R₀ + 1) :
    deriv (fun θ => partTh (DS g h z) (0, θ)) 0
      = 2 * deriv (deriv fun θ => TSol g h 0 θ z) 0 := by
  have h0D : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h := by
    have := seg_mem_D (ϱ₁ := ϱ₁) (κ₁ := κ₁) (h := h) hϱ₂ (y := 0) (by simpa using hκa)
    simpa using this
  have hz : z ∈ ball (0 : ℂ) (R₀ + 1) := mem_ball_zero_iff.mpr hz1
  have h0 : |((0 : ℂ)).im| < σ := by simpa using hσ
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun θ => TSol g h 0 θ z := ⟨_, rfl⟩
  have hfan : ∀ θ : ℂ, |θ.im| < σ → AnalyticAt ℂ f θ := by
    intro θ hθ
    rw [hf]
    exact AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => TSol g h p.1 p.2.1 p.2.2)
      (f := fun θ : ℂ => (((0 : ℂ), θ, z) : ℂ × ℂ × ℂ)) (x := θ)
      (hT.analytic (0, θ, z) ⟨h0D, hθ, hz⟩) (analyticAt_const.prod (analyticAt_id.prod
        analyticAt_const))
  have hneg : ∀ θ : ℂ, |θ.im| < σ → |(-θ).im| < σ := fun θ hθ => by
    rwa [Complex.neg_im, abs_neg]
  have h1 : ∀ θ : ℂ, |θ.im| < σ → partTh (DS g h z) (0, θ) = deriv f θ - deriv f (-θ) := by
    intro θ hθ
    have hD : DifferentiableAt ℂ (DS g h z) (0, θ) := by
      have h2 := (analyticAt_FS_zero hT hϱ₂ hκa hz1 hθ).differentiableAt
      exact DifferentiableAt.comp (g := FS g h)
        (f := fun p : ℂ × ℂ => ((p.1, p.2, z) : ℂ × ℂ × ℂ)) (0, θ) h2
        (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _)))
    have h3 : HasDerivAt (fun θ' => DS g h z (0, θ')) (partTh (DS g h z) (0, θ)) θ :=
      HasFDerivAt.comp_hasDerivAt_of_eq (f := fun θ' : ℂ => (((0 : ℂ), θ') : ℂ × ℂ)) _
        hD.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) rfl
    have h4 : HasDerivAt (fun θ' => f θ' + f (-θ')) (deriv f θ + deriv f (-θ) * -1) θ :=
      (hfan θ hθ).differentiableAt.hasDerivAt.add
        (HasDerivAt.comp θ (hfan (-θ) (hneg θ hθ)).differentiableAt.hasDerivAt
          (hasDerivAt_neg θ))
    have h5 : (fun θ' => DS g h z (0, θ')) = fun θ' => f θ' + f (-θ') := by
      funext θ'
      rw [hf]
      unfold DS
      simp only [neg_zero]
    rw [h5] at h3
    rw [h3.unique h4]
    ring
  have h2 : (fun θ => partTh (DS g h z) (0, θ)) =ᶠ[𝓝 0] fun θ => deriv f θ - deriv f (-θ) := by
    filter_upwards [(isOpen_imStrip σ).mem_nhds h0] with θ hθ
    exact h1 θ hθ
  have hd := (hfan 0 h0).deriv.differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun θ => deriv f (-θ)) (deriv (deriv f) 0 * -1) 0 :=
    HasDerivAt.comp_of_eq (h₂ := deriv f) 0 hd (hasDerivAt_neg 0) (by simp)
  rw [h2.deriv_eq, (hd.fun_sub hd').deriv, ← hf]
  ring

/-- **`U_h(z(M + tp)) = 𝒰_h(z, tz)`** for real `t`. -/
theorem Uh_line_eq {R₀ σ ϱ₁ ϱ₂ κ₁ C_E h : ℝ} (M p : TrigPoly) (t : ℝ)
    (hT : E1Sol (M.line p t) R₀ σ ϱ₁ ϱ₂ κ₁ C_E h (TSol (M.line p t) h)) (hϱ₂ : 0 < ϱ₂)
    (hκa : κ₁ * h < aSing) (hσ : 0 < σ) {z : ℂ} (hz1 : ‖z‖ < R₀ + 1) :
    Uh (M.line p t) h z = Ucal M p h z (t * z) := by
  unfold Uh Ucal
  rw [d2theta_DS_eq hT hϱ₂ hκa hσ hz1]
  have e : (fun θ => TSol (M.line p t) h 0 θ z) = fun θ => TC (cfam M p z (t * z)) h 0 θ := by
    funext θ
    rw [TSol_eq_TC, prof_line]
  rw [e]
  ring

section

variable {M p : TrigPoly} {R₀ σ ϱ₁ ϱ₂ κ₁ Cw h : ℝ}

/-- The solution on the section `u = 0` as a function of `(θ, z, r)`. -/
def Phi92 (M p : TrigPoly) (h : ℝ) (q : ℂ × ℂ × ℂ) : ℂ := TC (cfam M p q.2.1 q.2.2) h 0 q.1

/-- `𝒰_h(z, r)` through the directional derivatives of the solution. -/
theorem Ucal_eq_dir (H : ZRFacts M p R₀ σ ϱ₁ ϱ₂ κ₁ Cw h)
    (h0D : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hσ : 0 < σ) {z r : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R₀ + 1)) (hr : r ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h))) (0, z, r) ∧
      Ucal M p h z r = -dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h)) (0, z, r) / (Lh h : ℂ) := by
  have h0 : (0 : ℂ) ∈ strip σ := by
    change |((0 : ℂ)).im| < σ
    simpa using hσ
  have han : ∀ θ ∈ strip σ, AnalyticAt ℂ (Phi92 M p h) (θ, z, r) := fun θ hθ =>
    H.analytic_zr h0D (θ, z, r) ⟨hθ, hz, hr⟩
  refine ⟨analyticAt_dirD (analyticAt_dirD (han 0 h0) _) _, ?_⟩
  have h1 : deriv (fun θ => TC (cfam M p z r) h 0 θ) =ᶠ[𝓝 0]
      fun θ => dirD (1, 0, 0) (Phi92 M p h) (θ, z, r) := by
    filter_upwards [(isOpen_imStrip σ).mem_nhds h0] with θ hθ
    exact (hasDerivAt_dirU (han θ hθ).differentiableAt).deriv
  unfold Ucal
  rw [h1.deriv_eq, (hasDerivAt_dirU (analyticAt_dirD (han 0 h0) (1, 0, 0)).differentiableAt).deriv]

/-- `𝒰_h` is analytic in `(z, r)` on `{|z| < R₀ + 1} × {|r| < 1}`. -/
theorem Ucal_analytic (H : ZRFacts M p R₀ σ ϱ₁ ϱ₂ κ₁ Cw h)
    (h0D : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ₁ h) (hσ : 0 < σ) {z r : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R₀ + 1)) (hr : r ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => Ucal M p h q.1 q.2) (z, r) := by
  have h1 := (Ucal_eq_dir H h0D hσ hz hr).1
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => (((0 : ℂ), q.1, q.2) : ℂ × ℂ × ℂ)) (z, r) :=
    analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
  have h3 : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h)) (0, q.1, q.2)) (z, r) :=
    AnalyticAt.comp (g := dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h)))
      (f := fun q : ℂ × ℂ => (((0 : ℂ), q.1, q.2) : ℂ × ℂ × ℂ)) (x := (z, r)) h1 h2
  refine (h3.neg.mul (analyticAt_const (v := ((Lh h : ℂ))⁻¹))).congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (⟨hz, hr⟩ : ((z, r) : ℂ × ℂ) ∈ ball (0 : ℂ) (R₀ + 1) ×ˢ ball (0 : ℂ) 1)] with q hq
  rw [(Ucal_eq_dir H h0D hσ hq.1 hq.2).2, div_eq_mul_inv]
  rfl

/-- **Lemma 9.2, item 2**: `∂_r 𝒰_h(z, 0) = -∂²_θ R_p(0, 0; z)/(2 L_h)`, the function `G_h` of
(9.8), for `p` with odd harmonics. -/
theorem Gh92_eq {tS κ : ℝ} {W : ℂ × ℂ × ℂ → ℝ → ℂ}
    (H : ZRFacts M p R₀ σ ϱ₁ (tS + 1) κ₁ Cw h) (hp : p.OddHarmonics) (hσ : 0 < σ) (hh : 0 < h)
    (hCw : 0 ≤ Cw) (hϱ₁ : 0 < ϱ₁) (htS0 : 0 ≤ tS) (hκ₁0 : 0 ≤ κ₁ * h) (hκ₁ : κ₁ * h ≤ 1 / 2)
    (hW : IsLabelFam M R₀ σ ϱ₁ tS κ h W) (h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h) {z : ℂ}
    (hz : ‖z‖ ≤ R₀)
    (hE : ∀ θ ∈ strip σ, ∀ t ≤ (0 : ℝ),
      ‖Eu (TSol M h) (W (0, θ, z) t) (θ + t / h) z‖ ≤ 1 / 10)
    (hEloc : ∀ u ∈ Dloc ϱ₁, ∀ θ ∈ strip σ, ‖Eu (TSol M h) u θ z‖ ≤ 1 / 10) :
    Gh92 M p h z = Gh_fun p W h z := by
  have h0 : (0 : ℂ) ∈ strip σ := by
    change |((0 : ℂ)).im| < σ
    simpa using hσ
  have hzb : z ∈ ball (0 : ℂ) (R₀ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have hr0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0D : (0 : ℂ) ∈ Dloc ϱ₁ ∪ Dout (tS + 1) κ₁ h := by
    right
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_im, Complex.zero_re, abs_zero]
      linarith [three_half_lt_aSing]
    · rw [Complex.zero_re]
      linarith
  have hst : ∀ θ ∈ strip σ, {θ : ℂ | |θ.im| < σ} ∈ 𝓝 θ := fun θ hθ =>
    (isOpen_imStrip σ).mem_nhds hθ
  have hPhi : ∀ θ ∈ strip σ, AnalyticAt ℂ (Phi92 M p h) (θ, z, 0) := fun θ hθ =>
    H.analytic_zr h0D (θ, z, 0) ⟨hθ, hzb, hr0⟩
  -- the derivative in `r` and the order of the derivatives
  have h1 : Gh92 M p h z
      = -dirD (0, 0, 1) (dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h))) (0, z, 0)
        / (Lh h : ℂ) := by
    have h2 : (fun r => Ucal M p h z r) =ᶠ[𝓝 0] fun r =>
        -dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h)) (0, z, r) / (Lh h : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hr0] with r hr
      exact (Ucal_eq_dir H h0D hσ hzb hr).2
    unfold Gh92
    rw [h2.deriv_eq]
    exact ((hasDerivAt_dirZ (Ucal_eq_dir H h0D hσ hzb hr0).1.differentiableAt).fun_neg.div_const
      _).deriv
  obtain ⟨d, hd⟩ : ∃ d, d = dirD (0, 0, 1) (Phi92 M p h) := ⟨_, rfl⟩
  have hdan : ∀ θ ∈ strip σ, AnalyticAt ℂ d (θ, z, 0) := fun θ hθ =>
    hd ▸ analyticAt_dirD (hPhi θ hθ) _
  have hswap : dirD (0, 0, 1) (dirD (1, 0, 0) (dirD (1, 0, 0) (Phi92 M p h))) (0, z, 0)
      = dirD (1, 0, 0) (dirD (1, 0, 0) d) (0, z, 0) := by
    rw [dirD_comm (analyticAt_dirD (hPhi 0 h0) (1, 0, 0)) (0, 0, 1) (1, 0, 0)]
    have h2 : dirD (0, 0, 1) (dirD (1, 0, 0) (Phi92 M p h)) =ᶠ[𝓝 (0, z, 0)]
        dirD (1, 0, 0) d := by
      filter_upwards [(hPhi 0 h0).eventually_analyticAt] with q hq
      rw [hd]
      exact dirD_comm hq (0, 0, 1) (1, 0, 0)
    exact dirD_congr h2 (1, 0, 0)
  -- `∂_r T(0, θ) = c + J_p(θ)`
  have hdT : ∀ θ ∈ strip σ, d (θ, z, 0) = Tr M p h z (0, θ, 0) := by
    intro θ hθ
    have h2 := hasDerivAt_dirZ (hPhi θ hθ).differentiableAt
    have h3 := hasDerivAt_dirZ (F := Fzr M p h z)
      (H.analytic_ur hzb (0, θ, 0) ⟨h0D, hθ, hr0⟩).differentiableAt
    rw [hd]
    exact h2.unique h3
  have hdJ : ∀ θ ∈ strip σ, d (θ, z, 0)
      = (Tr M p h z (0, 0, 0) - Jp p W h z 0) + Jp p W h z θ := by
    intro θ hθ
    rw [hdT θ hθ]
    linear_combination Tr_eq_Jp H hh hCw hϱ₁ htS0 hκ₁0 hκ₁ hW h0U hz hE hEloc hθ
  have hJan : ∀ θ ∈ strip σ, AnalyticAt ℂ (Jp p W h z) θ := by
    intro θ hθ
    have h2 : AnalyticAt ℂ (fun θ' => d (θ', z, 0)) θ :=
      AnalyticAt.comp (g := d) (f := fun θ' : ℂ => ((θ', z, 0) : ℂ × ℂ × ℂ)) (x := θ)
        (hdan θ hθ) (analyticAt_id.prod analyticAt_const)
    refine (h2.sub (analyticAt_const (v := Tr M p h z (0, 0, 0) - Jp p W h z 0))).congr ?_
    filter_upwards [hst θ hθ] with θ' hθ'
    simp only [Pi.sub_apply]
    rw [hdJ θ' hθ']
    ring
  have hd2 : dirD (1, 0, 0) (dirD (1, 0, 0) d) (0, z, 0) = deriv (deriv (Jp p W h z)) 0 := by
    have h2 : ∀ θ ∈ strip σ, dirD (1, 0, 0) d (θ, z, 0) = deriv (Jp p W h z) θ := by
      intro θ hθ
      have h3 := hasDerivAt_dirU (hdan θ hθ).differentiableAt
      have h4 : (fun θ' => d (θ', z, 0)) =ᶠ[𝓝 θ]
          fun θ' => (Tr M p h z (0, 0, 0) - Jp p W h z 0) + Jp p W h z θ' := by
        filter_upwards [hst θ hθ] with θ' hθ'
        exact hdJ θ' hθ'
      rw [← h3.deriv, h4.deriv_eq, deriv_const_add]
    have h3 := hasDerivAt_dirU (analyticAt_dirD (hdan 0 h0) (1, 0, 0)).differentiableAt
    have h4 : (fun θ' => dirD (1, 0, 0) d (θ', z, 0)) =ᶠ[𝓝 0] deriv (Jp p W h z) := by
      filter_upwards [hst 0 h0] with θ' hθ'
      exact h2 θ' hθ'
    rw [← h3.deriv, h4.deriv_eq]
  -- `R_p(0, θ) = J_p(θ) + J_p(-θ)`
  have hneg : ∀ θ ∈ strip σ, -θ ∈ strip σ := fun θ hθ => by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have hRp : ∀ θ ∈ strip σ, Rp_fun p W h (z, θ) = Jp p W h z θ + Jp p W h z (-θ) := by
    intro θ hθ
    rw [(Jp_eq_sum p hW h0U hϱ₁ htS0 hz hθ).2, (Jp_eq_sum p hW h0U hϱ₁ htS0 hz (hneg θ hθ)).2]
    unfold Rp_fun
    rw [Finset.sum_filter_of_ne (fun ℓ _ hne => by
      by_contra hc
      rw [Int.not_odd_iff_even] at hc
      exact hne (by rw [hp ℓ hc]; simp))]
    have h2 : ∀ ℓ : ℤ, Ps_fun W 0 ℓ 0 h z (0, 0, θ) = -Pu_fun W 0 (-ℓ) 0 h z (0, 0, -θ) := by
      intro ℓ
      rw [Ps_fun_eq]
      simp only [reflUX_apply, neg_zero]
    have h3 : ∑ ℓ ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff ℓ : ℂ) * Pu_fun W 0 (-ℓ) 0 h z (0, 0, -θ)
        = ∑ ℓ ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
          (p.coeff ℓ : ℂ) * Pu_fun W 0 ℓ 0 h z (0, 0, -θ) := by
      refine Finset.sum_bij (fun ℓ _ => -ℓ) (fun ℓ hℓ => ?_) (fun a _ b _ hab => ?_)
        (fun b hb => ⟨-b, ?_, by simp⟩) (fun ℓ _ => ?_)
      · rw [Finset.mem_Icc] at hℓ ⊢
        omega
      · exact neg_injective hab
      · rw [Finset.mem_Icc] at hb ⊢
        omega
      · rw [p.coeff_neg]
    rw [← h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h2]
    ring
  have hG : deriv (deriv fun θ => Rp_fun p W h (z, θ)) 0 = 2 * deriv (deriv (Jp p W h z)) 0 := by
    have h2 : ∀ θ ∈ strip σ, deriv (fun θ => Rp_fun p W h (z, θ)) θ
        = deriv (Jp p W h z) θ - deriv (Jp p W h z) (-θ) := by
      intro θ hθ
      have h3 : (fun θ => Rp_fun p W h (z, θ)) =ᶠ[𝓝 θ]
          fun θ' => Jp p W h z θ' + Jp p W h z (-θ') := by
        filter_upwards [hst θ hθ] with θ' hθ'
        exact hRp θ' hθ'
      have h4 : HasDerivAt (fun θ' => Jp p W h z θ' + Jp p W h z (-θ'))
          (deriv (Jp p W h z) θ + deriv (Jp p W h z) (-θ) * -1) θ :=
        (hJan θ hθ).differentiableAt.hasDerivAt.add
          (HasDerivAt.comp θ (hJan (-θ) (hneg θ hθ)).differentiableAt.hasDerivAt
            (hasDerivAt_neg θ))
      rw [h3.deriv_eq, h4.deriv]
      ring
    have h3 : deriv (fun θ => Rp_fun p W h (z, θ)) =ᶠ[𝓝 0]
        fun θ => deriv (Jp p W h z) θ - deriv (Jp p W h z) (-θ) := by
      filter_upwards [hst 0 h0] with θ' hθ'
      exact h2 θ' hθ'
    have h4 := (hJan 0 h0).deriv.differentiableAt.hasDerivAt
    have h5 : HasDerivAt (fun θ => deriv (Jp p W h z) (-θ))
        (deriv (deriv (Jp p W h z)) 0 * -1) 0 :=
      HasDerivAt.comp_of_eq (h₂ := deriv (Jp p W h z)) 0 h4 (hasDerivAt_neg 0) (by simp)
    rw [h3.deriv_eq, (h4.fun_sub h5).deriv]
    ring
  unfold Gh_fun
  rw [h1, hswap, hd2, hG]
  ring

end

/-! ## Item 1 for `G_h = ∂_r 𝒰_h(·, 0)` -/

theorem periodN_two {M : TrigPoly} (hM : M.PeriodPi) : M.PeriodN 2 := fun k hk =>
  hM k (Int.not_even_iff_odd.mp fun h => hk (by exact_mod_cast h.two_dvd))

/-- **Lemma 9.2, item 1, for `G_h = ∂_r 𝒰_h(·, 0)`**: for every `R` the functions `G_h` are analytic
and bounded on `|z| < R` uniformly in small `h`. -/
theorem Gh92_item1 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics)
    {R : ℝ} (hR : 0 < R) :
    ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      DifferentiableOn ℂ (Gh92 M p h) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖Gh92 M p h z‖ ≤ C := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ, h₉, C, hh₉, hκa, -, hmain⟩ := lemma_9_2_item1_TSol hR hM0 (periodN_two hM) p
  obtain ⟨κ₁, h₁, Cw, hκ₁, hh₁, hCw, hzr⟩ := exists_zrFacts hM0 (OddHarmonics.meanZero hp)
    (R₀ := R) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 3 + 1) hR one_pos one_pos (by norm_num)
  obtain ⟨κS, h₃, hh₃, hEal⟩ := Eu_along_TSol hR hM0 (σ := 1) one_pos (ϱ₁ := 1) one_pos
    (tS := 3) (by norm_num)
  obtain ⟨κ₂, h₄, C_E, -, hh₄, hCE, hCEh, hsol⟩ :=
    E1_exists hR hM0 one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κ', hκ'⟩ : ∃ x, x = max κS 1 := ⟨_, rfl⟩
  have hκ'S : κS ≤ κ' := hκ' ▸ le_max_left _ _
  have hκ'0 : 0 < κ' := lt_of_lt_of_le one_pos (hκ' ▸ le_max_right _ _)
  refine ⟨C, min (min h₉ h₁) (min (min h₃ h₄) (aSing / κ')), by positivity, fun h hh hlt => ?_⟩
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₉ : h < h₉ := hlA.trans_le (min_le_left _ _)
  have hlt₁ : h < h₁ := hlA.trans_le (min_le_right _ _)
  have hlt₃ : h < h₃ := (hlB.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hlt₄ : h < h₄ := (hlB.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hκ'a : κ' * h < aSing := by
    have h1 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hκ'0] at h1
    linarith
  obtain ⟨W, hW, hdiff, hbd⟩ := hmain h hh hlt₉
  obtain ⟨hκ₁h, H⟩ := hzr h hh hlt₁
  have hκh : κ * h < aSing := by
    rcases le_or_gt κ 0 with h1 | h1
    · have : κ * h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hh.le
      linarith
    · have : κ * h < κ * h₉ := mul_lt_mul_of_pos_left hlt₉ h1
      linarith
  have h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h := UsetO_subset κ h (zero_mem_UsetO hκh)
  have h0U' : (0 : ℂ) ∈ Uset (1 / 8) κ' h := UsetO_subset κ' h (zero_mem_UsetO hκ'a)
  have heq : ∀ z ∈ ball (0 : ℂ) R, Gh92 M p h z = Gh_fun p W h z := by
    intro z hz
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    refine Gh92_eq H hp one_pos hh hCw one_pos (by norm_num) (by positivity) hκ₁h hW h0U hzR
      (fun θ hθ t ht => ?_) (fun u hu θ hθ => ?_)
    · obtain ⟨-, -, -, hre, htb⟩ := hW.1 0 h0U θ hθ z hzR
      refine hEal κ' hκ'S h hh hlt₃ 0 h0U' z hzR (W (0, θ, z)) (fun s hs => ?_) (fun s hs => ?_)
        (θ + t / h) ?_ t ht
      · refine (htb s hs).trans ((min_le_left _ _).trans ?_)
        have h1 : 0 ≤ dltU 0 := by
          have : dltU 0 = aSing := by simp [dltU]
          rw [this]
          exact ha0.le
        linarith [abs_nonneg s]
      · linarith [hre s hs]
      · change |(θ + (t : ℂ) / h).im| < 1
        rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
        exact hθ
    · refine ((hsol h hh hlt₄).bound_loc u hu θ hθ z hzR).trans ?_
      calc C_E * ‖z‖ * h ≤ C_E * R * h₄ := by gcongr
        _ ≤ 1 / 10 := hCEh
  refine ⟨hdiff.congr heq, fun z hz => ?_⟩
  rw [heq z hz]
  exact hbd z (mem_ball_zero_iff.mp hz)

/-! ## Formula (9.9) -/

open scoped Nat in
/-- **Formula (9.9)**: for small `h` the Taylor coefficient `[z^{k+1}] U_h(z(M + tp))` is the value
at `t` of a polynomial `Q_h` of degree at most `k + 1`, and `[z^k] G_h` is the coefficient of `t`
in `Q_h`. -/
theorem formula_9_9 {M p : TrigPoly} (hM0 : M.MeanZero) (hp0 : p.MeanZero) (k : ℕ) :
    ∃ (Q : ℝ → Polynomial ℂ) (h₁ : ℝ), 0 < h₁ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → (Q h).natDegree ≤ k + 1 ∧
        iteratedDeriv k (Gh92 M p h) 0 / (k ! : ℂ) = (Q h).coeff 1) ∧
      ∀ t : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, (Q h).eval (t : ℂ)
        = iteratedDeriv (k + 1) (Uh (M.line p t) h) 0 / ((k + 1) ! : ℂ) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₁, h₁, Cw, hκ₁, hh₁, -, hzr⟩ := exists_zrFacts hM0 hp0 (R₀ := 1) (σ := 1) (ϱ₁ := 1)
    (ϱ₂ := 2) one_pos one_pos one_pos one_lt_two
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) (1 + 1) := mem_ball_self (by norm_num)
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0D : ∀ h : ℝ, κ₁ * h ≤ 1 / 2 → (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    intro h hκh
    right
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_im, Complex.zero_re, abs_zero]
      linarith [three_half_lt_aSing]
    · rw [Complex.zero_re]
      norm_num
  have hQ : ∀ h : ℝ, ∃ Q : Polynomial ℂ, 0 < h → h < h₁ → Q.natDegree ≤ k + 1 ∧
      (∀ t : ℂ, iteratedDeriv (k + 1) (fun z => Ucal M p h z (t * z)) 0 / ((k + 1) ! : ℂ)
        = Q.eval t) ∧ iteratedDeriv k (Gh92 M p h) 0 / (k ! : ℂ) = Q.coeff 1 := by
    intro h
    by_cases hc : 0 < h ∧ h < h₁
    · obtain ⟨hκh, H⟩ := hzr h hc.1 hc.2
      have hf : AnalyticAt ℂ (fun q : ℂ × ℂ => Ucal M p h q.1 q.2) 0 :=
        Ucal_analytic H (h0D h hκh) one_pos h00 h01
      obtain ⟨Q, hdeg, hev, hco⟩ := taylor_line_polynomial (k + 1) _ hf
      refine ⟨Polynomial.C (((k + 1) ! : ℂ)⁻¹) * Q, fun _ _ => ⟨?_, fun t => ?_, ?_⟩⟩
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg
      · rw [Polynomial.eval_mul, Polynomial.eval_C, ← hev t, div_eq_inv_mul]
      · have h1 : (fun z => dir2 (0, 1) (fun q : ℂ × ℂ => Ucal M p h q.1 q.2) (z, 0)) =ᶠ[𝓝 0]
            Gh92 M p h := by
          filter_upwards [isOpen_ball.mem_nhds h00] with z hz
          have h2 := (Ucal_analytic H (h0D h hκh) one_pos hz h01).differentiableAt
          have h3 : HasDerivAt (fun r => Ucal M p h z r)
              (fderiv ℂ (fun q : ℂ × ℂ => Ucal M p h q.1 q.2) (z, 0) (0, 1)) 0 :=
            HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℂ => ((z, r) : ℂ × ℂ)) (0 : ℂ)
              h2.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) rfl
          exact h3.deriv.symm
        rw [Polynomial.coeff_C_mul, hco k rfl, h1.iteratedDeriv_eq k, Nat.factorial_succ]
        have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have h3 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        push_cast
        field_simp
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose Q hQ using hQ
  refine ⟨Q, h₁, hh₁, fun h hh hlt => ⟨(hQ h hh hlt).1, (hQ h hh hlt).2.2⟩, fun t => ?_⟩
  obtain ⟨κ₂, h₂, C_E, hκ₂, hh₂, -, -, hsol⟩ := E1_exists one_pos (meanZero_line hM0 hp0 t)
    one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (min h₁ h₂) (aSing / κ₂) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  have hlA := hlt.trans_le (min_le_left _ _)
  have hκa : κ₂ * h < aSing := by
    have h1 := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  have h2 : Uh (M.line p t) h =ᶠ[𝓝 0] fun z => Ucal M p h z (t * z) := by
    filter_upwards [isOpen_ball.mem_nhds h00] with z hz
    exact Uh_line_eq M p t (hsol h hh (hlA.trans_le (min_le_right _ _))) two_pos hκa one_pos
      (mem_ball_zero_iff.mp hz)
  rw [h2.iteratedDeriv_eq (k + 1)]
  exact ((hQ h hh (hlA.trans_le (min_le_left _ _))).2.1 t).symm

/-! ## Item 3 and hypothesis H2 -/

open scoped Nat in
/-- The inputs of `lemma_9_2_item3` for `G_h = ∂_r 𝒰_h(·, 0)`: polynomials converging to
`t ↦ [z^{k+1}] χ[z(M + tp)]`. -/
theorem Gh92_input3 (hE2 : E2Statement) {M p : TrigPoly} (hM0 : M.MeanZero) (hp0 : p.MeanZero)
    (k : ℕ) :
    ∃ (Q : ℝ → Polynomial ℂ) (h₁ : ℝ), 0 < h₁ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → (Q h).natDegree ≤ k + 1 ∧
        iteratedDeriv k (Gh92 M p h) 0 / (k ! : ℂ) = (Q h).coeff 1) ∧
      ∀ t : ℝ, Tendsto (fun h => (Q h).eval (t : ℂ)) (𝓝[>] 0)
        (𝓝 (iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ))) := by
  obtain ⟨Q, h₁, hh₁, hQ, hev⟩ := formula_9_9 hM0 hp0 k
  refine ⟨Q, h₁, hh₁, hQ, fun t => ?_⟩
  have h1 := (lemma_8_2_TSol hE2 (meanZero_line hM0 hp0 t) one_pos).2.2.2 (k + 1)
  refine h1.congr' ?_
  filter_upwards [hev t] with h hh
  exact hh.symm

open scoped Nat in
/-- **Lemma 9.2, item 3, for the solution of (E1), given (E2)**: as `h → 0+` the functions
`G_h = ∂_r U_h(zM + rp)|_{r = 0}` converge locally uniformly on `ℂ` to an entire function `G_{M,p}`,
whose Taylor coefficients are `[z^k] G_{M,p} = [t¹][z^{k+1}] χ[z(M + tp)]` (formula (9.10)). -/
theorem lemma_9_2_item3_TSol (hE2 : E2Statement) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (Gh92 M p) G (𝓝[>] 0) (ball 0 R)) ∧
      ∀ k : ℕ, ∀ P : Polynomial ℂ, (∀ t : ℝ,
        iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ) = P.eval (t : ℂ)) →
          iteratedDeriv k G 0 / (k ! : ℂ) = P.coeff 1 :=
  lemma_9_2_item3
    (c := fun k t => iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ))
    (fun _ hR => Gh92_item1 hM0 hM hp hR) (Gh92_input3 hE2 hM0 (OddHarmonics.meanZero hp))

/-- **Hypothesis H2 from (E2)**, for the family of hypotheses H1 with `R₀ = 1` and
`χ = χ[z(M + tp)]`. -/
theorem exists_H2_TSol (hE2 : E2Statement) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    ∃ H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ),
      (∀ t : ℝ, (H t).R₀ = 1 ∧ (H t).χ = chiStokes (M.line p t)) ∧ Nonempty (H2 H) := by
  have hp0 := OddHarmonics.meanZero hp
  obtain ⟨H, hH⟩ := exists_H1_line hE2 hM0 hp0
  refine ⟨H, hH, exists_H2 (Gh := Gh92 M p) (fun R hR => Gh92_item1 hM0 hM hp hR) fun k => ?_⟩
  obtain ⟨Q, h₁, hh₁, hQ, hlim⟩ := Gh92_input3 hE2 hM0 hp0 k
  refine ⟨Q, h₁, hh₁, hQ, fun t => ?_⟩
  rw [(hH t).2, coeffZ_eq_iteratedDeriv (chiStokes_entire hE2 (meanZero_line hM0 hp0 t))
    (H t).rc_pos]
  exact hlim t

open scoped Nat in
/-- **Theorem 4, item (1), given (E2)**: for `M` with zero mean and period `π` and `p` with odd
harmonics the series (1.12) converges for all complex `μ`, and its sum `G_{M,p}(μ)` is the locally
uniform limit of the functions `G_h` of (9.8) on `ℂ`; for real `μ` the series of Definition 1.1
converges to it. Moreover `G_{M,p}(0) = 4π p̂₁` (Corollary 9.4). -/
theorem theorem_4_item_1_TSol (hE2 : E2Statement) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M p j : ℂ))) (G μ)) ∧
      (∀ μ : ℝ, GSummable M p μ ∧ (Gfun M p μ : ℂ) = G μ) ∧
      G 0 = 4 * π * (p.coeff 1 : ℂ) ∧
      ∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (Gh92 M p) G (𝓝[>] 0) (ball 0 R) := by
  obtain ⟨H, hH, ⟨h2⟩⟩ := exists_H2_TSol hE2 hM0 hM hp
  obtain ⟨-, hsum, hreal⟩ := theorem_4_item_1 h2 hM0 hM hp
  obtain ⟨G, hG, hconv, htay⟩ := lemma_9_2_item3_TSol hE2 hM0 hM hp
  -- the two functions have the same Taylor coefficients
  have he : ∀ μ, G μ = h2.G μ := by
    intro μ
    have h3 := Complex.hasSum_taylorSeries_of_entire hG 0 μ
    refine (h3.congr_fun fun j => ?_).unique (hsum μ)
    obtain ⟨P, -, hP, hP1⟩ := theorem_4_item_2_chiStokes hE2 hM0 hM hp j
    have h4 := htay j P hP
    rw [hP1] at h4
    have h5 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    rw [sub_zero, smul_eq_mul, smul_eq_mul, ← h4]
    field_simp
  refine ⟨G, hG, fun μ => (he μ).symm ▸ hsum μ, fun μ => ⟨(hreal μ).1, ?_⟩, ?_, hconv⟩
  · rw [he]
    exact (hreal μ).2
  · rw [he]
    exact (prop_1_2_i h2 hM0 hM hp).1

end Separatrix.Dynamics
