module

public import Separatrix.Dynamics.TwoTraj
public import Separatrix.Dynamics.LabelTraj
public import Separatrix.Dynamics.Lemma51Sym

/-!
# Lemma 5.1 for the solution with two angles

Sections 5.1 and 5.3. Let `F` be a solution of the Hamilton–Jacobi equation (6.4) on
`D_ρ = D^loc ∪ {|Im u| < a - ρ - Re u, Re u > -2}` with `|∂_u F - ψ₀²| ≤ B m(u)`
(`IsSol`), and `E = ∂_u F/ψ₀² - 1` (`Efun`).

* `Drho`: the domain; `IsSol.hasDerivAt_graph`: **the graph of `F` is invariant**: along
  `U' = 1 + E(U, α + ωt)` the functions `q = q⁰(U)`, `p = ψ₀(U)(1 + E)` solve equation (A).
* `one_add_tanh_tube`: `1 + |tanh u| ≤ C_T/d(t)` in the tube of Lemma 5.1.
* `IsSol.exists_label`: **the label trajectory** with `U(0) = u₀` on `[-t_*, 0]`,
  `|U - u₀ - t| ≤ C_T B log(1 + |t|/δ)`, for `δ(u₀) ≥ max(2ρ, 32 C_T B, 40 C_T B t_*)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

namespace Two

/-! ## The domain -/

/-- `D_ρ = D^loc ∪ D^out` with `ϱ₁ = 1`, `ϱ₂ = 2`, `κ₁h = ρ`. -/
def Drho (ρ : ℝ) : Set ℂ := Dloc 1 ∪ {u | |u.im| < aSing - ρ - u.re ∧ -2 < u.re}

theorem Drho_eq (κ h : ℝ) : Dloc 1 ∪ Dout 2 κ h = Drho (κ * h) := rfl

theorem isOpen_Drho (ρ : ℝ) : IsOpen (Drho ρ) := by
  have h := isOpen_D (ϱ₁ := 1) (ϱ₂ := 2) (κ := ρ) (h := 1)
  rwa [Drho_eq, mul_one] at h

theorem cosh_ne_zero_Drho {ρ : ℝ} (hρ : 0 ≤ ρ) {u : ℂ} (hu : u ∈ Drho ρ) : Complex.cosh u ≠ 0 := by
  have h : u ∈ Dloc 1 ∪ Dout 2 ρ 1 := by rwa [Drho_eq, mul_one]
  exact cosh_ne_zero_of_D zero_le_one (by linarith) h

theorem psi0_ne_zero_Drho {ρ : ℝ} (hρ : 0 ≤ ρ) {u : ℂ} (hu : u ∈ Drho ρ) : psi0 u ≠ 0 :=
  div_ne_zero two_ne_zero (cosh_ne_zero_Drho hρ hu)

theorem Dout_subset_Drho {ϱ₂ κ h : ℝ} : Dout ϱ₂ κ h ⊆ Drho (κ * h) := by
  intro u hu
  rcases lt_or_ge u.re (-1) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨hu.1, by linarith⟩

section

variable {K : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {ρ B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ}

/-! ## The motion on the graph -/

theorem analyticAt_psi0_fst' (hρ : 0 ≤ ρ) {p : ℂ × ℂ × ℂ} (hp : p.1 ∈ Drho ρ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => psi0 q.1) p := by
  have h1 : AnalyticAt ℂ psi0 p.1 := by
    have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
    rw [e]
    exact analyticAt_const.div (Complex.differentiable_cosh.analyticAt _)
      (cosh_ne_zero_Drho hρ hp)
  exact AnalyticAt.comp (g := psi0) (f := fun q : ℂ × ℂ × ℂ => q.1) (x := p) h1 analyticAt_fst

theorem IsSol.analyticAt_Efun (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Drho ρ ×ˢ polyStrip 1) : AnalyticAt ℂ (Efun F) p :=
  ((analyticAt_dirD (hF.analytic p hp) (1, 0, 0)).div ((analyticAt_psi0_fst' hρ hp.1).pow 2)
    (pow_ne_zero 2 (psi0_ne_zero_Drho hρ hp.1))).sub analyticAt_const

theorem IsSol.analyticAt_Pgr (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Drho ρ ×ˢ polyStrip 1) : AnalyticAt ℂ (Pgr F) p :=
  (analyticAt_dirD (hF.analytic p hp) (1, 0, 0)).div (analyticAt_psi0_fst' hρ hp.1)
    (psi0_ne_zero_Drho hρ hp.1)

theorem Pgr_eq' (hρ : 0 ≤ ρ) {p : ℂ × ℂ × ℂ} (hp : p.1 ∈ Drho ρ) :
    Pgr F p = psi0 p.1 * (1 + Efun F p) := by
  have h := psi0_ne_zero_Drho hρ hp
  unfold Pgr Efun
  field_simp
  ring

/-- `D_ω P = K ψ₀' - (P/ψ₀) ∂_u P` for `P = ∂_u F/ψ₀` (`dir_Pgr` on the domain `D_ρ`). -/
theorem IsSol.dir_Pgr (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Drho ρ ×ˢ polyStrip 1) :
    dirD (0, ω.1, ω.2) (Pgr F) p
      = K p.2 * sinq0 p.1 - Pgr F p / psi0 p.1 * dirD (1, 0, 0) (Pgr F) p := by
  have hψ := psi0_ne_zero_Drho hρ hp.1
  have hc := cosh_ne_zero_Drho hρ hp.1
  have hFa := hF.analytic p hp
  have hW := analyticAt_dirD hFa (1, 0, 0)
  have hψa := analyticAt_psi0_fst' hρ hp.1
  have hd : DifferentiableAt ℂ (Pgr F) p := (hF.analyticAt_Pgr hρ hp).differentiableAt
  -- the derivatives of the quotient
  have e1 : dirD (1, 0, 0) (Pgr F) p = dirD (1, 0, 0) (dirD (1, 0, 0) F) p / psi0 p.1
      - dirD (1, 0, 0) F p * sinq0 p.1 / psi0 p.1 ^ 2 := by
    refine (hasDerivAt_dirU (F := Pgr F) (u := p.1) (θ := p.2.1) (z := p.2.2) hd).unique ?_
    refine ((hasDerivAt_dirU (F := dirD (1, 0, 0) F) (u := p.1) (θ := p.2.1) (z := p.2.2)
      hW.differentiableAt).fun_div (hasDerivAt_psi0 hc) hψ).congr_deriv ?_
    field_simp
  have e2 : ∀ a b : ℂ, dirD (0, a, b) (Pgr F) p
      = dirD (0, a, b) (dirD (1, 0, 0) F) p / psi0 p.1 := by
    intro a b
    have h2 := (hasDerivAt_dirTh (F := Pgr F) (u := p.1) (θ := p.2.1)
      (z := p.2.2) hd).unique ((hasDerivAt_dirTh (F := dirD (1, 0, 0) F) (u := p.1) (θ := p.2.1)
        (z := p.2.2) hW.differentiableAt).div_const (psi0 p.1))
    have h3 := (hasDerivAt_dirZ (F := Pgr F) (u := p.1) (θ := p.2.1)
      (z := p.2.2) hd).unique ((hasDerivAt_dirZ (F := dirD (1, 0, 0) F) (u := p.1) (θ := p.2.1)
        (z := p.2.2) hW.differentiableAt).div_const (psi0 p.1))
    have h2' : dirD (0, 1, 0) (Pgr F) p = dirD (0, 1, 0) (dirD (1, 0, 0) F) p / psi0 p.1 := h2
    have h3' : dirD (0, 0, 1) (Pgr F) p = dirD (0, 0, 1) (dirD (1, 0, 0) F) p / psi0 p.1 := h3
    rw [dirD_angles (Pgr F) p a b, dirD_angles (dirD (1, 0, 0) F) p a b, h2', h3']
    ring
  have e3 : dirD (0, ω.1, ω.2) (Pgr F) p
      = dirD (1, 0, 0) (dirD (0, ω.1, ω.2) F) p / psi0 p.1 := by
    rw [dirD_comm hFa (1, 0, 0) (0, ω.1, ω.2)]
    exact e2 _ _
  -- the derivative of the equation in `u`
  have hline : HasDerivAt (fun u => dirD (0, ω.1, ω.2) F (u, p.2)
      + dirD (1, 0, 0) F (u, p.2) ^ 2 / (2 * psi0 u ^ 2) - K p.2 * psi0 u ^ 2 / 2) _ p.1 :=
    ((hasDerivAt_dirU (F := dirD (0, ω.1, ω.2) F) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (analyticAt_dirD hFa _).differentiableAt).add
      (((hasDerivAt_dirU (F := dirD (1, 0, 0) F) (u := p.1) (θ := p.2.1) (z := p.2.2)
        hW.differentiableAt).pow 2).div
        (((hasDerivAt_psi0 hc).pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hψ)))).sub
      ((((hasDerivAt_psi0 hc).pow 2).const_mul (K p.2)).div_const 2)
  have hzero : (fun u => dirD (0, ω.1, ω.2) F (u, p.2)
      + dirD (1, 0, 0) F (u, p.2) ^ 2 / (2 * psi0 u ^ 2) - K p.2 * psi0 u ^ 2 / 2)
      =ᶠ[𝓝 p.1] fun _ => 0 := by
    filter_upwards [(isOpen_Drho ρ).mem_nhds hp.1] with u hu
    exact hF.hj (u, p.2) ⟨hu, hp.2⟩
  have h0 := hline.unique ((hasDerivAt_const p.1 (0 : ℂ)).congr_of_eventuallyEq hzero)
  rw [e3, e1]
  unfold Pgr
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h0
  field_simp at h0 ⊢
  linear_combination h0

/-- **The invariance of the graph of `F`**: if `U' = 1 + E(U, α + ωt)` at `t`, then
`q = q⁰(U)` and `p = ψ₀(U)(1 + E(U, α + ωt))` satisfy `q' = p`, `p' = K(α + ωt) sin q` at `t`. -/
theorem IsSol.hasDerivAt_graph (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) {U : ℝ → ℂ}
    {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) {t : ℝ} (hUD : U t ∈ Drho ρ)
    (hst : (U t).re < 0 ∨ |(U t).im| < π / 2)
    (hU : HasDerivAt U (1 + Efun F (U t, shiftA α ω t)) t) :
    HasDerivAt (fun s => q0C (U s)) (Pgr F (U t, shiftA α ω t)) t ∧
      HasDerivAt (fun s => Pgr F (U s, shiftA α ω s))
        (K (shiftA α ω t) * Complex.sin (q0C (U t))) t := by
  have hp : ((U t, shiftA α ω t) : ℂ × ℂ × ℂ) ∈ Drho ρ ×ˢ polyStrip 1 := ⟨hUD, shiftA_mem hα ω t⟩
  have hq : HasDerivAt q0C (psi0 (U t)) (U t) := by
    rcases hst with h | h
    · exact hasDerivAt_q0C h
    · exact hasDerivAt_q0C_strip h
  have hs : Complex.sin (q0C (U t)) = sinq0 (U t) := by
    rcases hst with h | h
    · exact sin_q0C h
    · exact sin_q0C_strip h
  have hP := Pgr_eq' (F := F) hρ hp.1
  simp only at hP
  refine ⟨?_, ?_⟩
  · refine (HasDerivAt.comp (h₂ := q0C) (h := U) t hq hU).congr_deriv ?_
    rw [hP]
  · refine (hasDerivAt_curve (hF.analyticAt_Pgr hρ hp).differentiableAt hU).congr_deriv ?_
    rw [hF.dir_Pgr hρ hp, hs]
    simp only
    have h1 : Pgr F (U t, shiftA α ω t) / psi0 (U t) = 1 + Efun F (U t, shiftA α ω t) := by
      rw [hP, mul_div_cancel_left₀ _ (psi0_ne_zero_Drho hρ hUD)]
    rw [h1]
    ring

/-! ## The bound of `E` in the tube of Lemma 5.1 -/

/-- `C_T(t_*)`. -/
def CT (tS : ℝ) : ℝ := (aSing + tS) + Real.cosh (2 * tS + 1) * (3 + 4 * (aSing + tS))

theorem CT_pos {tS : ℝ} (htS : 0 ≤ tS) : 0 < CT tS := by
  have := aSing_pos
  have := Real.cosh_pos (2 * tS + 1)
  unfold CT
  positivity

/-- `1 + |tanh u| ≤ C_T/d(t)` for the points `u = u₀ + t + ξ`, `|ξ| ≤ d(t)/8`, of the tube. -/
theorem one_add_tanh_tube {u₀ ξ : ℂ} {t tS : ℝ} (hδ : 0 < dltU u₀)
    (hre : |u₀.re| ≤ 1 / 8 * dltU u₀) (ht0 : t ≤ 0) (htS : -tS ≤ t)
    (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) :
    1 + ‖Complex.tanh (u₀ + t + ξ)‖ ≤ CT tS / (dltU u₀ + |t|) := by
  have hu₀ : u₀ ∈ Uset (1 / 8) (dltU u₀) 1 := ⟨by rw [mul_one], hre⟩
  have hd : 0 < dltU u₀ + |t| := by positivity
  have hδa : dltU u₀ ≤ aSing := by
    unfold dltU
    linarith [abs_nonneg u₀.im]
  have hdle : dltU u₀ + |t| ≤ aSing + tS := by
    rw [abs_of_nonpos ht0]
    linarith
  have hψ : ‖psi0 (u₀ + t + ξ)‖ ≤ (6 + 8 * (aSing + tS)) / (dltU u₀ + |t|) := by
    have hpos : 0 ≤ aSing + tS := hd.le.trans hdle
    rcases le_or_gt (dltU u₀ + |t|) 1 with h1 | h1
    · refine (lemma_5_1_item4_point' hu₀ (by linarith) ht0 hξ hd h1).1.trans ?_
      gcongr
      linarith
    · refine (lemma_5_1_item4_far' hu₀ (by linarith) ht0 htS hξ h1).1.trans ?_
      gcongr
      linarith
  have hout := lemma_5_1_step1 (κ₁ := 0) hu₀ (by linarith) (by rw [zero_mul]; linarith) ht0 htS hξ
  have hR : |(u₀ + t + ξ).re| ≤ 2 * tS + 1 := by
    have h1 := hout.1
    have h2 := hout.2
    rw [zero_mul, sub_zero] at h1
    have h3 := abs_nonneg (u₀ + t + ξ).im
    have hre' : (u₀ + t + ξ).re = u₀.re + t + ξ.re := by simp
    have h4 := (Complex.abs_re_le_norm ξ).trans hξ
    rw [abs_le] at h4 hre ⊢
    have h5 : |t| = -t := abs_of_nonpos ht0
    rw [h5] at h4
    have := aSing_lt_two
    constructor
    · linarith
    · rw [hre']
      nlinarith
  have hsinh : ‖Complex.sinh (u₀ + t + ξ)‖ ≤ Real.cosh (2 * tS + 1) :=
    (norm_sinh_le_cosh_re _).trans (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * tS + 1)]
      exact hR))
  have htanh : ‖Complex.tanh (u₀ + t + ξ)‖
      = ‖Complex.sinh (u₀ + t + ξ)‖ * ‖psi0 (u₀ + t + ξ)‖ / 2 := by
    rw [Complex.tanh_eq_sinh_div_cosh, norm_div, psi0, norm_div, Complex.norm_ofNat]
    ring
  have hone : 1 ≤ (aSing + tS) / (dltU u₀ + |t|) := by rwa [le_div_iff₀ hd, one_mul]
  have hch := Real.cosh_pos (2 * tS + 1)
  calc 1 + ‖Complex.tanh (u₀ + t + ξ)‖
      ≤ (aSing + tS) / (dltU u₀ + |t|)
        + Real.cosh (2 * tS + 1) * ((6 + 8 * (aSing + tS)) / (dltU u₀ + |t|)) / 2 := by
        rw [htanh]
        gcongr
    _ = CT tS / (dltU u₀ + |t|) := by
        unfold CT
        field_simp
        ring

theorem IsSol.norm_Efun_le (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Drho ρ ×ˢ polyStrip 1) : ‖Efun F p‖ ≤ (1 + ‖Complex.tanh p.1‖) * B := by
  have h1 := psi0_ne_zero_Drho hρ hp.1
  have h2 : Efun F p = (dirD (1, 0, 0) F p - psi0 p.1 ^ 2) / psi0 p.1 ^ 2 := by
    unfold Efun
    field_simp
  have h3 : 0 < ‖psi0 p.1‖ ^ 2 := by positivity
  rw [h2, norm_div, norm_pow, div_le_iff₀ h3]
  refine (hF.bound_w p hp).trans (le_of_eq ?_)
  unfold mWeight
  ring

/-- The points of the tube lie in `D_ρ`, and one of `Re u < 0`, `|Im u| < π/2` holds. -/
theorem tube_mem {u₀ x : ℂ} {t tS : ℝ} (hδ : 0 < dltU u₀) (hδρ : 2 * ρ ≤ dltU u₀)
    (hre : |u₀.re| ≤ 1 / 8 * dltU u₀) (ht0 : t ≤ 0) (htS : -tS ≤ t)
    (hx : ‖x - (u₀ + t)‖ ≤ (dltU u₀ + |t|) / 8) :
    x ∈ Drho ρ ∧ (x.re < 0 ∨ |x.im| < π / 2) := by
  have hu₀ : u₀ ∈ Uset (1 / 8) (dltU u₀) 1 := ⟨by rw [mul_one], hre⟩
  have e : u₀ + (t : ℂ) + (x - (u₀ + t)) = x := by ring
  constructor
  · have h1 := lemma_5_1_step1 (κ₁ := ρ) (ξ := x - (u₀ + t)) hu₀ (by linarith) (by linarith) ht0
      htS hx
    rw [e] at h1
    have h2 := Dout_subset_Drho h1
    rwa [mul_one] at h2
  · have h4 := (Complex.abs_re_le_norm (x - (u₀ + t))).trans hx
    have h5 := (Complex.abs_im_le_norm (x - (u₀ + t))).trans hx
    have hr : (x - (u₀ + t)).re = x.re - u₀.re - t := by simp; ring
    have hi : (x - (u₀ + t)).im = x.im - u₀.im := by simp
    rw [hr] at h4
    rw [hi] at h5
    rw [abs_of_nonpos ht0] at h4 h5
    have h6 := abs_le.mp h4
    have h7 := abs_le.mp hre
    rcases lt_or_ge (-t) (dltU u₀) with h8 | h8
    · right
      have h9 : |x.im| ≤ |u₀.im| + |x.im - u₀.im| := by
        have := abs_add_le u₀.im (x.im - u₀.im)
        rwa [add_sub_cancel] at this
      have h10 : dltU u₀ = π / 2 - |u₀.im| := rfl
      linarith
    · left
      linarith

/-! ## The label trajectory -/

theorem IsSol.norm_Efun_tube (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    {u₀ x : ℂ} {t tS : ℝ} (hδ : 0 < dltU u₀) (hδρ : 2 * ρ ≤ dltU u₀)
    (hre : |u₀.re| ≤ 1 / 8 * dltU u₀) (ht0 : t ≤ 0) (htS : -tS ≤ t)
    (hx : ‖x - (u₀ + t)‖ ≤ (dltU u₀ + |t|) / 8) {β : ℂ × ℂ} (hβ : β ∈ polyStrip 1) :
    ‖Efun F (x, β)‖ ≤ CT tS * B / (dltU u₀ + |t|) := by
  have hxD := (tube_mem hδ hδρ hre ht0 htS hx).1
  have h1 := one_add_tanh_tube (ξ := x - (u₀ + t)) hδ hre ht0 htS hx
  rw [show u₀ + (t : ℂ) + (x - (u₀ + t)) = x by ring] at h1
  refine (hF.norm_Efun_le hρ (p := (x, β)) ⟨hxD, hβ⟩).trans ?_
  calc (1 + ‖Complex.tanh x‖) * B ≤ CT tS / (dltU u₀ + |t|) * B := by gcongr
    _ = _ := by ring

theorem IsSol.differentiableOn_Efun (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) {β : ℂ × ℂ}
    (hβ : β ∈ polyStrip 1) : DifferentiableOn ℂ (fun x => Efun F (x, β)) (Drho ρ) := by
  intro x hx
  have h1 := (hF.analyticAt_Efun hρ (p := (x, β)) ⟨hx, hβ⟩).differentiableAt
  exact (DifferentiableAt.comp (g := Efun F) (f := fun x : ℂ => ((x, β) : ℂ × ℂ × ℂ)) x h1
    (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt

/-- **The label trajectory of `F`** (Lemma 5.1 for the solution with two angles): for
`|Re u₀| ≤ δ/8`, `δ = δ(u₀) ≥ max(2ρ, 32 C_T B, 40 C_T B t_*)` and `α ∈ 𝕋²₁` the problem
`U' = 1 + E(U, α + ωt)`, `U(0) = u₀`, has a solution on `[-t_*, 0]` with
`|U(t) - u₀ - t| ≤ C_T B log(1 + |t|/δ) ≤ min(d(t)/16, 1/20, |t|/32)`. -/
theorem IsSol.exists_label (hF : IsSol K ω (Drho ρ) 1 B B' F) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    {u₀ : ℂ} {tS : ℝ} (htS : 0 ≤ tS) (hδ : 0 < dltU u₀) (hδρ : 2 * ρ ≤ dltU u₀)
    (hre : |u₀.re| ≤ 1 / 8 * dltU u₀) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (h32 : 32 * (CT tS * B) ≤ dltU u₀) (h40 : 40 * (CT tS * B) * tS ≤ dltU u₀) :
    ∃ U : ℝ → ℂ, U 0 = u₀ ∧ ∀ t ∈ Icc (-tS) 0,
      HasDerivAt U (1 + Efun F (U t, shiftA α ω t)) t ∧
      ‖U t - u₀ - t‖ ≤ CT tS * B * Real.log (1 + |t| / dltU u₀) ∧
      ‖U t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20) ∧ ‖U t - u₀ - t‖ ≤ |t| / 32 := by
  have hK : 0 ≤ CT tS * B := mul_nonneg (CT_pos htS).le hB
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun t => min ((dltU u₀ + |t|) / 16) (1 / 20) := ⟨_, rfl⟩
  have hrc : Continuous r := by
    rw [hr]
    exact ((continuous_const.add continuous_abs).div_const _).min continuous_const
  have hr0 : ∀ t, 0 < r t := fun t => by
    rw [hr]
    exact lt_min (by positivity) (by norm_num)
  have hr8 : ∀ t, 2 * r t ≤ (dltU u₀ + |t|) / 8 := fun t => by
    have := min_le_left ((dltU u₀ + |t|) / 16) (1 / 20)
    rw [hr]
    linarith
  have hrmin : ∀ t, min (dltU u₀ / 16) (1 / 20) ≤ r t := fun t => by
    rw [hr]
    exact min_le_min (by linarith [abs_nonneg t]) le_rfl
  have hrmin0 : 0 < min (dltU u₀ / 16) (1 / 20) := lt_min (by positivity) (by norm_num)
  have hlog : ∀ t : ℝ, CT tS * B * Real.log (1 + |t| / dltU u₀)
      ≤ CT tS * B * (|t| / dltU u₀) := fun t => by
    have h1 : Real.log (1 + |t| / dltU u₀) ≤ |t| / dltU u₀ := by
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |t| / dltU u₀)
      linarith
    gcongr
  have hlog2 : ∀ t : ℝ, CT tS * B * (|t| / dltU u₀) ≤ |t| / 32 := fun t => by
    have h4 : CT tS * B * (|t| / dltU u₀) ≤ dltU u₀ / 32 * (|t| / dltU u₀) := by
      gcongr
      linarith
    refine h4.trans (le_of_eq ?_)
    field_simp
  have hstrict : ∀ t ∈ Icc (-tS) 0, CT tS * B * Real.log (1 + |t| / dltU u₀) < r t := by
    intro t ht
    have ht' : |t| ≤ tS := by
      rw [abs_of_nonpos ht.2]
      linarith [ht.1]
    refine (hlog t).trans_lt ?_
    rw [hr]
    refine lt_min ?_ ?_
    · refine (hlog2 t).trans_lt ?_
      linarith [abs_nonneg t]
    · have h4 : CT tS * B * (|t| / dltU u₀) ≤ 1 / 40 := by
        rw [mul_div_assoc', div_le_div_iff₀ hδ (by norm_num)]
        have : CT tS * B * |t| ≤ CT tS * B * tS := by gcongr
        linarith
      linarith
  have hmem : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u₀ + t)‖ ≤ 2 * r t → x ∈ Drho ρ := fun t ht x hx =>
    (tube_mem hδ hδρ hre ht.2 ht.1 (hx.trans (hr8 t))).1
  have hbd : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u₀ + t)‖ ≤ 2 * r t →
      ‖Efun F (x, shiftA α ω t)‖ ≤ CT tS * B / (dltU u₀ + |t|) := fun t ht x hx =>
    hF.norm_Efun_tube hρ hB hδ hδρ hre ht.2 ht.1 (hx.trans (hr8 t)) (shiftA_mem hα ω t)
  have hcont : ContinuousOn (Function.uncurry fun (t : ℝ) (x : ℂ) => Efun F (x, shiftA α ω t))
      {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - (u₀ + p.1)‖ ≤ r p.1} := by
    intro p hp
    have hx : p.2 ∈ Drho ρ := hmem p.1 hp.1 p.2 (hp.2.trans (by linarith [hr0 p.1]))
    have h1 := (hF.analyticAt_Efun hρ (p := (p.2, shiftA α ω p.1))
      ⟨hx, shiftA_mem hα ω p.1⟩).continuousAt
    have h2 : Continuous fun q : ℝ × ℂ => ((q.2, shiftA α ω q.1) : ℂ × ℂ × ℂ) :=
      continuous_snd.prodMk ((continuous_shiftA α ω).comp continuous_fst)
    exact (ContinuousAt.comp (g := Efun F) (f := fun q : ℝ × ℂ =>
      ((q.2, shiftA α ω q.1) : ℂ × ℂ × ℂ)) h1 h2.continuousAt).continuousWithinAt
  have hlip : ∀ t ∈ Icc (-tS) 0, LipschitzOnWith
      (Real.toNNReal (CT tS * B / dltU u₀ / min (dltU u₀ / 16) (1 / 20)))
      (fun x => Efun F (x, shiftA α ω t)) (closedBall (u₀ + t) (r t)) := by
    intro t ht
    have hin : ∀ x ∈ closedBall (u₀ + (t : ℂ)) (2 * r t), ‖x - (u₀ + t)‖ ≤ 2 * r t :=
      fun x hx => by rwa [mem_closedBall, dist_eq_norm] at hx
    refine (lipschitz_disc_of_bound (hr0 t) (M := CT tS * B / dltU u₀)
      ((hF.differentiableOn_Efun hρ (shiftA_mem hα ω t)).mono fun x hx =>
        hmem t ht x (hin x hx)) fun x hx => ?_).weaken ?_
    · refine (hbd t ht x (hin x hx)).trans ?_
      apply div_le_div_of_nonneg_left hK hδ
      linarith [abs_nonneg t]
    · apply Real.toNNReal_le_toNNReal
      exact div_le_div_of_nonneg_left (by positivity) hrmin0 (hrmin t)
  obtain ⟨U, hU0, hU⟩ := lemma_5_1_existence (Φ := fun (t : ℝ) (x : ℂ) => Efun F (x, shiftA α ω t))
    (ρ := r) hδ hK htS hrc hr0 hcont hlip
    (fun t ht x hx => hbd t ht x (hx.trans (by linarith [hr0 t]))) hstrict
  refine ⟨U, hU0, fun t ht => ⟨(hU t ht).1, (hU t ht).2, ?_,
    (hU t ht).2.trans ((hlog t).trans (hlog2 t))⟩⟩
  have h1 := (hU t ht).2.trans (hstrict t ht).le
  rwa [hr] at h1

end

/-! ## A solution near a given curve -/

/-- **A solution of `X' = Φ(t, X)`, `X(a) = c(a)`, near a curve `c`.** Let `Φ` be continuous on the
tube `|x - c(t)| ≤ s`, `t ∈ [a, b]`, and Lipschitz in `x` there. If a function `B ≤ s` satisfies
`|Φ(t, x) - c'(t)| < B'(t)` whenever `|x - c(t)| = B(t)`, then the solution exists on `[a, b]` and
`|X - c| ≤ B`. -/
theorem tube_solution {Φ : ℝ → ℂ → ℂ} {c c' : ℝ → ℂ} {B B' : ℝ → ℝ} {a b s Mb : ℝ} {Lip : ℝ≥0}
    (hab : a ≤ b) (hs : 0 < s) (hMb : 0 ≤ Mb) (hcd : ∀ t ∈ Icc a b, HasDerivAt c (c' t) t)
    (hΦc : ContinuousOn (Function.uncurry Φ) {p : ℝ × ℂ | p.1 ∈ Icc a b ∧ ‖p.2 - c p.1‖ ≤ s})
    (hΦlip : ∀ t ∈ Icc a b, LipschitzOnWith Lip (Φ t) (closedBall (c t) s))
    (hΦb : ∀ t ∈ Icc a b, ∀ x : ℂ, ‖x - c t‖ ≤ s → ‖Φ t x‖ ≤ Mb)
    (hBd : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t) (hB0 : 0 ≤ B a) (hBs : ∀ t ∈ Icc a b, B t ≤ s)
    (hbound : ∀ t ∈ Ico a b, ∀ x : ℂ, ‖x - c t‖ = B t → ‖Φ t x - c' t‖ < B' t) :
    ∃ X : ℝ → ℂ, X a = c a ∧ ∀ t ∈ Icc a b, HasDerivAt X (Φ t (X t)) t ∧ ‖X t - c t‖ ≤ B t := by
  have hcc : ContinuousOn c (Icc a b) := fun t ht => (hcd t ht).continuousAt.continuousWithinAt
  -- the clamped time and the cut-off field
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, τ = fun t => max a (min b t) := ⟨_, rfl⟩
  have hτc : Continuous τ := by
    rw [hτ]
    exact continuous_const.max (continuous_const.min continuous_id)
  have hτmem : ∀ t, τ t ∈ Icc a b := fun t => by
    rw [hτ]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hτid : ∀ t ∈ Icc a b, τ t = t := fun t ht => by
    simp only [hτ, min_eq_right ht.2, max_eq_right ht.1]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ → ℂ, f = fun t x => Φ (τ t) (discRetr (c (τ t)) s x) := ⟨_, rfl⟩
  have hPmem : ∀ t x, ‖discRetr (c (τ t)) s x - c (τ t)‖ ≤ s := fun t x => discRetr_mem hs x
  have hfb : ∀ t x, ‖f t x‖ ≤ Mb := fun t x => by
    rw [hf]
    exact hΦb _ (hτmem t) _ (hPmem t x)
  have hflip : ∀ t, LipschitzWith (2 * Lip) (f t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := (hΦlip (τ t) (hτmem t)).dist_le_mul _ (mem_closedBall_iff_norm.mpr (hPmem t x)) _
      (mem_closedBall_iff_norm.mpr (hPmem t y))
    have h2 := discRetr_lip (c := c (τ t)) hs x y
    rw [hf]
    simp only [dist_eq_norm] at h1 ⊢
    calc _ ≤ Lip * ‖discRetr (c (τ t)) s x - discRetr (c (τ t)) s y‖ := h1
      _ ≤ Lip * (2 * ‖x - y‖) := by gcongr
      _ = ((2 * Lip : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hfc : ∀ x, Continuous fun t => f t x := by
    intro x
    have hcτ : Continuous fun t => c (τ t) := hcc.comp_continuous hτc hτmem
    have hg : Continuous fun t => (τ t, discRetr (c (τ t)) s x) :=
      hτc.prodMk (continuous_discRetr hcτ continuous_const continuous_const fun _ => hs)
    rw [hf]
    exact hΦc.comp_continuous hg fun t => ⟨hτmem t, hPmem t x⟩
  -- the Picard–Lindelöf theorem on `[a - 1, b + 1]`
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, (L : ℝ) = Mb := ⟨⟨Mb, hMb⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = Mb * (b - a + 1) :=
    ⟨⟨Mb * (b - a + 1), mul_nonneg hMb (by linarith)⟩, rfl⟩
  have ht₀ : a ∈ Icc (a - 1) (b + 1) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof f (⟨a, ht₀⟩ : Icc (a - 1) (b + 1)) (c a) A 0 L (2 * Lip) := by
    refine ⟨fun t _ => (hflip t).lipschitzOnWith, fun x _ => (hfc x).continuousOn,
      fun t _ x _ => by rw [hL]; exact hfb t x, ?_⟩
    have h0 : ((⟨a, ht₀⟩ : Icc (a - 1) (b + 1)) : ℝ) = a := rfl
    rw [hL, hA, NNReal.coe_zero, sub_zero, h0, max_eq_left (by linarith)]
    exact le_of_eq (by ring)
  obtain ⟨X, hX0, hXd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hX0' : X a = c a := hX0
  have hd : ∀ t ∈ Icc a b, HasDerivAt X (f t (X t)) t := by
    intro t ht
    exact (hXd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hfin : ∀ t ∈ Icc a b, ‖X t - c t‖ ≤ s → f t (X t) = Φ t (X t) := by
    intro t ht h
    rw [hf]
    simp only [hτid t ht]
    rw [discRetr_of_mem hs h]
  have hle : ∀ t ∈ Icc a b, ‖X t - c t‖ ≤ B t := by
    have h1 := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun t => X t - c t)
      (f' := fun t => f t (X t) - c' t) (a := a) (b := b) (B := B) (B' := B')
      (fun t ht => ((hd t ht).sub (hcd t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hd t (Ico_subset_Icc_self ht)).sub
        (hcd t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (by rw [hX0', sub_self, norm_zero]; exact hB0)
      (fun t ht => (hBd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hBd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht h => by
        have ht' := Ico_subset_Icc_self ht
        rw [hfin t ht' (h.le.trans (hBs t ht'))]
        exact hbound t ht (X t) h)
    exact fun t ht => h1 ht
  refine ⟨X, hX0', fun t ht => ⟨?_, hle t ht⟩⟩
  have h1 := hd t ht
  rwa [hfin t ht ((hle t ht).trans (hBs t ht))] at h1

section

variable {K K₀ : ℂ × ℂ → ℂ} {ω : ℝ × ℝ} {ρ B B' B₀ B₀' : ℝ} {F F₀ : ℂ × ℂ × ℂ → ℂ}

/-- **The background trajectory with the same starting point at `t = -t_*`.** Let `U` be the label
trajectory of `F` with `U(0) = u`, and let `F₀` be a solution for another function `K₀` with
`|E - E₀| ≤ η(1 + |tanh u|)`. If `16 C_T B₀ ≤ δ` and `192 C_T η (δ + t_*) ≤ δ²`, then the label
trajectory `X` of `F₀` with `X(-t_*) = U(-t_*)` exists on `[-t_*, 0]` and `|X - U| ≤ δ/32`. -/
theorem forward_label (hF₀ : IsSol K₀ ω (Drho ρ) 1 B₀ B₀' F₀) (hρ : 0 ≤ ρ) (hB₀ : 0 ≤ B₀)
    {η : ℝ} (hη : 0 < η) (hdiff : ∀ p ∈ Drho ρ ×ˢ polyStrip 1,
      ‖Efun F₀ p - Efun F p‖ ≤ (1 + ‖Complex.tanh p.1‖) * η)
    {u : ℂ} {tS : ℝ} (htS : 0 ≤ tS) (hδ : 0 < dltU u) (hδρ : 2 * ρ ≤ dltU u)
    (hre : |u.re| ≤ 1 / 8 * dltU u) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (h16 : 16 * (CT tS * B₀) ≤ dltU u) (h192 : 192 * (CT tS * η) * (dltU u + tS) ≤ dltU u ^ 2)
    {U : ℝ → ℂ} (hU : ∀ t ∈ Icc (-tS) 0, HasDerivAt U (1 + Efun F (U t, shiftA α ω t)) t ∧
      ‖U t - u - t‖ ≤ |t| / 32) :
    ∃ X : ℝ → ℂ, X (-tS) = U (-tS) ∧ ∀ t ∈ Icc (-tS) 0,
      HasDerivAt X (1 + Efun F₀ (X t, shiftA α ω t)) t ∧ ‖X t - U t‖ ≤ dltU u / 32 := by
  have hCT := CT_pos htS
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = dltU u := ⟨_, rfl⟩
  rw [← hδd] at hδ hδρ h16 h192 ⊢
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ, x = 16 * (CT tS * B₀) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = CT tS * η := ⟨_, rfl⟩
  have ha0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have hb0 : 0 < b₁ := by rw [hb₁]; positivity
  rw [← ha₁] at h16
  rw [← hb₁] at h192
  -- the points of the tube around `U`
  have hin : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - U t‖ ≤ δ / 32 →
      ‖x - (u + t)‖ ≤ (δ + |t|) / 32 := by
    intro t ht x hx
    have e : x - (u + t) = (x - U t) + (U t - u - t) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [(hU t ht).2]
  have hin8 : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - (u + t)‖ ≤ (δ + |t|) / 8 →
      x ∈ Drho ρ ∧ ‖Efun F₀ (x, shiftA α ω t)‖ ≤ CT tS * B₀ / (δ + |t|) := by
    intro t ht x hx
    rw [hδd] at hx ⊢
    exact ⟨(tube_mem (hδd ▸ hδ) (hδd ▸ hδρ) hre ht.2 ht.1 hx).1,
      hF₀.norm_Efun_tube hρ hB₀ (hδd ▸ hδ) (hδd ▸ hδρ) hre ht.2 ht.1 hx (shiftA_mem hα ω t)⟩
  -- the Lipschitz estimate on `|x - u - t| ≤ d/16`
  have hlip : ∀ t ∈ Icc (-tS) 0, LipschitzOnWith (Real.toNNReal (a₁ / (δ + |t|) ^ 2))
      (fun x => Efun F₀ (x, shiftA α ω t)) (closedBall (u + t) ((δ + |t|) / 16)) := by
    intro t ht
    have hd : 0 < δ + |t| := by positivity
    have h2 : ∀ x ∈ closedBall (u + (t : ℂ)) (2 * ((δ + |t|) / 16)),
        ‖x - (u + t)‖ ≤ (δ + |t|) / 8 := fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      linarith
    refine (lipschitz_disc_of_bound (by positivity) (M := CT tS * B₀ / (δ + |t|))
      ((hF₀.differentiableOn_Efun hρ (shiftA_mem hα ω t)).mono fun x hx =>
        (hin8 t ht x (h2 x hx)).1) fun x hx => (hin8 t ht x (h2 x hx)).2).weaken (le_of_eq ?_)
    congr 1
    rw [ha₁]
    field_simp
  have hmem : ∀ t ∈ Icc (-tS) 0, ∀ x : ℂ, ‖x - U t‖ ≤ δ / 32 →
      x ∈ closedBall (u + (t : ℂ)) ((δ + |t|) / 16) := fun t ht x hx => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hin t ht x hx
    have : 0 ≤ δ + |t| := by positivity
    linarith
  have hUin : ∀ t ∈ Icc (-tS) 0, ‖U t - U t‖ ≤ δ / 32 := fun t _ => by
    rw [sub_self, norm_zero]
    positivity
  have hcont : ContinuousOn (Function.uncurry fun (t : ℝ) (x : ℂ) =>
      1 + Efun F₀ (x, shiftA α ω t)) {p : ℝ × ℂ | p.1 ∈ Icc (-tS) 0 ∧ ‖p.2 - U p.1‖ ≤ δ / 32} := by
    intro p hp
    have h0 : 0 ≤ δ + |p.1| := by positivity
    have hx := (hin8 p.1 hp.1 p.2 ((hin p.1 hp.1 p.2 hp.2).trans (by linarith))).1
    have h1 := (hF₀.analyticAt_Efun hρ (p := (p.2, shiftA α ω p.1))
      ⟨hx, shiftA_mem hα ω p.1⟩).continuousAt
    have h2 : Continuous fun q : ℝ × ℂ => ((q.2, shiftA α ω q.1) : ℂ × ℂ × ℂ) :=
      continuous_snd.prodMk ((continuous_shiftA α ω).comp continuous_fst)
    exact (continuousAt_const.add (ContinuousAt.comp (g := Efun F₀) (f := fun q : ℝ × ℂ =>
      ((q.2, shiftA α ω q.1) : ℂ × ℂ × ℂ)) h1 h2.continuousAt)).continuousWithinAt
  -- the barrier
  obtain ⟨Br, hBr⟩ : ∃ Br : ℝ → ℝ, Br = fun t =>
      2 * b₁ * (Real.exp (a₁ / (δ - t)) * (1 + Real.log ((δ + tS) / (δ - t)))) := ⟨_, rfl⟩
  have hBrd : ∀ t ∈ Icc (-tS) 0, HasDerivAt Br (Br t * (a₁ / (δ - t) ^ 2)
      + 2 * b₁ * (Real.exp (a₁ / (δ - t)) * (1 / (δ - t)))) t := by
    intro t ht
    have hd : 0 < δ - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun t : ℝ => δ - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub δ
    have h2 : HasDerivAt (fun t => a₁ / (δ - t)) (a₁ / (δ - t) ^ 2) t := by
      refine ((hasDerivAt_const t a₁).fun_div h1 hd.ne').congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun t => 1 + Real.log ((δ + tS) / (δ - t))) (1 / (δ - t)) t := by
      have h4 : HasDerivAt (fun t => (δ + tS) / (δ - t)) ((δ + tS) / (δ - t) ^ 2) t := by
        refine ((hasDerivAt_const t (δ + tS)).fun_div h1 hd.ne').congr_deriv ?_
        ring
      have h5 : (δ + tS) / (δ - t) ≠ 0 := by
        have : 0 < (δ + tS) / (δ - t) := by positivity
        exact this.ne'
      refine ((h4.log h5).const_add 1).congr_deriv ?_
      field_simp
    rw [hBr]
    refine (((h2.exp).fun_mul h3).const_mul (2 * b₁)).congr_deriv ?_
    ring
  have hlog0 : ∀ t ∈ Icc (-tS) 0, 0 ≤ Real.log ((δ + tS) / (δ - t)) := fun t ht => by
    have hd : 0 < δ - t := by linarith [ht.2]
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd]
    linarith [ht.1]
  have hBr0 : ∀ t ∈ Icc (-tS) 0, 0 ≤ Br t := fun t ht => by
    have := hlog0 t ht
    rw [hBr]
    positivity
  have hBrs : ∀ t ∈ Icc (-tS) 0, Br t ≤ δ / 32 := by
    intro t ht
    have hd : 0 < δ - t := by linarith [ht.2]
    have hdδ : δ ≤ δ - t := by linarith [ht.2]
    have h1 : Real.exp (a₁ / (δ - t)) ≤ 3 := by
      have h2 : a₁ / (δ - t) ≤ 1 := by
        rw [div_le_one hd]
        linarith
      have h3 := Real.exp_one_lt_d9
      have h4 := Real.exp_le_exp.mpr h2
      linarith
    have h2 : 1 + Real.log ((δ + tS) / (δ - t)) ≤ (δ + tS) / δ := by
      have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < (δ + tS) / (δ - t))
      have h4 : (δ + tS) / (δ - t) ≤ (δ + tS) / δ :=
        div_le_div_of_nonneg_left (by linarith) hδ hdδ
      linarith
    have h3 := hlog0 t ht
    calc Br t = 2 * b₁ * (Real.exp (a₁ / (δ - t)) * (1 + Real.log ((δ + tS) / (δ - t)))) := by
          rw [hBr]
      _ ≤ 2 * b₁ * (3 * ((δ + tS) / δ)) := by gcongr
      _ = 6 * b₁ * (δ + tS) / δ := by ring
      _ ≤ δ / 32 := by
          rw [div_le_div_iff₀ hδ (by norm_num)]
          nlinarith
  suffices h : ∃ X : ℝ → ℂ, X (-tS) = U (-tS) ∧ ∀ t ∈ Icc (-tS) 0,
      HasDerivAt X (1 + Efun F₀ (X t, shiftA α ω t)) t ∧ ‖X t - U t‖ ≤ Br t by
    obtain ⟨X, hX0, hX⟩ := h
    exact ⟨X, hX0, fun t ht => ⟨(hX t ht).1, (hX t ht).2.trans (hBrs t ht)⟩⟩
  refine tube_solution (Φ := fun t x => 1 + Efun F₀ (x, shiftA α ω t))
    (c := U) (c' := fun t => 1 + Efun F (U t, shiftA α ω t)) (B := Br) (s := δ / 32)
    (Mb := 1 + CT tS * B₀ / δ) (Lip := Real.toNNReal (a₁ / δ ^ 2)) (a := -tS) (b := 0)
    (by linarith) (by positivity) (by positivity) (fun t ht => (hU t ht).1) hcont
    (fun t ht => ?_) (fun t ht x hx => ?_) hBrd (hBr0 _ ⟨le_rfl, by linarith⟩) hBrs
    (fun t ht x hx => ?_)
  · have h1 := ((hlip t ht).mono fun x hx => hmem t ht x (by
      rwa [mem_closedBall, dist_eq_norm] at hx)).weaken
      (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_left ha0 (by positivity)
        (pow_le_pow_left₀ hδ.le (by linarith [abs_nonneg t] : δ ≤ δ + |t|) 2)))
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_add_left]
    exact h1.dist_le_mul x hx y hy
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    have h0 : 0 ≤ δ + |t| := by positivity
    have h1 := (hin8 t ht x ((hin t ht x hx).trans (by linarith))).2
    have h2 : CT tS * B₀ / (δ + |t|) ≤ CT tS * B₀ / δ :=
      div_le_div_of_nonneg_left (by positivity) hδ (by linarith [abs_nonneg t])
    linarith
  · have ht' := Ico_subset_Icc_self ht
    have hd : 0 < δ - t := by linarith [ht.2]
    have hdt : δ + |t| = δ - t := by rw [abs_of_nonpos ht'.2]; ring
    have hxs : ‖x - U t‖ ≤ δ / 32 := hx.le.trans (hBrs t ht')
    have h1 := (hlip t ht').dist_le_mul x (hmem t ht' x hxs) (U t) (hmem t ht' _ (hUin t ht'))
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, hx, hdt] at h1
    have hUt : ‖U t - (u + t)‖ ≤ (δ + |t|) / 8 := by
      have h0 : 0 ≤ δ + |t| := by positivity
      exact (hin t ht' _ (hUin t ht')).trans (by linarith)
    have h2 := hdiff (U t, shiftA α ω t) ⟨(hin8 t ht' _ hUt).1, shiftA_mem hα ω t⟩
    have h3 := one_add_tanh_tube (ξ := U t - (u + t)) (hδd ▸ hδ) hre ht'.2 ht'.1
      (by rw [← hδd]; exact hUt)
    rw [show u + (t : ℂ) + (U t - (u + t)) = U t by ring, ← hδd, hdt] at h3
    have h4 : ‖Efun F₀ (U t, shiftA α ω t) - Efun F (U t, shiftA α ω t)‖ ≤ b₁ / (δ - t) := by
      refine h2.trans ?_
      calc (1 + ‖Complex.tanh (U t)‖) * η ≤ CT tS / (δ - t) * η := by gcongr
        _ = b₁ / (δ - t) := by rw [hb₁]; ring
    have h5 : 1 + Efun F₀ (x, shiftA α ω t) - (1 + Efun F (U t, shiftA α ω t))
        = (Efun F₀ (x, shiftA α ω t) - Efun F₀ (U t, shiftA α ω t))
          + (Efun F₀ (U t, shiftA α ω t) - Efun F (U t, shiftA α ω t)) := by ring
    have h6 : 1 ≤ Real.exp (a₁ / (δ - t)) := Real.one_le_exp (by positivity)
    calc ‖1 + Efun F₀ (x, shiftA α ω t) - (1 + Efun F (U t, shiftA α ω t))‖
        ≤ a₁ / (δ - t) ^ 2 * Br t + b₁ / (δ - t) := by
          rw [h5]
          exact (norm_add_le _ _).trans (add_le_add h1 h4)
      _ < Br t * (a₁ / (δ - t) ^ 2) + 2 * b₁ * (Real.exp (a₁ / (δ - t)) * (1 / (δ - t))) := by
          have h7 : b₁ / (δ - t) < 2 * b₁ * (Real.exp (a₁ / (δ - t)) * (1 / (δ - t))) := by
            have h8 : 0 < b₁ * (1 / (δ - t)) := by positivity
            calc b₁ / (δ - t) = 1 * (b₁ * (1 / (δ - t))) := by ring
              _ < 2 * Real.exp (a₁ / (δ - t)) * (b₁ * (1 / (δ - t))) := by
                  gcongr
                  linarith
              _ = _ := by ring
          linarith

end

end Two

end Separatrix.Dynamics
