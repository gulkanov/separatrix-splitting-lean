module

public import Separatrix.Dynamics.CylFrozenA
public import Separatrix.Dynamics.TwoLabel

/-!
# S2, part b. The sums over `k₁`: the modes in `θ` of the solution at `x = 0`

For `x = 0` the solution with two angles is the function of `(u, θ)` with the modes
`W_ℓ = Σ_j W_{(j,ℓ)}`, `T_ℓ = Σ_j T_{(j,ℓ)}`. They satisfy the mode equations of the problem with
one angle and the profile `Σ_j c_{(j,ℓ)}`, up to the term `-iν P_ℓ`, `P_ℓ = Σ_j j T_{(j,ℓ)}` (the
derivative in the slow angle).

* `s2_tsum_snd`: `Σ_k F_k = Σ_ℓ Σ_j F_{(j,ℓ)}`; `s2_tsum_conv`: **the partial Cauchy product**
  `Σ_j (F ⋆ G)_{(j,ℓ)} = Σ_b F̂_b Ĝ_{ℓ-b}`; `s2_hasDerivAt_tsum`: termwise differentiation.
* `s2Maj`: the majorant `σ_ℓ = Σ_j e^{2|j|} S_{(j,ℓ)}`; `s2Maj_props`: its norm.
* `S2Red`: the mode equations and the bounds at `x = 0`; `s2_red_of_slow`: **they hold for every
  solution with the bounds `SlowModes`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Sums over the first index -/

/-- The map `j ↦ (j, ℓ)` is injective. -/
theorem s2_inj (ℓ : ℤ) : Function.Injective fun j : ℤ => ((j, ℓ) : ℤ × ℤ) := fun _ _ h =>
  congrArg Prod.fst h

/-- `Σ_k F_k = Σ_ℓ Σ_j F_{(j,ℓ)}`. -/
theorem s2_tsum_snd {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℤ × ℤ → E}
    (hF : Summable F) :
    (Summable fun ℓ : ℤ => ∑' j : ℤ, F (j, ℓ)) ∧ ∑' k, F k = ∑' ℓ : ℤ, ∑' j : ℤ, F (j, ℓ) := by
  have h1 : Summable fun p : ℤ × ℤ => F ((Equiv.prodComm ℤ ℤ) p) :=
    ((Equiv.prodComm ℤ ℤ).summable_iff).mpr hF
  refine ⟨h1.prod, ?_⟩
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq F, h1.tsum_prod]
  rfl

/-- **The partial Cauchy product**:
`Σ_j Σ_l F_l G_{(j,ℓ)-l} = Σ_b (Σ_a F_{(a,b)})(Σ_a G_{(a,ℓ-b)})`. -/
theorem s2_tsum_conv {F G : ℤ × ℤ → ℂ} (hF : Summable fun k => ‖F k‖)
    (hG : Summable fun k => ‖G k‖) (ℓ : ℤ) :
    (Summable fun j : ℤ => ∑' l, F l * G ((j, ℓ) - l)) ∧
      ∑' j : ℤ, ∑' l, F l * G ((j, ℓ) - l)
        = ∑' b : ℤ, (∑' a : ℤ, F (a, b)) * ∑' a : ℤ, G (a, ℓ - b) := by
  obtain ⟨H, hH⟩ : ∃ H : (ℤ × ℤ) → ℤ → ℂ, H = fun l j => F l * G ((j, ℓ) - l) := ⟨_, rfl⟩
  have hP : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) => F p.1 * G p.2 :=
    summable_mul_of_summable_norm hF hG
  have hi : Function.Injective fun q : (ℤ × ℤ) × ℤ => ((q.1, (q.2, ℓ) - q.1) :
      (ℤ × ℤ) × (ℤ × ℤ)) := by
    intro q q' h
    have h0 : ((q.1, (q.2, ℓ) - q.1) : (ℤ × ℤ) × (ℤ × ℤ)) = (q'.1, (q'.2, ℓ) - q'.1) := h
    have h1 : q.1 = q'.1 := (Prod.ext_iff.mp h0).1
    have h2 : ((q.2, ℓ) : ℤ × ℤ) - q.1 = (q'.2, ℓ) - q'.1 := (Prod.ext_iff.mp h0).2
    rw [h1, sub_left_inj] at h2
    exact Prod.ext h1 (Prod.ext_iff.mp h2).1
  have hHs : Summable (Function.uncurry H) := by
    have h1 := hP.comp_injective hi
    refine h1.congr fun q => ?_
    rw [hH]
    rfl
  have hHs' : Summable fun p : ℤ × (ℤ × ℤ) => H p.2 p.1 :=
    ((Equiv.prodComm ℤ (ℤ × ℤ)).summable_iff).mpr hHs
  have hrow : ∀ l, ∑' j, H l j = F l * ∑' a : ℤ, G (a, ℓ - l.2) := by
    intro l
    rw [hH]
    simp only
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.subRight l.1).tsum_eq fun a => G (a, ℓ - l.2)
  have hrs : Summable fun l => F l * ∑' a : ℤ, G (a, ℓ - l.2) := by
    refine hHs.prod.congr fun l => ?_
    exact hrow l
  have e : ∀ j : ℤ, ∑' l, F l * G ((j, ℓ) - l) = ∑' l, H l j := fun j => by rw [hH]
  refine ⟨hHs'.prod.congr fun j => (e j).symm, ?_⟩
  calc ∑' j : ℤ, ∑' l, F l * G ((j, ℓ) - l) = ∑' j, ∑' l, H l j := tsum_congr e
    _ = ∑' l, ∑' j, H l j := hHs.tsum_comm
    _ = ∑' l, F l * ∑' a : ℤ, G (a, ℓ - l.2) := tsum_congr hrow
    _ = ∑' b : ℤ, ∑' a : ℤ, F (a, b) * ∑' a : ℤ, G (a, ℓ - b) := (s2_tsum_snd hrs).2
    _ = _ := tsum_congr fun b => tsum_mul_right

/-- **Termwise differentiation** of a series of holomorphic functions. -/
theorem s2_hasDerivAt_tsum {ι : Type*} {U : Set ℂ} (hU : IsOpen U) {F G : ι → ℂ → ℂ} {b : ι → ℝ}
    (hb : Summable b) (hF : ∀ k, ∀ x ∈ U, HasDerivAt (F k) (G k x) x)
    (hFb : ∀ k, ∀ x ∈ U, ‖F k x‖ ≤ b k) {x : ℂ} (hx : x ∈ U) :
    HasDerivAt (fun y => ∑' k, F k y) (∑' k, G k x) x := by
  have hd : ∀ k, DifferentiableOn ℂ (F k) U := fun k y hy =>
    (hF k y hy).differentiableAt.differentiableWithinAt
  have hsum : DifferentiableOn ℂ (fun y => ∑' k, F k y) U :=
    differentiableOn_tsum_of_summable_norm hb hd hU hFb
  have h1 := hasSum_deriv_of_summable_norm hb hd hU hFb hx
  have h2 : (fun k => deriv (F k) x) = fun k => G k x := funext fun k => (hF k x hx).deriv
  rw [h2] at h1
  rw [h1.tsum_eq]
  exact (hsum.differentiableAt (hU.mem_nhds hx)).hasDerivAt

/-! ## The majorant -/

/-- The majorant `σ_ℓ = Σ_j e^{2|j|} S_{(j,ℓ)}` of the sums over the first index. -/
def s2Maj (S : ℤ × ℤ → ℝ) (ℓ : ℤ) : ℝ := ∑' j : ℤ, wtS 2 j * S (j, ℓ)

/-- `e^{σ|(j,ℓ)|} = e^{σ|j|} e^{σ|ℓ|}`. -/
theorem s2_wtS_mul (σ : ℝ) (j ℓ : ℤ) : Two.wtS σ (j, ℓ) = wtS σ j * wtS σ ℓ := by
  unfold Two.wtS wtS kabs
  rw [← Real.exp_add]
  congr 1
  ring

/-- `|j| ≤ e^{2|j|}`. -/
theorem s2_abs_le_wtS (j : ℤ) : |(j : ℝ)| ≤ wtS 2 j := by
  unfold wtS
  have h1 := Real.add_one_le_exp (2 * |(j : ℝ)|)
  have h2 := abs_nonneg (j : ℝ)
  linarith

/-- The properties of the majorant: `‖σ‖₁ ≤ ‖S‖₂`. -/
theorem s2Maj_props {S : ℤ × ℤ → ℝ} (hS0 : ∀ k, 0 ≤ S k)
    (hSs : Summable fun k => Two.wtS 2 k * S k) :
    (∀ ℓ, Summable fun j : ℤ => wtS 2 j * S (j, ℓ)) ∧ (∀ ℓ, 0 ≤ s2Maj S ℓ) ∧
      (Summable fun ℓ => wtS 1 ℓ * s2Maj S ℓ) ∧ nrmS 1 (s2Maj S) ≤ Two.nrmS 2 S := by
  have hw1 : ∀ ℓ : ℤ, wtS 1 ℓ ≤ wtS 2 ℓ := fun ℓ => by
    unfold wtS
    apply Real.exp_le_exp.mpr
    have := abs_nonneg (ℓ : ℝ)
    linarith
  have hrow : ∀ ℓ, Summable fun j : ℤ => wtS 2 j * S (j, ℓ) := by
    intro ℓ
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (wtS_pos _ _).le (hS0 _)) (fun j => ?_)
      (hSs.comp_injective (s2_inj ℓ))
    change wtS 2 j * S (j, ℓ) ≤ Two.wtS 2 (j, ℓ) * S (j, ℓ)
    rw [s2_wtS_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hS0 _)
    exact le_mul_of_one_le_right (wtS_pos _ _).le (one_le_wtS (by norm_num) ℓ)
  have h0 : ∀ ℓ, 0 ≤ s2Maj S ℓ := fun ℓ =>
    tsum_nonneg fun j => mul_nonneg (wtS_pos _ _).le (hS0 _)
  obtain ⟨h1, h2⟩ := s2_tsum_snd hSs
  have h3 : ∀ ℓ, ∑' j : ℤ, Two.wtS 2 (j, ℓ) * S (j, ℓ) = wtS 2 ℓ * s2Maj S ℓ := by
    intro ℓ
    unfold s2Maj
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [s2_wtS_mul]
    ring
  have h1' : Summable fun ℓ => wtS 2 ℓ * s2Maj S ℓ := h1.congr h3
  have hle : ∀ ℓ, wtS 1 ℓ * s2Maj S ℓ ≤ wtS 2 ℓ * s2Maj S ℓ := fun ℓ =>
    mul_le_mul_of_nonneg_right (hw1 ℓ) (h0 ℓ)
  have hs : Summable fun ℓ => wtS 1 ℓ * s2Maj S ℓ :=
    h1'.of_nonneg_of_le (fun ℓ => mul_nonneg (wtS_pos _ _).le (h0 ℓ)) hle
  refine ⟨hrow, h0, hs, ?_⟩
  unfold nrmS Two.nrmS
  rw [h2]
  exact (hs.tsum_le_tsum hle h1').trans (le_of_eq (tsum_congr fun ℓ => (h3 ℓ).symm))

/-- The sum over the first index of a family dominated by `m S`, also with the factor `j`. -/
theorem s2_sum_le {S : ℤ × ℤ → ℝ} (hS0 : ∀ k, 0 ≤ S k)
    (hSs : Summable fun k => Two.wtS 2 k * S k) {F : ℤ × ℤ → ℂ} {m : ℝ} (hm : 0 ≤ m)
    (hF : ∀ k, ‖F k‖ ≤ m * S k) (ℓ : ℤ) :
    (Summable fun j : ℤ => F (j, ℓ)) ∧ (Summable fun j : ℤ => (j : ℂ) * F (j, ℓ)) ∧
      ‖∑' j : ℤ, F (j, ℓ)‖ ≤ m * s2Maj S ℓ ∧
      ‖∑' j : ℤ, (j : ℂ) * F (j, ℓ)‖ ≤ m * s2Maj S ℓ := by
  obtain ⟨hrow, -, -, -⟩ := s2Maj_props hS0 hSs
  have h1 : ∀ j : ℤ, ‖F (j, ℓ)‖ ≤ m * (wtS 2 j * S (j, ℓ)) := fun j => by
    refine (hF (j, ℓ)).trans (mul_le_mul_of_nonneg_left ?_ hm)
    exact le_mul_of_one_le_left (hS0 _) (one_le_wtS (by norm_num) j)
  have h2 : ∀ j : ℤ, ‖(j : ℂ) * F (j, ℓ)‖ ≤ m * (wtS 2 j * S (j, ℓ)) := fun j => by
    rw [norm_mul, Complex.norm_intCast]
    calc |(j : ℝ)| * ‖F (j, ℓ)‖ ≤ wtS 2 j * (m * S (j, ℓ)) :=
          mul_le_mul (s2_abs_le_wtS j) (hF _) (norm_nonneg _) (wtS_pos _ _).le
      _ = m * (wtS 2 j * S (j, ℓ)) := by ring
  have hs := (hrow ℓ).mul_left m
  have he : ∑' j : ℤ, m * (wtS 2 j * S (j, ℓ)) = m * s2Maj S ℓ := tsum_mul_left
  refine ⟨Summable.of_norm_bounded hs h1, Summable.of_norm_bounded hs h2, ?_, ?_⟩
  · rw [← he]
    exact tsum_of_norm_bounded hs.hasSum h1
  · rw [← he]
    exact tsum_of_norm_bounded hs.hasSum h2

/-! ## The modes in `θ` at `x = 0` -/

/-- **The mode equations and the bounds at `x = 0`**: `W_ℓ`, `T_ℓ` are the modes in `θ` of
`∂_uT - ψ₀²` and `T - 4 tanh u`, `P_ℓ` those of `-i∂_xT`, `c_ℓ` those of the profile, `σ` is a
majorant of all of them. -/
structure S2Red (C κ h s ν : ℝ) (c : ℤ → ℂ) (W T P : ℤ → ℂ → ℂ) (σ : ℤ → ℝ) : Prop where
  S0 : ∀ ℓ, 0 ≤ σ ℓ
  Ss : Summable fun ℓ => wtS 1 ℓ * σ ℓ
  Sn : nrmS 1 σ ≤ C
  dT : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), HasDerivAt (T ℓ) (W ℓ u) u
  eq : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), W ℓ u + I * ((ℓ / h : ℝ) : ℂ) * T ℓ u
    = c ℓ * psi0 u ^ 2 / 2 - (2 * psi0 u ^ 2)⁻¹ * (∑' b, W b u * W (ℓ - b) u) - I * ν * P ℓ u
  bW : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖W ℓ u‖ ≤ s2Wt s h u * σ ℓ
  bT : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖T ℓ u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * σ ℓ
  bP : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖P ℓ u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * σ ℓ

/-- `Σ_j F_{(j,ℓ)}` for the modes `F_k(u)`. -/
def s2Sum (F : ℤ × ℤ → ℂ → ℂ) (ℓ : ℤ) (u : ℂ) : ℂ := ∑' j : ℤ, F (j, ℓ) u

/-- `Σ_j j F_{(j,ℓ)}` for the modes `F_k(u)`. -/
def s2SumJ (F : ℤ × ℤ → ℂ → ℂ) (ℓ : ℤ) (u : ℂ) : ℂ := ∑' j : ℤ, (j : ℂ) * F (j, ℓ) u

/-- **The solution at `x = 0`**: the sums over `k₁` of the modes with the bounds `SlowModes` satisfy
`S2Red`. -/
theorem s2_red_of_slow {C κ h s ν : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hκh : 0 < κ * h)
    {c : ℤ × ℤ → ℂ} (hc : Summable c) (H : SlowModes C κ h s (ν, 1 / h) c) :
    ∃ σ : ℤ → ℝ, S2Red C κ h s ν (fun ℓ => ∑' j : ℤ, c (j, ℓ)) (s2Sum (Two.WT c (ν, 1 / h)))
      (s2Sum (Two.T1T c (ν, 1 / h))) (s2SumJ (Two.T1T c (ν, 1 / h))) σ := by
  obtain ⟨⟨S₁, S₁', HM⟩, S, hS0, hSs, hSn, hbW, -, hbT⟩ := H
  obtain ⟨hrow, hσ0, hσs, hσn⟩ := s2Maj_props hS0 hSs
  have hW0 : ∀ u, 0 ≤ s2Wt s h u := s2Wt_nonneg hs hh.le
  have hT0 : ∀ u, 0 ≤ ‖psi0 u‖ ^ 2 * (s + h) := fun u => by positivity
  have hsW := fun (ℓ : ℤ) (u : ℂ) (hu : u ∈ Two.Drho (κ * h)) =>
    s2_sum_le hS0 hSs (F := fun k => Two.WT c (ν, 1 / h) k u) (hW0 u) (fun k => hbW k u hu) ℓ
  have hsT := fun (ℓ : ℤ) (u : ℂ) (hu : u ∈ Two.Drho (κ * h)) =>
    s2_sum_le hS0 hSs (F := fun k => Two.T1T c (ν, 1 / h) k u) (hT0 u) (fun k => hbT k u hu) ℓ
  refine ⟨s2Maj S, hσ0, hσs, hσn.trans hSn, fun ℓ u hu => ?_, fun ℓ u hu => ?_,
    fun ℓ u hu => (hsW ℓ u hu).2.2.1, fun ℓ u hu => (hsT ℓ u hu).2.2.1,
    fun ℓ u hu => (hsT ℓ u hu).2.2.2⟩
  · -- the derivative
    obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
    have h1 : Summable S₁' := HM.S's.of_nonneg_of_le HM.S'0 fun k =>
      le_mul_of_one_le_left (HM.S'0 k) (Two.one_le_wtS (by norm_num) k)
    have h2 := (h1.comp_injective (s2_inj ℓ)).mul_left
      (M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3))
    exact s2_hasDerivAt_tsum (Two.isOpen_Drho (κ * h)) h2
      (F := fun j v => Two.T1T c (ν, 1 / h) (j, ℓ) v) (G := fun j v => Two.WT c (ν, 1 / h) (j, ℓ) v)
      (fun j v hv => HM.dT (j, ℓ) v hv)
      (fun j v hv => (HM.bT (j, ℓ) v hv).trans
        (mul_le_mul_of_nonneg_right (hmbd κ h hκh v hv) (HM.S'0 _))) hu
  · -- the equation
    obtain ⟨hs1, -, -, -⟩ := hsW ℓ u hu
    obtain ⟨hs2, hs3, -, -⟩ := hsT ℓ u hu
    have hWn : Summable fun k => ‖Two.WT c (ν, 1 / h) k u‖ := by
      have h1 : Summable S := hSs.of_nonneg_of_le hS0 fun k =>
        le_mul_of_one_le_left (hS0 k) (Two.one_le_wtS (by norm_num) k)
      exact (h1.mul_left (s2Wt s h u)).of_nonneg_of_le (fun k => norm_nonneg _)
        fun k => hbW k u hu
    obtain ⟨hs4, hs5⟩ := s2_tsum_conv hWn hWn ℓ
    have hL := (hs1.hasSum.add (hs2.hasSum.mul_left (I * ((ℓ / h : ℝ) : ℂ)))).add
      (hs3.hasSum.mul_left (I * ν))
    have hR := ((hc.comp_injective (s2_inj ℓ)).hasSum.mul_right (psi0 u ^ 2 / 2)).sub
      (hs4.hasSum.mul_left (2 * psi0 u ^ 2)⁻¹)
    have he := hL.unique (hR.congr_fun fun j => ?_)
    · rw [hs5] at he
      unfold s2Sum s2SumJ
      simp only [Function.comp_apply] at he
      linear_combination he
    · have h1 := HM.eq (j, ℓ) u hu
      have h2 : (lamK (ν, 1 / h) (j, ℓ) : ℂ) = j * ν + ((ℓ / h : ℝ) : ℂ) := by
        unfold lamK
        push_cast
        ring
      rw [h2, div_eq_inv_mul _ (2 * psi0 u ^ 2)] at h1
      simp only [Function.comp_apply]
      linear_combination h1

end Separatrix.Dynamics.Cyl
