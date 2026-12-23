module

public import Separatrix.Laplace.SeriesE

/-!
# The series `B̃^±`, `B^±` and `W^± = x²∂ₓB^±/4` (Section 11.4, Step 4)

* `LapT.LHa`: the transform of an admissible function (`𝔸₂` or `ĝ(s)/(n - s)`) as an element of
  `Hol Ω`; `LapT.dHol_LHa_div`: `∂ₓ 𝓛[ĝ/(n - s)] = 𝓛ĝ - n 𝓛[ĝ/(n - s)]`, so that on the mode `n`
  the operator `𝒟` gives `𝓛ĝ`.
* `SC`: `Ŝ^{[n]}_{(j)} = 2 Σ_m p_m Ê^{[n-m]}_{(j)}`; `BtC`: the Borel function
  `-Ŝ^{[n]}(s)/(n - s)` of the mode `n` of `B̃` (`Ŝ^{[0]}(s)/s` for `n = 0`).
* `LapT.Btser`: `B̃^± = Σ_j z^j Σ_n e^{inθ} 𝓛^±[-Ŝ^{[n]}_{(j)}(s)/(n - s)]`; the modes of order `j`
  run over a finite set `E j` containing the modes of the coefficient of `-2pℰ^±` (the same sets
  will serve both signs). `LapT.calD_Btser`: **`𝒟B̃^± = -2pℰ^±`**.
* `LapT.Bser`: `B^± = B̃^±(x + 𝒵^±)`; `LapT.eq_B`: **`[(1 - ṽ^±) ∂ₓ - i∂_θ] B^± = -2p/x²`**.
* `LapT.Wser`: `W^± = x²∂ₓB^±/4`; `LapT.eq_11_9_W`: **`W^±` solves the linearized equation (11.9)**
  with `v = ṽ^±`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

/-! ## Generic facts in `TR Ω` -/

section Generic

variable {Ω : Set ℂ}

theorem calDR_single (hΩ : IsOpen Ω) (n : ℤ) (a : Hol Ω) :
    calDR hΩ (single n a) = single n (dHol hΩ a + (n : ℂ) • a) := by
  unfold calDR
  rw [DxR_single, DθR_single, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    single_mul_single, zero_add, ← single_sub]
  congr 1
  apply Hol.ext
  intro x
  change (dHol hΩ a).fn x - I * ((I * n) * a.fn x) = (dHol hΩ a).fn x + (n : ℂ) * a.fn x
  linear_combination (-(n : ℂ) * a.fn x) * I_mul_I

theorem calDR_sum (hΩ : IsOpen Ω) {ι : Type*} (S : Finset ι) (P : ι → TR Ω) :
    calDR hΩ (∑ i ∈ S, P i) = ∑ i ∈ S, calDR hΩ (P i) := by
  unfold calDR
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem DθR_coordInvR (h0 : (0 : ℂ) ∉ Ω) : DθR (coordInvR Ω h0) = 0 := by
  rw [coordInvR, DθR_single, Int.cast_zero, mul_zero, zero_smul, single_zero]

theorem dHol_holInv (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω) :
    dHol hΩ (holInv Ω h0) = -(holInv Ω h0 ^ 2) := by
  apply Hol.ext
  intro x
  rw [dHol_apply]
  have h : extO (holInv Ω h0).fn =ᶠ[𝓝 (x : ℂ)] fun y => y⁻¹ :=
    eventually_of_mem (hΩ.mem_nhds x.property) fun y hy => extO_of_mem _ hy
  rw [h.deriv_eq, deriv_inv]
  change -((x : ℂ) ^ 2)⁻¹ = -((x : ℂ)⁻¹ ^ 2)
  rw [inv_pow]

theorem DxR_coordInvR (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω) :
    DxR hΩ (coordInvR Ω h0) = -(coordInvR Ω h0 ^ 2) := by
  rw [coordInvR, DxR_single, dHol_holInv, single_neg, single_pow, smul_zero]

end Generic

theorem ClassA.neg {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) : ClassA N (fun s => -f s) := by
  have h := hf.const_mul (-1)
  have e : (fun s => -1 * f s) = fun s => -f s := by
    funext s
    ring
  rwa [e] at h

/-! ## Transforms of admissible functions -/

namespace LapT

variable (L : LapT)

theorem mem_holSub_adm {f : ℂ → ℂ} (hf : L.Adm f) : (fun x : L.Ω => L.T f x) ∈ holSub L.Ω := by
  have hd : DifferentiableOn ℂ (L.T f) L.Ω := fun _ hx =>
    (L.hasDerivAt_adm hf hx).differentiableAt.differentiableWithinAt
  exact hd.congr fun _ hx => extO_of_mem _ hx

open Classical in
/-- **`𝓛 f` as a holomorphic function on `Ω`** for an admissible `f` (and `0` otherwise). -/
def LHa (f : ℂ → ℂ) : Hol L.Ω :=
  if hf : L.Adm f then Hol.mk (fun x => L.T f x) (L.mem_holSub_adm hf) else 0

theorem LHa_apply {f : ℂ → ℂ} (hf : L.Adm f) (x : L.Ω) : (L.LHa f).fn x = L.T f x := by
  unfold LHa
  rw [dite_eq_left hf]
  rfl

theorem LHa_eq_LH {f : ℂ → ℂ} (hf : ClassA 2 f) : L.LHa f = L.LH f :=
  Hol.ext fun x => by rw [L.LHa_apply (L.adm_classA hf), L.LH_apply hf]

/-- **`∂ₓ 𝓛[ĝ/(n - s)] = 𝓛ĝ - n 𝓛[ĝ/(n - s)]`**, since `-s/(n - s) = 1 - n/(n - s)`. -/
theorem dHol_LHa_div {g : ℂ → ℂ} (hg : ClassA 2 g) {n : ℝ} (hn : n ≠ 0) :
    dHol L.isOpen (L.LHa (fun s => g s / ((n : ℂ) - s)))
      = L.LH g - (n : ℂ) • L.LHa (fun s => g s / ((n : ℂ) - s)) := by
  have hf := L.adm_div hg hn
  apply Hol.ext
  intro x
  rw [Hol.fn_sub, Hol.fn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L.LH_apply hg,
    L.LHa_apply hf, dHol_apply]
  have h : extO (L.LHa (fun s => g s / ((n : ℂ) - s))).fn
      =ᶠ[𝓝 (x : ℂ)] L.T (fun s => g s / ((n : ℂ) - s)) :=
    eventually_of_mem (L.isOpen.mem_nhds x.property) fun y hy => by
      rw [extO_of_mem _ hy, L.LHa_apply hf]
  rw [h.deriv_eq, (L.hasDerivAt_adm hf x.property).deriv]
  have hg' : ClassA 2 (fun s => -(n : ℂ) * g s) := hg.const_mul _
  have e1 : L.T (fun s => -s * (g s / ((n : ℂ) - s))) x
      = L.T (fun s => g s + (-(n : ℂ) * g s) / ((n : ℂ) - s)) x := by
    refine L.congr (fun s hs => ?_) x.property
    have hns : (n : ℂ) - s ≠ 0 := fun h => hs (by
      rw [← (sub_eq_zero.mp h), ofReal_im])
    field_simp
    ring
  have e2 : (fun s => (-(n : ℂ) * g s) / ((n : ℂ) - s))
      = fun s => -(n : ℂ) * (g s / ((n : ℂ) - s)) := by
    funext s
    ring
  rw [e1, L.add_adm (L.adm_classA hg) (L.adm_div hg' hn) x.property, e2, L.const_mul]
  ring

theorem dHol_LH_dslope {S : ℂ → ℂ} (hS : ClassA 2 S) (hS0 : S 0 = 0) :
    dHol L.isOpen (L.LH (dslope S 0)) = L.LH (fun s => -S s) := by
  rw [L.dHol_LH (hS.dslope two_pos)]
  refine L.LH_ext (hS.dslope two_pos).neg_mul_id hS.neg fun x hx => L.congr (fun s _ => ?_) hx
  have h := sub_smul_dslope S 0 s
  rw [sub_zero, smul_eq_mul, hS0, sub_zero] at h
  rw [← h]
  ring

end LapT

/-! ## `Ŝ` and the Borel functions of `B̃` -/

theorem classA_EhatC' (M : TrigPoly) (hM : M.Gap) (j : ℕ) (n : ℤ) :
    ClassA 2 (EhatC M j n) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    by_cases hn : n = 0
    · subst hn
      rw [EhatC_zero_zero]
      exact classA_pow_div 2 1
    · rw [EhatC_zero_ne M hn]
      exact ClassA.zero
  · rw [EhatC_pos M hj.ne']
    exact ClassA.sum _ fun r _ => (classA_pow_div_fact r).convA two_pos (classA_YpowC' M hM r j n)

theorem EhatC_at_zero (M : TrigPoly) (j : ℕ) (n : ℤ) : EhatC M j n 0 = 0 := by
  simp [EhatC, convA]

/-- **`Ŝ^{[n]}_{(j)} = 2 Σ_m p_m Ê^{[n-m]}_{(j)}`** (Step 4 of Section 11.4). -/
def SC (M p : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  2 * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg, (p.coeff m : ℂ) * EhatC M j (n - m) s

theorem classA_SC (M p : TrigPoly) (hM : M.Gap) (j : ℕ) (n : ℤ) : ClassA 2 (SC M p j n) :=
  (ClassA.sum (Finset.Icc (-(p.deg : ℤ)) p.deg) fun m _ =>
    (classA_EhatC' M hM j (n - m)).const_mul (p.coeff m : ℂ)).const_mul 2

theorem SC_zero (M p : TrigPoly) (j : ℕ) (n : ℤ) : SC M p j n 0 = 0 := by
  simp [SC, EhatC_at_zero]

/-- The Borel function of the mode `n` of `B̃`: `-Ŝ^{[n]}(s)/(n - s)`, and `Ŝ^{[0]}(s)/s` for
`n = 0`. -/
def BtC (M p : TrigPoly) (j : ℕ) (n : ℤ) : ℂ → ℂ :=
  if n = 0 then dslope (SC M p j 0) 0 else fun s => (-SC M p j n s) / (((n : ℝ) : ℂ) - s)

namespace LapT

variable (L : LapT) {M : TrigPoly} (p : TrigPoly)

theorem adm_BtC (hM : M.Gap) (j : ℕ) (n : ℤ) : L.Adm (BtC M p j n) := by
  unfold BtC
  split_ifs with hn
  · exact L.adm_classA ((classA_SC M p hM j 0).dslope two_pos)
  · exact L.adm_div (classA_SC M p hM j n).neg (Int.cast_ne_zero.mpr hn)

/-- **On the mode `n`, `𝒟` maps the transform of `BtC` to that of `-Ŝ^{[n]}`.** -/
theorem calDR_single_BtC (hM : M.Gap) (j : ℕ) (n : ℤ) :
    calDR L.isOpen (single n (L.LHa (BtC M p j n))) = single n (L.LH (fun s => -SC M p j n s)) := by
  rw [calDR_single]
  congr 1
  unfold BtC
  split_ifs with hn
  · subst hn
    rw [L.LHa_eq_LH ((classA_SC M p hM j 0).dslope two_pos), Int.cast_zero, zero_smul, add_zero,
      L.dHol_LH_dslope (classA_SC M p hM j 0) (SC_zero M p j 0)]
  · rw [L.dHol_LHa_div (classA_SC M p hM j n).neg (Int.cast_ne_zero.mpr hn), ofReal_intCast]
    abel

variable (M)

/-- The profile `p(θ) = Σ_m p_m e^{imθ}` in `TR Ω`. -/
def PR : TR L.Ω := trigR L.Ω (Finset.Icc (-(p.deg : ℤ)) p.deg) fun m => (p.coeff m : ℂ)

/-- `-2 p ℰ^±`. -/
def Gser : (TR L.Ω)⟦X⟧ := PowerSeries.C (algebraMap ℂ (TR L.Ω) (-2) * L.PR p) * L.Eser M

/-- **`B̃^± = Σ_j z^j Σ_n e^{inθ} 𝓛^±[-Ŝ^{[n]}_{(j)}(s)/(n - s)]`**; the modes of order `j` run
over a finite set `E j`. -/
def Btser (E : ℕ → Finset ℤ) : (TR L.Ω)⟦X⟧ := PowerSeries.mk fun j =>
  ∑ n ∈ E j, single n (L.LHa (BtC M p j n))

/-- **`B^± = B̃^±(x + 𝒵^±)`**. -/
def Bser (E : ℕ → Finset ℤ) : (TR L.Ω)⟦X⟧ := tshift (DxR L.isOpen) (L.Zser M) (L.Btser M p E)

/-- **`W^± = x² ∂ₓB^±/4`**. -/
def Wser (E : ℕ → Finset ℤ) : (TR L.Ω)⟦X⟧ :=
  PowerSeries.C (algebraMap ℂ (TR L.Ω) (1 / 4) * coordR L.Ω ^ 2)
    * liftD (DxR L.isOpen) (L.Bser M p E)

variable {M}

theorem mv_PR (m : ℤ) (x : L.Ω) : mv (L.PR p) m x = p.coeff m := by
  rw [PR, mv_trigR]
  split_ifs with h
  · rfl
  · have h' : (p.deg : ℤ) < |m| := by
      rw [Finset.mem_Icc] at h
      rcases le_or_gt 0 m with hm | hm
      · rw [abs_of_nonneg hm]
        omega
      · rw [abs_of_neg hm]
        omega
    rw [p.coeff_eq_zero m h']
    simp

theorem support_PR : (L.PR p).coeff.support ⊆ Finset.Icc (-(p.deg : ℤ)) p.deg := by
  rw [PR, trigR]
  exact support_sum_single_subset _ _

theorem T_negSC (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    L.T (fun s => -SC M p j n s) x
      = -(2 * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
          (p.coeff m : ℂ) * L.T (EhatC M j (n - m)) x) := by
  have e : (fun s => -SC M p j n s) = fun s => (-2) * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
      (fun m s => (p.coeff m : ℂ) * EhatC M j (n - m) s) m s := by
    funext s
    simp only [SC]
    ring
  rw [e, L.const_mul, L.T_sum _ (fun m _ => (classA_EhatC' M hM j (n - m)).const_mul _) x.property]
  simp only [L.const_mul]
  ring

/-- The modes of `-2pℰ^±`. -/
theorem mv_Gser (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    mv (PowerSeries.coeff j (L.Gser M p)) n x = L.T (fun s => -SC M p j n s) x := by
  rw [Gser, PowerSeries.coeff_C_mul, mul_assoc, mv_algebraMap_mul,
    mv_mul _ _ (L.support_PR p), L.T_negSC p hM]
  simp only [L.mv_PR p, L.mv_Eser hM]
  ring

/-- **`𝒟B̃^± = -2pℰ^±`** (Step 4 of Section 11.4). -/
theorem calD_Btser (hM : M.Gap) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (L.Gser M p)).coeff.support ⊆ E j) :
    calD (DxR L.isOpen) DθR (L.Btser M p E) = L.Gser M p := by
  refine PowerSeries.ext fun j => ?_
  rw [coeff_calD, Btser, PowerSeries.coeff_mk, calDR_sum]
  simp only [L.calDR_single_BtC p hM]
  refine TR_ext fun n x => ?_
  rw [mv_sum_single]
  split_ifs with hn
  · rw [L.LH_apply (classA_SC M p hM j n).neg, L.mv_Gser p hM]
  · replace hn : n ∉ (PowerSeries.coeff j (L.Gser M p)).coeff.support := fun h => hn (hE j h)
    rw [Finsupp.notMem_support_iff] at hn
    change 0 = ((PowerSeries.coeff j (L.Gser M p)).coeff n).fn x
    rw [hn]
    rfl

/-- `ℰ^±(x + 𝒵^±) = x^{-2}`. -/
theorem tshift_Eser :
    tshift (DxR L.isOpen) (fixZ (DxR L.isOpen) (L.Yser M)) (L.Eser M)
      = PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2) := by
  have hZ0 := constantCoeff_fixZ (DxR L.isOpen) (L.constantCoeff_Yser M)
  have h := tshift_mul_eq_one (DxR L.isOpen) hZ0 (L.Eser_mul_sq M)
  rw [tshift_pow (DxR L.isOpen) hZ0,
    tshift_coord_sub_fixZ (DxR L.isOpen) (DxR_coordR L.isOpen) (L.constantCoeff_Yser M)] at h
  have hinv : PowerSeries.C (coordR L.Ω) ^ 2 * PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2)
      = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, coordR_mul_coordInvR, one_pow, map_one]
  calc tshift (DxR L.isOpen) (fixZ (DxR L.isOpen) (L.Yser M)) (L.Eser M)
      = tshift (DxR L.isOpen) (fixZ (DxR L.isOpen) (L.Yser M)) (L.Eser M)
        * (PowerSeries.C (coordR L.Ω) ^ 2 * PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2)) := by
        rw [hinv, mul_one]
    _ = PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2) := by
        rw [← mul_assoc, h, one_mul]

theorem DxR_PR : DxR L.isOpen (L.PR p) = 0 := DxR_trigR L.isOpen _ _

/-- **`[(1 - ṽ^±) ∂ₓ - i ∂_θ] B^± = -2p/x²`** (Step 4 of Section 11.4). -/
theorem eq_B (hM : M.Gap) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (L.Gser M p)).coeff.support ⊆ E j) :
    (1 - L.vser M) * liftD (DxR L.isOpen) (L.Bser M p E)
        - PowerSeries.C (algebraMap ℂ (TR L.Ω) I) * liftD DθR (L.Bser M p E)
      = PowerSeries.C (algebraMap ℂ (TR L.Ω) (-2) * L.PR p
          * coordInvR L.Ω L.zero_not_mem ^ 2) := by
  have hZ0 := constantCoeff_fixZ (DxR L.isOpen) (L.constantCoeff_Yser M)
  have h := transport (DxR L.isOpen) DθR (DθR_DxR L.isOpen) (L.constantCoeff_Yser M)
    (L.Btser M p E)
  rw [L.calD_Btser p hM hE] at h
  have hc : liftD (DxR L.isOpen) (PowerSeries.C (algebraMap ℂ (TR L.Ω) (-2) * L.PR p)) = 0 := by
    rw [liftD_C, Derivation.leibniz, Derivation.map_algebraMap, L.DxR_PR p, smul_zero, smul_zero,
      add_zero, map_zero]
  have hG : tshift (DxR L.isOpen) (fixZ (DxR L.isOpen) (L.Yser M)) (L.Gser M p)
      = PowerSeries.C (algebraMap ℂ (TR L.Ω) (-2) * L.PR p)
        * PowerSeries.C (coordInvR L.Ω L.zero_not_mem ^ 2) := by
    rw [Gser, tshift_mul (DxR L.isOpen) hZ0, tshift_of_liftD_eq_zero (DxR L.isOpen) _ hc,
      L.tshift_Eser]
  rw [hG, ← map_mul] at h
  exact h

/-- **`W^±` solves the linearized equation (11.9)** with `v = ṽ^±`:
`x [(1 - v) Wₓ - i W_θ] = (2 - 2v + x vₓ) W + p`. -/
theorem eq_11_9_W (hM : M.Gap) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (L.Gser M p)).coeff.support ⊆ E j) :
    PowerSeries.C (coordR L.Ω) * ((1 - L.vser M) * liftD (DxR L.isOpen) (L.Wser M p E)
        - PowerSeries.C (algebraMap ℂ (TR L.Ω) I) * liftD DθR (L.Wser M p E))
      = (2 - 2 * L.vser M + PowerSeries.C (coordR L.Ω) * liftD (DxR L.isOpen) (L.vser M))
          * L.Wser M p E + PowerSeries.C (L.PR p) := by
  have hcomm : ∀ a, DxR L.isOpen (DθR a) = DθR (DxR L.isOpen a) := fun a =>
    (DθR_DxR L.isOpen a).symm
  set e := PowerSeries.C (coordR L.Ω) with he
  set ι := PowerSeries.C (coordInvR L.Ω L.zero_not_mem) with hι
  set P := PowerSeries.C (L.PR p) with hP
  set c4 := PowerSeries.C (algebraMap ℂ (TR L.Ω) (1 / 4)) with hc4
  set m2 := PowerSeries.C (algebraMap ℂ (TR L.Ω) (-2)) with hm2
  set i := PowerSeries.C (algebraMap ℂ (TR L.Ω) I) with hi
  set B := L.Bser M p E with hB
  set v := L.vser M with hv
  have hDe : liftD (DxR L.isOpen) e = 1 := by rw [he, liftD_C, DxR_coordR, map_one]
  have hΘe : liftD DθR e = 0 := by rw [he, liftD_C, DθR_coordR, map_zero]
  have hDι : liftD (DxR L.isOpen) ι = -ι ^ 2 := by
    rw [hι, liftD_C, DxR_coordInvR, map_neg, map_pow]
  have hDP : liftD (DxR L.isOpen) P = 0 := by rw [hP, liftD_C, L.DxR_PR p, map_zero]
  have hDc4 : liftD (DxR L.isOpen) c4 = 0 := liftD_C_algebraMap _ _
  have hΘc4 : liftD DθR c4 = 0 := liftD_C_algebraMap _ _
  have hDm2 : liftD (DxR L.isOpen) m2 = 0 := liftD_C_algebraMap _ _
  have hDi : liftD (DxR L.isOpen) i = 0 := liftD_C_algebraMap _ _
  have heι : e * ι = 1 := by rw [he, hι, ← map_mul, coordR_mul_coordInvR, map_one]
  have h4 : (4 : (TR L.Ω)⟦X⟧) * c4 = 1 := by
    rw [hc4, ← map_ofNat (PowerSeries.C (R := TR L.Ω)) 4, ← map_ofNat (algebraMap ℂ (TR L.Ω)) 4,
      ← map_mul, ← map_mul, show (4 : ℂ) * (1 / 4) = 1 by norm_num, map_one, map_one]
  have hm2' : m2 = -2 := by
    rw [hm2, map_neg, map_neg, map_ofNat, map_ofNat]
  have hW : L.Wser M p E = c4 * e ^ 2 * liftD (DxR L.isOpen) B := by
    rw [Wser, map_mul, map_pow]
  have hDW : liftD (DxR L.isOpen) (c4 * e ^ 2 * liftD (DxR L.isOpen) B)
      = c4 * (2 * e * liftD (DxR L.isOpen) B
        + e ^ 2 * liftD (DxR L.isOpen) (liftD (DxR L.isOpen) B)) := by
    rw [liftD_mul, liftD_mul, hDc4, pow_two, liftD_mul, hDe]
    ring
  have hΘW : liftD DθR (c4 * e ^ 2 * liftD (DxR L.isOpen) B)
      = c4 * e ^ 2 * liftD DθR (liftD (DxR L.isOpen) B) := by
    rw [liftD_mul, liftD_mul, hΘc4, pow_two, liftD_mul, hΘe]
    ring
  -- the derivative of the equation for `B`
  have hstar := L.eq_B p hM hE
  rw [map_mul, map_mul, map_pow, ← hv, ← hB, ← hi, ← hm2, ← hP, ← hι] at hstar
  have hL : liftD (DxR L.isOpen) ((1 - v) * liftD (DxR L.isOpen) B - i * liftD DθR B)
      = -liftD (DxR L.isOpen) v * liftD (DxR L.isOpen) B
        + (1 - v) * liftD (DxR L.isOpen) (liftD (DxR L.isOpen) B)
        - i * liftD DθR (liftD (DxR L.isOpen) B) := by
    rw [map_sub, liftD_mul, liftD_mul, map_sub, liftD_one, hDi, liftD_comm _ _ hcomm]
    ring
  have hR : liftD (DxR L.isOpen) (m2 * P * ι ^ 2) = m2 * P * (-2 * ι ^ 3) := by
    rw [liftD_mul, liftD_mul, hDm2, hDP, pow_two, liftD_mul, hDι]
    ring
  have hstar' : -liftD (DxR L.isOpen) v * liftD (DxR L.isOpen) B
      + (1 - v) * liftD (DxR L.isOpen) (liftD (DxR L.isOpen) B)
      - i * liftD DθR (liftD (DxR L.isOpen) B) = m2 * P * (-2 * ι ^ 3) := by
    rw [← hL, ← hR, hstar]
  rw [hW, hDW, hΘW]
  linear_combination (c4 * e ^ 3) * hstar' + (-2 * c4 * e ^ 3 * ι ^ 3 * P) * hm2'
    + (4 * c4 * ((e * ι) ^ 2 + e * ι + 1) * P) * heι + P * h4

end LapT

end Separatrix.Laplace
