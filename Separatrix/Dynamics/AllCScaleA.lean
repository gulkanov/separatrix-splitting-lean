module

public import Separatrix.Dynamics.HalfUniform

/-!
# S10a. The mean of `f(0, ·)` as a part of the frequency of the pendulum

The Hamiltonian (1.1) contains the sum `Jg² + εf(α) + ε'm(2α₂)`. If a constant is moved from the
perturbation to `Jg²`, neither the trajectories nor the actions (1.3) change.

* `TrigPoly2.sub0 f = f - f̄₀`; `f0_sub0`, `Af_sub0`, `pf_sub0`: its mean over `θ` at `x = 0` is
  zero, and `A_f`, `p_f` are the same.
* `SplitAt.of_sum_eq`: the statement about the splitting depends only on `Jg² + V`.
* `SplitAt.mono`: the change of the main term and of the bound of the error.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The polynomial `f - f̄₀` -/

/-- `f - f̄₀`: only the coefficient with the index `(0, 0)` is changed. -/
def TrigPoly2.sub0 (f : TrigPoly2) : TrigPoly2 where
  coeff k := f.coeff k - if k = 0 then f.f0 else 0
  deg := f.deg
  coeff_neg k := by simp only [neg_eq_zero, f.coeff_neg]
  coeff_eq_zero k hk := by
    have h0 : k ≠ 0 := by
      rintro rfl
      simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, or_self] at hk
      omega
    rw [f.coeff_eq_zero k hk, ite_eq_right h0, sub_zero]

/-- The coefficients of `f - f̄₀`. -/
theorem coeff_sub0 (f : TrigPoly2) (k : ℤ × ℤ) :
    f.sub0.coeff k = f.coeff k - if k = 0 then f.f0 else 0 := rfl

/-- The index `0` belongs to the range of summation. -/
theorem s10_zero_mem_Icc_deg (d : ℕ) : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) d :=
  Finset.mem_Icc.mpr ⟨by simp, by simp⟩

/-- The mean of `f(0, ·) - f̄₀` is zero. -/
theorem f0_sub0 (f : TrigPoly2) : f.sub0.f0 = 0 := by
  have h1 : ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      (if ((j, 0) : ℤ × ℤ) = 0 then f.f0 else 0) = f.f0 := by
    rw [Finset.sum_eq_single 0]
    · exact ite_eq_left rfl
    · exact fun j _ hj => ite_eq_right fun h => hj (congrArg Prod.fst h)
    · exact fun h => absurd (s10_zero_mem_Icc_deg f.deg) h
  change ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.sub0.coeff (j, 0) = 0
  simp only [coeff_sub0]
  rw [Finset.sum_sub_distrib, h1]
  exact sub_self _

/-- `A_f` does not contain the coefficient `f̂_{0,0}`. -/
theorem Af_sub0 (f : TrigPoly2) : f.sub0.Af = f.Af := by
  unfold TrigPoly2.Af
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub0]
  by_cases hj : j = 0
  · simp [hj]
  · rw [ite_eq_right fun h => hj (congrArg Prod.fst h), sub_zero]

/-- `p_f` does not contain the coefficient `f̂_{0,0}`. -/
theorem pf_sub0 (f : TrigPoly2) : f.sub0.pf = f.pf := by
  refine trigPoly_ext (fun ℓ => ?_) rfl
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.sub0.coeff (j, ℓ) else 0)
    = if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0
  split_ifs with h
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : ((j, ℓ) : ℤ × ℤ) ≠ 0 := fun h1 => by
      have h2 : ℓ = 0 := congrArg Prod.snd h1
      omega
    rw [coeff_sub0, ite_eq_right h0, sub_zero]
  · rfl

/-- `(f - f̄₀)(α) = f(α) - f̄₀` for real `α`. -/
theorem trigR2_sub0 (f : TrigPoly2) (α : ℝ × ℝ) : trigR2 f.sub0 α = trigR2 f α - f.f0 := by
  have h1 : ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      (if ((j, ℓ) : ℤ × ℤ) = 0 then f.f0 else 0) * Real.cos (j * α.1 + ℓ * α.2) = f.f0 := by
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · rw [ite_eq_left (show ((0, 0) : ℤ × ℤ) = 0 from rfl)]
      simp
    · intro ℓ _ hℓ
      rw [ite_eq_right fun h => hℓ (congrArg Prod.snd h), zero_mul]
    · exact fun h => absurd (s10_zero_mem_Icc_deg f.deg) h
    · intro j _ hj
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [ite_eq_right fun h => hj (congrArg Prod.fst h), zero_mul]
    · exact fun h => absurd (s10_zero_mem_Icc_deg f.deg) h
  have h2 : trigR2 f.sub0 α = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, ℓ) * Real.cos (j * α.1 + ℓ * α.2)
        - (if ((j, ℓ) : ℤ × ℤ) = 0 then f.f0 else 0) * Real.cos (j * α.1 + ℓ * α.2)) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
    rw [coeff_sub0, sub_mul]
  rw [h2]
  simp only [Finset.sum_sub_distrib]
  rw [h1]
  rfl

/-- The perturbation with `f - f̄₀` differs by the constant `ε f̄₀`. -/
theorem Vpert_sub0 (f : TrigPoly2) (m : ℝ → ℝ) (ε ε' : ℝ) (β : ℝ × ℝ) :
    Vpert ε ε' (trigR2 f) m β = Vpert ε ε' (trigR2 f.sub0) m β + ε * f.f0 := by
  unfold Vpert
  rw [trigR2_sub0]
  ring

/-- The mean `f̄₀` does not change under `α₂ ↦ -α₂`. -/
theorem f0_reflTP (f : TrigPoly2) : (reflTP f).f0 = f.f0 := by
  unfold TrigPoly2.f0
  refine Finset.sum_congr rfl fun j _ => ?_
  change f.coeff (j, -0) = f.coeff (j, 0)
  rw [neg_zero]

/-! ## The systems with the same sum `Jg² + V` -/

section

variable {J g g' : ℝ} {V V' : ℝ × ℝ → ℝ} {ω α : ℝ × ℝ}

/-- The trajectories of `W^u` depend only on the sum `Jg² + V`. -/
theorem IsWuTraj.of_sum_eq (hV : ∀ β, J * g ^ 2 + V β = J * g' ^ 2 + V' β) {φ I : ℝ → ℝ}
    (h : IsWuTraj J g V ω α φ I) : IsWuTraj J g' V' ω α φ I :=
  ⟨h.cont_φ, h.cont_I, h.deriv_φ, fun t ht => by rw [← hV]; exact h.deriv_I t ht, h.arrival,
    h.first, h.lim_φ, h.lim_I⟩

/-- The trajectories of `W^s` depend only on the sum `Jg² + V`. -/
theorem IsWsTraj.of_sum_eq (hV : ∀ β, J * g ^ 2 + V β = J * g' ^ 2 + V' β) {φ I : ℝ → ℝ}
    (h : IsWsTraj J g V ω α φ I) : IsWsTraj J g' V' ω α φ I :=
  ⟨h.cont_φ, h.cont_I, h.deriv_φ, fun t ht => by rw [← hV]; exact h.deriv_I t ht, h.arrival,
    h.last, h.lim_φ, h.lim_I⟩

/-- The gradients of the two perturbations are the same. -/
theorem fderiv_of_sum_eq (hV : ∀ β, J * g ^ 2 + V β = J * g' ^ 2 + V' β) (β : ℝ × ℝ) :
    fderiv ℝ V β = fderiv ℝ V' β := by
  have e : V = fun β => V' β + (J * g' ^ 2 - J * g ^ 2) := by
    funext β
    linarith [hV β]
  rw [e, fderiv_add_const]

/-- **The splitting depends only on the sum `Jg² + V`.** -/
theorem SplitAt.of_sum_eq (hV : ∀ β, J * g ^ 2 + V β = J * g' ^ 2 + V' β) {D E : ℝ}
    (h : SplitAt J g V ω D E) : SplitAt J g' V' ω D E := by
  have hV' : ∀ β, J * g' ^ 2 + V' β = J * g ^ 2 + V β := fun β => (hV β).symm
  have hd : ∀ β, fderiv ℝ V' β = fderiv ℝ V β := fderiv_of_sum_eq hV'
  have eU : actU V' ω = actU V ω := by
    funext α φ
    simp only [actU, hd]
  have eS : actS V' ω = actS V ω := by
    funext α φ
    simp only [actS, hd]
  refine ⟨fun α => ?_, fun φu Iu φs Is hu hs => ?_⟩
  · obtain ⟨⟨φ, I, h1, h2, h3⟩, φ', I', h1', h2', h3'⟩ := h.1 α
    simp only [hd]
    exact ⟨⟨φ, I, h1.of_sum_eq hV, fun ψ Y hψ => h2 ψ Y (hψ.of_sum_eq hV'), h3⟩,
      φ', I', h1'.of_sum_eq hV, fun ψ Y hψ => h2' ψ Y (hψ.of_sum_eq hV'), h3'⟩
  · have h4 := h.2 φu Iu φs Is (fun α => (hu α).of_sum_eq hV') fun α => (hs α).of_sum_eq hV'
    simp only [splitDet, eU, eS] at h4 ⊢
    exact h4

/-- The change of the main term and of the bound of the error. -/
theorem SplitAt.mono {D E D' E' : ℝ} (h : SplitAt J g V ω D E) (hE : |D - D'| + E ≤ E') :
    SplitAt J g V ω D' E' := by
  refine ⟨h.1, fun φu Iu φs Is hu hs => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 φu Iu φs Is hu hs
  refine ⟨h1, ?_⟩
  have h3 := abs_sub_le (splitDet V ω φu φs) D D'
  linarith

end

end Separatrix.Dynamics
