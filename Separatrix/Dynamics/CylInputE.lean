module

public import Separatrix.Dynamics.CylInputD

/-!
# S3, fifth part: the profiles `cSF` and `cFr`

* `s3_TF_per`, `s3_TF_perPi`, `s3_TF_indep`: the periods of `TF c ω` in `θ` and the independence of
  `x` through the support of the profile.
* `s3_K_even`: `K = 1 + Σ_k c_k e^{ik·α}` is even if `c_{-k} = c_k`.
* `s3_cSF_*`, `s3_cFr_*`: the summability, the symmetry and the support of the two profiles.
* `s3_slowS_cSF_le`: `|S(x)| ≤ C|τ||x|²` for `f̄₀ = 0`; `s3_slowS_cFr`: `S = 0` for the frozen
  profile.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Periods and support -/

section

variable {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ}

/-- `TF c ω` has the period `2π` in `θ`. -/
theorem s3_TF_per (u x θ : ℂ) : Two.TF c ω (u, x, θ + 2 * π) = Two.TF c ω (u, x, θ) := by
  unfold Two.TF
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  unfold Two.eK
  simp only
  have e : I * ((k.1 : ℂ) * x + (k.2 : ℂ) * (θ + 2 * π))
      = I * ((k.1 : ℂ) * x + (k.2 : ℂ) * θ) + (k.2 : ℂ) * (2 * π * I) := by ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `TF c ω` has the period `π` in `θ` if the coefficients with odd `k₂` vanish. -/
theorem s3_TF_perPi (hc : ∀ k : ℤ × ℤ, Odd k.2 → c k = 0) (u x θ : ℂ) :
    Two.TF c ω (u, x, θ + π) = Two.TF c ω (u, x, θ) := by
  have hsupp := Two.WT_support (P := fun k : ℤ × ℤ => Even k.2) (fun k l h1 h2 => by
    have h3 : Even (k.2 - l.2) := h2
    have h4 := h3.add h1
    rwa [sub_add_cancel] at h4) (c := c) (ω := ω)
    (fun k hk => hc k (Int.not_even_iff_odd.mp hk))
  unfold Two.TF
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : Even k.2
  · congr 1
    obtain ⟨j, hj⟩ := hk
    unfold Two.eK
    simp only
    have e : I * ((k.1 : ℂ) * x + (k.2 : ℂ) * (θ + π))
        = I * ((k.1 : ℂ) * x + (k.2 : ℂ) * θ) + (j : ℂ) * (2 * π * I) := by
      rw [hj]
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp only [(hsupp k hk u).2, zero_mul]

/-- `TF c ω` does not depend on `x` if the coefficients with `k₁ ≠ 0` vanish. -/
theorem s3_TF_indep (hc : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c k = 0) (u x x' θ : ℂ) :
    Two.TF c ω (u, x, θ) = Two.TF c ω (u, x', θ) := by
  have hsupp := Two.WT_support (P := fun k : ℤ × ℤ => k.1 = 0) (fun k l h1 h2 => by
    have h3 : k.1 - l.1 = 0 := h2
    have h4 : l.1 = 0 := h1
    change k.1 = 0
    omega) (c := c) (ω := ω) (fun k hk => hc k hk)
  unfold Two.TF
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : k.1 = 0
  · congr 1
    unfold Two.eK
    simp only [hk, Int.cast_zero, zero_mul]
  · simp only [(hsupp k hk u).2, zero_mul]

/-- The profile is even if `c_{-k} = c_k`. -/
theorem s3_K_even (hc : ∀ k, c (-k) = c k) (α : ℂ × ℂ) :
    (1 + ∑' k, c k * Two.eK k (-α)) = 1 + ∑' k, c k * Two.eK k α := by
  congr 1
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (fun k => c k * Two.eK k (-α))]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, Two.eK_neg, hc]

end

/-! ## The profile with two angles -/

section

variable {M : TrigPoly} {f : TrigPoly2} {μ τ z : ℂ}

theorem s3_cSF_support (k : ℤ × ℤ) (hk : k ∉ (Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ))
      (M.deg + f.deg : ℕ) ×ˢ Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ)) (M.deg + f.deg : ℕ))) :
    cSF M f μ τ z k = 0 := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hk
  unfold cSF
  have h1 : f.coeff k = 0 := by
    refine f.coeff_eq_zero k ?_
    by_contra h
    push Not at h
    obtain ⟨h2, h3⟩ := h
    rw [abs_le] at h2 h3
    refine hk ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> omega
  by_cases h2 : k.1 = 0
  · have h3 : M.coeff k.2 = 0 := by
      refine M.coeff_eq_zero k.2 ?_
      by_contra h
      rw [not_lt, abs_le] at h
      refine hk ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> omega
    rw [h1, h3]
    simp
  · rw [h1, ite_eq_right h2]
    simp

theorem s3_cSF_summable : Summable fun k => Two.wtS 2 k * ‖cSF M f μ τ z k‖ := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ))
      (M.deg + f.deg : ℕ) ×ˢ Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ)) (M.deg + f.deg : ℕ))
    fun k hk => ?_
  rw [s3_cSF_support k hk, norm_zero, mul_zero]

theorem s3_cSF_neg (k : ℤ × ℤ) : cSF M f μ τ z (-k) = cSF M f μ τ z k := by
  unfold cSF
  rw [f.coeff_neg, Prod.fst_neg, Prod.snd_neg, M.coeff_neg]
  simp only [neg_eq_zero]

theorem s3_cSF_zero_odd (hM : M.PeriodPi) (k : ℤ × ℤ) (hk : Odd k.2) : cSF M f μ τ 0 k = 0 := by
  have h1 : k.2 ≠ 0 := fun h0 => by
    rw [h0] at hk
    exact absurd hk (by decide)
  unfold cSF
  rw [hM k.2 hk, ite_eq_right h1]
  simp

/-- The slow part of `cSF` is `τ Σ_j f̂_{j,0} e^{ijx}`. -/
theorem s3_slowS_cSF (hM0 : M.MeanZero) (x : ℂ) :
    s3_slowS (cSF M f μ τ z) x
      = τ * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, 0) : ℂ) * cexp (I * j * x) := by
  unfold s3_slowS
  have hM' : M.coeff 0 = 0 := hM0
  have h1 : HasSum (fun k : ℤ × ℤ => if k.2 = 0 then cSF M f μ τ z k * Two.eK k (x, 0) else 0)
      (∑ k ∈ Finset.Icc (-(f.deg : ℤ)) f.deg ×ˢ ({0} : Finset ℤ),
        if k.2 = 0 then cSF M f μ τ z k * Two.eK k (x, 0) else 0) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    split_ifs with h2
    · have h3 : f.coeff k = 0 := by
        refine f.coeff_eq_zero k (Or.inl ?_)
        by_contra h
        rw [not_lt, abs_le] at h
        exact hk (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h, Finset.mem_singleton.mpr h2⟩)
      unfold cSF
      rw [h3, h2, hM']
      simp
    · rfl
  rw [h1.tsum_eq, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_singleton, ite_eq_left rfl]
  unfold cSF Two.eK
  simp only [ite_true, hM', ofReal_zero, mul_zero, ite_self, zero_add, Int.cast_zero, add_zero]
  rw [mul_assoc, mul_assoc]

/-- **The slow part near `x = 0`**: `|S(x)| ≤ C|τ||x|²` if `f̄₀ = 0`. -/
theorem s3_slowS_cSF_le (hM0 : M.MeanZero) (hf0 : f.f0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ τ z x : ℂ, ‖x‖ ≤ 2 →
      ‖s3_slowS (cSF M f μ τ z) x‖ ≤ C * ‖τ‖ * ‖x‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := s3_slow_sum_le f.deg (fun j => f.coeff (j, 0)) (fun j => by
    have := f.coeff_neg (j, 0)
    simpa using this) hf0
  refine ⟨C, hC, fun μ τ z x hx => ?_⟩
  rw [s3_slowS_cSF hM0, norm_mul]
  calc _ ≤ ‖τ‖ * (C * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (h1 x hx) (norm_nonneg _)
    _ = _ := by ring

/-! ## The frozen profile -/

theorem s3_cFr_fst (k : ℤ × ℤ) (hk : k.1 ≠ 0) : cFr M f μ z k = 0 := by
  unfold cFr
  rw [ite_eq_right fun h => hk h.1]

theorem s3_cFr_support (k : ℤ × ℤ) (hk : k ∉ (Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ))
      (M.deg + f.deg : ℕ) ×ˢ Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ)) (M.deg + f.deg : ℕ))) :
    cFr M f μ z k = 0 := by
  by_cases h1 : k.1 = 0
  · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hk
    have h2 : ((M.deg + f.deg : ℕ) : ℤ) < |k.2| := by
      by_contra h
      rw [not_lt, abs_le] at h
      refine hk ⟨⟨?_, ?_⟩, h⟩ <;> rw [h1] <;> push_cast <;> omega
    push_cast at h2
    unfold cFr
    split_ifs
    · rw [M.coeff_eq_zero k.2 (by omega), Finset.sum_eq_zero fun j _ => by
        rw [f.coeff_eq_zero (j, k.2) (Or.inr (by simp only; omega)), ofReal_zero]]
      simp
    · rfl
  · exact s3_cFr_fst k h1

theorem s3_cFr_summable : Summable fun k => Two.wtS 2 k * ‖cFr M f μ z k‖ := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ))
      (M.deg + f.deg : ℕ) ×ˢ Finset.Icc (-((M.deg + f.deg : ℕ) : ℤ)) (M.deg + f.deg : ℕ))
    fun k hk => ?_
  rw [s3_cFr_support k hk, norm_zero, mul_zero]

theorem s3_cFr_neg (k : ℤ × ℤ) : cFr M f μ z (-k) = cFr M f μ z k := by
  have h1 : ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, -k.2) : ℂ)
      = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, k.2) : ℂ) := by
    refine Finset.sum_nbij' (fun j => -j) (fun j => -j) (fun j hj => ?_) (fun j hj => ?_)
      (fun j _ => neg_neg j) (fun j _ => neg_neg j) (fun j _ => ?_)
    · rw [Finset.mem_Icc] at hj ⊢
      constructor <;> omega
    · rw [Finset.mem_Icc] at hj ⊢
      constructor <;> omega
    · have h2 := f.coeff_neg (-j, k.2)
      simp only [Prod.neg_mk, neg_neg] at h2
      rw [h2]
  unfold cFr
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, ne_eq, M.coeff_neg, h1]

theorem s3_cFr_zero_odd (hM : M.PeriodPi) (k : ℤ × ℤ) (hk : Odd k.2) : cFr M f μ 0 k = 0 := by
  unfold cFr
  rw [hM k.2 hk]
  simp

/-- The slow part of the frozen profile is zero. -/
theorem s3_slowS_cFr (x : ℂ) : s3_slowS (cFr M f μ z) x = 0 := by
  unfold s3_slowS
  have h1 : ∀ k : ℤ × ℤ, (if k.2 = 0 then cFr M f μ z k * Two.eK k (x, 0) else 0) = 0 := fun k => by
    split_ifs with hk
    · unfold cFr
      rw [ite_eq_right fun h => h.2 hk, zero_mul]
    · rfl
  simp only [h1, tsum_zero]

end

end Separatrix.Dynamics.Cyl
