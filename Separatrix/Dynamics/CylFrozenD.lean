module

public import Separatrix.Dynamics.CylFrozenC

/-!
# S2, part d. The series in `(x, θ)` and the profiles at `x = 0`

* `s2_eK_sub_le`: `|e^{ik·(x,θ)} - e^{ik·(0,θ)}| ≤ |x| e^{2|k|}` for `|x| ≤ 1/2`, `|Im θ| < 1`.
* `s2_series_x`: **the dependence on `x`**: `|Σ_k F_k (e^{ik·(x,θ)} - e^{ik·(0,θ)})| ≤ |x| m ‖S‖₂`
  if `|F_k| ≤ m S_k`; `s2_series_zero`: the series at `x = 0` through the sums over `k₁`.
* `s2_cSF_sum`: **the profiles coincide at `x = 0`**: `Σ_j c_{(j,ℓ)}` is the same for `cSF` and
  `cFr` if `f̄₀ = 0` and `M` has zero mean.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The series in the angles -/

/-- `e^{ik·(0,θ)}` depends only on `k₂`. -/
theorem s2_eK_zero (j ℓ : ℤ) (θ : ℂ) : Two.eK (j, ℓ) (0, θ) = Two.eK (0, ℓ) (0, θ) := by
  unfold Two.eK
  congr 1
  push_cast
  ring

/-- The points used below lie in the strip `|Im α| < 1`. -/
theorem s2_mem_polyStrip {x θ : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hθ : θ ∈ strip 1) :
    ((x, θ) : ℂ × ℂ) ∈ polyStrip 1 := by
  refine ⟨?_, hθ⟩
  have h1 := Complex.abs_im_le_norm x
  change |x.im| < 1
  linarith

/-- `|e^{ik·(x,θ)} - e^{ik·(0,θ)}| ≤ |x| e^{2|k|}`. -/
theorem s2_eK_sub_le (k : ℤ × ℤ) {x θ : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hθ : θ ∈ strip 1) :
    ‖Two.eK k (x, θ) - Two.eK k (0, θ)‖ ≤ ‖x‖ * Two.wtS 2 k := by
  have e : Two.eK k (x, θ) - Two.eK k (0, θ)
      = (cexp (I * k.1 * x) - 1) * Two.eK (0, k.2) (0, θ) := by
    have h1 : Two.eK k (x, θ) = cexp (I * k.1 * x) * Two.eK (0, k.2) (0, θ) := by
      unfold Two.eK
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, s2_eK_zero k.1 k.2 θ]
    ring
  have h0 : ((0, θ) : ℂ × ℂ) ∈ polyStrip 1 := s2_mem_polyStrip (by simp) hθ
  have h2 : ‖Two.eK (0, k.2) (0, θ)‖ ≤ wtS 1 k.2 := by
    have h3 := Two.norm_eK_le h0 (0, k.2)
    rw [s2_wtS_mul] at h3
    have h4 : wtS 1 0 = 1 := by simp [wtS]
    rwa [h4, one_mul] at h3
  have h3 : ‖cexp (I * k.1 * x) - 1‖ ≤ ‖x‖ * wtS 2 k.1 := by
    have h4 := Complex.norm_exp_sub_sum_le_norm_mul_exp (I * k.1 * x) 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one] at h4
    have h5 : ‖I * (k.1 : ℂ) * x‖ = |(k.1 : ℝ)| * ‖x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [h5] at h4
    have h6 := abs_nonneg (k.1 : ℝ)
    have h7 : |(k.1 : ℝ)| ≤ Real.exp |(k.1 : ℝ)| := by
      have := Real.add_one_le_exp |(k.1 : ℝ)|
      linarith
    have h8 : Real.exp (|(k.1 : ℝ)| * ‖x‖) ≤ Real.exp |(k.1 : ℝ)| :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖cexp (I * k.1 * x) - 1‖ ≤ |(k.1 : ℝ)| * ‖x‖ * Real.exp (|(k.1 : ℝ)| * ‖x‖) := h4
      _ ≤ Real.exp |(k.1 : ℝ)| * ‖x‖ * Real.exp |(k.1 : ℝ)| := by gcongr
      _ = ‖x‖ * wtS 2 k.1 := by
          unfold wtS
          rw [two_mul, Real.exp_add]
          ring
  have h9 : wtS 1 k.2 ≤ wtS 2 k.2 := by
    unfold wtS
    apply Real.exp_le_exp.mpr
    have := abs_nonneg (k.2 : ℝ)
    linarith
  rw [e, norm_mul]
  calc ‖cexp (I * k.1 * x) - 1‖ * ‖Two.eK (0, k.2) (0, θ)‖
      ≤ (‖x‖ * wtS 2 k.1) * wtS 2 k.2 :=
        mul_le_mul h3 (h2.trans h9) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (wtS_pos _ _).le)
    _ = ‖x‖ * Two.wtS 2 k := by
        have h10 : Two.wtS 2 k = wtS 2 k.1 * wtS 2 k.2 := s2_wtS_mul 2 k.1 k.2
        rw [h10]
        ring

section

variable {S : ℤ × ℤ → ℝ} {F : ℤ × ℤ → ℂ} {m : ℝ}

/-- The series `Σ_k F_k e^{ik·α}` converges absolutely for `|Im α| < 1`. -/
theorem s2_series_summable (hS0 : ∀ k, 0 ≤ S k) (hSs : Summable fun k => Two.wtS 2 k * S k)
    (hm : 0 ≤ m) (hF : ∀ k, ‖F k‖ ≤ m * S k) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    Summable fun k => F k * Two.eK k α := by
  refine Summable.of_norm_bounded (hSs.mul_left m) fun k => ?_
  have h1 : Two.wtS 1 k ≤ Two.wtS 2 k := by
    unfold Two.wtS
    apply Real.exp_le_exp.mpr
    have := kabs_nonneg k
    linarith
  rw [norm_mul]
  calc ‖F k‖ * ‖Two.eK k α‖ ≤ (m * S k) * Two.wtS 2 k :=
        mul_le_mul (hF k) ((Two.norm_eK_le hα k).trans h1) (norm_nonneg _)
          (mul_nonneg hm (hS0 k))
    _ = m * (Two.wtS 2 k * S k) := by ring

/-- **The dependence on `x`** of a series with the bounds `|F_k| ≤ m S_k`. -/
theorem s2_series_x (hS0 : ∀ k, 0 ≤ S k) (hSs : Summable fun k => Two.wtS 2 k * S k)
    (hm : 0 ≤ m) (hF : ∀ k, ‖F k‖ ≤ m * S k) {x θ : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hθ : θ ∈ strip 1) :
    ‖(∑' k, F k * Two.eK k (x, θ)) - ∑' k, F k * Two.eK k (0, θ)‖
      ≤ ‖x‖ * (m * Two.nrmS 2 S) := by
  have h1 := s2_series_summable hS0 hSs hm hF (s2_mem_polyStrip hx hθ)
  have h2 := s2_series_summable hS0 hSs hm hF (s2_mem_polyStrip (x := 0) (by simp) hθ)
  rw [← h1.tsum_sub h2, ← mul_assoc]
  refine tsum_of_norm_bounded (hSs.hasSum.mul_left (‖x‖ * m)) fun k => ?_
  rw [← mul_sub, norm_mul]
  calc ‖F k‖ * ‖Two.eK k (x, θ) - Two.eK k (0, θ)‖ ≤ (m * S k) * (‖x‖ * Two.wtS 2 k) :=
        mul_le_mul (hF k) (s2_eK_sub_le k hx hθ) (norm_nonneg _) (mul_nonneg hm (hS0 k))
    _ = ‖x‖ * m * (Two.wtS 2 k * S k) := by ring

end

/-- **The series at `x = 0`** through the sums over `k₁`. -/
theorem s2_series_zero {F F' : ℤ × ℤ → ℂ} {θ : ℂ} (hθ : θ ∈ strip 1)
    (hF : Summable fun k => F k * Two.eK k (0, θ))
    (hF' : Summable fun k => F' k * Two.eK k (0, θ)) {Z : ℤ → ℝ}
    (hZs : Summable fun ℓ => wtS 1 ℓ * Z ℓ) {m : ℝ}
    (hb : ∀ ℓ : ℤ, ‖(∑' j : ℤ, F (j, ℓ)) - ∑' j : ℤ, F' (j, ℓ)‖ ≤ m * Z ℓ) :
    ‖(∑' k, F k * Two.eK k (0, θ)) - ∑' k, F' k * Two.eK k (0, θ)‖ ≤ m * nrmS 1 Z := by
  have h0 : ((0, θ) : ℂ × ℂ) ∈ polyStrip 1 := s2_mem_polyStrip (by simp) hθ
  have hred : ∀ G : ℤ × ℤ → ℂ, ∀ ℓ : ℤ, ∑' j : ℤ, G (j, ℓ) * Two.eK (j, ℓ) (0, θ)
      = (∑' j : ℤ, G (j, ℓ)) * Two.eK (0, ℓ) (0, θ) := fun G ℓ => by
    rw [← tsum_mul_right]
    exact tsum_congr fun j => by rw [s2_eK_zero]
  obtain ⟨h1, h2⟩ := s2_tsum_snd hF
  obtain ⟨h3, h4⟩ := s2_tsum_snd hF'
  simp only [hred] at h1 h2 h3 h4
  rw [h2, h4, ← h1.tsum_sub h3]
  refine tsum_of_norm_bounded (hZs.hasSum.mul_left m) fun ℓ => ?_
  have h5 : ‖Two.eK (0, ℓ) (0, θ)‖ ≤ wtS 1 ℓ := by
    have h6 := Two.norm_eK_le h0 (0, ℓ)
    rw [s2_wtS_mul] at h6
    have h7 : wtS 1 0 = 1 := by simp [wtS]
    rwa [h7, one_mul] at h6
  rw [← sub_mul, norm_mul]
  calc ‖(∑' j : ℤ, F (j, ℓ)) - ∑' j : ℤ, F' (j, ℓ)‖ * ‖Two.eK (0, ℓ) (0, θ)‖
      ≤ (m * Z ℓ) * wtS 1 ℓ :=
        mul_le_mul (hb ℓ) h5 (norm_nonneg _) ((norm_nonneg _).trans (hb ℓ))
    _ = m * (wtS 1 ℓ * Z ℓ) := by ring

/-! ## The profiles at `x = 0` -/

/-- The Fourier coefficients of the profile `cSF` have a finite support. -/
theorem s2_cSF_summable (M : TrigPoly) (f : TrigPoly2) (μ τ z : ℂ) : Summable (cSF M f μ τ z) := by
  have h1 : Summable fun k : ℤ × ℤ => if k.1 = 0 then μ * (M.coeff k.2 : ℂ) else 0 := by
    apply summable_of_ne_finset_zero (s := {0} ×ˢ Finset.Icc (-(M.deg : ℤ)) M.deg)
    intro k hk
    split_ifs with h
    · have h1 : k.2 ∉ Finset.Icc (-(M.deg : ℤ)) M.deg := fun h2 =>
        hk (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, h2⟩)
      rw [coeff_support M _ h1]
      simp
    · rfl
  have h2 : Summable fun k : ℤ × ℤ => (if k.2 = 0 then τ else z) * (f.coeff k : ℂ) := by
    apply summable_of_ne_finset_zero
      (s := Finset.Icc (-(f.deg : ℤ)) f.deg ×ˢ Finset.Icc (-(f.deg : ℤ)) f.deg)
    intro k hk
    rw [Two.coeff2_support f k hk]
    simp
  exact h1.add h2

/-- The Fourier coefficients of the frozen profile have a finite support. -/
theorem s2_cFr_summable (M : TrigPoly) (f : TrigPoly2) (μ z : ℂ) : Summable (cFr M f μ z) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = max M.deg f.deg := ⟨_, rfl⟩
  apply summable_of_ne_finset_zero (s := {0} ×ˢ Finset.Icc (-(d : ℤ)) d)
  intro k hk
  unfold cFr
  split_ifs with h
  · have h1 : k.2 ∉ Finset.Icc (-(d : ℤ)) d := fun h2 =>
      hk (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h.1, h2⟩)
    have h2 : (d : ℤ) < |k.2| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h1
      rw [lt_abs]
      omega
    have h3 : (M.deg : ℤ) ≤ d := by
      rw [hd]
      exact_mod_cast le_max_left _ _
    have h4 : (f.deg : ℤ) ≤ d := by
      rw [hd]
      exact_mod_cast le_max_right _ _
    rw [M.coeff_eq_zero k.2 (by omega), Finset.sum_eq_zero fun j _ => by
      rw [f.coeff_eq_zero (j, k.2) (Or.inr (by change (f.deg : ℤ) < |k.2|; omega))]
      simp]
    simp
  · rfl

/-- **The profiles `cSF` and `cFr` coincide at `x = 0`** if the mean of the slow part vanishes
there and `M` has zero mean. -/
theorem s2_cSF_sum {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) (hf0 : f.f0 = 0)
    (μ τ z : ℂ) (ℓ : ℤ) : ∑' j : ℤ, cSF M f μ τ z (j, ℓ) = ∑' j : ℤ, cFr M f μ z (j, ℓ) := by
  have hf : ∀ j ∉ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, ℓ) : ℂ) = 0 := by
    intro j hj
    rw [Two.coeff2_support f (j, ℓ) fun h => hj (Finset.mem_product.mp h).1]
    simp
  have hs1 : HasSum (fun j : ℤ => if j = 0 then μ * (M.coeff ℓ : ℂ) else 0)
      (μ * (M.coeff ℓ : ℂ)) := hasSum_ite_eq 0 _
  have hs2 : HasSum (fun j : ℤ => (if ℓ = 0 then τ else z) * (f.coeff (j, ℓ) : ℂ))
      ((if ℓ = 0 then τ else z) * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, ℓ) : ℂ)) :=
    (hasSum_sum_of_ne_finset_zero hf).mul_left _
  have h1 : ∑' j : ℤ, cSF M f μ τ z (j, ℓ) = μ * (M.coeff ℓ : ℂ)
      + (if ℓ = 0 then τ else z) * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, ℓ) : ℂ) :=
    (hs1.add hs2).tsum_eq
  rw [h1]
  by_cases hℓ : ℓ = 0
  · have h2 : ∀ j : ℤ, cFr M f μ z (j, ℓ) = 0 := fun j => by
      unfold cFr
      simp [hℓ]
    have h3 : ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, 0) : ℂ) = (f.f0 : ℂ) := by
      unfold TrigPoly2.f0
      push_cast
      rfl
    simp only [h2, tsum_zero]
    rw [hℓ, h3, hf0, show M.coeff 0 = 0 from hM]
    simp
  · have h2 : (fun j : ℤ => cFr M f μ z (j, ℓ)) = fun j : ℤ => if j = 0 then
        μ * (M.coeff ℓ : ℂ) + z * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, ℓ) : ℂ)
        else 0 := by
      funext j
      unfold cFr
      simp [hℓ]
    rw [h2, (hasSum_ite_eq 0 _).tsum_eq]
    simp [hℓ]

end Separatrix.Dynamics.Cyl
