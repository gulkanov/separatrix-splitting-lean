module

public import Separatrix.Borel.Theorem3

/-!
# The scaling between the backgrounds `cos 2θ` and `cos 4θ` (Remark 12.12)

If `x'(ξ, θ)` solves (11.15) with the background `cos 2θ`, then `x(ξ, θ) = ½ x'(2ξ, 2θ)` solves it
with the background `cos 4θ` and the same amplitude. In the Borel plane this reads
`Ŷ^{[2m]}[cos 4θ](s) = ¼ Ŷ^{[m]}[cos 2θ](s/2)`, `Ê^{[2m]}[cos 4θ](s) = 2 Ê^{[m]}[cos 2θ](s/2)`. Here
these identities are proved directly from the recursion of Definition 1.1.

* `scale_QY`, `scale_Ypow`, `Ehat_cos_four_scale`: the scaling.
* `Gterm_cos_four_eq`: the coefficients of `G_{cos 4θ, cos θ}` are `Ê^{[0]}_{(j)}[cos 2θ](1/2)`.
* `Zb_le_tsum`: the bound `E₀ ≥ Z_b` of Lemma 12.4 for the real series.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set Real
open scoped ENNReal

/-! ## The scaling of the functions of Definition 1.1 -/

theorem integral_half (F : ℝ → ℝ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, F (t / 2) = 2 * ∫ v in (0 : ℝ)..(s / 2), F v := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := s) F (two_ne_zero (α := ℝ))
  rw [zero_div, smul_eq_mul] at h
  exact h

theorem integral_scale {F G : ℝ → ℝ} (h : ∀ t, F t = G (t / 2)) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, F t = 2 * ∫ v in (0 : ℝ)..(s / 2), G v := by
  rw [← integral_half]
  exact intervalIntegral.integral_congr fun t _ => h t

theorem mem_evens' {B : ℕ} {n : ℤ} : n ∈ evens B ↔ |n| ≤ B ∧ Even n := by
  simp only [evens, Finset.mem_filter, Finset.mem_Icc, abs_le]

/-- A sum over the even `n = 2m` reduces to the even `m` if the terms with odd `m` vanish. -/
theorem sum_evens_double (B : ℕ) {F : ℤ → ℝ} (hF : ∀ m : ℤ, ¬ Even m → F (2 * m) = 0) :
    ∑ n ∈ evens (2 * B), F n = ∑ m ∈ evens B, F (2 * m) := by
  classical
  have hinj : Set.InjOn (fun m : ℤ => 2 * m) (evens B : Set ℤ) := fun a _ b _ h => by
    simpa using h
  rw [← Finset.sum_image (f := F) hinj]
  symm
  refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    rw [mem_evens'] at hm ⊢
    refine ⟨?_, even_two_mul m⟩
    rw [abs_mul]
    push_cast
    norm_num
    exact hm.1
  · rw [mem_evens'] at hn
    obtain ⟨m, hm⟩ := hn.2
    have e : n = 2 * m := by omega
    subst e
    refine hF m fun hme => hn' (Finset.mem_image.mpr ⟨m, mem_evens'.mpr ⟨?_, hme⟩, rfl⟩)
    have h1 := hn.1
    rw [abs_mul] at h1
    push_cast at h1
    norm_num at h1
    exact h1

theorem cos_four_coeff_two_mul (m : ℤ) :
    (TrigPoly.cos 4).coeff (2 * m) = (TrigPoly.cos 2).coeff m := by
  simp only [TrigPoly.cos, Nat.cast_ofNat]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem Yhat_cos_two_of_not_even {j : ℕ} {m : ℤ} (hm : ¬ Even m) (s : ℝ) :
    Yhat (TrigPoly.cos 2) j m s = 0 :=
  Yhat_cos_two_eq_zero j m (fun h => hm (by
    obtain ⟨k, hk⟩ := h
    exact ⟨j + 2 * k, by omega⟩)) s

/-- **The scaling**: `Q̂^{[2m]}_{(j)}[cos 4θ](t) = ½ Q̂^{[m]}_{(j)}[cos 2θ](t/2)` and
`Ŷ^{[2m]}_{(j)}[cos 4θ](s) = ¼ Ŷ^{[m]}_{(j)}[cos 2θ](s/2)`. -/
theorem scale_QY (j : ℕ) :
    (∀ (m : ℤ) (t : ℝ), Qhat (TrigPoly.cos 4) j (2 * m) t
      = 1 / 2 * Qhat (TrigPoly.cos 2) j m (t / 2)) ∧
    ∀ (m : ℤ) (s : ℝ), Yhat (TrigPoly.cos 4) j (2 * m) s
      = 1 / 4 * Yhat (TrigPoly.cos 2) j m (s / 2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hQ : ∀ (m : ℤ) (t : ℝ), Qhat (TrigPoly.cos 4) j (2 * m) t
        = 1 / 2 * Qhat (TrigPoly.cos 2) j m (t / 2) := by
      intro m t
      rw [Qhat_eq, Qhat_eq]
      have hd : j * (TrigPoly.cos 4).deg = 2 * (j * (TrigPoly.cos 2).deg) := by
        change j * 4 = 2 * (j * 2)
        ring
      rw [hd, mul_left_comm (1 / 2 : ℝ)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      have hj₁' := Finset.mem_Ioo.mp hj₁
      have hY1 := (ih j₁ hj₁'.2).2
      have hY2 := (ih (j - j₁) (by omega)).2
      rw [sum_evens_double _ (fun m₁ hm₁ => ?_), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun m₁ _ => ?_
        obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ =>
            1 / 4 * ((((m₁ : ℝ) - v) - (((m - m₁ : ℤ) : ℝ) - t / 2 + v)) ^ 2
              * Yhat (TrigPoly.cos 2) j₁ m₁ v
              * Yhat (TrigPoly.cos 2) (j - j₁) (m - m₁) (t / 2 - v)) := ⟨_, rfl⟩
        have e : ∀ u : ℝ, ((((2 * m₁ : ℤ) : ℝ) - u) - (((2 * m - 2 * m₁ : ℤ) : ℝ) - t + u)) ^ 2
              * Yhat (TrigPoly.cos 4) j₁ (2 * m₁) u
              * Yhat (TrigPoly.cos 4) (j - j₁) (2 * m - 2 * m₁) (t - u) = G (u / 2) := by
          intro u
          have e2 : 2 * m - 2 * m₁ = 2 * (m - m₁) := by ring
          rw [e2, hY1, hY2, hG]
          simp only
          rw [show (t - u) / 2 = t / 2 - u / 2 by ring]
          push_cast
          ring
        rw [integral_scale e, hG, intervalIntegral.integral_const_mul]
        ring
      · have e : ∀ u : ℝ, Yhat (TrigPoly.cos 4) j₁ (2 * m₁) u = 0 := fun u => by
          rw [hY1, Yhat_cos_two_of_not_even hm₁, mul_zero]
        simp [e]
    refine ⟨hQ, fun m s => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · rw [Yhat_zero, Yhat_zero, mul_zero]
      · rw [Yhat_one, Yhat_one, cos_four_coeff_two_mul]
        by_cases hm : m = 0
        · simp [hm]
        · have h2m : 2 * m ≠ 0 := by omega
          rw [ite_eq_right hm, ite_eq_right h2m]
          have e : (((2 * m : ℤ) : ℝ) - s) = 2 * ((m : ℝ) - s / 2) := by
            push_cast
            ring
          rw [e, mul_pow]
          generalize ((m : ℝ) - s / 2) ^ 4 = X
          push_cast
          ring
    · rw [Yhat_of_two_le _ hj, Yhat_of_two_le _ hj]
      obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ =>
          2 * (((m : ℝ) - v) ^ 2 * Qhat (TrigPoly.cos 2) j m v) := ⟨_, rfl⟩
      have e : ∀ t : ℝ, (((2 * m : ℤ) : ℝ) - t) ^ 2 * Qhat (TrigPoly.cos 4) j (2 * m) t
          = G (t / 2) := by
        intro t
        rw [hQ, hG]
        push_cast
        ring
      rw [integral_scale e, hG, intervalIntegral.integral_const_mul]
      have e3 : (((2 * m : ℤ) : ℝ) - s) = 2 * ((m : ℝ) - s / 2) := by
        push_cast
        ring
      rw [e3, mul_pow]
      generalize ((m : ℝ) - s / 2) ^ 4 = X
      ring

/-- The scaling of the convolution powers. -/
theorem scale_Ypow (r : ℕ) : ∀ (j : ℕ) (m : ℤ) (s : ℝ),
    Ypow (TrigPoly.cos 4) (r + 1) j (2 * m) s
      = (1 / 2) ^ (r + 2) * Ypow (TrigPoly.cos 2) (r + 1) j m (s / 2) := by
  induction r with
  | zero =>
    intro j m s
    change Yhat (TrigPoly.cos 4) j (2 * m) s = _ * Yhat (TrigPoly.cos 2) j m (s / 2)
    rw [(scale_QY j).2]
    norm_num
  | succ r ih =>
    intro j m s
    change Ypow (TrigPoly.cos 4) (r + 2) j (2 * m) s
      = (1 / 2) ^ (r + 3) * Ypow (TrigPoly.cos 2) (r + 2) j m (s / 2)
    rw [Ypow, Ypow]
    have hd : j * (TrigPoly.cos 4).deg = 2 * (j * (TrigPoly.cos 2).deg) := by
      change j * 4 = 2 * (j * 2)
      ring
    rw [hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hY1 := (scale_QY j₁).2
    rw [sum_evens_double _ (fun m₁ hm₁ => ?_), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m₁ _ => ?_
      unfold conv
      obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => (1 / 2) ^ (r + 4)
          * (Yhat (TrigPoly.cos 2) j₁ m₁ v
            * Ypow (TrigPoly.cos 2) (r + 1) (j - j₁) (m - m₁) (s / 2 - v)) := ⟨_, rfl⟩
      have e : ∀ t : ℝ, Yhat (TrigPoly.cos 4) j₁ (2 * m₁) t
          * Ypow (TrigPoly.cos 4) (r + 1) (j - j₁) (2 * m - 2 * m₁) (s - t) = G (t / 2) := by
        intro t
        have e2 : 2 * m - 2 * m₁ = 2 * (m - m₁) := by ring
        rw [e2, hY1, ih, hG]
        simp only
        rw [show (s - t) / 2 = s / 2 - t / 2 by ring]
        ring
      rw [integral_scale e, hG, intervalIntegral.integral_const_mul]
      ring
    · have e : ∀ u : ℝ, Yhat (TrigPoly.cos 4) j₁ (2 * m₁) u = 0 := fun u => by
        rw [hY1, Yhat_cos_two_of_not_even hm₁, mul_zero]
      simp [conv, e]

/-- **The scaling of `Ê`** (Remark 12.12):
`Ê^{[2m]}_{(j)}[cos 4θ](s) = 2 Ê^{[m]}_{(j)}[cos 2θ](s/2)`. -/
theorem Ehat_cos_four_scale (j : ℕ) (m : ℤ) (s : ℝ) :
    Ehat (TrigPoly.cos 4) j (2 * m) s = 2 * Ehat (TrigPoly.cos 2) j m (s / 2) := by
  unfold Ehat
  by_cases hj : j = 0
  · by_cases hm : m = 0
    · simp only [hj, hm, mul_zero, ↓reduceIte]
      ring
    · have h2m : 2 * m ≠ 0 := by omega
      simp only [hj, hm, h2m, ↓reduceIte, mul_zero]
  · simp only [hj, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    unfold conv
    refine integral_scale (G := fun v : ℝ => v ^ (r' + 1 + 1) / ((r' + 1).factorial : ℝ)
      * Ypow (TrigPoly.cos 2) (r' + 1) j m (s / 2 - v)) (fun t => ?_) s
    rw [scale_Ypow]
    simp only
    rw [show (s - t) / 2 = s / 2 - t / 2 by ring, show t / 2 = t * (1 / 2) by ring, mul_pow]
    ring

/-! ## The coefficients of `G` -/

/-- `Σ_k p̂_k Ê^{[1-k]}_{(j)}(1)` for `M = cos 4θ`, `p = cos θ` is `Ê^{[0]}_{(j)}[cos 2θ](1/2)`. -/
theorem Gterm_cos_four_eq (j : ℕ) :
    Gterm (TrigPoly.cos 4) (TrigPoly.cos 1) j = Ehat (TrigPoly.cos 2) j 0 (1 / 2) := by
  have hIcc : Finset.Icc (-((TrigPoly.cos 1).deg : ℤ)) ((TrigPoly.cos 1).deg : ℤ)
      = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  have h1 : Ehat (TrigPoly.cos 2) j 1 (1 / 2) = 0 := Ehat_cos_two_eq_zero (by omega) _
  have e0 := Ehat_cos_four_scale j 0 1
  have e1 := Ehat_cos_four_scale j 1 1
  rw [h1, mul_zero, mul_one] at e1
  rw [mul_zero] at e0
  rw [Gterm, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have c1 : (TrigPoly.cos 1).coeff (-1) = 1 / 2 := by simp [TrigPoly.cos]
  have c0 : (TrigPoly.cos 1).coeff 0 = 0 := by simp [TrigPoly.cos]
  have c2 : (TrigPoly.cos 1).coeff 1 = 1 / 2 := by simp [TrigPoly.cos]
  rw [c1, c0, c2, show (1 : ℤ) - -1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num, e0, e1]
  ring

theorem Ehat_cos_two_nonneg (j : ℕ) (n : ℤ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Ehat (TrigPoly.cos 2) j n s :=
  Ehat_nonneg (TrigPoly.cos 2) cos_two_coeff_nonneg j n hs

/-- **`E₀(s) ≥ Z_b(s)` for the real series**: if `Σ_j |μ|^j Ê^{[0]}_{(j)}(s)` converges, its sum is
at least `sinh(λs)/λ`, `λ = |μ|/√8` (Lemma 12.4). -/
theorem Zb_le_tsum {μ s : ℝ} (hμ : μ ≠ 0) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hsum : Summable fun j : ℕ => |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 s) :
    Real.sinh (|μ| / √8 * s) / (|μ| / √8) ≤ ∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 s := by
  have hlam : 0 < |μ| / √8 := div_pos (abs_pos.mpr hμ) (by positivity)
  have h := (lemma_12_4 hlam hs).2.1
  rw [two_sqrt_two_mul_div_sqrt_eight] at h
  have hnn : ∀ j : ℕ, 0 ≤ |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 s := fun j =>
    mul_nonneg (pow_nonneg (abs_nonneg μ) j) (Ehat_cos_two_nonneg j 0 hs.1.le)
  have e : Esum (ENNReal.ofReal |μ|) 0 s
      = ENNReal.ofReal (∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j 0 s) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_congr fun j => ?_
    rw [ENNReal.ofReal_mul (pow_nonneg (abs_nonneg μ) j), ENNReal.ofReal_pow (abs_nonneg μ)]
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp h

end Separatrix.Borel
