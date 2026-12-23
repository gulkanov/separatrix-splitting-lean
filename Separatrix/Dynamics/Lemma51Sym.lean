module

public import Separatrix.Dynamics.Geometry

/-!
# Lemma 5.1 for `Im u₀ < 0`: reflection in the real axis

The paper proves Lemma 5.1 for `Im u₀ ≥ 0`: "otherwise all sets are reflected in the real axis".
The set `𝒰^γ_κ`, the domain `D^out`, the function `δ` and the moduli of `ψ₀`, `sin q⁰`,
`cos q⁰`, `cosh u` and `u² + a²` are invariant under `u ↦ ū`, which exchanges the singularities
`±ia`. The estimates (3.9) of `E^u` are pointwise, so they need no symmetry of `T^u`. Here the
pointwise statements of Steps 1–3 and of item 4 are proved without the sign condition.

* `dltU_conj`, `conj_mem_Uset`, `conj_add_real`, `norm_conj_sub_aI`, `norm_conj_add_aI`,
  `psi0_conj`, `sinq0_conj`, `cosq0_conj`: the reflection.
* `lemma_5_1_step2_neg`: Step 2 for `Im u₀ ≤ 0`, with the singularities exchanged.
* `lemma_5_1_step3_swap`: Step 3 with the two distances exchanged.
* `lemma_5_1_item3_point'`, `lemma_5_1_item4_point'`, `lemma_5_1_item4_far'`: items 3 and 4 at
  the points `u₀ + t + ξ` for any sign of `Im u₀`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set

theorem dltU_conj (u : ℂ) : dltU (starRingEnd ℂ u) = dltU u := by
  simp [dltU]

theorem conj_mem_Uset {γ κ h : ℝ} {u : ℂ} (hu : u ∈ Uset γ κ h) :
    starRingEnd ℂ u ∈ Uset γ κ h := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, ?_⟩
  · rw [dltU_conj]
    exact h1
  · rw [dltU_conj, Complex.conj_re]
    exact h2

theorem conj_add_real (u : ℂ) (t : ℝ) (ξ : ℂ) :
    starRingEnd ℂ (u + t + ξ) = starRingEnd ℂ u + t + starRingEnd ℂ ξ := by
  simp [map_add, Complex.conj_ofReal]

theorem norm_conj_sub_aI (w : ℂ) : ‖starRingEnd ℂ w - aSing * I‖ = ‖w + aSing * I‖ := by
  have e : starRingEnd ℂ w - aSing * I = starRingEnd ℂ (w + aSing * I) := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [e, Complex.norm_conj]

theorem norm_conj_add_aI (w : ℂ) : ‖starRingEnd ℂ w + aSing * I‖ = ‖w - aSing * I‖ := by
  have e : starRingEnd ℂ w + aSing * I = starRingEnd ℂ (w - aSing * I) := by
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [e, Complex.norm_conj]

theorem psi0_conj (u : ℂ) : psi0 (starRingEnd ℂ u) = starRingEnd ℂ (psi0 u) := by
  simp [psi0, Complex.cosh_conj, map_div₀, map_ofNat]

theorem sinq0_conj (u : ℂ) : sinq0 (starRingEnd ℂ u) = starRingEnd ℂ (sinq0 u) := by
  simp [sinq0, Complex.cosh_conj, Complex.sinh_conj, map_div₀, map_mul, map_pow, map_ofNat]

theorem cosq0_conj (u : ℂ) : cosq0 (starRingEnd ℂ u) = starRingEnd ℂ (cosq0 u) := by
  simp [cosq0, psi0_conj, map_sub, map_div₀, map_pow, map_ofNat]

/-- **Step 2 of Lemma 5.1 for `Im u₀ ≤ 0`**: the singularities exchange their roles. -/
theorem lemma_5_1_step2_neg {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 ≤ κ * h) (him : u₀.im ≤ 0) (ht0 : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8) :
    49 / 100 * (dltU u₀ + |t|) ≤ ‖u₀ + t + ξ + aSing * I‖ ∧
      5 / 24 * (dltU u₀ + |t|) ≤ ‖u₀ + t + ξ - aSing * I‖ := by
  have h := lemma_5_1_step2 (u₀ := starRingEnd ℂ u₀) (ξ := starRingEnd ℂ ξ)
    (conj_mem_Uset hu₀) hκh (by rw [Complex.conj_im]; linarith) ht0
    (by rw [Complex.norm_conj, dltU_conj]; exact hξ)
  rw [dltU_conj, ← conj_add_real, norm_conj_sub_aI, norm_conj_add_aI] at h
  exact h

theorem norm_cosh_conj (u : ℂ) : ‖Complex.cosh (starRingEnd ℂ u)‖ = ‖Complex.cosh u‖ := by
  rw [Complex.cosh_conj, Complex.norm_conj]

theorem norm_sq_add_aSing_conj (u : ℂ) :
    ‖starRingEnd ℂ u ^ 2 + (aSing : ℂ) ^ 2‖ = ‖u ^ 2 + (aSing : ℂ) ^ 2‖ := by
  have e : starRingEnd ℂ u ^ 2 + (aSing : ℂ) ^ 2 = starRingEnd ℂ (u ^ 2 + (aSing : ℂ) ^ 2) := by
    simp [map_add, map_pow, Complex.conj_ofReal]
  rw [e, Complex.norm_conj]

/-- **Step 3 of Lemma 5.1 with the distances exchanged** (for `Im u₀ ≤ 0`). -/
theorem lemma_5_1_step3_swap {E u : ℂ} {CE zabs h d R : ℝ} (hCE : 0 ≤ CE) (hz : 0 ≤ zabs)
    (hh : 0 ≤ h) (hd : 0 < d)
    (hE : ‖E‖ ≤ CE * zabs * h * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3)
    (hR : |u.re| ≤ R) (h1 : 49 / 100 * d ≤ ‖u + aSing * I‖)
    (h2 : 5 / 24 * d ≤ ‖u - aSing * I‖) :
    ‖E‖ ≤ 24 * CE * (Real.cosh R / aSing) ^ 2 / (5 * aSing) * zabs * h / d := by
  refine lemma_5_1_step3 (u := starRingEnd ℂ u) hCE hz hh hd ?_ (by rwa [Complex.conj_re])
    (by rwa [norm_conj_sub_aI]) (by rwa [norm_conj_add_aI])
  rwa [norm_cosh_conj, norm_sq_add_aSing_conj]

/-- **Lemma 5.1, item 3, for any sign of `Im u₀`**: at the points `u = u₀ + t + ξ`,
`|E^u(u, θ)| ≤ C₁ |z| h/d(t)`, `C₁ = 24 C_E C_Π²/(5a)`, `C_Π = cosh ϱ₂/a`. -/
theorem lemma_5_1_item3_point' {g : Separatrix.Borel.TrigPoly} {R₀ σ ϱ₁ κ₁ C_E h κ tS t : ℝ}
    {T : ℂ → ℂ → ℂ → ℂ} (hT : E1Sol g R₀ σ ϱ₁ (2 * tS + 1) κ₁ C_E h T) {u₀ ξ θ z : ℂ}
    (hu₀ : u₀ ∈ Uset (1 / 8) κ h) (hκh : 0 < κ * h) (hκ₁ : κ₁ * h ≤ dltU u₀ / 2)
    (ht0 : t ≤ 0) (htS : -tS ≤ t) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8)
    (hθ : θ ∈ Separatrix.Laplace.strip σ) (hz : ‖z‖ ≤ R₀) (hCE : 0 ≤ C_E) (hh : 0 ≤ h) :
    ‖Eu T (u₀ + t + ξ) θ z‖
      ≤ 24 * C_E * (Real.cosh (2 * tS + 1) / aSing) ^ 2 / (5 * aSing) * ‖z‖ * h
        / (dltU u₀ + |t|) := by
  rcases le_total 0 u₀.im with him | him
  · exact lemma_5_1_item3_point hT hu₀ hκh hκ₁ him ht0 htS hξ hθ hz hCE hh
  have hout := lemma_5_1_step1 hu₀ hκh hκ₁ ht0 htS hξ
  obtain ⟨d1, d2⟩ := lemma_5_1_step2_neg hu₀ hκh.le him ht0 hξ
  have hδ : 0 < dltU u₀ := lt_of_lt_of_le hκh hu₀.1
  have hd : 0 < dltU u₀ + |t| := by positivity
  have hR : |(u₀ + t + ξ).re| ≤ 2 * tS + 1 := by
    rw [abs_le]
    refine ⟨hout.2.le, ?_⟩
    have hre : (u₀ + t + ξ).re = u₀.re + t + ξ.re := by simp
    have h1 := (abs_le.mp hu₀.2).2
    have h2 := (abs_le.mp (Complex.abs_re_le_norm ξ)).2
    have hδa : dltU u₀ ≤ aSing := by
      unfold dltU
      linarith [abs_nonneg u₀.im]
    have hat : |t| ≤ tS := by rw [abs_of_nonpos ht0]; linarith
    have := aSing_lt_two
    rw [hre]
    nlinarith
  exact lemma_5_1_step3_swap hCE (norm_nonneg z) hh hd (hT.bound_out _ hout θ hθ z hz) hR d1 d2

/-- **Lemma 5.1, item 4 for `d(t) ≤ 1`, for any sign of `Im u₀`**. -/
theorem lemma_5_1_item4_point' {u₀ ξ : ℂ} {t κ h : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 ≤ κ * h) (ht0 : t ≤ 0) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8)
    (hd : 0 < dltU u₀ + |t|) (hd1 : dltU u₀ + |t| ≤ 1) :
    ‖psi0 (u₀ + t + ξ)‖ ≤ 6 / (dltU u₀ + |t|) ∧
      ‖sinq0 (u₀ + t + ξ)‖ + ‖cosq0 (u₀ + t + ξ)‖ ≤ 46 / (dltU u₀ + |t|) ^ 2 := by
  rcases le_total 0 u₀.im with him | him
  · exact lemma_5_1_item4_point hu₀ hκh him ht0 hξ hd hd1
  have h := lemma_5_1_item4_point (u₀ := starRingEnd ℂ u₀) (ξ := starRingEnd ℂ ξ)
    (conj_mem_Uset hu₀) hκh (by rw [Complex.conj_im]; linarith) ht0
    (by rw [Complex.norm_conj, dltU_conj]; exact hξ) (by rwa [dltU_conj]) (by rwa [dltU_conj])
  rw [dltU_conj, ← conj_add_real, psi0_conj, sinq0_conj, cosq0_conj, Complex.norm_conj,
    Complex.norm_conj, Complex.norm_conj] at h
  exact h

/-- **Lemma 5.1, item 4 for `d(t) > 1`, for any sign of `Im u₀`**. -/
theorem lemma_5_1_item4_far' {u₀ ξ : ℂ} {t κ h tS : ℝ} (hu₀ : u₀ ∈ Uset (1 / 8) κ h)
    (hκh : 0 < κ * h) (ht0 : t ≤ 0) (htS : -tS ≤ t) (hξ : ‖ξ‖ ≤ (dltU u₀ + |t|) / 8)
    (hd1 : 1 < dltU u₀ + |t|) :
    ‖psi0 (u₀ + t + ξ)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|) ∧
      ‖sinq0 (u₀ + t + ξ)‖ + ‖cosq0 (u₀ + t + ξ)‖
        ≤ (33 + 32 * Real.cosh (2 * tS + 1)) * (aSing + tS) ^ 2 / (dltU u₀ + |t|) ^ 2 := by
  rcases le_total 0 u₀.im with him | him
  · exact lemma_5_1_item4_far hu₀ hκh him ht0 htS hξ hd1
  have h := lemma_5_1_item4_far (u₀ := starRingEnd ℂ u₀) (ξ := starRingEnd ℂ ξ)
    (conj_mem_Uset hu₀) hκh (by rw [Complex.conj_im]; linarith) ht0 htS
    (by rw [Complex.norm_conj, dltU_conj]; exact hξ) (by rwa [dltU_conj])
  rw [dltU_conj, ← conj_add_real, psi0_conj, sinq0_conj, cosq0_conj, Complex.norm_conj,
    Complex.norm_conj, Complex.norm_conj] at h
  exact h

end Separatrix.Dynamics
