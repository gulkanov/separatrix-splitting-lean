module

public import Separatrix.Dynamics.WeakWeight
public import Separatrix.Dynamics.SharpTransport
public import Separatrix.Dynamics.TwoDet

/-!
# The bound of the determinant for `|τ| ≤ c₀h`

An addition to the paper. For the solution of equation (6.4) with the weak term `τf`, a background
of period `π` in `θ` and `|τ| ≤ c₀h`, `|ν| ≤ ν₀h`, the determinant `F = det ∂²_α 𝒟(0, 0)` satisfies
`|F| ≤ C (|∂²_x 𝒟(0, 0)| + e) e`, `e = |τ| L_h + h L_h²`, `L_h = h^{-1} e^{-a/h}`. So `F` is of the
order `τ² L_h` of its leading term up to `|τ|` of order `h`.

* `E1t_norm_psi`: `‖E_1‖_ρ = O(|τ|)` from the bound of `Dynamics/WeakWeight.lean`.
* `norm_Dsym_sub_le`: `𝒟 - 𝒟_B = O(|τ|/h)` on the segment `u = iy`.
* `TF_shPi`: the solution for a background of period `π`.
* `HalfFam`, `half_bound_gen`: the bound of the determinant for a family of profiles.
* `half_bound`: **the bound of the determinant** for the profile `zM + τf`; `rough_bound_one`: the
  bound of Lemma 7.3 for `|τ| ≤ c₀h` without the condition on the period of the background.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Two

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The weak part on the segment -/

section

variable {c c₀ : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {s t : ℤ × ℤ → ℝ}

/-- **The weak part of `E` is `O(|τ|)`**: `‖E_1‖_ρ ≤ ‖s‖` if `|W_k - W₀,k| ≤ |ψ₀|² s_k` on `D`. -/
theorem E1t_norm_psi {h κ₀ : ℝ} (hh : 0 < h) (hκ₀ : 0 < κ₀) (hκa : κ₀ * h < aSing)
    (hss : Summable fun k => wtS 1 k * s k)
    (hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ D)
    (hWd : ∀ k, DifferentiableOn ℂ (WT c ω k) D) (hWd₀ : ∀ k, DifferentiableOn ℂ (WT c₀ ω k) D)
    (hs : ∀ k, ∀ u ∈ D, ‖WT c ω k u - WT c₀ ω k u‖ ≤ ‖psi0 u‖ ^ 2 * s k) :
    FinNorm 1 (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h)) ∧
      normR 1 (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h)) ≤ nrmS 1 s := by
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hκh := mul_pos hκ₀ hh
  have hyS1 : aSing - κ₀ * h < aSing := by linarith
  have hcont : ∀ k, Continuous (E1t c c₀ ω (aSing - κ₀ * h) k) := fun k =>
    (continuous_eMode_seg hyS0 hyS1 hseg hWd k).sub (continuous_eMode_seg hyS0 hyS1 hseg hWd₀ k)
  have hb : ∀ k, supY (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h) k)
      ≤ 1 / 2 * (s k + s (-k)) := by
    intro k
    refine supY_le hyS0 fun y hy => ?_
    have hy1 : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
    have hy2 : |y| < aSing := lt_of_le_of_lt hy1 hyS1
    have hu := hseg y hy1
    have hu' : -((y : ℂ) * I) ∈ D := by
      rw [neg_iy]
      exact hseg _ (by rwa [abs_neg])
    have h1 := hs k _ hu
    have h2 := hs (-k) _ hu'
    rw [psi0_neg] at h2
    obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 ((y : ℂ) * I)‖ ^ 2 := ⟨_, rfl⟩
    have hp0 : 0 < p := by
      have := norm_pos_iff.mpr (psi0_iy_ne_zero hy2)
      rw [hp]
      positivity
    rw [← hp] at h1 h2
    have e : E1t c c₀ ω (aSing - κ₀ * h) k y
        = (WT c ω k ((y : ℂ) * I) - WT c₀ ω k ((y : ℂ) * I)
          + (WT c ω (-k) (-((y : ℂ) * I)) - WT c₀ ω (-k) (-((y : ℂ) * I))))
          / (2 * psi0 ((y : ℂ) * I) ^ 2) := by
      unfold E1t eMode
      rw [clampY_of_mem hy]
      ring
    rw [e, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, ← hp, div_le_iff₀ (by positivity)]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hsym := hasSum_wt_symm hss
  have hs1 := hsym.mul_left (1 / 2)
  have hterm : ∀ k, Real.exp (1 * kabs k) * supY (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h) k)
      ≤ 1 / 2 * (wtS 1 k * (s k + s (-k))) := fun k => by
    calc _ ≤ Real.exp (1 * kabs k) * (1 / 2 * (s k + s (-k))) :=
          mul_le_mul_of_nonneg_left (hb k) (Real.exp_pos _).le
      _ = _ := by unfold wtS; ring
  have hs2 := Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le
    (supY_nonneg hyS0 (hcont k))) hterm hs1.summable
  refine ⟨⟨hcont, hs2⟩, ?_⟩
  calc normR 1 (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h))
      ≤ ∑' k, 1 / 2 * (wtS 1 k * (s k + s (-k))) := hs2.tsum_le_tsum hterm hs1.summable
    _ = nrmS 1 s := by rw [hs1.tsum_eq]; ring

/-- The difference of two series of modes. -/
theorem norm_tsum_sub_le {W W₀ : ℤ × ℤ → ℂ} {b : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip 1)
    (h1 : Summable fun k => W k * eK k α) (h2 : Summable fun k => W₀ k * eK k α)
    (hss : Summable fun k => wtS 1 k * s k) (hb : ∀ k, ‖W k - W₀ k‖ ≤ b * s k) :
    ‖(∑' k, W k * eK k α) - ∑' k, W₀ k * eK k α‖ ≤ b * nrmS 1 s := by
  rw [← h1.tsum_sub h2]
  refine tsum_of_norm_bounded (hss.hasSum.mul_left b) fun k => ?_
  rw [← sub_mul, norm_mul]
  calc ‖W k - W₀ k‖ * ‖eK k α‖ ≤ (b * s k) * wtS 1 k :=
        mul_le_mul (hb k) (norm_eK_le hα k) (norm_nonneg _) ((norm_nonneg _).trans (hb k))
    _ = _ := by ring

/-- `|ψ₀(iy)|² ≤ 4a²/δ(y)²`. -/
theorem norm_psi0_iy_sq_le {y : ℝ} (hy : |y| < aSing) :
    ‖psi0 ((y : ℂ) * I)‖ ^ 2 ≤ 4 * aSing ^ 2 / dlt aSing y ^ 2 := by
  obtain ⟨h1, h2⟩ := inv_cos_le hy
  have h3 : ‖psi0 ((y : ℂ) * I)‖ = 2 * (Real.cos y)⁻¹ := by
    unfold psi0
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg h1.le, div_eq_mul_inv]
  have h4 : 0 ≤ (Real.cos y)⁻¹ := (inv_pos.mpr h1).le
  calc ‖psi0 ((y : ℂ) * I)‖ ^ 2 = 4 * (Real.cos y)⁻¹ ^ 2 := by rw [h3]; ring
    _ ≤ 4 * (aSing / dlt aSing y) ^ 2 := by gcongr
    _ = _ := by rw [div_pow]; ring

/-- **The weak part of `𝒟` on the segment**: `|𝒟 - 𝒟_B| ≤ 2‖t‖ + 8a²‖s‖/κ'` for `δ(y) ≥ κ'`, if
`|W_k - W₀,k| ≤ |ψ₀|² s_k` on `D` and `|T₁,k(0) - T₁,₀,k(0)| ≤ t_k`. -/
theorem norm_Dsym_sub_le {K K₀ : ℂ × ℂ → ℂ} {S S' S₀ S₀' : ℤ × ℤ → ℝ} {B B' B₀ B₀' : ℝ}
    (H : Modes c ω D 1 S S') (H₀ : Modes c₀ ω D 1 S₀ S₀')
    (hF : IsSol K ω D 1 B B' (TF c ω)) (hF₀ : IsSol K₀ ω D 1 B₀ B₀' (TF c₀ ω))
    (hK : ∀ α, K (-α) = K α) (hK₀ : ∀ α, K₀ (-α) = K₀ α)
    (hw : ∀ p ∈ D ×ˢ polyStrip 1, dirD (1, 0, 0) (TF c ω) p = wF c ω p)
    (hw₀ : ∀ p ∈ D ×ˢ polyStrip 1, dirD (1, 0, 0) (TF c₀ ω) p = wF c₀ ω p)
    (hs0 : ∀ k, 0 ≤ s k) (hss : Summable fun k => wtS 1 k * s k)
    (hts : Summable fun k => wtS 1 k * t k)
    (hs : ∀ k, ∀ u ∈ D, ‖WT c ω k u - WT c₀ ω k u‖ ≤ ‖psi0 u‖ ^ 2 * s k)
    (ht : ∀ k, ‖T1T c ω k 0 - T1T c₀ ω k 0‖ ≤ t k) {κ' : ℝ} (hκ' : 0 < κ') {y : ℝ}
    (hy : |y| < aSing) (hseg : ∀ v : ℝ, |v| ≤ |y| → (v : ℂ) * I ∈ D) (hδ : κ' ≤ dlt aSing y)
    {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    ‖Dsym (TF c ω) ((y : ℂ) * I) α - Dsym (TF c₀ ω) ((y : ℂ) * I) α‖
      ≤ 2 * nrmS 1 t + 8 * aSing ^ 2 * nrmS 1 s / κ' := by
  have ha := aSing_pos
  have hN0 : 0 ≤ nrmS 1 s := nrmS_nonneg hs0
  have hα' := neg_mem_polyStrip hα
  have hseg' : ∀ v : ℝ, |v| ≤ |y| → -((v : ℂ) * I) ∈ D := fun v hv => by
    rw [neg_iy]
    exact hseg _ (by rwa [abs_neg])
  have h0D : (0 : ℂ) ∈ D := by simpa using hseg 0 (by simp)
  -- the value at `u = 0`
  have h0 : ∀ α ∈ polyStrip 1, ‖TF c ω (0, α) - TF c₀ ω (0, α)‖ ≤ nrmS 1 t := by
    intro α hα
    have h1 := norm_tsum_sub_le (W := fun k => T1T c ω k 0) (W₀ := fun k => T1T c₀ ω k 0) (b := 1)
      hα (summable_modes H.S's H.bT h0D hα).1.of_norm (summable_modes H₀.S's H₀.bT h0D hα).1.of_norm
      hts (fun k => by rw [one_mul]; exact ht k)
    rw [one_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold TF
    simp only
    congr 1
    ring
  have h0' : ‖Dsym (TF c ω) 0 α - Dsym (TF c₀ ω) 0 α‖ ≤ 2 * nrmS 1 t := by
    have h1 := h0 α hα
    have h2 := h0 (-α) hα'
    unfold Dsym
    rw [neg_zero]
    calc _ = ‖(TF c ω (0, α) - TF c₀ ω (0, α)) + (TF c ω (0, -α) - TF c₀ ω (0, -α))‖ := by
          congr 1
          ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  -- the derivative in `y`
  have hw1 : ∀ u ∈ D, ∀ α ∈ polyStrip 1, ‖wF c ω (u, α) - wF c₀ ω (u, α)‖
      ≤ ‖psi0 u‖ ^ 2 * nrmS 1 s := by
    intro u hu α hα
    refine le_trans (le_of_eq ?_) (norm_tsum_sub_le (W := fun k => WT c ω k u)
      (W₀ := fun k => WT c₀ ω k u) (b := ‖psi0 u‖ ^ 2) hα (summable_modes H.Ss H.bW hu hα).1.of_norm
      (summable_modes H₀.Ss H₀.bW hu hα).1.of_norm hss (fun k => hs k u hu))
    unfold wF
    simp only
    congr 1
    ring
  have hd : ∀ v : ℝ, |v| ≤ |y| → HasDerivAt (fun v : ℝ => (Dsym (TF c ω) ((v : ℂ) * I) α
        - Dsym (TF c₀ ω) ((v : ℂ) * I) α) - (Dsym (TF c ω) 0 α - Dsym (TF c₀ ω) 0 α))
      (I * (wF c ω ((v : ℂ) * I, α) - wF c ω (-((v : ℂ) * I), -α))
        - I * (wF c₀ ω ((v : ℂ) * I, α) - wF c₀ ω (-((v : ℂ) * I), -α))) v := by
    intro v hv
    obtain ⟨L, Dα, hL, -, hL1, -⟩ := transport_seg hF hK (lt_of_le_of_lt hv hy) (hseg v hv)
      (hseg' v hv) hα
    obtain ⟨L₀, Dα₀, hL₀, -, hL1₀, -⟩ := transport_seg hF₀ hK₀ (lt_of_le_of_lt hv hy) (hseg v hv)
      (hseg' v hv) hα
    have h1 : HasDerivAt (fun v : ℝ => ((v, α) : ℝ × (ℂ × ℂ))) (1, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v α)
    have h2 := HasFDerivAt.comp_hasDerivAt_of_eq v hL h1 rfl
    have h3 := HasFDerivAt.comp_hasDerivAt_of_eq v hL₀ h1 rfl
    rw [hL1, hw _ ⟨hseg v hv, hα⟩, hw _ ⟨hseg' v hv, hα'⟩] at h2
    rw [hL1₀, hw₀ _ ⟨hseg v hv, hα⟩, hw₀ _ ⟨hseg' v hv, hα'⟩] at h3
    exact (h2.sub h3).sub_const _
  have hb : ∀ v : ℝ, |v| ≤ |y| → ‖I * (wF c ω ((v : ℂ) * I, α) - wF c ω (-((v : ℂ) * I), -α))
        - I * (wF c₀ ω ((v : ℂ) * I, α) - wF c₀ ω (-((v : ℂ) * I), -α))‖
        ≤ 8 * aSing ^ 2 * nrmS 1 s / (aSing - |v|) ^ 2 := by
    intro v hv
    have hva : |v| < aSing := lt_of_le_of_lt hv hy
    have h1 := hw1 _ (hseg v hv) α hα
    have h2 := hw1 _ (hseg' v hv) (-α) hα'
    rw [psi0_neg] at h2
    have h3 := norm_psi0_iy_sq_le hva
    have e : I * (wF c ω ((v : ℂ) * I, α) - wF c ω (-((v : ℂ) * I), -α))
        - I * (wF c₀ ω ((v : ℂ) * I, α) - wF c₀ ω (-((v : ℂ) * I), -α))
        = I * ((wF c ω ((v : ℂ) * I, α) - wF c₀ ω ((v : ℂ) * I, α))
          - (wF c ω (-((v : ℂ) * I), -α) - wF c₀ ω (-((v : ℂ) * I), -α))) := by ring
    rw [e, norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ ‖psi0 ((v : ℂ) * I)‖ ^ 2 * nrmS 1 s + ‖psi0 ((v : ℂ) * I)‖ ^ 2 * nrmS 1 s :=
          (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * nrmS 1 s * ‖psi0 ((v : ℂ) * I)‖ ^ 2 := by ring
      _ ≤ 2 * nrmS 1 s * (4 * aSing ^ 2 / dlt aSing v ^ 2) := by gcongr
      _ = 8 * aSing ^ 2 * nrmS 1 s / dlt aSing v ^ 2 := by ring
      _ = _ := rfl
  have h1 := seg_growth hy (by positivity : 0 ≤ 8 * aSing ^ 2 * nrmS 1 s) (by simp) hd hb le_rfl
  have h2 : 8 * aSing ^ 2 * nrmS 1 s / (aSing - |y|) ≤ 8 * aSing ^ 2 * nrmS 1 s / κ' :=
    div_le_div_of_nonneg_left (by positivity) hκ' hδ
  calc ‖Dsym (TF c ω) ((y : ℂ) * I) α - Dsym (TF c₀ ω) ((y : ℂ) * I) α‖
      = ‖(Dsym (TF c ω) 0 α - Dsym (TF c₀ ω) 0 α)
          + ((Dsym (TF c ω) ((y : ℂ) * I) α - Dsym (TF c₀ ω) ((y : ℂ) * I) α)
            - (Dsym (TF c ω) 0 α - Dsym (TF c₀ ω) 0 α))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h0' (h1.trans h2))

/-! ## The background of period `π` -/

/-- The solution for a profile with even harmonics of the fast angle does not change under the shift
of this angle by `π`. -/
theorem TF_shPi (hc : ∀ k : ℤ × ℤ, Odd k.2 → c₀ k = 0) (u : ℂ) (α : ℂ × ℂ) :
    Dsym (TF c₀ ω) u (shPi α) = Dsym (TF c₀ ω) u α := by
  have hsupp := WT_support (P := fun k : ℤ × ℤ => Even k.2) (fun k l h1 h2 => by
    have h3 : Even (k.2 - l.2) := h2
    have h4 := h3.add h1
    rwa [sub_add_cancel] at h4) (c := c₀) (ω := ω)
    (fun k hk => hc k (Int.not_even_iff_odd.mp hk))
  have key : ∀ (v : ℂ) (x θ θ' : ℂ), (∃ m : ℤ, θ' = θ + m * π) →
      TF c₀ ω (v, x, θ') = TF c₀ ω (v, x, θ) := by
    rintro v x θ θ' ⟨m, rfl⟩
    unfold TF
    congr 1
    refine tsum_congr fun k => ?_
    by_cases hk : Even k.2
    · congr 1
      obtain ⟨j, hj⟩ := hk
      unfold eK
      simp only
      have e : I * ((k.1 : ℂ) * x + (k.2 : ℂ) * (θ + m * π))
          = I * ((k.1 : ℂ) * x + (k.2 : ℂ) * θ) + ((j * m : ℤ) : ℂ) * (2 * π * I) := by
        rw [hj]
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [(hsupp k hk v).2, zero_mul, zero_mul]
  unfold Dsym shPi
  rw [Prod.neg_mk, key u α.1 α.2 (α.2 + π) ⟨1, by push_cast; ring⟩,
    key (-u) (-α.1) (-α.2) (-(α.2 + π)) ⟨-1, by push_cast; ring⟩]
  rfl

end

/-! ## The bound of the determinant -/

/-- The value of `e` in `entries_of_transport_parity` for `B = C_B/h`, `B₁ = C_D|τ|/h`,
`ε_E = C_E|τ|`, `ς = 1/8`: it is `O(|τ| L_h + h L_h²)`. -/
theorem half_e_le {h κ₀ CB CD CE q x : ℝ} (hh : 0 < h) (hCB : 0 ≤ CB) (hCD : 0 ≤ CD)
    (hCE : 0 ≤ CE) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    q * (2 * (CD * x / h) + 96 * (CB / h) * (CE * x) / (1 / 8)
        + CB / h * Real.exp (2 + (1 - 3 * (1 / 8)) / 2) * Real.exp (-((aSing - κ₀ * h) / h)))
          * Real.exp (-((aSing - κ₀ * h) / h))
      ≤ q * Real.exp κ₀ * (2 * CD + 768 * CB * CE + CB * Real.exp 3 * Real.exp κ₀)
        * (x * Lh h + h * Lh h ^ 2) := by
  have e1 : Real.exp (-((aSing - κ₀ * h) / h)) = Real.exp κ₀ * (h * Lh h) := by
    have e2 : -((aSing - κ₀ * h) / h) = κ₀ + -(aSing / h) := by field_simp; ring
    rw [e2, Real.exp_add, Lh]
    field_simp
  have e3 : Real.exp (2 + (1 - 3 * (1 / 8)) / 2) ≤ Real.exp 3 :=
    Real.exp_le_exp.mpr (by norm_num)
  have hL : 0 ≤ Lh h := (Lh_pos hh).le
  have hk := Real.exp_pos κ₀
  rw [e1]
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp κ₀ := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = Lh h := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (2 + (1 - 3 * (1 / 8)) / 2) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = Real.exp 3 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G' := hG' ▸ (Real.exp_pos _).le
  rw [← hG, ← hG'] at e3
  rw [← hK, ← hLd, ← hG, ← hG']
  rw [← hK] at hk
  rw [← hLd] at hL
  calc q * (2 * (CD * x / h) + 96 * (CB / h) * (CE * x) / (1 / 8) + CB / h * G * (K * (h * L)))
        * (K * (h * L))
      = q * K * ((2 * CD + 768 * CB * CE) * (x * L) + CB * G * K * (h * L ^ 2)) := by
        field_simp
        ring
    _ ≤ q * K * ((2 * CD + 768 * CB * CE) * (x * L) + CB * G' * K * (h * L ^ 2)) := by gcongr
    _ ≤ q * K * ((2 * CD + 768 * CB * CE + CB * G' * K) * (x * L)
          + (2 * CD + 768 * CB * CE + CB * G' * K) * (h * L ^ 2)) := by
        have h1 : 0 ≤ CB * G' * K := by positivity
        have h2 : 0 ≤ 2 * CD + 768 * CB * CE := by positivity
        have h3 : 0 ≤ x * L := by positivity
        have h4 : 0 ≤ h * L ^ 2 := by positivity
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ h3)
          (mul_le_mul_of_nonneg_right ?_ h4)) (by positivity)
        · linarith
        · linarith
    _ = _ := by ring

/-- `2e^{-x/8} ≤ h` for the harmonics that can be in resonance, `|x ν| > 1/(2h)`, `|ν| ≤ ν₀h`. -/
theorem half_resonance {h ν ν₀ : ℝ} (hh : 0 < h) (hν : |ν| ≤ ν₀ * h) (hs : 32 * ν₀ * h ≤ 1)
    (x : ℝ) (hx : 1 / (2 * h) < x * |ν|) : 2 * Real.exp (-(1 / 8 * x)) ≤ h := by
  have h0 : 0 < 1 / (2 * h) := by positivity
  have hν0 : 0 < |ν| := by
    rcases (abs_nonneg ν).eq_or_lt with h1 | h1
    · rw [← h1, mul_zero] at hx
      linarith
    · exact h1
  have hx0 : 0 < x := by
    by_contra hc
    have : x * |ν| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hν0.le
    linarith
  have h1 : 1 / (2 * h) < x * (ν₀ * h) :=
    lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hν hx0.le)
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 := exp_neg_le_inv (x := 1 / 8 * x) (by positivity)
  have h3 : (1 / 8 * x)⁻¹ ≤ h / 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    have h4 : (h / 2)⁻¹ = 2 / h := by rw [inv_div]
    rw [h4, div_le_iff₀ hh]
    have h5 : x * (ν₀ * h) * (2 * h) = (32 * ν₀ * h) * (x * h) / 16 := by ring
    rw [h5] at h1
    have h6 : (32 * ν₀ * h) * (x * h) ≤ 1 * (x * h) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    linarith
  linarith

/-- The facts about a one-parameter family of profiles `c(τ)`, `|τ| ≤ h`, used in the bound of the
determinant for `|τ| ≤ c₀h`: `c(0)` has zero mean and does not depend on the slow angle, `K(τ, ·)`
is even, `‖c(τ) - c(0)‖ ≤ Φ|τ|`, and the solutions with the profiles `c(τ)` have the bounds of
`exists_two_sol` on `D^loc ∪ D^out` with the parameter `κ`. -/
structure HalfFam (C κ Φ h ν : ℝ) (c : ℂ → ℤ × ℤ → ℂ) (K : ℂ → ℂ × ℂ → ℂ) : Prop where
  mean : c 0 0 = 0
  zero_fst : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c 0 k = 0
  even : ∀ τ α, K τ (-α) = K τ α
  diff : ∀ τ, Summable (fun k => wtS 1 k * ‖c τ k - c 0 k‖) ∧
    nrmS 1 (fun k => ‖c τ k - c 0 k‖) ≤ Φ * ‖τ‖
  sol : ∃ S S' : ℤ × ℤ → ℝ, nrmS 1 S ≤ C * (h + h) ∧ nrmS 1 S' ≤ C ∧
    (∀ τ : ℂ, ‖τ‖ ≤ h → Modes (c τ) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S' ∧
      IsSol (K τ) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 (nrmS 1 S) (nrmS 1 S')
        (TF (c τ) (ν, 1 / h)) ∧
      ∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (c τ) (ν, 1 / h)) p = wF (c τ) (ν, 1 / h) p) ∧
    ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h,
      DifferentiableOn ℂ (fun τ => WT (c τ) (ν, 1 / h) k u) (ball 0 h) ∧
        DifferentiableOn ℂ (fun τ => T1T (c τ) (ν, 1 / h) k u) (ball 0 h)
  sol₀ : ∃ S₀ S₀' : ℤ × ℤ → ℝ, nrmS 1 S₀ ≤ C * (h + 0) ∧
    Modes (c 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S₀ S₀'

/-- **The weak part of the solution** for a family of profiles: the bounds of `W(τ) - W(0)` in the
weight `|ψ₀|²` and of `T₁(τ) - T₁(0)` at `u = 0`. -/
theorem half_weak :
    ∃ Cw Cw' : ℝ, 0 < Cw ∧ 0 < Cw' ∧ ∀ (κ h ν C Φ : ℝ) (c : ℂ → ℤ × ℤ → ℂ) (τ : ℂ)
      (S S' : ℤ × ℤ → ℝ), 0 < h → 0 < κ * h → κ * h ≤ 1 → 4 * Cw' * C ≤ κ →
      nrmS 1 S ≤ C * (h + h) → nrmS 1 S' ≤ C →
      (Summable (fun k => wtS 1 k * ‖c τ k - c 0 k‖) ∧
        nrmS 1 (fun k => ‖c τ k - c 0 k‖) ≤ Φ * ‖τ‖) →
      (∀ τ' : ℂ, ‖τ'‖ ≤ h → Modes (c τ') (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S') →
      (∀ k, DifferentiableOn ℂ (fun τ => T1T (c τ) (ν, 1 / h) k 0) (ball 0 h)) →
      (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ h → ‖τ‖ < h / 2 →
      ∃ s t : ℤ × ℤ → ℝ, (∀ k, 0 ≤ s k) ∧ Summable (fun k => wtS 1 k * s k) ∧
        nrmS 1 s ≤ Cw * Φ * ‖τ‖ ∧
        (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (c τ) (ν, 1 / h) k u
          - WT (c 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * s k) ∧
        Summable (fun k => wtS 1 k * t k) ∧ nrmS 1 t ≤ 8 * C * ‖τ‖ / h ∧
        ∀ k, ‖T1T (c τ) (ν, 1 / h) k 0 - T1T (c 0) (ν, 1 / h) k 0‖ ≤ t k := by
  obtain ⟨Cw, Cw', hCw, hCw', hweak⟩ := weak_weight (ϱ₁ := 1) (ϱ₂ := 2) one_pos one_lt_two
  refine ⟨Cw, Cw', hCw, hCw', ?_⟩
  intro κ h ν C Φ c τ S S' hh hκh hκh1 hκ hnS hnS' hdiff hone hpar h0D hτ2
  have hτh : ‖τ‖ ≤ h := by linarith
  have Hτ := hone τ hτh
  have H0 := hone 0 (by rw [norm_zero]; exact hh.le)
  obtain ⟨s, hs0, hss, hsn, hs⟩ := hweak κ h 1 hκh hκh1 zero_le_one (ν, 1 / h) (c τ)
    (c 0) S S' S S' Hτ H0 (Hτ.holoW isOpen_D) (H0.holoW isOpen_D) hdiff.1 (by
      calc Cw' * (nrmS 1 S + nrmS 1 S) ≤ Cw' * (C * (h + h) + C * (h + h)) := by gcongr
        _ = 4 * Cw' * C * h := by ring
        _ ≤ κ * h := mul_le_mul_of_nonneg_right hκ hh.le)
  refine ⟨s, fun k => 8 * ‖τ‖ / h * S' k, hs0, hss, hsn.trans ?_, hs, ?_, ?_, fun k => ?_⟩
  · calc Cw * nrmS 1 (fun k => ‖c τ k - c 0 k‖) ≤ Cw * (Φ * ‖τ‖) :=
          mul_le_mul_of_nonneg_left hdiff.2 hCw.le
      _ = _ := by ring
  · refine (Hτ.S's.mul_left (8 * ‖τ‖ / h)).congr fun k => ?_
    ring
  · rw [nrmS_smul]
    calc 8 * ‖τ‖ / h * nrmS 1 S' ≤ 8 * ‖τ‖ / h * C := by gcongr
      _ = _ := by ring
  · have h1 := norm_sub_zero_le (f := fun τ => T1T (c τ) (ν, 1 / h) k 0) (r := h)
      (M := mWeight 0 * S' k) hh (hpar k) (fun τ' hτ' =>
        (hone τ' (mem_ball_zero_iff.mp hτ').le).bT k 0 h0D) hτ2
    have h3 : mWeight 0 = 4 := by
      unfold mWeight
      rw [psi0]
      norm_num
    rw [h3] at h1
    refine h1.trans (le_of_eq ?_)
    ring

/-- The background part of `E` contains only even harmonics of the fast angle. -/
theorem EBt_odd {c₀ : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} (hc : ∀ k : ℤ × ℤ, Odd k.2 → c₀ k = 0) (yS : ℝ)
    {k₂ : ℤ} (hk : Odd k₂) (y : ℝ) : EBt c₀ ω yS k₂ y = 0 := by
  have hsupp := WT_support (P := fun k : ℤ × ℤ => Even k.2) (fun k l h1 h2 => by
    have h3 : Even (k.2 - l.2) := h2
    have h4 := h3.add h1
    rwa [sub_add_cancel] at h4) (c := c₀) (ω := ω)
    (fun k hk => hc k (Int.not_even_iff_odd.mp hk))
  have hk' : ¬Even k₂ := Int.not_even_iff_odd.mpr hk
  unfold EBt eMode
  rw [(hsupp (0, k₂) hk' _).1, (hsupp (-(0, k₂)) (by simpa using hk') _).1]
  simp

/-- **The bound of the determinant for fixed parameters**: the first claim uses that the background
has the period `π` in the fast angle, the second one does not. -/
theorem half_core {c : ℂ → ℤ × ℤ → ℂ} {K : ℂ → ℂ × ℂ → ℂ}
    (hmean0 : c 0 0 = 0) (hfst0 : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c 0 k = 0)
    (hKn : ∀ τ α, K τ (-α) = K τ α)
    {κ κ₀ h ν ν₀ C η AE A0 CB CE CD : ℝ} {τ : ℂ} {S S' S₀ S₀' s t : ℤ × ℤ → ℝ} (hh : 0 < h)
    (hC : 0 < C) (hη0 : 0 < η) (hηa : 512 * aSing * η ≤ 1) (hη4 : η ≤ 1 / 4)
    (hAE : AE = 2 * aSing * C) (hA0 : A0 = 2 * aSing ^ 2 * C ^ 2)
    (hCB : CB = 8 * C + 32 * aSing ^ 3 * C) (hCE : 0 ≤ CE)
    (hCD : CD = 16 * C + 8 * aSing ^ 2 * CE) (hκ01 : κ + 1 ≤ κ₀) (hκ2 : 2304 * AE ≤ κ₀)
    (hκ3 : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) (hκ4 : 3 ≤ κ₀) (hs1 : 4 * h ≤ 1) (hs3 : 32 * ν₀ * h ≤ 1)
    (hs5 : ν₀ * (aSing + 1) * h ≤ 5 / 16) (hs7 : 18 * AE / aSing * h ≤ 4 / 128)
    (hs8 : (3 + κ₀) * h ≤ aSing) (hs9 : ν₀ * h ≤ 1) (hν : |ν| ≤ ν₀ * h)
    (hτη : CE * ‖τ‖ ≤ η * h) (hτh : ‖τ‖ ≤ h) (hnS : nrmS 1 S ≤ C * (h + h)) (hnS' : nrmS 1 S' ≤ C)
    (hnS₀ : nrmS 1 S₀ ≤ C * (h + 0))
    (hone : ∀ τ' : ℂ, ‖τ'‖ ≤ h → Modes (c τ') (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S' ∧
      IsSol (K τ') (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 (nrmS 1 S) (nrmS 1 S')
        (TF (c τ') (ν, 1 / h)) ∧
      ∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (c τ') (ν, 1 / h)) p = wF (c τ') (ν, 1 / h) p)
    (H₀ : Modes (c 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S₀ S₀')
    (hpar : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h,
      DifferentiableOn ℂ (fun τ => WT (c τ) (ν, 1 / h) k u) (ball 0 h))
    (hs0 : ∀ k, 0 ≤ s k) (hss : Summable fun k => wtS 1 k * s k) (hsn : nrmS 1 s ≤ CE * ‖τ‖)
    (hs : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (c τ) (ν, 1 / h) k u
      - WT (c 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * s k)
    (hts : Summable fun k => wtS 1 k * t k) (htn : nrmS 1 t ≤ 8 * C * ‖τ‖ / h)
    (ht : ∀ k, ‖T1T (c τ) (ν, 1 / h) k 0 - T1T (c 0) (ν, 1 / h) k 0‖ ≤ t k) {e : ℝ}
    (he : cEnt (1 - 3 * (1 / 8)) * (2 * (CD * ‖τ‖ / h) + 96 * (CB / h) * (CE * ‖τ‖) / (1 / 8)
        + CB / h * Real.exp (2 + (1 - 3 * (1 / 8)) / 2) * Real.exp (-((aSing - κ₀ * h) / h)))
          * Real.exp (-((aSing - κ₀ * h) / h)) ≤ e) :
    ((∀ k : ℤ × ℤ, Odd k.2 → c 0 k = 0) →
      ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
        ≤ 25 * ‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0‖ * e + 50 * e ^ 2) ∧
      ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
        ≤ 25 / 4 * cDet (1 - 3 * (1 / 8)) * (CB / h) ^ 2 * Real.exp (-((aSing - κ₀ * h) / h)) := by
  have ha := aSing_pos
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha2 : aSing ≤ 2 := by
    unfold aSing
    linarith [Real.pi_le_four]
  have hAE0 : 0 ≤ AE := by rw [hAE]; positivity
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hκ0 : 0 < κ₀ := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hκa : κ₀ * h < aSing := by nlinarith
  obtain ⟨Hτ, hIs, hwF⟩ := hone τ hτh
  obtain ⟨H0, hIs0, hwF0⟩ := hone 0 (by rw [norm_zero]; exact hh.le)
  -- the segment
  have hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ Dloc 1 ∪ Dout 2 κ h := by
    intro y hy
    refine seg_mem_D two_pos (lt_of_le_of_lt hy ?_)
    have : (κ + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ01 hh.le
    linarith
  have hymem : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), |y| ≤ aSing - κ₀ * h ∧
      |y| < aSing := fun y hy => by
    have h1 : |y| ≤ aSing - κ₀ * h := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
    refine ⟨h1, lt_of_le_of_lt h1 ?_⟩
    have := mul_pos hκ0 hh
    linarith
  obtain ⟨⟨hEB, hEBn⟩, -, hmean⟩ := seg_hyp (c := fun τ => c τ) (A := 0) (η := η) (τ := 0)
    hh isOpen_D (by linarith) hκa hC le_rfl hmean0 (by rw [mul_zero]; positivity) (by simp)
    (by simpa using hh) hnS hnS₀ (fun τ' hτ' => (hone τ' hτ').1) H₀ hpar hseg
  obtain ⟨hE1, hE1n⟩ := E1t_norm_psi hh hκ0 hκa hss hseg (Hτ.holoW isOpen_D) (H0.holoW isOpen_D) hs
  have hTr := fun (y : ℝ) (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) (α : ℂ × ℂ)
      (hα : α ∈ polyStrip (1 - 1 / 8)) =>
    seg_transport (c := fun τ => c τ) hh hh1 (by linarith) hC hfst0 (hKn τ) hnS
      hnS' Hτ hIs hwF hseg hy (polyStrip_mono (by norm_num) hα)
  have hTr0 := fun (y : ℝ) (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) (α : ℂ × ℂ)
      (hα : α ∈ polyStrip (1 - 1 / 8)) =>
    (seg_transport (c := fun τ => c τ) hh hh1 (by linarith) hC hfst0 (hKn 0) hnS
      hnS' H0 hIs0 hwF0 hseg hy (polyStrip_mono (by norm_num) hα)).2
  rw [← hAE] at hEBn
  rw [← hA0] at hmean
  rw [← hCB] at hTr hTr0
  -- the difference `𝒟 - 𝒟_B`
  have hD1 : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip (1 - 1 / 8),
      ‖Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I) α
        - Dsym (TF (c 0) (ν, 1 / h)) ((y : ℂ) * I) α‖ ≤ CD * ‖τ‖ / h := by
    intro y hy α hα
    obtain ⟨h1, h2⟩ := hymem y hy
    refine (norm_Dsym_sub_le Hτ H0 hIs hIs0 (hKn τ) (hKn 0) hwF hwF0 hs0
      hss hts hs ht (by positivity : 0 < κ₀ * h) h2 (fun v hv => hseg v (hv.trans h1))
      (dlt_pos_of_mem (Ioo_subset_Icc_self hy)) (polyStrip_mono (by norm_num) hα)).trans ?_
    have hs0' : 0 ≤ nrmS 1 s := nrmS_nonneg hs0
    have h3 : 8 * aSing ^ 2 * nrmS 1 s / (κ₀ * h) ≤ 8 * aSing ^ 2 * (CE * ‖τ‖) / (1 * h) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hh.le)
    calc 2 * nrmS 1 t + 8 * aSing ^ 2 * nrmS 1 s / (κ₀ * h)
        ≤ 2 * (8 * C * ‖τ‖ / h) + 8 * aSing ^ 2 * (CE * ‖τ‖) / (1 * h) :=
          add_le_add (mul_le_mul_of_nonneg_left htn (by norm_num)) h3
      _ = CD * ‖τ‖ / h := by
          rw [hCD]
          ring
  have hBan : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), AnalyticOnNhd ℂ
      (Dsym (TF (c 0) (ν, 1 / h)) ((y : ℂ) * I)) (polyStrip (1 - 1 / 8)) := by
    intro y hy α hα
    obtain ⟨h1, -⟩ := hymem y hy
    exact Dsym_analyticAt hIs0 (hseg y h1) (by
      rw [neg_iy]
      exact hseg _ (by rwa [abs_neg])) α (polyStrip_mono (by norm_num) hα)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := small_conditions hh hs1 hη0 hηa hη4 hκ2 hκ4 hν hs5 hs7
    hs8 hs9 hκ3
  have h0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  refine ⟨fun hodd0 => ?_, ?_⟩
  swap
  · have hdet := det_of_transport (B := CB / h) (εE := CE * ‖τ‖) (η := η)
      (𝒟 := fun y : ℝ => Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I))
      zero_le_one hh (by linarith) hη4 (by linarith) hκa hEB hEBn hE1
      (hE1n.trans hsn) (by linarith) (by linarith) hτη c2 (by norm_num) c3 (by norm_num) hA00 hmean
      c4 c5 c6 c7 c8
      (fun y hy α hα => (hTr y hy α hα).1) (fun y hy α hα => (hTr y hy α hα).2)
      (fun y _ α _ => Dsym_TF_periodic _ _ _ α)
      (by
        rw [h0]
        exact fderiv_even_zero (Dsym_zero_neg _))
    rw [h0] at hdet
    exact hdet
  have hdet := entries_of_transport_parity (B := CB / h) (B₁ := CD * ‖τ‖ / h) (εE := CE * ‖τ‖)
    (𝒟 := fun y : ℝ => Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I))
    (𝒟B := fun y : ℝ => Dsym (TF (c 0) (ν, 1 / h)) ((y : ℂ) * I))
    zero_le_one hh (by linarith) hη4 (by linarith) hκa hEB hEBn hE1
    (hE1n.trans hsn) (by linarith) (by linarith) hτη c2 (by norm_num) c3 (by norm_num) hA00 hmean
    c4 c5 c6 c7 c8
    (fun y hy α hα => (hTr y hy α hα).1) (fun y hy α hα => (hTr y hy α hα).2)
    (fun y _ α _ => Dsym_TF_periodic _ _ _ α)
    (by
      rw [h0]
      exact fderiv_even_zero (Dsym_zero_neg _)) ha2
    (fun k₂ hk y _ => EBt_odd hodd0 _ hk y) (half_resonance hh hν hs3) hBan
    hTr0 (fun y _ α _ => TF_shPi hodd0 _ α) hD1 he
  rw [h0] at hdet
  exact hdet

/-- The last step: `25 A (Kx) + 50 (Kx)² ≤ 50 (K + K²)(A + x) x`. -/
theorem half_last {A K x : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    25 * A * (K * x) + 50 * (K * x) ^ 2 ≤ 50 * (K + K ^ 2) * (A + x) * x := by
  have q1 : 0 ≤ K ^ 2 * A * x := by positivity
  have q2 : 0 ≤ K * x ^ 2 := by positivity
  have q3 : 0 ≤ K * A * x := by positivity
  nlinarith

/-- **The bound of the determinant for a family of profiles.** For `K₀ ≥ 1`, `C > 0`, `Φ ≥ 0`
there are `κ ≥ 2K₀` and `c₀, C', h₁`, depending only on `K₀`, `C`, `Φ`, `ν₀`, such that for
`0 < h < h₁`, `|ν| ≤ ν₀h`, every family with the properties `HalfFam` and `|τ| ≤ c₀h` the matrix
`D = ∂²_α 𝒟(0, 0)` satisfies `|det D| ≤ C' h^{-2} e^{-a/h}`, and if the background has the period
`π` in the fast angle, then `|det D| ≤ C' (|D₁₁| + e) e`, `e = |τ| L_h + h L_h²`. -/
theorem half_bound_gen {K₀ C Φ ν₀ : ℝ} (hK₀ : 1 ≤ K₀) (hC : 0 < C) (hΦ : 0 ≤ Φ) :
    ∃ κ c₀ C' h₁ : ℝ, 2 * K₀ ≤ κ ∧ 0 < c₀ ∧ 0 ≤ C' ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      κ * h ≤ 1 ∧ h ≤ 1 ∧ ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ (c : ℂ → ℤ × ℤ → ℂ) (K : ℂ → ℂ × ℂ → ℂ),
        HalfFam C κ Φ h ν c K → ∀ τ : ℂ, ‖τ‖ ≤ c₀ * h →
          ((∀ k : ℤ × ℤ, Odd k.2 → c 0 k = 0) →
            ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
              ≤ C' * (‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0‖
                + (‖τ‖ * Lh h + h * Lh h ^ 2)) * (‖τ‖ * Lh h + h * Lh h ^ 2)) ∧
          ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
            ≤ C' / h ^ 2 * Real.exp (-(aSing / h)) := by
  have ha := aSing_pos
  have ha1 : 1 ≤ aSing := one_le_aSing
  obtain ⟨Cw, Cw', hCw, hCw', hweak⟩ := half_weak
  -- the constants
  obtain ⟨CE, hCE⟩ : ∃ x, x = Cw * Φ := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  obtain ⟨κ₁, hκ₁⟩ : ∃ x, x = 2 * K₀ + 4 * Cw' * C := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ x, x = 1 / (512 * aSing) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηa : 512 * aSing * η ≤ 1 := by
    rw [hη]
    field_simp
    exact le_rfl
  have hη4 : η ≤ 1 / 4 := by nlinarith
  obtain ⟨AE, hAE⟩ : ∃ x, x = 2 * aSing * C := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ x, x = 2 * aSing ^ 2 * C ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ x, x = κ₁ + 4 + 2304 * AE + 2 * (A0 + 20 * AE ^ 2) := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ x, x = 8 * C + 32 * aSing ^ 3 * C := ⟨_, rfl⟩
  obtain ⟨CD, hCD⟩ : ∃ x, x = 16 * C + 8 * aSing ^ 2 * CE := ⟨_, rfl⟩
  have hAE0 : 0 ≤ AE := by rw [hAE]; positivity
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  have hCD0 : 0 ≤ CD := by rw [hCD]; positivity
  have hP0 : 0 < 4 * Cw' * C := by positivity
  have hP2 : 0 ≤ 2 * (A0 + 20 * AE ^ 2) := by positivity
  have hκ10 : 2 ≤ κ₁ := by linarith
  have hκ01 : κ₁ + 1 ≤ κ₀ := by linarith
  have hκ2 : 2304 * AE ≤ κ₀ := by linarith
  have hκ3 : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀ := by linarith
  have hκ4 : 3 ≤ κ₀ := by linarith
  -- small `h`
  obtain ⟨h₁, hh₁, hsmall⟩ := exists_threshold (((eventually_mul_le 4 one_pos).and
    ((eventually_mul_le κ₁ one_pos).and (eventually_mul_le (32 * ν₀) one_pos))).and
    ((eventually_mul_le (ν₀ * (aSing + 1)) (by norm_num : (0 : ℝ) < 5 / 16)).and
      ((eventually_mul_le (18 * AE / aSing) (by norm_num : (0 : ℝ) < 4 / 128)).and
        ((eventually_mul_le (3 + κ₀) ha).and (eventually_mul_le ν₀ one_pos)))))
  obtain ⟨C₄, hC₄⟩ : ∃ x, x = cEnt (1 - 3 * (1 / 8)) * Real.exp κ₀
      * (2 * CD + 768 * CB * CE + CB * Real.exp 3 * Real.exp κ₀) := ⟨_, rfl⟩
  have hC₄0 : 0 ≤ C₄ := by
    have := cEnt_nonneg (1 - 3 * (1 / 8))
    rw [hC₄]
    positivity
  obtain ⟨C₅, hC₅⟩ : ∃ x, x = 25 / 4 * cDet (1 - 3 * (1 / 8)) * CB ^ 2 * Real.exp κ₀ := ⟨_, rfl⟩
  have hC₅0 : 0 ≤ C₅ := by
    have := cDet_nonneg (1 - 3 * (1 / 8))
    rw [hC₅]
    positivity
  refine ⟨κ₁, min (1 / 4) (η / (CE + 1)), 50 * (C₄ + C₄ ^ 2) + C₅, h₁, by linarith, by positivity,
    by positivity, hh₁, ?_⟩
  intro h hh hlt
  obtain ⟨⟨hs1, hs2, hs3⟩, hs5, hs7, hs8, hs9⟩ := hsmall h hh hlt
  have hh1 : h ≤ 1 := by linarith
  refine ⟨hs2, hh1, fun ν hν c K H τ hτ => ?_⟩
  have hκ₁h : 0 < κ₁ * h := by positivity
  have hτ4 : ‖τ‖ ≤ 1 / 4 * h :=
    hτ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hτη : CE * ‖τ‖ ≤ η * h := by
    have h1 : ‖τ‖ ≤ η / (CE + 1) * h :=
      hτ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    calc CE * ‖τ‖ ≤ (CE + 1) * (η / (CE + 1) * h) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
      _ = η * h := by field_simp
  have hτh : ‖τ‖ ≤ h := by linarith
  have hτ2 : ‖τ‖ < h / 2 := by linarith
  obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := H.sol
  obtain ⟨S₀, S₀', hnS₀, H₀⟩ := H.sol₀
  have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    have := seg_mem_D (ϱ₁ := 1) (ϱ₂ := 2) (κ₁ := κ₁) (h := h) two_pos (y := 0) (by
      rw [abs_zero]
      nlinarith)
    simpa using this
  obtain ⟨s, t, hs0, hss, hsn, hs, hts, htn, htb⟩ := hweak κ₁ h ν C Φ c τ S S' hh hκ₁h hs2
    (by linarith) hnS hnS' (H.diff τ) (fun τ' hτ' => (hone τ' hτ').1) (fun k => (hpar k 0 h0D).2)
    h0D hτ2
  rw [← hCE] at hsn
  obtain ⟨hd1, hd2⟩ := half_core H.mean H.zero_fst H.even hh hC hη0 hηa hη4 hAE hA0 hCB hCE0 hCD
    hκ01 hκ2 hκ3 hκ4 hs1 hs3 hs5 hs7 hs8 hs9 hν hτη hτh hnS hnS' hnS₀ hone H₀
    (fun k u hu => (hpar k u hu).1) hs0 hss hsn hs hts htn htb
    (half_e_le hh hCB0 hCD0 hCE0 (norm_nonneg τ) (cEnt_nonneg _))
  rw [← hC₄] at hd1
  have hL0 := (Lh_pos hh).le
  have hx0 : 0 ≤ ‖τ‖ * Lh h + h * Lh h ^ 2 := by positivity
  have hA0' := norm_nonneg (hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0)
  constructor
  · intro hodd
    refine ((hd1 hodd).trans (half_last hA0' hC₄0 hx0)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hx0
    linarith
  · refine hd2.trans ?_
    have e1 : 25 / 4 * cDet (1 - 3 * (1 / 8)) * (CB / h) ^ 2 * Real.exp (-((aSing - κ₀ * h) / h))
        = C₅ / h ^ 2 * Real.exp (-(aSing / h)) := by
      have e2 : -((aSing - κ₀ * h) / h) = κ₀ + -(aSing / h) := by field_simp; ring
      rw [e2, Real.exp_add, hC₅]
      field_simp
    rw [e1]
    have h1 : C₅ ≤ 50 * (C₄ + C₄ ^ 2) + C₅ := le_add_of_nonneg_left (by positivity)
    gcongr

/-- **The family `zM + τf`** has the properties `HalfFam`, `Φ = ‖f‖`. -/
theorem halfFam_cMf {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h : ℝ, 0 < h → h ≤ 1 → 2 * K₀ ≤ κ → κ * h ≤ 1 → ∀ ν : ℝ,
      ∀ z : ℂ, ‖z‖ ≤ R₀ → HalfFam C κ (nrmS 1 (bf f 1)) h ν (fun τ => cMf M f z τ)
        (fun τ => KMf M f z τ) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol hM f (R₀ := R₀) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 2)
    hR₀ zero_le_one one_pos one_lt_two
  refine ⟨K₀, C, hK₀, hC, fun κ h hh hh1 hκ hκh1 ν z hz => ?_⟩
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hcd : ∀ (τ : ℂ) k, ‖cMf M f z τ k - cMf M f z 0 k‖ = ‖τ‖ * bf f 1 k := fun τ k => by
    have e : cMf M f z τ k - cMf M f z 0 k = τ * f.coeff k := by
      unfold cMf
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold bf
    ring
  refine ⟨?_, fun k hk => ?_, fun τ α => KMf_neg M f z τ α, fun τ => ⟨?_, le_of_eq ?_⟩, ?_, ?_⟩
  · unfold cMf
    have h1 : M.coeff 0 = 0 := hM
    simp [h1]
  · unfold cMf
    rw [ite_eq_right hk]
    simp
  · refine ((summable_bf f 1 1).mul_left ‖τ‖).congr fun k => ?_
    rw [hcd]
    ring
  · rw [mul_comm, ← nrmS_smul]
    congr 1
    funext k
    rw [hcd]
  · obtain ⟨S, S', hnS, hnS', hone, -, hpar⟩ := hsol κ h h hh hh1 hκh hκh1 hh.le (by nlinarith) ν
    exact ⟨S, S', hnS, hnS', fun τ hτ => hone z τ hz hτ, fun k u hu => hpar z hz k u hu⟩
  · obtain ⟨S₀, S₀', hnS₀, -, hone₀, -, -⟩ := hsol κ h 0 hh hh1 hκh hκh1 le_rfl (by nlinarith) ν
    exact ⟨S₀, S₀', hnS₀, (hone₀ z 0 hz (by rw [norm_zero])).1⟩

/-- **The bound of the determinant for `|τ| ≤ c₀h`**: with `e = |τ| L_h + h L_h²`,
`|det ∂²_α 𝒟(0, 0)| ≤ C (|∂²_x 𝒟(0, 0)| + e) e` for `|z| ≤ R₀`, `|τ| ≤ c₀h`, `|ν| ≤ ν₀h` and small
`h`, if the background has the period `π` in the fast angle. -/
theorem half_bound {M : TrigPoly} (hM : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2)
    {R₀ ν₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ c₀ C h₁ : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ c₀ * h → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C * (‖hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0 0 0‖
              + (‖τ‖ * Lh h + h * Lh h ^ 2)) * (‖τ‖ * Lh h + h * Lh h ^ 2) := by
  obtain ⟨K₀, C, hK₀, hC, hfam⟩ := halfFam_cMf hM f hR₀
  have hΦ : 0 ≤ nrmS 1 (bf f 1) := nrmS_nonneg fun k => by
    unfold bf
    positivity
  obtain ⟨κ, c₀, C', h₁, hκ, hc₀, hC', hh₁, hb⟩ := half_bound_gen (ν₀ := ν₀) hK₀ hC hΦ
  refine ⟨c₀, C', h₁, hc₀, hC', hh₁, fun h hh hlt z τ hz hτ ν hν => ?_⟩
  obtain ⟨hκh, hh1, hb⟩ := hb h hh hlt
  refine (hb ν hν _ _ (hfam κ h hh hh1 hκ hκh ν z hz) τ hτ).1 fun k hk => ?_
  have h1 : M.coeff k.2 = 0 := hM2 k.2 (fun h2 => by
    have h3 : (2 : ℤ) ∣ k.2 := by exact_mod_cast h2
    exact (Int.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h3))
  unfold cMf
  rw [h1]
  simp

/-- **Lemma 7.3 with `N = 1` for `|τ| ≤ c₀h`** and an arbitrary background: the bound of
`det_bound_one` in the wider range. -/
theorem rough_bound_one {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ ν₀ : ℝ}
    (hR₀ : 0 ≤ R₀) :
    ∃ c₀ C h₁ : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ c₀ * h → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C / h ^ 2 * Real.exp (-(aSing / h)) := by
  obtain ⟨K₀, C, hK₀, hC, hfam⟩ := halfFam_cMf hM f hR₀
  have hΦ : 0 ≤ nrmS 1 (bf f 1) := nrmS_nonneg fun k => by
    unfold bf
    positivity
  obtain ⟨κ, c₀, C', h₁, hκ, hc₀, hC', hh₁, hb⟩ := half_bound_gen (ν₀ := ν₀) hK₀ hC hΦ
  refine ⟨c₀, C', h₁, hc₀, hC', hh₁, fun h hh hlt z τ hz hτ ν hν => ?_⟩
  obtain ⟨hκh, hh1, hb⟩ := hb h hh hlt
  exact (hb ν hν _ _ (hfam κ h hh hh1 hκ hκh ν z hz) τ hτ).2

end Separatrix.Dynamics.Two
