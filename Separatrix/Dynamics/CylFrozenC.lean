module

public import Separatrix.Dynamics.CylFrozenB

/-!
# S2, part c. The comparison at `x = 0`

Two solutions of (6.4) with the same frequencies `(ν, 1/h)`, `|ν| ≤ ν₀h`, whose profiles coincide
at `x = 0` (`Σ_j c_{(j,ℓ)} = Σ_j c'_{(j,ℓ)}` for all `ℓ`), differ at `x = 0` by `O(h)`. The modes in
`θ` of the difference satisfy `d_ℓ' + i(ℓ/h)d_ℓ = -[N(W)_ℓ - N(W')_ℓ] - iν(P_ℓ - P'_ℓ)`. The first
term is small against the difference of `W`, `W'`, because `|(2ψ₀²)⁻¹| m_s ≤ (s₀ + C₃/κ)/2`, the
second one is `O(ν)`.

* `s2_best`: the smallest majorant of a family.
* `s2_NN_sub_le`: the difference of the quadratic terms in the weight `m_s`.
* `s2_red_compare`: **the comparison**: `|W_ℓ - W'_ℓ| ≤ C_B m_s Z_ℓ`,
  `|T_ℓ - T'_ℓ| ≤ C_M |ψ₀|²(s + h) Z_ℓ` with `‖Z‖ ≤ 4Cν₀h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The smallest majorant** of a family of functions in the weight `m > 0`. -/
theorem s2_best {ι : Type*} {D : Set ℂ} (hDn : D.Nonempty) {m : ℂ → ℝ} (hm : ∀ u ∈ D, 0 < m u)
    {w : ι → ℂ → ℂ} {a : ι → ℝ} (ha : ∀ i, ∀ u ∈ D, ‖w i u‖ ≤ m u * a i) :
    ∃ X : ι → ℝ, (∀ i, 0 ≤ X i) ∧ (∀ i, X i ≤ a i) ∧ (∀ i, ∀ u ∈ D, ‖w i u‖ ≤ m u * X i) ∧
      ∀ i b, (∀ u ∈ D, ‖w i u‖ ≤ m u * b) → X i ≤ b := by
  obtain ⟨u₀, hu₀⟩ := hDn
  have : Nonempty D := ⟨⟨u₀, hu₀⟩⟩
  have hle : ∀ i b, (∀ u ∈ D, ‖w i u‖ ≤ m u * b) → ∀ u : D, ‖w i u‖ / m u ≤ b := fun i b h u => by
    rw [div_le_iff₀ (hm u u.property), mul_comm]
    exact h u u.property
  have hbdd : ∀ i, BddAbove (range fun u : D => ‖w i u‖ / m u) := fun i => ⟨a i, by
    rintro x ⟨u, rfl⟩
    exact hle i (a i) (ha i) u⟩
  refine ⟨fun i => ⨆ u : D, ‖w i u‖ / m u, fun i => ?_, fun i => ciSup_le (hle i (a i) (ha i)),
    fun i u hu => ?_, fun i b h => ciSup_le (hle i b h)⟩
  · exact (div_nonneg (norm_nonneg _) (hm u₀ hu₀).le).trans (le_ciSup (hbdd i) ⟨u₀, hu₀⟩)
  · have h1 := le_ciSup (hbdd i) ⟨u, hu⟩
    rw [div_le_iff₀ (hm u hu), mul_comm] at h1
    exact h1

/-- **The difference of the quadratic terms** at a point `u` in the weight `m_s`: if
`|W_ℓ| ≤ m_s σ_ℓ`, `|W'_ℓ| ≤ m_s σ'_ℓ`, `|W_ℓ - W'_ℓ| ≤ m_s X_ℓ` and `s + h(1 + |tanh u|) ≤ ε`, then
`|N(W)_ℓ - N(W')_ℓ| ≤ m_s (ε/2)(X ⋆ σ + σ' ⋆ X)_ℓ`. -/
theorem s2_NN_sub_le {s h ε : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {u : ℂ} (hψ : psi0 u ≠ 0)
    (hε : s + h * (1 + ‖Complex.tanh u‖) ≤ ε) {W W' : ℤ → ℂ → ℂ} {σ σ' X : ℤ → ℝ}
    (hσ0 : ∀ ℓ, 0 ≤ σ ℓ) (hσ0' : ∀ ℓ, 0 ≤ σ' ℓ) (hX0 : ∀ ℓ, 0 ≤ X ℓ)
    (hσs : Summable fun ℓ => wtS 1 ℓ * σ ℓ) (hσs' : Summable fun ℓ => wtS 1 ℓ * σ' ℓ)
    (hXs : Summable fun ℓ => wtS 1 ℓ * X ℓ) (hW : ∀ ℓ, ‖W ℓ u‖ ≤ s2Wt s h u * σ ℓ)
    (hW' : ∀ ℓ, ‖W' ℓ u‖ ≤ s2Wt s h u * σ' ℓ) (hX : ∀ ℓ, ‖W ℓ u - W' ℓ u‖ ≤ s2Wt s h u * X ℓ)
    (ℓ : ℤ) : ‖(2 * psi0 u ^ 2)⁻¹ * (∑' b, W b u * W (ℓ - b) u)
      - (2 * psi0 u ^ 2)⁻¹ * (∑' b, W' b u * W' (ℓ - b) u)‖
      ≤ s2Wt s h u * (ε / 2 * (convS X σ ℓ + convS σ' X ℓ)) := by
  have hm0 : ∀ v, 0 ≤ s2Wt s h v := s2Wt_nonneg hs hh
  have hd : Dom {u} (s2Wt s h) 1 W σ := ⟨hσ0, hσs, fun k => differentiableOn_singleton,
    fun k v hv => by rw [mem_singleton_iff.mp hv]; exact hW k⟩
  have hd' : Dom {u} (s2Wt s h) 1 W' σ' := ⟨hσ0', hσs', fun k => differentiableOn_singleton,
    fun k v hv => by rw [mem_singleton_iff.mp hv]; exact hW' k⟩
  have h1 := bil_sub (q := fun v => (2 * psi0 v ^ 2)⁻¹) zero_le_one hm0 hd hd' ℓ
    (mem_singleton u)
  unfold bil at h1
  rw [h1]
  obtain ⟨hc1, -, -⟩ := weighted_conv_le (zero_le_one : (0 : ℝ) ≤ 1) hX0 hσ0 hXs hσs
  obtain ⟨hc2, -, -⟩ := weighted_conv_le (zero_le_one : (0 : ℝ) ≤ 1) hσ0' hX0 hσs' hXs
  obtain ⟨m, hm⟩ : ∃ m, m = s2Wt s h u := ⟨_, rfl⟩
  have hm1 : 0 ≤ m := hm ▸ hm0 u
  rw [← hm] at hW hW' hX ⊢
  have b1 : ‖∑' b, (W b u - W' b u) * W (ℓ - b) u‖ ≤ m ^ 2 * convS X σ ℓ := by
    unfold convS
    rw [← tsum_mul_left]
    refine tsum_of_norm_bounded ((hc1 ℓ).mul_left (m ^ 2)).hasSum fun b => ?_
    rw [norm_mul]
    calc ‖W b u - W' b u‖ * ‖W (ℓ - b) u‖ ≤ (m * X b) * (m * σ (ℓ - b)) :=
          mul_le_mul (hX b) (hW (ℓ - b)) (norm_nonneg _) (mul_nonneg hm1 (hX0 b))
      _ = m ^ 2 * (X b * σ (ℓ - b)) := by ring
  have b2 : ‖∑' b, W' b u * (W (ℓ - b) u - W' (ℓ - b) u)‖ ≤ m ^ 2 * convS σ' X ℓ := by
    unfold convS
    rw [← tsum_mul_left]
    refine tsum_of_norm_bounded ((hc2 ℓ).mul_left (m ^ 2)).hasSum fun b => ?_
    rw [norm_mul]
    calc ‖W' b u‖ * ‖W (ℓ - b) u - W' (ℓ - b) u‖ ≤ (m * σ' b) * (m * X (ℓ - b)) :=
          mul_le_mul (hW' b) (hX (ℓ - b)) (norm_nonneg _) (mul_nonneg hm1 (hσ0' b))
      _ = m ^ 2 * (σ' b * X (ℓ - b)) := by ring
  have c1 : 0 ≤ convS X σ ℓ := tsum_nonneg fun b => mul_nonneg (hX0 b) (hσ0 _)
  have c2 : 0 ≤ convS σ' X ℓ := tsum_nonneg fun b => mul_nonneg (hσ0' b) (hX0 _)
  obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 u‖ ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    have := norm_pos_iff.mpr hψ
    rw [hp]
    positivity
  have hq : ‖(2 * psi0 u ^ 2)⁻¹‖ = (2 * p)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, hp]
  obtain ⟨r, hr⟩ : ∃ r, r = s + h * (1 + ‖Complex.tanh u‖) := ⟨_, rfl⟩
  have hmr : m = p * r := by rw [hm, hp, hr]; rfl
  rw [← hr] at hε
  rw [← mul_add, norm_mul, hq]
  calc (2 * p)⁻¹ * ‖(∑' b, (W b u - W' b u) * W (ℓ - b) u)
        + ∑' b, W' b u * (W (ℓ - b) u - W' (ℓ - b) u)‖
      ≤ (2 * p)⁻¹ * (m ^ 2 * convS X σ ℓ + m ^ 2 * convS σ' X ℓ) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = m * (r / 2 * (convS X σ ℓ + convS σ' X ℓ)) := by
        rw [hmr]
        field_simp
    _ ≤ m * (ε / 2 * (convS X σ ℓ + convS σ' X ℓ)) := by gcongr

/-- **The comparison at `x = 0`** of two solutions whose profiles coincide at `x = 0`: with the
constants `C_B`, `C_M`, `C₃` of the operators and the weights, for `|ν| ≤ ν₀h`,
`2C_B C(s₀ + C₃/κ) ≤ 1` the differences of the modes in `θ` are `O(ν₀h)` in the weights `m_s`,
`|ψ₀|²(s + h)`. -/
theorem s2_red_compare : ∃ CB CM C₃ : ℝ, 1 ≤ CB ∧ 0 ≤ CM ∧ 0 < C₃ ∧
    ∀ C κ h s s' s₀ ν ν₀ : ℝ, 0 ≤ C → 0 < κ → 0 < h → κ * h ≤ 1 → 0 ≤ s' → s' ≤ s → s ≤ s₀ →
      0 ≤ ν₀ → |ν| ≤ ν₀ * h → 2 * CB * C * (s₀ + C₃ / κ) ≤ 1 →
      ∀ (c : ℤ → ℂ) (W T P W' T' P' : ℤ → ℂ → ℂ) (σ σ' : ℤ → ℝ),
        S2Red C κ h s ν c W T P σ → S2Red C κ h s' ν c W' T' P' σ' →
        ∃ Z : ℤ → ℝ, (∀ ℓ, 0 ≤ Z ℓ) ∧ (Summable fun ℓ => wtS 1 ℓ * Z ℓ) ∧
          nrmS 1 Z ≤ 4 * C * ν₀ * h ∧
          (∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖W ℓ u - W' ℓ u‖ ≤ s2Wt s h u * (CB * Z ℓ)) ∧
          ∀ ℓ, ∀ u ∈ Two.Drho (κ * h),
            ‖T ℓ u - T' ℓ u‖ ≤ ‖psi0 u‖ ^ 2 * (CM * ((s + h) * Z ℓ)) := by
  obtain ⟨CB, hCB, hB⟩ := s2_Blam_wt (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨CM, hCM, hG⟩ := s2_Glam_mass (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨CB, CM, C₃, hCB, hCM, hC₃, ?_⟩
  intro C κ h s s' s₀ ν ν₀ hC hκ hh hκh1 hs' hss hs0 hν₀ hν hsm c W T P W' T' P' σ σ' R R'
  have hκh : 0 < κ * h := mul_pos hκ hh
  have hs : 0 ≤ s := hs'.trans hss
  obtain ⟨ε, hε⟩ : ∃ ε, ε = s₀ + C₃ / κ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    have h1 : 0 ≤ C₃ / κ := by positivity
    rw [hε]
    linarith
  rw [← hε] at hsm
  -- the weights
  have hεu : ∀ u ∈ Two.Drho (κ * h), s + h * (1 + ‖Complex.tanh u‖) ≤ ε := by
    intro u hu
    have h1 := mul_le_mul_of_nonneg_left (hm3 κ h hκh hκh1 u hu) hh.le
    have h2 : h * (C₃ / (κ * h)) = C₃ / κ := by field_simp
    rw [hε]
    linarith
  have hψ : ∀ u ∈ Two.Drho (κ * h), psi0 u ≠ 0 := fun u hu => Two.psi0_ne_zero_Drho hκh.le hu
  have hWpos : ∀ u ∈ Two.Drho (κ * h), 0 < s2Wt s h u := fun u hu => by
    have := norm_pos_iff.mpr (hψ u hu)
    unfold s2Wt
    positivity
  have hmono : ∀ u, s2Wt s' h u ≤ s2Wt s h u := fun u => by
    unfold s2Wt
    gcongr
  have hT_le : ∀ u, ‖psi0 u‖ ^ 2 * (s + h) ≤ s2Wt s h u := fun u => by
    unfold s2Wt
    have h1 := norm_nonneg (Complex.tanh u)
    gcongr
    nlinarith
  have hbW' : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖W' ℓ u‖ ≤ s2Wt s h u * σ' ℓ := fun ℓ u hu =>
    (R'.bW ℓ u hu).trans (mul_le_mul_of_nonneg_right (hmono u) (R'.S0 ℓ))
  have hsub : ∀ {F F' : ℂ} {m a a' : ℝ}, ‖F‖ ≤ m * a → ‖F'‖ ≤ m * a' →
      ‖F - F'‖ ≤ m * (a + a') := fun {F F' m a a'} h1 h2 => by
    have := norm_sub_le F F'
    rw [mul_add]
    linarith
  have ha : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖W ℓ u - W' ℓ u‖ ≤ s2Wt s h u * (σ ℓ + σ' ℓ) :=
    fun ℓ u hu => hsub (R.bW ℓ u hu) (hbW' ℓ u hu)
  have hmono' : ∀ u, ‖psi0 u‖ ^ 2 * (s' + h) ≤ ‖psi0 u‖ ^ 2 * (s + h) := fun u => by gcongr
  have hTa : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h),
      ‖T ℓ u - T' ℓ u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * (σ ℓ + σ' ℓ) := fun ℓ u hu =>
    hsub (R.bT ℓ u hu)
      ((R'.bT ℓ u hu).trans (mul_le_mul_of_nonneg_right (hmono' u) (R'.S0 ℓ)))
  have hPa : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h),
      ‖P ℓ u - P' ℓ u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * (σ ℓ + σ' ℓ) := fun ℓ u hu =>
    hsub (R.bP ℓ u hu)
      ((R'.bP ℓ u hu).trans (mul_le_mul_of_nonneg_right (hmono' u) (R'.S0 ℓ)))
  -- the smallest majorant of the difference
  have hσσ : ∀ ℓ, 0 ≤ σ ℓ + σ' ℓ := fun ℓ => add_nonneg (R.S0 ℓ) (R'.S0 ℓ)
  have hσσs : Summable fun ℓ => wtS 1 ℓ * (σ ℓ + σ' ℓ) :=
    (R.Ss.add R'.Ss).congr fun ℓ => by ring
  have h3D : (-3 : ℂ) ∈ Two.Drho (κ * h) := by
    left
    change (-3 : ℂ).re < -1
    norm_num
  obtain ⟨X, hX0, hXa, hXb, hXm⟩ := s2_best ⟨-3, h3D⟩ hWpos ha
  have hXs : Summable fun ℓ => wtS 1 ℓ * X ℓ :=
    hσσs.of_nonneg_of_le (fun ℓ => mul_nonneg (wtS_pos _ _).le (hX0 ℓ))
      fun ℓ => mul_le_mul_of_nonneg_left (hXa ℓ) (wtS_pos _ _).le
  have hc1 := summable_convS_smul (C := 1) zero_le_one hX0 R.S0 hXs R.Ss
  have hc2 := summable_convS_smul (C := 1) zero_le_one R'.S0 hX0 R'.Ss hXs
  simp only [one_mul] at hc1 hc2
  have hn1 := nrmS_convS_le zero_le_one hX0 R.S0 hXs R.Ss
  have hn2 := nrmS_convS_le zero_le_one R'.S0 hX0 R'.Ss hXs
  -- the majorant of the right-hand side
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ → ℝ, Y = fun ℓ => convS X σ ℓ + convS σ' X ℓ := ⟨_, rfl⟩
  have hY0 : ∀ ℓ, 0 ≤ Y ℓ := fun ℓ => by
    rw [hY]
    exact add_nonneg (tsum_nonneg fun b => mul_nonneg (hX0 b) (R.S0 _))
      (tsum_nonneg fun b => mul_nonneg (R'.S0 b) (hX0 _))
  have hYs : Summable fun ℓ => wtS 1 ℓ * Y ℓ := (hc1.add hc2).congr fun ℓ => by rw [hY]; ring
  have hYn : nrmS 1 Y ≤ 2 * C * nrmS 1 X := by
    have h1 : nrmS 1 Y = nrmS 1 (convS X σ) + nrmS 1 (convS σ' X) := by
      rw [hY]
      exact nrmS_add hc1 hc2
    have hXn : 0 ≤ nrmS 1 X := nrmS_nonneg hX0
    have h2 := mul_le_mul_of_nonneg_left R.Sn hXn
    have h3 := mul_le_mul_of_nonneg_right R'.Sn hXn
    rw [h1]
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ → ℝ, Z = fun ℓ => ε / 2 * Y ℓ + ν₀ * h * (σ ℓ + σ' ℓ) := ⟨_, rfl⟩
  have hZ0 : ∀ ℓ, 0 ≤ Z ℓ := fun ℓ => by
    have h1 := hY0 ℓ
    have h2 := hσσ ℓ
    rw [hZ]
    positivity
  have hZ1 : Summable fun ℓ => wtS 1 ℓ * (ε / 2 * Y ℓ) :=
    (hYs.mul_left (ε / 2)).congr fun ℓ => by ring
  have hZ2 : Summable fun ℓ => wtS 1 ℓ * (ν₀ * h * (σ ℓ + σ' ℓ)) :=
    (hσσs.mul_left (ν₀ * h)).congr fun ℓ => by ring
  have hZs : Summable fun ℓ => wtS 1 ℓ * Z ℓ := (hZ1.add hZ2).congr fun ℓ => by rw [hZ]; ring
  have hZn : nrmS 1 Z ≤ ε * C * nrmS 1 X + 2 * C * (ν₀ * h) := by
    have h1 : nrmS 1 Z = ε / 2 * nrmS 1 Y + ν₀ * h * (nrmS 1 σ + nrmS 1 σ') := by
      rw [hZ, ← nrmS_add R.Ss R'.Ss, ← nrmS_smul, ← nrmS_smul]
      exact nrmS_add hZ1 hZ2
    have h2 := mul_le_mul_of_nonneg_left hYn (by positivity : 0 ≤ ε / 2)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add R.Sn R'.Sn)
      (by positivity : 0 ≤ ν₀ * h)
    rw [h1]
    linarith
  -- the equation for the difference
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℂ → ℂ, g = fun ℓ u =>
      -((2 * psi0 u ^ 2)⁻¹ * (∑' b, W b u * W (ℓ - b) u)
        - (2 * psi0 u ^ 2)⁻¹ * (∑' b, W' b u * W' (ℓ - b) u)) - I * ν * (P ℓ u - P' ℓ u) :=
    ⟨_, rfl⟩
  have hgb : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖g ℓ u‖ ≤ s2Wt s h u * Z ℓ := by
    intro ℓ u hu
    have h1 := s2_NN_sub_le hs hh.le (hψ u hu) (hεu u hu) R.S0 R'.S0 hX0 R.Ss R'.Ss hXs
      (fun ℓ => R.bW ℓ u hu) (fun ℓ => hbW' ℓ u hu) (fun ℓ => hXb ℓ u hu) ℓ
    have h2 : ‖I * ν * (P ℓ u - P' ℓ u)‖ ≤ s2Wt s h u * (ν₀ * h * (σ ℓ + σ' ℓ)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |ν| * ‖P ℓ u - P' ℓ u‖ ≤ ν₀ * h * (s2Wt s h u * (σ ℓ + σ' ℓ)) :=
            mul_le_mul hν ((hPa ℓ u hu).trans
              (mul_le_mul_of_nonneg_right (hT_le u) (hσσ ℓ))) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hg, hZ, hY]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, mul_add]
    exact add_le_add h1 h2
  have hsol : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), T ℓ u - T' ℓ u = Glam (ℓ / h) (g ℓ) u ∧
      W ℓ u - W' ℓ u = Blam (ℓ / h) (g ℓ) u := by
    intro ℓ u hu
    have hS : 0 ≤ (s + h) * (σ ℓ + σ' ℓ) := mul_nonneg (by linarith) (hσσ ℓ)
    exact s2_eq_Glam (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2) hκh (ℓ / h)
      (f := fun u => T ℓ u - T' ℓ u) (f' := fun u => W ℓ u - W' ℓ u) (g := g ℓ) hS hS
      (fun v hv => (R.dT ℓ v hv).sub (R'.dT ℓ v hv))
      (fun v hv => by
        refine (hTa ℓ v hv).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (s2_psi_le_mWeight v) hS)
      (fun v hv => by
        refine (ha ℓ v hv).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (s2Wt_le_mWeight hs v) (hσσ ℓ))
      (fun v hv => by
        have h1 := R.eq ℓ v hv
        have h2 := R'.eq ℓ v hv
        rw [hg]
        linear_combination h1 - h2) hu
  have hW1 : ∀ ℓ, ∀ u ∈ Two.Drho (κ * h), ‖W ℓ u - W' ℓ u‖ ≤ s2Wt s h u * (CB * Z ℓ) := by
    intro ℓ u hu
    rw [(hsol ℓ u hu).2]
    exact hB κ h hκh hh.le s hs (ℓ / h) (g ℓ) (Z ℓ) (hZ0 ℓ) (fun v hv => hgb ℓ v hv) u hu
  refine ⟨Z, hZ0, hZs, ?_, hW1, fun ℓ u hu => ?_⟩
  · -- the norm
    have h1 : nrmS 1 X ≤ CB * nrmS 1 Z := by
      rw [← nrmS_smul]
      exact hXs.tsum_le_tsum (fun ℓ => mul_le_mul_of_nonneg_left (hXm ℓ _ (hW1 ℓ))
        (wtS_pos _ _).le) ((hZs.mul_left CB).congr fun ℓ => by ring)
    have h2 : 0 ≤ nrmS 1 Z := nrmS_nonneg hZ0
    have h3 : ε * C * nrmS 1 X ≤ 1 / 2 * nrmS 1 Z := by
      calc ε * C * nrmS 1 X ≤ ε * C * (CB * nrmS 1 Z) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 2 * (2 * CB * C * ε) * nrmS 1 Z := by ring
        _ ≤ 1 / 2 * 1 * nrmS 1 Z := by gcongr
        _ = _ := by ring
    linarith
  · rw [(hsol ℓ u hu).1]
    refine hG κ h hκh (ℓ / h) (g ℓ) ((s + h) * Z ℓ) (mul_nonneg (by linarith) (hZ0 ℓ))
      (fun v hv => ?_) u hu
    refine (hgb ℓ v hv).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (s2Wt_le_mWeight hs v) (hZ0 ℓ)

end Separatrix.Dynamics.Cyl
