module

public import Separatrix.Dynamics.CylInput
public import Separatrix.Dynamics.CylHessian
public import Separatrix.Dynamics.CylEntries

/-!
# S9. The splitting for `e^{-a/(2h)} ≤ |τ| ≤ s₀`

For `|τ| ≤ ρh` the statement is `prop_2_1_splitDet_sharp`. For `ρh ≤ |τ| ≤ s₀` the solution with the
weak term `τf` is the solution `FS … τ z` at `z = τ`, and the determinant is computed from the slow
entry `𝒟_xx = 4A_f τ + o(τ)` and the fast entry `𝒟⁰_θθ = -2L_h(τ G_{M,p_f}(μ) + o(τ))` of the
problem frozen at `x = 0`.

* `s9_cSF_diag`, `s9_FS_diag`: the profile `cSF` for `z = τ` is `μM + τf`.
* `s9_Gfun_bdd`: `G_{M,p_f}` is bounded on `[-R₀, R₀]`.
* `s9_product`: the arithmetic of the product of the two entries.
* `s9_det`: the determinant for `ρh ≤ |τ| ≤ s₀`.
* `prop_2_1_slow`: **the splitting for `e^{-a/(2h)} ≤ |τ| ≤ s₀`**, `s₀` independent of `h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-- For `z = τ` the profile `cSF` is the profile `μM(θ) + τf(x, θ)`. -/
theorem s9_cSF_diag (M : TrigPoly) (f : TrigPoly2) (μ τ : ℂ) :
    cSF M f μ τ τ = Two.cMf M f μ τ := by
  funext k
  unfold cSF Two.cMf
  rw [ite_self]

/-- For `z = τ` the solution `FS` is the solution for `K = 1 + μM + τf`. -/
theorem s9_FS_diag (M : TrigPoly) (f : TrigPoly2) (h ν : ℝ) (μ τ : ℂ) :
    FS M f h ν μ τ τ = Two.TF (Two.cMf M f μ τ) (ν, 1 / h) := by
  unfold FS
  rw [s9_cSF_diag]

/-- `G_{M,p_f}` is bounded on `[-R₀, R₀]`. -/
theorem s9_Gfun_bdd {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    (R₀ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ ∈ Icc (-R₀) R₀, |Gfun M f.pf μ| ≤ B := by
  obtain ⟨G, hG, -, hreal, -, -⟩ :=
    theorem_4_item_1_TSol E2_holds hM0 hM (Two.pf_oddHarmonics f)
  have hc : ContinuousOn (fun μ : ℝ => ‖G μ‖) (Icc (-R₀) R₀) :=
    (hG.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max B 0, le_max_right _ _, fun μ hμ => ?_⟩
  have h1 : ‖G μ‖ ≤ B := hB ⟨μ, hμ, rfl⟩
  rw [← (hreal μ).2, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

/-- `C√h` is small for small `h`. -/
theorem s9_sqrt_small (C : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ h : ℝ in 𝓝[>] 0, C * √h ≤ d := by
  have h1 : Tendsto (fun h : ℝ => C * √h) (𝓝 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => C * √h := by fun_prop
    simpa using this.tendsto 0
  exact (h1.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hd)

/-- **The product of the two entries.** Let `D₁₁ = 4A τ + O(ε₂|τ|)`, `D⁰ = -2Lτ G + O(ε₁|τ|L)`,
`q = 1 + O(X)`, `ε₁, ε₂ ≤ 1`. Then `q D₁₁ D⁰ = -8A G τ² L + (error)`. -/
theorem s9_product {D₁ D₀ q : ℂ} {A G B τ L ε₁ ε₂ X : ℝ} (hL : 0 ≤ L)
    (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (hG : |G| ≤ B)
    (h1 : ‖D₁ - (4 * A * τ : ℝ)‖ ≤ ε₂ * |τ|) (h2 : ‖D₀ - (-2 * L * τ * G : ℝ)‖ ≤ ε₁ * |τ| * L)
    (hq : ‖q - 1‖ ≤ X) :
    ‖D₁‖ ≤ (4 * |A| + 1) * |τ| ∧
      ‖q * D₁ * D₀ - (-8 * A * G * τ ^ 2 * L : ℝ)‖
        ≤ ((4 * |A| + 1) * (2 * B + 1) * X + ε₂ * (2 * B + 1) + (4 * |A| + 1) * ε₁)
          * (τ ^ 2 * L) := by
  have hB : 0 ≤ B := (abs_nonneg G).trans hG
  have hX : 0 ≤ X := (norm_nonneg _).trans hq
  have hτ : 0 ≤ |τ| := abs_nonneg τ
  have n1 : ‖((4 * A * τ : ℝ) : ℂ)‖ = 4 * |A| * |τ| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    norm_num
  have n2 : ‖((-2 * L * τ * G : ℝ) : ℂ)‖ = 2 * L * |τ| * |G| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL]
    norm_num
  have b1 : ‖D₁‖ ≤ (4 * |A| + 1) * |τ| := by
    have h3 := norm_le_norm_add_norm_sub ((4 * A * τ : ℝ) : ℂ) D₁
    rw [norm_sub_rev] at h3
    have h4 : ε₂ * |τ| ≤ 1 * |τ| := by gcongr
    rw [n1] at h3
    linarith
  have b2 : ‖D₀‖ ≤ (2 * B + 1) * (|τ| * L) := by
    have h3 := norm_le_norm_add_norm_sub ((-2 * L * τ * G : ℝ) : ℂ) D₀
    rw [norm_sub_rev] at h3
    have h4 : ε₁ * |τ| * L ≤ 1 * |τ| * L := by gcongr
    have h5 : 2 * L * |τ| * |G| ≤ 2 * L * |τ| * B := by gcongr
    rw [n2] at h3
    linarith
  refine ⟨b1, ?_⟩
  have e : q * D₁ * D₀ - ((-8 * A * G * τ ^ 2 * L : ℝ) : ℂ)
      = (q - 1) * D₁ * D₀ + (D₁ - (4 * A * τ : ℝ)) * D₀
        + ((4 * A * τ : ℝ) : ℂ) * (D₀ - (-2 * L * τ * G : ℝ)) := by
    push_cast
    ring
  have hsq : |τ| * |τ| = τ ^ 2 := by rw [← sq, sq_abs]
  have c1 : ‖(q - 1) * D₁ * D₀‖ ≤ X * ((4 * |A| + 1) * |τ|) * ((2 * B + 1) * (|τ| * L)) := by
    rw [norm_mul, norm_mul]
    gcongr
  have c2 : ‖(D₁ - (4 * A * τ : ℝ)) * D₀‖ ≤ ε₂ * |τ| * ((2 * B + 1) * (|τ| * L)) := by
    rw [norm_mul]
    gcongr
  have c3 : ‖((4 * A * τ : ℝ) : ℂ) * (D₀ - (-2 * L * τ * G : ℝ))‖
      ≤ (4 * |A| + 1) * |τ| * (ε₁ * |τ| * L) := by
    rw [norm_mul, n1]
    gcongr
    linarith
  rw [e]
  refine norm_add₃_le.trans ((add_le_add (add_le_add c1 c2) c3).trans (le_of_eq ?_))
  rw [← hsq]
  ring

/-- **The determinant for `ρh ≤ |τ| ≤ s₀`**: for every `ρ > 0` and `ε > 0` there are `h₀, s₀ > 0`
such that for `h < h₀` and real `τ` in this range
`|∂²_x𝒟 ∂²_θ𝒟 - (∂_x∂_θ𝒟)² + 8 A_f G_{M,p_f}(μ) τ² L_h| ≤ ε τ² L_h` at `(0, 0)`. -/
theorem s9_det {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    (hf0 : f.f0 = 0) {R₀ ν₀ ε ρ : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ h₀ s₀ : ℝ, 0 < h₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ,
      |ν| ≤ ν₀ * h → ∀ τ : ℝ, ρ * h ≤ |τ| → |τ| ≤ s₀ →
        ‖Two.D11 M f h μ ν τ * Two.D22 M f h μ ν τ - Two.D12 M f h μ ν τ ^ 2
          - (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h : ℝ)‖ ≤ ε * τ ^ 2 * Lh h := by
  obtain ⟨A, κ₀, s₁, hA, hνA, hκ₀, hs₁, hs₁1, hin⟩ :=
    exists_cylInput hM0 hM f hf0 (R₀ := R₀) (ν₀ := ν₀) hR₀.le hν₀.le
  obtain ⟨κ₁, hκ₁, hdet⟩ := det_of_cylInput hA
  obtain ⟨h₁, hh₁, hin⟩ := hin (max κ₀ κ₁) (le_max_left _ _)
  obtain ⟨C, h₂, N, hC, hh₂, hdet⟩ := hdet (max κ₀ κ₁) (le_max_right _ _)
  obtain ⟨B, hB, hGB⟩ := s9_Gfun_bdd hM0 hM f R₀
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 4 * |f.Af| + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * B + 1 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = min 1 (ε / (6 * P)) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ x : ℝ, x = min 1 (ε / (6 * Q)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; positivity
  have hPε : P * ε₁ ≤ ε / 6 := by
    calc P * ε₁ ≤ P * (ε / (6 * P)) := by rw [hε₁]; gcongr; exact min_le_right _ _
      _ = ε / 6 := by field_simp
  have hQε : ε₂ * Q ≤ ε / 6 := by
    calc ε₂ * Q ≤ ε / (6 * Q) * Q := by rw [hε₂]; gcongr; exact min_le_right _ _
      _ = ε / 6 := by field_simp
  obtain ⟨h₃, z₀, hh₃, hz₀, hz₀1, hfast⟩ := frozen_fast_entry hM0 hM f hR₀ hε₁0
  obtain ⟨h₄, s₄, hh₄, hs₄, hslow⟩ := slow_entry hM0 hM f hR₀ hν₀ hε₂0
  -- the small quantities
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C * P * (1 + Q) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  obtain ⟨h₅, hh₅, hsm⟩ := exists_threshold ((eventually_mul_le 1 hρ).and
    ((s9_sqrt_small T (by positivity : 0 < ε / 6)).and
      (s8_exp_small (C * (1 + P)) (N + 1) (by positivity : 0 < ε / 6 * ρ ^ 2))))
  refine ⟨min (min h₁ h₂) (min (min h₃ h₄) h₅), min (min s₁ z₀) (min s₄ (ε / (6 * T))),
    by positivity, by positivity, fun h hh hlt μ hμ ν hν τ hτ1 hτ2 => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  rw [le_min_iff, le_min_iff, le_min_iff] at hτ2
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5⟩ := hlt
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := hτ2
  obtain ⟨e1, e2, e3⟩ := hsm h hh l5
  have hL := Lh_pos hh
  have hτz : |τ| < 1 := t2.trans_lt hz₀1
  have hτ0 : 0 < |τ| := lt_of_lt_of_le (by positivity) hτ1
  have nμ : ‖(μ : ℂ)‖ ≤ R₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hμ
  have nτ : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hI := hin h hh l1 ν hν μ τ nμ (by rw [nτ]; exact t1)
  obtain ⟨q, hq, hd⟩ := hdet h hh l2 ν ‖(τ : ℂ)‖ (hν.trans (by gcongr)) (norm_nonneg _)
    (by rw [nτ]; exact hτz.le) _ _ hI τ (by rw [mem_ball_zero_iff, nτ]; exact hτz)
  rw [s9_FS_diag, nτ] at hd
  rw [nτ] at hq
  have hτh : h ^ 2 ≤ |τ| := by
    calc h ^ 2 = 1 * h * h := by ring
      _ ≤ ρ * h := by gcongr
      _ ≤ |τ| := hτ1
  have hf := hfast h hh l3 μ hμ ν τ hτh t2
  have hs := hslow h hh l4 μ hμ ν hν τ t3
  obtain ⟨p1, p2⟩ := s9_product (q := q) hL.le (hε₁ ▸ min_le_left _ _) hε₂0.le
    (hε₂ ▸ min_le_left _ _) (hGB μ hμ) hs hf hq
  rw [← hP] at p1
  rw [← hP, ← hQ] at p2
  -- the exponentially small error
  have hX0 : 0 ≤ |τ| + √h := by positivity
  have hsq : |τ| * |τ| = τ ^ 2 := by rw [← sq, sq_abs]
  have hexp : C * (1 / h) ^ N * Real.exp (-(2 * aSing / h)) * (1 + P) ≤ ε / 6 * (τ ^ 2 * Lh h) := by
    have h6 : Real.exp (-(2 * aSing / h)) = Real.exp (-(aSing / h)) * Real.exp (-(aSing / h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc C * (1 / h) ^ N * Real.exp (-(2 * aSing / h)) * (1 + P)
        = C * (1 + P) * (1 / h) ^ (N + 1) * Real.exp (-(aSing / h)) * (h ^ 2 * Lh h) := by
          rw [h6, Lh, pow_succ]
          field_simp
      _ ≤ ε / 6 * ρ ^ 2 * (h ^ 2 * Lh h) := by gcongr
      _ = ε / 6 * ((ρ * h) ^ 2 * Lh h) := by ring
      _ ≤ ε / 6 * (|τ| ^ 2 * Lh h) := by gcongr
      _ = ε / 6 * (τ ^ 2 * Lh h) := by rw [sq_abs]
  -- the first error of `det_of_cylInput`
  have hd1 : C * ‖Two.D11 M f h μ ν τ‖ * |τ| * (|τ| + √h) * Lh h
      + C * (1 / h) ^ N * Real.exp (-(2 * aSing / h)) * (1 + ‖Two.D11 M f h μ ν τ‖)
      ≤ C * P * (|τ| + √h) * (τ ^ 2 * Lh h) + ε / 6 * (τ ^ 2 * Lh h) := by
    refine add_le_add ?_ (le_trans ?_ hexp)
    · calc C * ‖Two.D11 M f h μ ν τ‖ * |τ| * (|τ| + √h) * Lh h
          ≤ C * (P * |τ|) * |τ| * (|τ| + √h) * Lh h := by gcongr
        _ = C * P * (|τ| + √h) * (|τ| * |τ| * Lh h) := by ring
        _ = _ := by rw [hsq]
    · gcongr
      calc ‖Two.D11 M f h μ ν τ‖ ≤ P * |τ| := p1
        _ ≤ P * 1 := by gcongr
        _ = P := mul_one P
  have hTX : T * (|τ| + √h) ≤ ε / 3 := by
    have h7 : T * |τ| ≤ ε / 6 := by
      calc T * |τ| ≤ T * (ε / (6 * T)) := by gcongr
        _ = ε / 6 := by field_simp
    linarith
  have hsum : C * P * (|τ| + √h) + ε / 6 + (P * Q * (C * (|τ| + √h)) + ε₂ * Q + P * ε₁) ≤ ε := by
    have h8 : C * P * (|τ| + √h) + P * Q * (C * (|τ| + √h)) = T * (|τ| + √h) := by
      rw [hT]
      ring
    linarith
  have hfin := (norm_add_le _ _).trans (add_le_add (hd.trans hd1) p2)
  calc _ = _ := ?_
    _ ≤ _ := hfin
    _ = (C * P * (|τ| + √h) + ε / 6 + (P * Q * (C * (|τ| + √h)) + ε₂ * Q + P * ε₁))
        * (τ ^ 2 * Lh h) := by ring
    _ ≤ ε * (τ ^ 2 * Lh h) := by gcongr
    _ = ε * τ ^ 2 * Lh h := by ring
  congr 1
  unfold Two.D11 Two.D12 Two.D22
  ring

/-- **Proposition 2.1 for all small `τ`**, if the mean of `f(0, ·)` vanishes: for `M` with zero mean
and period `π`, `f` with `f̄₀ = Σ_j f̂_{j,0} = 0`, and every `ε > 0` there are `h₀, s₀ > 0` such
that for `0 < h < h₀`, `|μ| ≤ R₀`, `|ν| ≤ ν₀h` and all real `τ`, `e^{-a/(2h)} ≤ |τ| ≤ s₀`, the
splitting is `-8A_f G_{M,p_f}(μ) τ² L_h` with an error of at most `ε τ² L_h`. -/
theorem prop_2_1_slow {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    (hf0 : f.f0 = 0) {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ s₀ : ℝ, 0 < h₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ,
      |ν| ≤ ν₀ * h → ∀ τ : ℝ, Real.exp (-(aSing / (2 * h))) ≤ |τ| → |τ| ≤ s₀ →
        SplitAtDim (V21 M f μ τ) (ν, 1 / h) (-8 * f.Af * Gfun M f.pf μ * τ ^ 2 * Lh h)
          (ε * τ ^ 2 * Lh h) := by
  obtain ⟨h₁, ρ, hh₁, hρ, hsharp⟩ := prop_2_1_splitDet_sharp hM0 hM f hR₀ hν₀ hε
  obtain ⟨h₂, s₂, hh₂, hs₂, hdet⟩ := s9_det hM0 hM f hf0 hR₀ hν₀ hε hρ
  obtain ⟨e₂, h₃, he₂, hh₃, hsm⟩ := exists_small_sol_const hM0 f (R₀ := R₀) hR₀.le
  refine ⟨min h₁ (min h₂ h₃), min s₂ e₂, by positivity, by positivity,
    fun h hh hlt μ hμ ν hν τ hτ1 hτ2 => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  rw [le_min_iff] at hτ2
  obtain ⟨l1, l2, l3⟩ := hlt
  -- the known range `|τ| ≤ ρh`
  rcases le_total |τ| (ρ * h) with hτρ | hτρ
  · exact hsharp h hh l1 μ hμ ν hν τ hτ1 hτρ
  -- the new range
  have nτ : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have H := hsm h hh l3 ν (μ : ℂ) (τ : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) (by rw [nτ]; exact hτ2.2)
  have hK : ∀ α ∈ polyStrip 1, conj (Two.KMf M f μ τ (conj α.1, conj α.2))
      = Two.KMf M f μ τ α := fun α _ => Two.conj_KMf _ _ _ _ _
  refine H.splitAtDim (Two.analyticOnNhd_KMf _ _ _ _ _) (Two.norm_KMf_le _ _ _ _) hK
    (KMf_toC M f μ τ) (V21_neg M f μ τ) ?_
  obtain ⟨S, S', hIs⟩ := H.sol
  rw [Two.det_hessM_eq (Two.Dsym_analyticAt hIs Two.zero_mem_Dreal
    (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))]
  exact hdet h hh l2 μ hμ ν hν τ hτρ hτ2.1

end Separatrix.Dynamics.Cyl
