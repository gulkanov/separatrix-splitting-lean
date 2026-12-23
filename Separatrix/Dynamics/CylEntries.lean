module

public import Separatrix.Dynamics.CylDefs

/-!
# S8. The frozen problem, the slow entry, the solution for real data

* `s8_TF_nu`: the solution for a profile without the slow angle does not depend on the slow
  frequency `ν`.
* `s8_Uvec_lip`, `s8_Uvec_unif`: the normalized fast entry `U_h(c)` is Lipschitz in the coefficients
  `c` uniformly in `h`, and converges to its limit `X(c)` uniformly on bounded sets.
* `s8_cFr_eq`: the coefficients of the frozen profile, `c = μM̂ + z q̂`, `q = f(0, ·) - (mean)`.
* `s8_fderiv_X`: `dX(μM̂)[q̂] = G_{M,p_f}(μ)`.
* `s8_linear`: `|U_h(μM̂ + z q̂) - U_h(μM̂) - z G_{M,p_f}(μ)| ≤ ε|z|` for small `h` and `z`.
* `s8_exp_small`: `K h^{-n} e^{-a/h} → 0`; `s8_Uvec_zero`: `|U_h(zM̂)| ≤ C e^{-a/h}`.
* `frozen_fast_entry_of_exp`, `frozen_fast_entry`: **the fast entry of the frozen problem** for
  `C e^{-a/h} ≤ |z| ≤ z₀` and for `h² ≤ |z| ≤ z₀`.
* `slow_entry`: **the slow entry** `∂²_x 𝒟(0, 0) = 4A_f τ + o(τ)`.
* `exists_small_sol_const`: **the solution with a small `E` for `|τ| ≤ e₂`**, `e₂` independent of
  `h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The slow frequency -/

/-- The iterations for a profile with `c_k = 0` for `k₁ ≠ 0` do not depend on the slow frequency. -/
theorem s8_itT_nu {c : ℤ × ℤ → ℂ} (hc : ∀ k : ℤ × ℤ, ¬k.1 = 0 → c k = 0) (ν ν' w : ℝ) (q : ℂ → ℂ)
    (n : ℕ) : ∀ (k : ℤ × ℤ) (u : ℂ),
      Two.itT (fun k => Blam (lamK (ν, w) k)) q (Two.w0T c (ν, w)) n k u
        = Two.itT (fun k => Blam (lamK (ν', w) k)) q (Two.w0T c (ν', w)) n k u := by
  have hP : ∀ k l : ℤ × ℤ, l.1 = 0 → (k - l).1 = 0 → k.1 = 0 := fun k l h1 h2 => by
    rw [Prod.fst_sub] at h2
    omega
  induction n with
  | zero => intro k u; rfl
  | succ n ih =>
    intro k u
    by_cases hk : k.1 = 0
    · have hl : lamK (ν, w) k = lamK (ν', w) k := by
        unfold lamK
        simp [hk]
      change Two.TT _ q _ (Two.itT _ q _ n) k u = Two.TT _ q _ (Two.itT _ q _ n) k u
      unfold Two.TT
      have h1 : Two.w0T c (ν, w) k u = Two.w0T c (ν', w) k u := by
        unfold Two.w0T
        rw [hl]
      have h2 : Two.bil q (Two.itT (fun k => Blam (lamK (ν, w) k)) q (Two.w0T c (ν, w)) n)
          (Two.itT (fun k => Blam (lamK (ν, w) k)) q (Two.w0T c (ν, w)) n) k
          = Two.bil q (Two.itT (fun k => Blam (lamK (ν', w) k)) q (Two.w0T c (ν', w)) n)
            (Two.itT (fun k => Blam (lamK (ν', w) k)) q (Two.w0T c (ν', w)) n) k := by
        funext v
        unfold Two.bil
        congr 1
        exact tsum_congr fun l => by rw [ih l v, ih (k - l) v]
      rw [h1, h2]
      change _ - Blam (lamK (ν, w) k) _ u = _ - Blam (lamK (ν', w) k) _ u
      rw [hl]
    · rw [Two.itT_support (P := fun k => k.1 = 0) hP hc _ _ k hk,
        Two.itT_support (P := fun k => k.1 = 0) hP hc _ _ k hk]

/-- **The solution for a profile without the slow angle does not depend on the slow frequency.** -/
theorem s8_TF_nu {c : ℤ × ℤ → ℂ} (hc : ∀ k : ℤ × ℤ, ¬k.1 = 0 → c k = 0) (ν ν' w : ℝ) :
    Two.TF c (ν, w) = Two.TF c (ν', w) := by
  have hP : ∀ k l : ℤ × ℤ, l.1 = 0 → (k - l).1 = 0 → k.1 = 0 := fun k l h1 h2 => by
    rw [Prod.fst_sub] at h2
    omega
  have hW : ∀ (k : ℤ × ℤ) (u : ℂ), Two.WT c (ν, w) k u = Two.WT c (ν', w) k u := by
    intro k u
    unfold Two.WT Two.fixT
    congr 1
    funext n
    exact s8_itT_nu hc ν ν' w _ n k u
  have hN : ∀ k : ℤ × ℤ, Two.NT c (ν, w) k = Two.NT c (ν', w) k := by
    intro k
    funext v
    unfold Two.NT
    congr 1
    exact tsum_congr fun l => by rw [hW l v, hW (k - l) v]
  have hT : ∀ (k : ℤ × ℤ) (u : ℂ), Two.T1T c (ν, w) k u = Two.T1T c (ν', w) k u := by
    intro k u
    by_cases hk : k.1 = 0
    · have hl : lamK (ν, w) k = lamK (ν', w) k := by
        unfold lamK
        simp [hk]
      unfold Two.T1T
      rw [hl, hN]
    · rw [(Two.WT_support (P := fun k => k.1 = 0) hP hc k hk u).2,
        (Two.WT_support (P := fun k => k.1 = 0) hP hc k hk u).2]
  funext p
  unfold Two.TF
  congr 1
  exact tsum_congr fun k => by rw [hT]

/-! ## The uniform convergence of the normalized fast entry -/

/-- `U_h` is Lipschitz on bounded sets of coefficients, uniformly in `h`. -/
theorem s8_Uvec_lip (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ L h₁ : ℝ, 0 ≤ L ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ c c' : Fin d → ℂ, ‖c‖ ≤ R → ‖c'‖ ≤ R →
      ‖Uvec h c' - Uvec h c‖ ≤ L * ‖c' - c‖ := by
  obtain ⟨C, h₁, hC, hh₁, hU⟩ := Uvec_facts d (R := 3 * R + 1) (by positivity)
  refine ⟨2 * C / (2 * R + 1), h₁, by positivity, hh₁, fun h hh hlt c c' hc hc' => ?_⟩
  obtain ⟨hb, hd⟩ := hU h hh hlt
  rcases eq_or_ne c' c with rfl | hne
  · simp
  obtain ⟨v, hv⟩ : ∃ v, v = c' - c := ⟨_, rfl⟩
  have hv0 : 0 < ‖v‖ := by
    rw [hv, norm_pos_iff, sub_ne_zero]
    exact hne
  have hvR : ‖v‖ ≤ 2 * R := by
    rw [hv]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hr1 : 1 < (2 * R + 1) / ‖v‖ := by
    rw [one_lt_div hv0]
    linarith
  have hmem : ∀ ζ ∈ ball (0 : ℂ) ((2 * R + 1) / ‖v‖), ‖c + ζ • v‖ < 3 * R + 1 := by
    intro ζ hζ
    rw [mem_ball_zero_iff, lt_div_iff₀ hv0] at hζ
    have h1 := norm_add_le c (ζ • v)
    rw [norm_smul] at h1
    linarith
  have h1 := norm_sub_le_of_bounded (f := fun ζ : ℂ => Uvec h (c + ζ • v)) (c := 0) (z := 1)
    (R := (2 * R + 1) / ‖v‖) (M := C) ((hd c v).mono fun ζ hζ => hmem ζ hζ)
    (fun ζ hζ => hb _ (hmem ζ hζ)) (by rw [mem_ball_zero_iff, norm_one]; exact hr1)
  have e1 : c + (1 : ℂ) • v = c' := by rw [one_smul, hv, add_sub_cancel]
  have e0 : c + (0 : ℂ) • v = c := by rw [zero_smul, add_zero]
  simp only [e1, e0] at h1
  refine h1.trans (le_of_eq ?_)
  rw [sub_zero, norm_one, mul_one, ← hv]
  field_simp

/-- **`U_h(c) → X(c)` uniformly on bounded sets.** -/
theorem s8_Uvec_unif {d : ℕ} {X : (Fin d → ℂ) → ℂ}
    (hX : ∀ c, Tendsto (fun h => Uvec h c) (𝓝[>] 0) (𝓝 (X c))) {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ c : Fin d → ℂ, ‖c‖ ≤ R → ‖Uvec h c - X c‖ ≤ δ := by
  obtain ⟨L, h₁, hL, hh₁, hlip⟩ := s8_Uvec_lip d hR
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < h₁ := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hh₁).filter_mono nhdsWithin_le_nhds]
      with h hh hlt
    exact ⟨hh, hlt⟩
  -- the limit is Lipschitz with the same constant
  have hXl : ∀ c c' : Fin d → ℂ, ‖c‖ ≤ R → ‖c'‖ ≤ R → ‖X c' - X c‖ ≤ L * ‖c' - c‖ := by
    intro c c' hc hc'
    refine le_of_tendsto ((hX c').sub (hX c)).norm ?_
    filter_upwards [hev] with h hh
    exact hlip h hh.1 hh.2 c c' hc hc'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = δ / (3 * (L + 1)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hLe : L * e ≤ δ / 3 := by
    calc L * e ≤ (L + 1) * e := by gcongr; linarith
      _ = δ / 3 := by rw [he]; field_simp
  obtain ⟨t, htK, htf, hcov⟩ :=
    (isCompact_closedBall (0 : Fin d → ℂ) R).finite_cover_balls he0
  have hnet : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ c ∈ t, ‖Uvec h c - X c‖ ≤ δ / 3 := by
    rw [Filter.eventually_all_finite htf]
    intro c _
    have h1 := (Metric.tendsto_nhds.mp (hX c)) (δ / 3) (by positivity)
    filter_upwards [h1] with h h2
    rw [dist_eq_norm] at h2
    exact h2.le
  filter_upwards [hev, hnet] with h hh hn c hc
  have hcK : c ∈ closedBall (0 : Fin d → ℂ) R := mem_closedBall_zero_iff.mpr hc
  obtain ⟨x, hxt, hcx⟩ := mem_iUnion₂.mp (hcov hcK)
  have hx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (htK hxt)
  rw [mem_ball, dist_eq_norm] at hcx
  have b1 : ‖Uvec h c - Uvec h x‖ ≤ δ / 3 :=
    (hlip h hh.1 hh.2 x c hx hc).trans ((mul_le_mul_of_nonneg_left hcx.le hL).trans hLe)
  have b2 : ‖X x - X c‖ ≤ δ / 3 := by
    refine (hXl c x hc hx).trans ((mul_le_mul_of_nonneg_left ?_ hL).trans hLe)
    rw [norm_sub_rev]
    exact hcx.le
  have e1 : Uvec h c - X c = (Uvec h c - Uvec h x) + (Uvec h x - X x) + (X x - X c) := by ring
  rw [e1]
  refine norm_add₃_le.trans ?_
  linarith [hn x hxt]

/-! ## The frozen problem -/

/-- The coefficient vector `(M̂₁, …, M̂_d)` of a polynomial. -/
def s8vec (d : ℕ) (q : TrigPoly) (j : Fin d) : ℂ := (q.coeff (j + 1) : ℂ)

/-- The polynomial `f(0, ·)` without its mean has zero mean. -/
theorem s8_atZero_meanZero (f : TrigPoly2) : f.atZero.MeanZero := by
  change (if (0 : ℤ) = 0 then (0 : ℝ)
    else ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, 0)) = 0
  rw [ite_eq_left rfl]

/-- **The coefficients of the frozen profile**: `c = μM̂ + z q̂`, where `q = f(0, ·)` without its
mean. -/
theorem s8_cFr_eq {M : TrigPoly} (hM0 : M.MeanZero) (f : TrigPoly2) {d : ℕ} (hMd : M.deg ≤ d)
    (hfd : f.deg ≤ d) (μ z : ℂ) :
    cFr M f μ z = cvec2 (μ • s8vec d M + z • s8vec d f.atZero) := by
  have hM1 : ∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0 := fun n hn =>
    M.coeff_eq_zero n (lt_of_le_of_lt (by exact_mod_cast hMd) hn)
  have hf1 : ∀ n : ℤ, (d : ℤ) < |n| → f.atZero.coeff n = 0 := fun n hn =>
    f.atZero.coeff_eq_zero n (lt_of_le_of_lt (by exact_mod_cast hfd) hn)
  have hf0 := s8_atZero_meanZero f
  have e1 : cvec2 (μ • s8vec d M) = Two.cMf M f μ 0 := cvec2_poly hM0 hM1 μ f
  have e2 : cvec2 (s8vec d f.atZero) = Two.cMf f.atZero f 1 0 := by
    rw [← cvec2_poly hf0 hf1 1 f]
    congr 1
    funext j
    rw [one_mul]
    rfl
  funext k
  rw [cvec2_add_smul, e1, e2]
  obtain ⟨k₁, k₂⟩ := k
  unfold cFr Two.cMf
  simp only [zero_mul, add_zero, one_mul]
  by_cases h1 : k₁ = 0
  · by_cases h2 : k₂ = 0
    · rw [ite_eq_right (by simp [h2]), ite_eq_left h1, ite_eq_left h1, h2,
        show M.coeff 0 = 0 from hM0, show f.atZero.coeff 0 = 0 from hf0]
      simp
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h1]
      have h3 : f.atZero.coeff k₂ = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, k₂) :=
        ite_eq_right h2
      rw [h3, Complex.ofReal_sum]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right h1, mul_zero, add_zero]

/-- **The fast entry of the frozen problem through `U_h`.** -/
theorem s8_hes22_FF {M : TrigPoly} (hM0 : M.MeanZero) (f : TrigPoly2) {d : ℕ} (hMd : M.deg ≤ d)
    (hfd : f.deg ≤ d) {h : ℝ} (hh : 0 < h) (ν : ℝ) (μ z : ℂ) :
    hes22 (Two.Dsym (FF M f h ν μ z) 0)
      = -2 * Lh h * Uvec h (μ • s8vec d M + z • s8vec d f.atZero) := by
  have hL : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Lh_pos hh).ne'
  have hc : ∀ k : ℤ × ℤ, ¬k.1 = 0 → cFr M f μ z k = 0 := fun k hk =>
    ite_eq_right fun h => hk h.1
  unfold FF Uvec
  rw [s8_TF_nu hc ν 0 (1 / h), s8_cFr_eq hM0 f hMd hfd μ z]
  field_simp

/-- **`dX(μM̂)[q̂] = G_{M,p_f}(μ)`** for `q = f(0, ·)` without its mean and real `μ`. -/
theorem s8_fderiv_X {d : ℕ} {X : (Fin d → ℂ) → ℂ} (hX : AnalyticOnNhd ℂ X univ)
    (hval : ∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
      X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) {M : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (f : TrigPoly2) (hMd : M.deg ≤ d) (hfd : f.deg ≤ d) (μ : ℝ) :
    fderiv ℂ X ((μ : ℂ) • s8vec d M) (s8vec d f.atZero) = (Gfun M f.pf μ : ℂ) := by
  have hM1 : ∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0 := fun n hn =>
    M.coeff_eq_zero n (lt_of_le_of_lt (by exact_mod_cast hMd) hn)
  have hf1 : ∀ n : ℤ, (d : ℤ) < |n| → f.atZero.coeff n = 0 := fun n hn =>
    f.atZero.coeff_eq_zero n (lt_of_le_of_lt (by exact_mod_cast hfd) hn)
  have hf0 := s8_atZero_meanZero f
  have hsplit : s8vec d f.atZero = s8vec d (oddTP f.atZero) + s8vec d (evenTP f.atZero) := by
    funext j
    change (f.atZero.coeff (j + 1) : ℂ)
      = ((if Odd ((j : ℤ) + 1) then f.atZero.coeff (j + 1) else 0 : ℝ) : ℂ)
        + ((if Odd ((j : ℤ) + 1) then 0 else f.atZero.coeff (j + 1) : ℝ) : ℂ)
    split_ifs <;> simp
  have h1 := chi_entire_deriv_real hX hval hM0 hM (oddTP_odd f.atZero) hM1 (fun n hn => by
    change (if Odd n then f.atZero.coeff n else 0) = 0
    rw [hf1 n hn, ite_self]) μ
  have h2 := chi_deriv_even hX hval hM0 hM (p := evenTP f.atZero) (by
    change (if Odd (0 : ℤ) then 0 else f.atZero.coeff 0) = 0
    rw [show f.atZero.coeff 0 = 0 from hf0, ite_self]) (evenTP_periodPi f.atZero) hM1
    (fun n hn => by
      change (if Odd n then 0 else f.atZero.coeff n) = 0
      rw [hf1 n hn, ite_self]) μ
  rw [hsplit, map_add, pf_eq_oddTP]
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  rw [add_zero]

/-- **`U_h(μM̂ + zq̂) - U_h(μM̂) = z G_{M,p_f}(μ) + o(|z|)`** as `h, z → 0`, uniformly in
`|μ| ≤ R₀`: the difference `U_h - X` is holomorphic in `z`, small for `|z| < 1`, and its increment
is estimated by the lemma of Schwarz; `X` is replaced by its differential. -/
theorem s8_linear {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) {d : ℕ}
    (hMd : M.deg ≤ d) (hfd : f.deg ≤ d) {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ h₀ z₀ : ℝ, 0 < h₀ ∧ 0 < z₀ ∧ z₀ < 1 ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀,
      ∀ z : ℂ, ‖z‖ ≤ z₀ →
        ‖Uvec h ((μ : ℂ) • s8vec d M + z • s8vec d f.atZero) - Uvec h ((μ : ℂ) • s8vec d M)
          - (Gfun M f.pf μ : ℂ) * z‖ ≤ ε * ‖z‖ := by
  obtain ⟨X, hX, hlim, hval⟩ := exists_chi_entire d
  have hM1 : ∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0 := fun n hn =>
    M.coeff_eq_zero n (lt_of_le_of_lt (by exact_mod_cast hMd) hn)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = R₀ * ‖s8vec d M‖ + ‖s8vec d f.atZero‖ + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨C, h₁, hC, hh₁, hU⟩ := Uvec_facts d hR0
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin d → ℂ) R).exists_bound_of_continuousOn
    (hX.continuousOn.mono (subset_univ _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self hR0.le))
  obtain ⟨h₂, hh₂, hunif⟩ := exists_threshold (s8_Uvec_unif hlim hR0 (by positivity : 0 < ε / 4))
  refine ⟨min h₁ h₂, min (1 / 2) (ε / (8 * (B + 1))), by positivity, by positivity,
    (min_le_left _ _).trans_lt (by norm_num), fun h hh hlt μ hμ z hz => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  obtain ⟨z1, z2⟩ := le_min_iff.mp hz
  have nμ : ‖(μ : ℂ)‖ ≤ R₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hμ
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (μ : ℂ) • s8vec d M := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s8vec d f.atZero := ⟨_, rfl⟩
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ‖m + ζ • v‖ < R := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have h1 := norm_add_le m (ζ • v)
    have h2 : ‖m‖ ≤ R₀ * ‖s8vec d M‖ := by
      rw [hm, norm_smul]
      gcongr
    have h3 : ‖ζ • v‖ ≤ 1 * ‖v‖ := by
      rw [norm_smul]
      gcongr
    rw [hR, ← hv]
    linarith
  have hXd : DifferentiableOn ℂ (fun ζ : ℂ => X (m + ζ • v)) (ball 0 1) := by
    intro ζ _
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => m + ζ • v) ζ := by fun_prop
    exact ((hX (m + ζ • v) (mem_univ _)).differentiableAt.comp ζ h1).differentiableWithinAt
  -- the increment of `U_h - X`
  have h1 := norm_sub_le_of_bounded (f := fun ζ : ℂ => Uvec h (m + ζ • v) - X (m + ζ • v))
    (c := 0) (z := z) (R := 1) (M := ε / 4)
    ((((hU h hh l1).2 m v).mono fun ζ hζ => hmem ζ hζ).sub hXd)
    (fun ζ hζ => hunif h hh l2 _ (hmem ζ hζ).le) hzb
  -- the function `X` along the line
  have hX0 : X m = 0 := by
    have h2 := hval M hM0 hM1 μ
    rw [chiStokes_periodPi hM0 hM] at h2
    rw [hm]
    exact h2
  have hder : HasDerivAt (fun ζ : ℂ => X (m + ζ • v)) (Gfun M f.pf μ : ℂ) 0 := by
    have h2 : HasDerivAt (fun ζ : ℂ => m + ζ • v) v 0 := by
      have h3 := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add m
      simpa using h3
    have h4 : HasFDerivAt X (fderiv ℂ X m) m := (hX m (mem_univ _)).differentiableAt.hasFDerivAt
    have h5 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h4 h2 (by simp)
    rw [hm, hv, s8_fderiv_X hX hval hM0 hM f hMd hfd μ] at h5
    rw [hm, hv]
    exact h5
  have h6 := second_order_le (φ := fun ζ : ℂ => X (m + ζ • v)) one_pos hXd
    (fun ζ hζ => hB _ (mem_closedBall_zero_iff.mpr (hmem ζ hζ).le)) (by simpa using hX0) hder hzb
  have h7 : 4 * B / 1 ^ 2 * ‖z‖ ^ 2 ≤ ε / 2 * ‖z‖ := by
    have h8 : 4 * B * ‖z‖ ≤ ε / 2 := by
      calc 4 * B * ‖z‖ ≤ 4 * (B + 1) * (ε / (8 * (B + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp; norm_num
    calc 4 * B / 1 ^ 2 * ‖z‖ ^ 2 = 4 * B * ‖z‖ * ‖z‖ := by ring
      _ ≤ ε / 2 * ‖z‖ := by gcongr
  simp only [zero_smul, add_zero, sub_zero, hX0] at h1
  rw [← hm, ← hv]
  have e : Uvec h (m + z • v) - Uvec h m - (Gfun M f.pf μ : ℂ) * z
      = (Uvec h (m + z • v) - X (m + z • v) - Uvec h m)
        + (X (m + z • v) - (Gfun M f.pf μ : ℂ) * z) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 (h6.trans h7)).trans (le_of_eq ?_))
  ring

/-- `K h^{-n} e^{-a/h}` is small for small `h`. -/
theorem s8_exp_small (K : ℝ) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, K * (1 / h) ^ n * Real.exp (-(aSing / h)) ≤ d := by
  have h1 := eventually_mul_le (|K| * (n + 1).factorial / aSing ^ (n + 1)) hd
  filter_upwards [self_mem_nhdsWithin, h1] with h hh h2
  have hh : 0 < h := hh
  have ha := aSing_pos
  have h3 := exp_neg_le_factorial_div (x := aSing / h) (by positivity) (n + 1)
  calc K * (1 / h) ^ n * Real.exp (-(aSing / h))
      ≤ |K| * (1 / h) ^ n * ((n + 1).factorial / (aSing / h) ^ (n + 1)) := by
        gcongr
        exact le_abs_self K
    _ = |K| * (n + 1).factorial / aSing ^ (n + 1) * h := by
        rw [div_pow, div_pow, one_pow]
        field_simp
        ring
    _ ≤ d := h2

/-- **For a profile `zM` of period `π`** the fast entry is `O(h^{-1} e^{-2a/h})`, so
`|U_h(zM̂)| ≤ C e^{-a/h}`. -/
theorem s8_Uvec_zero {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) {d : ℕ}
    (hMd : M.deg ≤ d) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖Uvec h (z • s8vec d M)‖ ≤ C * Real.exp (-(aSing / h)) := by
  have hM1 : ∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0 := fun n hn =>
    M.coeff_eq_zero n (lt_of_le_of_lt (by exact_mod_cast hMd) hn)
  obtain ⟨C, h₁, hC, hh₁, hb⟩ := Two.hes22_zero hM0 (periodN_two hM) (liftTP M) hR₀
  refine ⟨C / 2, h₁, by positivity, hh₁, fun h hh hlt z hz => ?_⟩
  have h1 := hb h hh hlt z hz 0
  have e1 : cvec2 (z • s8vec d M) = Two.cMf M (liftTP M) z 0 := cvec2_poly hM0 hM1 z (liftTP M)
  have hL := Lh_pos hh
  have e2 : ‖(-2 * Lh h : ℂ)‖ = 2 * Lh h := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
  unfold Uvec
  rw [e1, norm_div, e2, div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  have h2 : Real.exp (-(2 * aSing / h)) = Real.exp (-(aSing / h)) * Real.exp (-(aSing / h)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, Lh]
  field_simp

/-- **The fast entry of the frozen problem**: `𝒟⁰_θθ(0, 0) = -2L_h(z G_{M,p_f}(μ) + o(|z|))`,
uniformly in `|μ| ≤ R₀`, for real `z`, `C e^{-a/h} ≤ |z| ≤ z₀`. For `z = 0` the entry is not zero in
general: it consists of the even harmonics and is `O(h^{-1} e^{-2a/h})`, therefore a lower bound for
`|z|` is needed. -/
theorem frozen_fast_entry_of_exp {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi)
    (f : TrigPoly2) {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ C h₀ z₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ 0 < z₀ ∧ z₀ < 1 ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ μ ∈ Icc (-R₀) R₀, ∀ ν z : ℝ, C * Real.exp (-(aSing / h)) ≤ |z| → |z| ≤ z₀ →
        ‖hes22 (Two.Dsym (FF M f h ν μ z) 0) - (-2 * Lh h * z * Gfun M f.pf μ : ℝ)‖
          ≤ ε * |z| * Lh h := by
  have hMd : M.deg ≤ max M.deg f.deg := le_max_left _ _
  have hfd : f.deg ≤ max M.deg f.deg := le_max_right _ _
  obtain ⟨h₁, z₀, hh₁, hz₀, hz₀1, hlin⟩ :=
    s8_linear hM0 hM f hMd hfd hR₀ (by positivity : 0 < ε / 4)
  obtain ⟨C, h₂, hC, hh₂, h0⟩ := s8_Uvec_zero hM0 hM hMd hR₀
  refine ⟨4 * C / ε + 1, min h₁ h₂, z₀, by positivity, by positivity, hz₀, hz₀1,
    fun h hh hlt μ hμ ν z hz1 hz2 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have hL := Lh_pos hh
  have nz : ‖(z : ℂ)‖ = |z| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have b1 := hlin h hh l1 μ hμ z (by rw [nz]; exact hz2)
  have b2 := h0 h hh l2 μ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ)
  have b3 : C * Real.exp (-(aSing / h)) ≤ ε / 4 * |z| := by
    calc C * Real.exp (-(aSing / h)) = ε / 4 * (4 * C / ε * Real.exp (-(aSing / h))) := by
          field_simp
      _ ≤ ε / 4 * |z| := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hz1) (by positivity)
          rw [add_mul, one_mul]
          linarith [Real.exp_pos (-(aSing / h))]
  rw [nz] at b1
  rw [s8_hes22_FF hM0 f hMd hfd hh]
  obtain ⟨U, hU⟩ : ∃ U : ℂ, U = Uvec h ((μ : ℂ) • s8vec (max M.deg f.deg) M
    + (z : ℂ) • s8vec (max M.deg f.deg) f.atZero) := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : ℂ, U₀ = Uvec h ((μ : ℂ) • s8vec (max M.deg f.deg) M) := ⟨_, rfl⟩
  rw [← hU, ← hU₀] at b1
  rw [← hU₀] at b2
  rw [← hU]
  have e : -2 * (Lh h : ℂ) * U - ((-2 * Lh h * z * Gfun M f.pf μ : ℝ) : ℂ)
      = -2 * (Lh h : ℂ) * ((U - U₀ - (Gfun M f.pf μ : ℂ) * z) + U₀) := by
    push_cast
    ring
  have e2 : ‖(-2 * Lh h : ℂ)‖ = 2 * Lh h := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
  rw [e, norm_mul, e2]
  calc 2 * Lh h * ‖(U - U₀ - (Gfun M f.pf μ : ℂ) * z) + U₀‖
      ≤ 2 * Lh h * (ε / 4 * |z| + ε / 4 * |z|) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add b1 (b2.trans b3))
    _ = ε * |z| * Lh h := by ring

/-- The fast entry of the frozen problem for `h² ≤ |z| ≤ z₀`. -/
theorem frozen_fast_entry {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ h₀ z₀ : ℝ, 0 < h₀ ∧ 0 < z₀ ∧ z₀ < 1 ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν z : ℝ,
      h ^ 2 ≤ |z| → |z| ≤ z₀ →
        ‖hes22 (Two.Dsym (FF M f h ν μ z) 0) - (-2 * Lh h * z * Gfun M f.pf μ : ℝ)‖
          ≤ ε * |z| * Lh h := by
  obtain ⟨C, h₁, z₀, -, hh₁, hz₀, hz₀1, H⟩ := frozen_fast_entry_of_exp hM0 hM f hR₀ hε
  obtain ⟨h₂, hh₂, hsm⟩ := exists_threshold (s8_exp_small C 2 one_pos)
  refine ⟨min h₁ h₂, z₀, by positivity, hz₀, hz₀1, fun h hh hlt μ hμ ν z hz1 hz2 => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  refine H h hh l1 μ hμ ν z ?_ hz2
  have h4 := hsm h hh l2
  calc C * Real.exp (-(aSing / h)) = C * (1 / h) ^ 2 * Real.exp (-(aSing / h)) * h ^ 2 := by
        field_simp
    _ ≤ 1 * h ^ 2 := by gcongr
    _ ≤ |z| := by rw [one_mul]; exact hz1

/-! ## The slow entry -/

/-- **The slow entry**: `𝒟_xx(0, 0) = τ(4A_f + o(1))` as `h, τ → 0`. -/
theorem slow_entry {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ s₀ : ℝ, 0 < h₀ ∧ 0 < s₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ,
      |ν| ≤ ν₀ * h → ∀ τ : ℝ, |τ| ≤ s₀ →
        ‖Two.D11 M f h μ ν τ - (4 * f.Af * τ : ℝ)‖ ≤ ε * |τ| := by
  obtain ⟨e₂, h₁, C₀, he₂, hh₁, hC₀, hreal⟩ := Two.exists_real_sol hM0 f (R₀ := R₀) hR₀.le
  obtain ⟨κ, K, h₂, -, hK, hh₂, -, hmain⟩ :=
    Two.first_var_entries hM0 (periodN_two hM) f hR₀ hν₀.le
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold (eventually_mul_le (3 * K) (by positivity : 0 < ε / 2))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 * (64 * C₀) / e₂ ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨min h₁ (min h₂ h₃), min (e₂ / 2) (ε / (2 * B)), by positivity, by positivity,
    fun h hh hlt μ hμ ν hν τ hτ => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  rw [le_min_iff] at hτ
  obtain ⟨l1, l2, l3⟩ := hlt
  have nμ : ‖(μ : ℂ)‖ ≤ R₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hμ
  have nτ : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hτm : (τ : ℂ) ∈ ball (0 : ℂ) e₂ := by
    rw [mem_ball_zero_iff, nτ]
    linarith [hτ.1]
  -- the entry is analytic in `τ`, bounded, and vanishes at `τ = 0`
  obtain ⟨d11, -, -, hb⟩ := Two.entries_tau (hreal h hh l1 ν) nμ
  have h0 := (Two.entries_zero M f h μ ν).1
  have hder := (d11.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self he₂))).hasDerivAt
  have h1 := second_order_le he₂ d11 (fun τ hτ => (hb τ hτ).1) h0 hder hτm
  rw [← hB, nτ] at h1
  -- the derivative at `τ = 0`
  obtain ⟨W, -, -, hW⟩ := hmain h hh l2
  obtain ⟨⟨e1, -, -⟩, ⟨o1, -, -⟩, p1, -, -⟩ := hW μ nμ ν hν
  have h2 : ‖deriv (Two.D11 M f h μ ν) 0 - 4 * (f.Af : ℂ)‖ ≤ ε / 2 := by
    have e : deriv (Two.D11 M f h μ ν) 0 - 4 * (f.Af : ℂ)
        = hes11 (firstVarO f W ν h μ)
          + (deriv (Two.D11 M (Two.evenPart f) h μ ν) 0 - 4 * (f.Af : ℂ)) := by
      rw [← e1]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add o1 p1).trans ?_)
    have h3 : K * Lh h ≤ K * (2 * h) := mul_le_mul_of_nonneg_left (Lh_le_two_mul hh) hK
    have h4 := hsm h hh l3
    linarith
  have e : Two.D11 M f h μ ν τ - ((4 * f.Af * τ : ℝ) : ℂ)
      = (Two.D11 M f h μ ν τ - deriv (Two.D11 M f h μ ν) 0 * τ)
        + (deriv (Two.D11 M f h μ ν) 0 - 4 * (f.Af : ℂ)) * τ := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, nτ]
  have h5 : B * |τ| ^ 2 ≤ ε / 2 * |τ| := by
    have h6 : B * |τ| ≤ ε / 2 := by
      calc B * |τ| ≤ B * (ε / (2 * B)) := by gcongr; exact hτ.2
        _ = ε / 2 := by field_simp
    calc B * |τ| ^ 2 = B * |τ| * |τ| := by ring
      _ ≤ ε / 2 * |τ| := by gcongr
  have h7 : ‖deriv (Two.D11 M f h μ ν) 0 - 4 * (f.Af : ℂ)‖ * |τ| ≤ ε / 2 * |τ| := by gcongr
  linarith

/-! ## The solution with a small `E` -/

/-- The solution of (6.4) away from the singularities for `|τ| ≤ e₂`, `e₂` independent of `h`. -/
theorem exists_small_sol_const {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) :
    ∃ e₂ h₁ : ℝ, 0 < e₂ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ e₂ →
        Two.SmallSol (Two.KMf M f z τ) (ν, 1 / h) (Two.TF (Two.cMf M f z τ) (ν, 1 / h)) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := Two.exists_two_sol hM f (R₀ := R₀) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 2)
    hR₀ zero_le_one one_pos one_lt_two
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨e₂, he⟩ : ∃ x : ℝ, x = min (1 / (8 * K₀)) (1 / (80 * C₃ * C)) := ⟨_, rfl⟩
  have he0 : 0 < e₂ := by rw [he]; positivity
  have he1 : K₀ * e₂ ≤ 1 / 8 := by
    calc K₀ * e₂ ≤ K₀ * (1 / (8 * K₀)) := by rw [he]; gcongr; exact min_le_left _ _
      _ = 1 / 8 := by field_simp
  have he2 : C₃ * C * e₂ ≤ 1 / 80 := by
    calc C₃ * C * e₂ ≤ C₃ * C * (1 / (80 * C₃ * C)) := by rw [he]; gcongr; exact min_le_right _ _
      _ = 1 / 80 := by field_simp
  refine ⟨e₂, min e₂ 1, he0, by positivity, fun h hh hlt ν z τ hz hτ => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  have hKh : K₀ * h ≤ K₀ * e₂ := by gcongr
  have hCh : C₃ * C * h ≤ C₃ * C * e₂ := by gcongr
  obtain ⟨S, S', hnS, -, hone, -, -⟩ := hsol (1 / (4 * h)) h e₂ hh l2.le
    (by rw [e]; norm_num) (by rw [e]; norm_num) he0.le (by rw [e]; linarith) ν
  obtain ⟨-, hIs, -⟩ := hone z τ hz hτ
  rw [Two.Dreal_eq hh.ne'] at hIs
  refine ⟨⟨_, _, hIs⟩, fun p hp => (hIs.bound_w p hp).trans ?_⟩
  have hD : p.1 ∈ Dloc 1 ∪ Dout 2 (1 / (4 * 1)) 1 := by
    rw [Two.Dreal_eq one_ne_zero]
    exact hp.1
  have h1 := hm3 (1 / (4 * 1)) 1 (by norm_num) (by norm_num) _ hD
  have h2 : C₃ / (1 / (4 * 1) * 1) = 4 * C₃ := by ring
  rw [h2] at h1
  unfold mWeight
  have h3 : (1 + ‖Complex.tanh p.1‖) * Two.nrmS 1 S ≤ 1 / 10 := by
    calc (1 + ‖Complex.tanh p.1‖) * Two.nrmS 1 S ≤ (1 + ‖Complex.tanh p.1‖) * (C * (h + e₂)) := by
          gcongr
      _ ≤ 4 * C₃ * (C * (h + e₂)) := by gcongr
      _ = 4 * (C₃ * C * h) + 4 * (C₃ * C * e₂) := by ring
      _ ≤ 1 / 10 := by linarith
  calc ‖psi0 p.1‖ ^ 2 * (1 + ‖Complex.tanh p.1‖) * Two.nrmS 1 S
      = ‖psi0 p.1‖ ^ 2 * ((1 + ‖Complex.tanh p.1‖) * Two.nrmS 1 S) := by ring
    _ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) := by gcongr
    _ = ‖psi0 p.1‖ ^ 2 / 10 := by ring

end Separatrix.Dynamics.Cyl
