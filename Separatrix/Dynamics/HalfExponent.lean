module

public import Separatrix.Dynamics.HalfFast

/-!
# The splitting for `τ ~ h` when `f = V(α₁) + W(α₂)`

An addition to the paper. Let `f = V(α₁) + W(α₂)` with even trigonometric polynomials `V`, `W`, for
instance `f = cos α₁ + cos α₂`, and `ε' = 0`. For `|τ| ≤ c₁h` and `h → 0`

`F = -32π A_f f̂_{0,1} (exp[aτf̄₀/(2h)] + o(1)) τ² L_h`, `f̄₀ = Σ_j f̂_{j,0}`.

This is the factor `Θ` of (13.4) in the paper, obtained there by a heuristic argument, with the
exponent stated in Section 13.2 for a general perturbation. For `ε = η^{1/2}` it gives the
asymptotics of the splitting: the right-hand side of (1.7) has to be multiplied by
`exp[π|ω̄₂|f̄₀/(4Jg³)]`, if `J` is sufficiently large.

* `TrigPoly2.Separable`: the class of the perturbations `V(α₁) + W(α₂)`.
* `Two.z_family`: the determinant as a function of the amplitude `z` of `W`, `|z| < 1`.
* `half_expansion`: **the asymptotics of `F` for `|τ| ≤ c₁h`**.
* `half_asymptotics_full`, `asymptotics_half_pos`, `Main.asymptotics_half_general`,
  `Main.asymptotics_half`: **the splitting for `ε = η^{1/2}`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The part of `f` that does not depend on the fast angle. -/
def TrigPoly2.slowPart (f : TrigPoly2) : TrigPoly2 where
  coeff k := if k.2 = 0 then f.coeff k else 0
  deg := f.deg
  coeff_neg k := by simp only [Prod.snd_neg, neg_eq_zero, f.coeff_neg]
  coeff_eq_zero k hk := by
    split_ifs
    · exact f.coeff_eq_zero k hk
    · rfl

/-- The part of `f` that contains the fast angle only. -/
def TrigPoly2.fastPart (f : TrigPoly2) : TrigPoly where
  coeff n := if n = 0 then 0 else f.coeff (0, n)
  deg := f.deg
  coeff_neg n := by
    have h := f.coeff_neg (0, n)
    simp only [neg_eq_zero]
    split_ifs
    · rfl
    · simpa using h
  coeff_eq_zero n hn := by
    split_ifs
    · rfl
    · exact f.coeff_eq_zero _ (Or.inr hn)

/-- `f = V(α₁) + W(α₂)`: no harmonic contains both angles. -/
def TrigPoly2.Separable (f : TrigPoly2) : Prop :=
  ∀ k : ℤ × ℤ, k.1 ≠ 0 → k.2 ≠ 0 → f.coeff k = 0

theorem fastPart_meanZero (f : TrigPoly2) : f.fastPart.MeanZero := by
  change (if (0 : ℤ) = 0 then (0 : ℝ) else f.coeff (0, 0)) = 0
  exact ite_eq_left rfl

theorem slowPart_slow (f : TrigPoly2) : f.slowPart.Slow := fun _ hk => ite_eq_right hk

theorem f0_slowPart (f : TrigPoly2) : f.slowPart.f0 = f.f0 := rfl

theorem Af_slowPart (f : TrigPoly2) : f.slowPart.Af = f.Af := rfl

theorem fEx_separable : fEx.Separable := by
  intro k h1 h2
  rw [Two.coeff_fEx]
  refine ite_eq_right fun h6 => ?_
  unfold Two.E4 at h6
  simp only [Finset.mem_insert, Finset.mem_singleton] at h6
  rcases h6 with rfl | rfl | rfl | rfl
  · exact h2 rfl
  · exact h2 rfl
  · exact h1 rfl
  · exact h1 rfl

theorem f0_fEx : fEx.f0 = 1 := by
  have h1 : fEx.f0 = ∑ j ∈ Finset.Icc (-1 : ℤ) 1, fEx.coeff (j, 0) := rfl
  have h2 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [h1, h2]
  norm_num [fEx]

/-- `p̂_f(1) = f̂_{0,1}` for `f = V(α₁) + W(α₂)`. -/
theorem pf_coeff_one {f : TrigPoly2} (hf : f.Separable) : f.pf.coeff 1 = f.coeff (0, 1) := by
  change (if (1 : ℤ) % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, 1) else 0) = _
  rw [ite_eq_left (by norm_num)]
  exact Finset.sum_eq_single 0 (fun j _ hj => hf (j, 1) hj one_ne_zero) fun h =>
    absurd (Finset.mem_Icc.mpr ⟨by simp, by simp⟩) h

namespace Two

/-- `V(α₁) + W(α₂)` as a member of the family `z W(θ) + s V(x)`. -/
theorem cMf_separable (M : TrigPoly) {f : TrigPoly2} (hf : f.Separable) (τ : ℂ) :
    cMf M f 0 τ = cMf f.fastPart f.slowPart τ τ := by
  funext k
  unfold cMf TrigPoly2.slowPart TrigPoly2.fastPart
  by_cases h1 : k.1 = 0
  · have h3 : (0, k.2) = k := Prod.ext h1.symm rfl
    by_cases h2 : k.2 = 0
    · simp [h1, h2]
    · simp [h1, h2, h3]
  · by_cases h2 : k.2 = 0
    · simp [h1, h2]
    · simp [h1, h2, hf k h1 h2]

/-- For `z = 0` the profile does not depend on the fast part. -/
theorem cMf_zero_left (W W' : TrigPoly) (V : TrigPoly2) (s : ℂ) : cMf W V 0 s = cMf W' V 0 s := by
  funext k
  unfold cMf
  simp

/-- At `z = 0` the entries `D₁₂`, `D₂₂` vanish. -/
theorem z_zero {c : ℤ × ℤ → ℂ} (hc : ∀ k : ℤ × ℤ, k.2 ≠ 0 → c k = 0) (ω : ℝ × ℝ)
    (hs : Summable fun k => wtS 1 k * ‖T1T c ω k 0‖) :
    hes12 (Dsym (TF c ω) 0) = 0 ∧ hes22 (Dsym (TF c ω) 0) = 0 := by
  have hsupp := WT_support (P := fun k : ℤ × ℤ => k.2 = 0) (fun k l h1 h2 => by
    have h3 : k.2 - l.2 = 0 := h2
    rw [h1, sub_zero] at h3
    exact h3) (c := c) (ω := ω) hc
  obtain ⟨h1, h2⟩ := hes_series hs
  constructor
  · rw [h1, (tsum_congr fun k => ?_).trans tsum_zero, mul_zero]
    by_cases hk : k.2 = 0
    · rw [hk]
      simp
    · rw [(hsupp k hk 0).2, mul_zero]
  · rw [h2, (tsum_congr fun k => ?_).trans tsum_zero, mul_zero]
    by_cases hk : k.2 = 0
    · rw [hk]
      simp
    · rw [(hsupp k hk 0).2, mul_zero]

/-- **The determinant as a function of the amplitude `z` of `W(θ)`**, `|z| < 1`, for a fixed slow
amplitude `|s| ≤ c₀h`: it is holomorphic, `O((|s| + L_h) L_h)`, and at `z = 0` the entries `D₁₂`,
`D₂₂` vanish. -/
theorem z_family {V : TrigPoly2} (hV : V.Slow) {W : TrigPoly} (hW : W.MeanZero) {ν₀ : ℝ} :
    ∃ c₀ C h₁ : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
    ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s : ℂ, ‖s‖ ≤ c₀ * h →
      DifferentiableOn ℂ (fun z => hes11 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)) (ball 0 1) ∧
      DifferentiableOn ℂ (fun z => hes12 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)) (ball 0 1) ∧
      DifferentiableOn ℂ (fun z => hes22 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)) (ball 0 1) ∧
      hes12 (Dsym (TF (cMf W V 0 s) (ν, 1 / h)) 0) = 0 ∧
      hes22 (Dsym (TF (cMf W V 0 s) (ν, 1 / h)) 0) = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖hes11 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)
          * hes22 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)
            - hes12 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0) ^ 2‖
        ≤ C * (‖s‖ + Lh h) * Lh h := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol hW V (R₀ := 1) (σ := 1)
    (ϱ₁ := 1) (ϱ₂ := 2) zero_le_one zero_le_one one_pos one_lt_two
  obtain ⟨K₁, C₁, hK₁, hC₁, hfam⟩ := halfFam_cMf hW V (R₀ := 1) zero_le_one
  obtain ⟨κ, c₀, C', h₁, hκ, hc₀, hC', hh₁, hnp⟩ := half_bound_np (ν₀ := ν₀) hK₁ hC₁
    (nrmS_nonneg (σ := 1) (s := bf V 1) fun k => by unfold bf; positivity)
  obtain ⟨C₂, r, h₂, hC₂, hr, hh₂, h11⟩ := D11_le hW V (R₀ := 1) zero_le_one
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold ((eventually_mul_le (8 * K₀) one_pos).and
    ((eventually_mul_le (2 * c₀) hr).and (eventually_mul_le 1 one_pos)))
  refine ⟨min c₀ 1, C' * (C₂ + 1), min h₁ (min h₂ h₃), by positivity, by positivity,
    by positivity, fun h hh hlt ν hν s hs => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨l1, l2, l3⟩ := hlt
  obtain ⟨s1, s2, s3⟩ := hsm h hh l3
  rw [one_mul] at s3
  have hs1 : ‖s‖ ≤ c₀ * h := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hs2 : ‖s‖ ≤ h := hs.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le).trans
    (le_of_eq (one_mul h)))
  have e14 : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', -, hnS', hone, hz, -⟩ := hsol (1 / (4 * h)) h h hh s3
    (by rw [e14]; norm_num) (by rw [e14]; norm_num) hh.le (by rw [e14]; linarith) ν
  rw [Dreal_eq hh.ne'] at hone hz
  obtain ⟨d11, d12, d22, -⟩ := gen_entries (c := fun z => cMf W V z s) (ω := (ν, 1 / h)) hnS'
    (isOpen_ball : IsOpen (ball (0 : ℂ) 1)) (fun ζ hζ => by
      obtain ⟨a1, a2, -⟩ := hone ζ s (mem_ball_zero_iff.mp hζ).le hs2
      refine ⟨a1, ?_⟩
      have e : Kc (cMf W V ζ s) = KMf W V ζ s := KMf_eq _ _ _ _
      rw [e]
      exact a2) (fun k u hu => (hz s hs2 k u hu).2)
  have h00 : ‖(0 : ℂ)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have H0 := (hone 0 s h00 hs2).1
  obtain ⟨z1, z2⟩ := z_zero (c := cMf W V 0 s) (fun k hk => by
    rw [cMf_zero_left W (TrigPoly.cos 1) V s]
    exact cZ_supp hV s k hk) (ν, 1 / h) (by
    refine (H0.S's.mul_left (mWeight 0)).of_nonneg_of_le
      (fun k => mul_nonneg (wtS_pos 1 k).le (norm_nonneg _)) fun k => ?_
    calc _ ≤ wtS 1 k * (mWeight 0 * S' k) :=
          mul_le_mul_of_nonneg_left (H0.bT k 0 zero_mem_Dreal) (wtS_pos 1 k).le
      _ = _ := by ring)
  refine ⟨d11, d12, d22, z1, z2, fun z hz' => ?_⟩
  have hz1 := (mem_ball_zero_iff.mp hz').le
  obtain ⟨hκh, hh1, hb⟩ := hnp h hh l1
  have h1 := (hb ν hν _ _ (hfam κ h hh hh1 hκ hκh ν z hz1) s hs1).1
  have han : AnalyticAt ℂ (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0) 0 :=
    Dsym_analyticAt (hone z s hz1 hs2).2.1 zero_mem_Dreal (by rw [neg_zero]; exact zero_mem_Dreal)
      0 (zero_mem_polyStrip one_pos)
  change ‖(hessM (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0) 0).det‖ ≤ C'
    * (‖hessM (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0) 0 0 0‖ + Lh h) * Lh h at h1
  rw [det_hessM_eq han, (hessM_diag han).1] at h1
  refine h1.trans ?_
  have h2 : ‖hes11 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)‖ ≤ C₂ * ‖s‖ :=
    h11 h hh l2 z hz1 ν s (by linarith)
  have hL := (Lh_pos hh).le
  have hsn := norm_nonneg s
  calc _ ≤ C' * (C₂ * ‖s‖ + Lh h) * Lh h := by gcongr
    _ ≤ C' * ((C₂ + 1) * (‖s‖ + Lh h)) * Lh h := by
        gcongr
        nlinarith
    _ = _ := by ring

end Two

/-- `K_f = 4π L_h (1 + o(1))`, uniformly in `|ν| ≤ ν₀h`. -/
theorem Kf_asymp {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) {ν₀ ε : ℝ} (hν₀ : 0 < ν₀)
    (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖Two.gA (ν, 1 / h) (0, 1) 0 + Two.gA (ν, 1 / h) (0, -1) 0 - 4 * π * Lh h‖ ≤ ε * Lh h := by
  obtain ⟨h₁, hh₁, hf⟩ := Two.formula_10_4_TSol E2_holds hM0 hM fEx (R₀ := 1) one_pos hν₀ hε
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, hC₀, hreal⟩ := Two.exists_real_sol hM0 (Two.evenPart fEx)
    (R₀ := 1) zero_le_one
  refine ⟨min h₁ (min h₂ 1), by positivity, fun h hh hlt ν hν => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨l1, l2, l3⟩ := hlt
  have h1 := hf h hh l1 0 ⟨by norm_num, by norm_num⟩ ν hν
  rw [Complex.ofReal_zero, Gfun_fEx_zero hM0 hM] at h1
  obtain ⟨K, hK⟩ : ∃ K, K = Two.gA (ν, 1 / h) (0, 1) 0 + Two.gA (ν, 1 / h) (0, -1) 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / 2 * (Two.hQ (ν, 1 / h) (1, 0) (0, 1) 0
    + Two.hQ (ν, 1 / h) (-1, 0) (0, 1) 0) + Two.hQ (ν, 1 / h) (0, 1) (0, 1) 0 := ⟨_, rfl⟩
  -- the derivative of `D₂₂`
  obtain ⟨Ce, r₀, hCe, hr₀, hr₀1, hent⟩ := Two.entries_fEx M hh l3.le ν
  rw [← hK, ← hX] at hent
  have hD22 : HasDerivAt (Two.D22 M fEx h 0 ν) (-K) 0 := by
    refine hasDerivAt_of_sq (C := Ce + ‖X‖) hr₀ fun τ hτ => ?_
    have h5 := (hent τ hτ).1
    have e : Two.D22 M fEx h 0 ν τ - -K * τ
        = (Two.D22 M fEx h 0 ν τ - (-K * τ + X * τ ^ 2)) + X * τ ^ 2 := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have h6 : ‖τ‖ ^ 3 ≤ ‖τ‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) (hτ.trans hr₀1) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hCe
    linarith
  -- the even part does not contain the fast angle
  have hev : deriv (Two.D22 M (Two.evenPart fEx) h 0 ν) 0 = 0 := by
    have h2 : Two.D22 M (Two.evenPart fEx) h 0 ν =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self he₂)] with τ hτ
      obtain ⟨S, S', -, -, hone, -⟩ := hreal h hh l2 ν
      have H := (hone 0 τ (by rw [norm_zero]; exact zero_le_one) (mem_ball_zero_iff.mp hτ).le).1
      unfold Two.D22
      refine (Two.z_zero (fun k hk => ?_) (ν, 1 / h) ?_).2
      · unfold Two.cMf
        have h3 : (Two.evenPart fEx).coeff k = 0 := by
          by_cases h4 : ((2 : ℕ) : ℤ) ∣ k.2
          · have h5 : fEx.coeff k = 0 := by
              rw [Two.coeff_fEx]
              refine ite_eq_right fun h6 => ?_
              unfold Two.E4 at h6
              simp only [Finset.mem_insert, Finset.mem_singleton] at h6
              rcases h6 with rfl | rfl | rfl | rfl
              · exact hk rfl
              · exact hk rfl
              · norm_num at h4
              · norm_num at h4
            unfold Two.evenPart
            simp [h5]
          · exact Two.evenPart_coeff fEx k h4
        rw [h3]
        simp
      · refine (H.S's.mul_left (mWeight 0)).of_nonneg_of_le
          (fun k => mul_nonneg (Two.wtS_pos 1 k).le (norm_nonneg _)) fun k => ?_
        calc _ ≤ Two.wtS 1 k * (mWeight 0 * S' k) :=
              mul_le_mul_of_nonneg_left (H.bT k 0 Two.zero_mem_Dreal) (Two.wtS_pos 1 k).le
          _ = _ := by ring
    rw [h2.deriv_eq]
    exact deriv_const _ _
  rw [hD22.deriv, hev, sub_zero] at h1
  rw [← hK, ← norm_neg]
  refine (le_of_eq ?_).trans h1
  congr 1
  ring

/-- **The slow entry** for the background `1 + s V(x)`:
`∂²_x 𝒟(0, 0) = 4A_V s + O(h|s| + |s|²)`. -/
theorem slow_entry {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (V : TrigPoly2) {ν₀ : ℝ}
    (hν₀ : 0 < ν₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s : ℂ,
      ‖s‖ ≤ h → ‖hes11 (Two.Dsym (Two.TF (Two.cZ V s 0) (ν, 1 / h)) 0) - 4 * V.Af * s‖
        ≤ C * (h * ‖s‖ + ‖s‖ ^ 2) := by
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, hC₀, hreal⟩ := Two.exists_real_sol hM0 V (R₀ := 1) zero_le_one
  obtain ⟨C, h₁, hh₁, hin⟩ := Two.section_10_inputs hM0 (periodN_two hM) V (R₀ := 1) one_pos
    hν₀
  refine ⟨3 * |C| + 4 * (64 * C₀) / e₂ ^ 2, min (min h₁ h₂) e₂, by positivity, by positivity,
    fun h hh hlt ν hν s hs => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  have hz : ‖(0 : ℂ)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have H : Two.RealFacts M V 1 e₂ C₀ h ν := hreal h hh l2 ν
  obtain ⟨d11, -, -, hb⟩ := Two.entries_tau H hz
  have h0 := (Two.entries_zero M V h 0 ν).1
  have hsb : s ∈ ball (0 : ℂ) e₂ := by rw [mem_ball_zero_iff]; linarith
  have hder := (d11.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self he₂))).hasDerivAt
  have h1 := second_order_le he₂ d11 (fun z hz' => (hb z hz').1) h0 hder hsb
  obtain ⟨-, -, -, -, -, -, -, -, -, b1, -, -, b2, -⟩ := hin h hh l1 0 hz ν hν
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = deriv (Two.D11 M V h 0 ν) 0 := ⟨_, rfl⟩
  rw [← ha₁] at h1 b1
  have hL : Lh h ≤ 2 * h := Lh_le_two_mul hh
  have hL0 := (Lh_pos hh).le
  have h2 : ‖a₁ - 4 * V.Af‖ ≤ 3 * |C| * h := by
    have e : a₁ - 4 * V.Af = (a₁ - deriv (Two.D11 M (Two.evenPart V) h 0 ν) 0)
        + (deriv (Two.D11 M (Two.evenPart V) h 0 ν) 0 - 4 * V.Af) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have h3 : C * Lh h ≤ |C| * (2 * h) := by
      calc C * Lh h ≤ |C| * Lh h := mul_le_mul_of_nonneg_right (le_abs_self C) hL0
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (abs_nonneg C)
    have h4 : C * h ≤ |C| * h := mul_le_mul_of_nonneg_right (le_abs_self C) hh.le
    linarith
  have hc : Two.cMf M V 0 s = Two.cZ V s 0 := by
    funext k
    unfold Two.cZ Two.cMf
    simp
  unfold Two.D11 at h1
  rw [hc] at h1
  have e : hes11 (Two.Dsym (Two.TF (Two.cZ V s 0) (ν, 1 / h)) 0) - 4 * V.Af * s
      = (hes11 (Two.Dsym (Two.TF (Two.cZ V s 0) (ν, 1 / h)) 0) - a₁ * s)
        + (a₁ - 4 * V.Af) * s := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hs0 := norm_nonneg s
  have h5 : ‖a₁ - 4 * V.Af‖ * ‖s‖ ≤ 3 * |C| * h * ‖s‖ := mul_le_mul_of_nonneg_right h2 hs0
  have h6 : 0 ≤ 4 * (64 * C₀) / e₂ ^ 2 * (h * ‖s‖) := by positivity
  have h7 : 0 ≤ 3 * |C| * ‖s‖ ^ 2 := by positivity
  linarith

/-- **The asymptotics of `F` for `τ ~ h`** when `f = V(α₁) + W(α₂)`, `ε' = 0`: there is `c₁ > 0`
such that `F = -32π A_f f̂_{0,1} (exp[aτf̄₀/(2h)] + o(1)) τ² L_h` as `h → 0`, uniformly in complex
`τ`, `|τ| ≤ c₁h`, and in `|ν| ≤ ν₀h`. -/
theorem half_expansion {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) {f : TrigPoly2}
    (hf : f.Separable) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ, ‖τ‖ ≤ c₁ * h →
        ‖Two.D11 M f h 0 ν τ * Two.D22 M f h 0 ν τ - Two.D12 M f h 0 ν τ ^ 2
          - -32 * π * f.Af * f.coeff (0, 1) * cexp (aSing * (τ * f.f0) / (2 * h)) * τ ^ 2 * Lh h‖
            ≤ ε * ‖τ‖ ^ 2 * Lh h := by
  obtain ⟨V, hVd⟩ : ∃ V, V = f.slowPart := ⟨_, rfl⟩
  have hV : V.Slow := hVd ▸ slowPart_slow f
  have hVf : V.f0 = f.f0 := by rw [hVd, f0_slowPart]
  have hVA : V.Af = f.Af := by rw [hVd, Af_slowPart]
  obtain ⟨U, hUd⟩ : ∃ U, U = f.fastPart := ⟨_, rfl⟩
  have hU : U.MeanZero := hUd ▸ fastPart_meanZero f
  have hU1 : U.coeff 1 = f.coeff (0, 1) := by
    rw [hUd]
    change (if (1 : ℤ) = 0 then (0 : ℝ) else f.coeff (0, 1)) = _
    exact ite_eq_right (by norm_num)
  obtain ⟨c₁, C₁, h₁, hc₁, hC₁, hh₁, hfast⟩ := Two.fast_deriv_W hV hU hν₀
  obtain ⟨c₂, C₂, h₂, hc₂, hC₂, hh₂, hzf⟩ := Two.z_family hV hU (ν₀ := ν₀)
  obtain ⟨C₃, h₃, hC₃, hh₃, hslow⟩ := slow_entry hM0 hM V hν₀
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (min c₁ c₂) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have hcc1 : c ≤ c₁ := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcc2 : c ≤ c₂ := hc ▸ (min_le_right _ _).trans (min_le_right _ _)
  have ha2 := aSing_lt_two
  have ha0 := aSing_pos
  -- the numbers `A_f` and `w = 2 f̂_{0,1}`
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = f.Af := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 2 * f.coeff (0, 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ‖w‖ := ⟨_, rfl⟩
  obtain ⟨Aα, hAα⟩ : ∃ A, A = ‖α‖ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := hW ▸ norm_nonneg _
  have hAα0 : 0 ≤ Aα := hAα ▸ norm_nonneg _
  refine ⟨c, hc0, fun ε hε => ?_⟩
  obtain ⟨e₁, he₁⟩ : ∃ x, x = Real.exp |f.f0| := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := he₁ ▸ Real.exp_pos _
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * Aα * W * e₁ + 1 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ x, x = min 1 (ε / (2 * P)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁1 : ε₁ ≤ 1 := hε₁ ▸ min_le_left _ _
  have hε₁2 : 4 * Aα * W * e₁ * ε₁ ≤ ε / 2 := by
    have h5 : ε₁ ≤ ε / (2 * P) := hε₁ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : 4 * Aα * W * e₁ * ε₁ ≤ P * ε₁ :=
      mul_le_mul_of_nonneg_right (by rw [hP]; linarith) hε₁0.le
    linarith
  obtain ⟨h₄, hh₄, hKf⟩ := Kf_asymp hM0 hM hν₀ hε₁0
  obtain ⟨Cd, hCd⟩ : ∃ x, x = W * ((4 * π + 1) * e₁) + C₁ := ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd := by rw [hCd]; positivity
  obtain ⟨Ct, hCt⟩ : ∃ x, x = 2 * C₃ * Cd + 4 * Aα * C₁ + 12 * C₂ := ⟨_, rfl⟩
  obtain ⟨h₅, hh₅, hsm⟩ := exists_threshold ((eventually_mul_le Ct (half_pos hε)).and
    (eventually_mul_le 2 one_pos))
  refine ⟨min (min h₁ h₂) (min h₃ (min h₄ h₅)), by positivity, fun h hh hlt ν hν τ hτ => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4, l5⟩ := hlt
  obtain ⟨s1, s2⟩ := hsm h hh l5
  have hτ0 := norm_nonneg τ
  have hτh : ‖τ‖ ≤ h := hτ.trans (mul_le_of_le_one_left hh.le hc1)
  have hL0 := Lh_pos hh
  have hL : Lh h ≤ 2 * h := Lh_le_two_mul hh
  obtain ⟨d, hd, hdb⟩ := hfast h hh l1 ν hν τ (hτ.trans (mul_le_mul_of_nonneg_right hcc1 hh.le))
  obtain ⟨g11, g12, g22, z1, z2, hB⟩ := hzf h hh l2 ν hν τ
    (hτ.trans (mul_le_mul_of_nonneg_right hcc2 hh.le))
  have hA := hslow h hh l3 ν hν τ hτh
  have hK := hKf h hh l4 ν hν
  obtain ⟨K, hKd⟩ : ∃ K, K = Two.gA (ν, 1 / h) (0, 1) 0 + Two.gA (ν, 1 / h) (0, -1) 0 := ⟨_, rfl⟩
  rw [← hKd] at hdb hK
  rw [hVf, hU1] at hdb
  rw [hVA, ← hα] at hA
  unfold Two.cZ at hA
  rw [Two.cMf_zero_left (TrigPoly.cos 1) U V τ] at hA
  obtain ⟨E, hE⟩ : ∃ E, E = cexp (aSing * (τ * f.f0) / (2 * h)) := ⟨_, rfl⟩
  rw [← hE, ← hw] at hdb
  rw [← hE]
  -- the determinant as a function of `z`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun z =>
    hes11 (Two.Dsym (Two.TF (Two.cMf U V z τ) (ν, 1 / h)) 0)
      * hes22 (Two.Dsym (Two.TF (Two.cMf U V z τ) (ν, 1 / h)) 0)
        - hes12 (Two.Dsym (Two.TF (Two.cMf U V z τ) (ν, 1 / h)) 0) ^ 2 := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = hes11 (Two.Dsym (Two.TF (Two.cMf U V 0 τ) (ν, 1 / h)) 0) := ⟨_, rfl⟩
  rw [← hA₀] at hA
  have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    rw [hφ]
    exact (g11.mul g22).sub (g12.pow 2)
  have hφ0 : φ 0 = 0 := by
    rw [hφ]
    simp only
    rw [z1, z2]
    ring
  have hφ' : HasDerivAt φ (A₀ * d) 0 := by
    have k11 := (g11.differentiableAt (isOpen_ball.mem_nhds hm0)).hasDerivAt
    have k12 := (g12.differentiableAt (isOpen_ball.mem_nhds hm0)).hasDerivAt
    rw [hφ]
    refine ((k11.mul hd).sub (k12.pow 2)).congr_deriv ?_
    rw [z1, z2, hA₀]
    norm_num
  have hτb : τ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have h1 := second_order_le one_pos hφd (B := C₂ * (‖τ‖ + Lh h) * Lh h) (fun z hz => by
    rw [hφ]
    exact hB z hz) hφ0 hφ' hτb
  have hF : Two.D11 M f h 0 ν τ * Two.D22 M f h 0 ν τ - Two.D12 M f h 0 ν τ ^ 2 = φ τ := by
    unfold Two.D11 Two.D22 Two.D12
    rw [Two.cMf_separable M hf, hφ, hUd, hVd]
  rw [hF]
  -- the bounds
  have hEb : ‖E‖ ≤ e₁ := by
    rw [hE, he₁]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hh.le,
      Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    calc aSing * (‖τ‖ * |f.f0|) ≤ 2 * (h * |f.f0|) := by gcongr
      _ = _ := by ring
  have hKb : ‖K‖ ≤ (4 * π + 1) * Lh h := by
    have e : K = (K - 4 * π * Lh h) + 4 * π * Lh h := by ring
    have e2 : ‖(4 * π * Lh h : ℂ)‖ = 4 * π * Lh h := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hL0.le]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [e2]
    have : ε₁ * Lh h ≤ 1 * Lh h := mul_le_mul_of_nonneg_right hε₁1 hL0.le
    linarith
  have hdn : ‖d‖ ≤ Cd * Lh h := by
    have e : d = (d + w * (K * E)) - w * (K * E) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← hW]
    have b1 : C₁ * h * Lh h ≤ C₁ * 1 * Lh h := by
      gcongr
      linarith
    have b2 : ‖K‖ * ‖E‖ ≤ (4 * π + 1) * Lh h * e₁ :=
      mul_le_mul hKb hEb (norm_nonneg _) (by positivity)
    calc _ ≤ C₁ * 1 * Lh h + W * ((4 * π + 1) * Lh h * e₁) :=
          add_le_add (hdb.trans b1) (mul_le_mul_of_nonneg_left b2 hW0)
      _ = _ := by rw [hCd]; ring
  have hA' : ‖A₀ - 4 * α * τ‖ ≤ 2 * C₃ * h * ‖τ‖ := by
    refine hA.trans ?_
    calc C₃ * (h * ‖τ‖ + ‖τ‖ ^ 2) ≤ C₃ * (h * ‖τ‖ + h * ‖τ‖) := by
          rw [sq]
          gcongr
      _ = _ := by ring
  have hdec : φ τ - -32 * π * f.Af * f.coeff (0, 1) * E * τ ^ 2 * Lh h
      = (φ τ - A₀ * d * τ)
        + ((A₀ - 4 * α * τ) * d * τ + 4 * α * τ ^ 2 * (d + w * (K * E)))
        - 4 * α * w * τ ^ 2 * E * (K - 4 * π * Lh h) := by
    rw [← hα, hw]
    ring
  have r1 : ‖φ τ - A₀ * d * τ‖ ≤ 12 * C₂ * h * (‖τ‖ ^ 2 * Lh h) := by
    refine h1.trans ?_
    rw [one_pow, div_one]
    calc 4 * (C₂ * (‖τ‖ + Lh h) * Lh h) * ‖τ‖ ^ 2 ≤ 4 * (C₂ * (h + 2 * h) * Lh h) * ‖τ‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  have r2 : ‖(A₀ - 4 * α * τ) * d * τ‖ ≤ 2 * C₃ * Cd * h * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul, norm_mul]
    calc _ ≤ (2 * C₃ * h * ‖τ‖) * (Cd * Lh h) * ‖τ‖ := by gcongr
      _ = _ := by ring
  have r3 : ‖4 * α * τ ^ 2 * (d + w * (K * E))‖ ≤ 4 * Aα * C₁ * h * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, ← hAα]
    calc _ ≤ 4 * Aα * ‖τ‖ ^ 2 * (C₁ * h * Lh h) := by gcongr
      _ = _ := by ring
  have r4 : ‖4 * α * w * τ ^ 2 * E * (K - 4 * π * Lh h)‖
      ≤ 4 * Aα * W * e₁ * ε₁ * (‖τ‖ ^ 2 * Lh h) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, ← hAα,
      ← hW]
    calc _ ≤ 4 * Aα * W * ‖τ‖ ^ 2 * e₁ * (ε₁ * Lh h) := by gcongr
      _ = _ := by ring
  have hPL : 0 ≤ ‖τ‖ ^ 2 * Lh h := by positivity
  rw [hdec]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add r1
    ((norm_add_le _ _).trans (add_le_add r2 r3)))) r4).trans ?_)
  calc _ = (Ct * h + 4 * Aα * W * e₁ * ε₁) * (‖τ‖ ^ 2 * Lh h) := by rw [hCt]; ring
    _ ≤ (ε / 2 + ε / 2) * (‖τ‖ ^ 2 * Lh h) :=
        mul_le_mul_of_nonneg_right (add_le_add s1 hε₁2) hPL
    _ = _ := by ring

/-- **The splitting for `ε = η^{1/2}`** when `f = V(α₁) + W(α₂)`, `ε' = 0`, for sufficiently large
`J`:
`Δ = -32π A_f f̂_{0,1} (ω̄₂/g³) (exp[πω̄₂f̄₀/(4Jg³)] + o(1)) η^{1/2} exp[-πω̄₂/(2g√η)]` as
`η → 0`. -/
theorem half_asymptotics_full {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2} (hf : f.Separable)
    {g ω₁ ω₂ : ℝ} (hg : 0 < g) (hω₂ : 0 < ω₂) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ, IsWuTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ, IsWsTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φs α) (Is α)) →
        |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
          - -32 * π * f.Af * f.coeff (0, 1) * Real.exp (π * ω₂ * f.f0 / (4 * J * g ^ 3))
            * (ω₂ / g ^ 3
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * ω₂ / (2 * g * √η)))))|
          ≤ δ * (ω₂ / g ^ 3
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  obtain ⟨c₁, hc₁, hexp⟩ := half_expansion (dilate2_meanZero hm) (dilate2_periodPi m) hf
    (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (by positivity)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = min (c₁ / 2) 1 := ⟨_, rfl⟩
  have hw₀0 : 0 < w₀ := by rw [hw₀]; positivity
  refine ⟨ω₂ / (g ^ 3 * w₀), by positivity, fun J hJ₀ δ hδ => ?_⟩
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hJ₀
  obtain ⟨w, hw⟩ : ∃ w, w = ω₂ / (J * g ^ 3) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hww : w ≤ w₀ := by
    rw [hw, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hJ₀
    linarith
  have hw1 : w ≤ c₁ / 2 := hww.trans (hw₀ ▸ min_le_left _ _)
  have hw2 : w ≤ 1 := hww.trans (hw₀ ▸ min_le_right _ _)
  obtain ⟨h₀, hh₀, hexp⟩ := hexp δ hδ
  obtain ⟨h₁, hh₁, horig⟩ := orig_facts hm f (ω₁ := ω₁) hJ hg hω₂ one_pos
  have hcont : Tendsto (fun η : ℝ => g * √η / ω₂) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun η : ℝ => g * √η / ω₂ := by fun_prop
    have := hc'.tendsto (0 : ℝ)
    simpa using this
  filter_upwards [self_mem_nhdsWithin, (hcont.mono_left nhdsWithin_le_nhds).eventually
    (eventually_lt_nhds (lt_min hh₀ hh₁))] with η hη hlt
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  obtain ⟨hlt0, hlt1⟩ := lt_min_iff.mp hlt
  obtain ⟨p1, p2⟩ := half_params hJ hg hω₂ hη0
  rw [← hw] at p1 p2
  obtain ⟨h, hh⟩ : ∃ h, h = g * √η / ω₂ := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hν : |ω₁ * √η / g| ≤ (|ω₁| * ω₂ / g ^ 2 + 1) * h := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hg, hh]
    have e : (|ω₁| * ω₂ / g ^ 2 + 1) * (g * √η / ω₂) = |ω₁| * √η / g + g * √η / ω₂ := by
      field_simp
    rw [e]
    have : 0 ≤ g * √η / ω₂ := by positivity
    linarith
  obtain ⟨hex, hdet⟩ := horig η hη0 hlt1 (η ^ (1 / 2 : ℝ)) (by
    rw [p1, ← hh, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hh0.le hw2) 0 ⟨by norm_num, by norm_num⟩
  refine ⟨hex, fun φu Iu φs Is hu hs' => ?_⟩
  have h1 := hdet φu Iu φs Is hu hs'
  rw [p1, zero_div, Complex.ofReal_zero, ← hh] at h1
  have hτn : ‖((w * h : ℝ) : ℂ)‖ = w * h := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 := hexp h hh0 (hh ▸ hlt0) (ω₁ * √η / g) hν ((w * h : ℝ) : ℂ) (by
    rw [hτn]
    exact mul_le_mul_of_nonneg_right (by linarith) hh0.le)
  rw [hτn] at h2
  rw [← hh] at p2
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ω₂ / g ^ 3 * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ)
    * Real.exp (-(π * ω₂ / (2 * g * √η)))) := ⟨_, rfl⟩
  rw [← hZ] at p2 ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = Two.D11 (dilate2 m) f h 0 (ω₁ * √η / g) ((w * h : ℝ) : ℂ)
      * Two.D22 (dilate2 m) f h 0 (ω₁ * √η / g) ((w * h : ℝ) : ℂ)
    - Two.D12 (dilate2 m) f h 0 (ω₁ * √η / g) ((w * h : ℝ) : ℂ) ^ 2 := ⟨_, rfl⟩
  rw [← hF] at h1 h2
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have ew : π * ω₂ * f.f0 / (4 * J * g ^ 3) = aSing * (w * f.f0) / 2 := by
    rw [aSing, hw]
    field_simp
    ring
  have hJg : 0 ≤ (J * g) ^ 2 := by positivity
  have p2' : (((J * g) ^ 2 : ℝ) : ℂ) * ((((w * h : ℝ) : ℂ)) ^ 2 * (Lh h : ℂ)) = (Z : ℂ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) p2
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = -32 * π * f.Af * f.coeff (0, 1) := ⟨_, rfl⟩
  have hNc : (-32 * π * f.Af * f.coeff (0, 1) : ℂ) = (N : ℂ) := by
    rw [hN]
    push_cast
    ring
  rw [hNc] at h2
  rw [← hN]
  have key : ‖(((splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
      - N * Real.exp (π * ω₂ * f.f0 / (4 * J * g ^ 3)) * Z : ℝ)) : ℂ)‖ ≤ δ * Z := by
    have e : (((splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
        - N * Real.exp (π * ω₂ * f.f0 / (4 * J * g ^ 3)) * Z : ℝ)) : ℂ)
        = (((J * g) ^ 2 : ℝ) : ℂ) * (F - N * cexp (aSing * (((w * h : ℝ) : ℂ) * f.f0) / (2 * h))
          * ((w * h : ℝ) : ℂ) ^ 2 * Lh h) := by
      have e2 : cexp (aSing * (((w * h : ℝ) : ℂ) * f.f0) / (2 * h))
          = ((Real.exp (aSing * (w * f.f0) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        field_simp
      rw [e2, Complex.ofReal_sub, h1, ew,
        Complex.ofReal_mul (N * Real.exp (aSing * (w * f.f0) / 2)) Z, ← p2']
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hJg]
    calc _ ≤ (J * g) ^ 2 * (δ * (w * h) ^ 2 * Lh h) := mul_le_mul_of_nonneg_left h2 hJg
      _ = δ * ((J * g) ^ 2 * ((w * h) ^ 2 * Lh h)) := by ring
      _ = _ := by rw [p2]
  rwa [Complex.norm_real, Real.norm_eq_abs] at key

/-- `Main.asymptotics_half_general` for `ω̄₂ > 0`. -/
theorem asymptotics_half_pos {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2} (hf : f.Separable)
    (hA : f.Af ≠ 0) (hf1 : f.coeff (0, 1) ≠ 0) {g ω₁ ω₂ : ℝ} (hg : 0 < g) (hω₂ : 0 < ω₂) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ, IsWuTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ, IsWsTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φs α) (Is α)) →
        ∀ R : ℝ, R = -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (0 / (J * g ^ 2))
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))) →
          R ≠ 0 ∧ |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
            φu φs / R - Real.exp (π * ω₂ * f.f0 / (4 * J * g ^ 3))| ≤ δ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = -32 * π * f.Af * f.coeff (0, 1) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hA) hf1
  have hNa : 0 < |N| := abs_pos.mpr hN0
  obtain ⟨J₀, hJ₀, hmain⟩ := half_asymptotics_full hm hf (ω₁ := ω₁) hg hω₂
  refine ⟨J₀, hJ₀, fun J hJ δ hδ => ?_⟩
  filter_upwards [hmain J hJ (|N| * δ) (by positivity), self_mem_nhdsWithin] with η hη hη0
  obtain ⟨hex, h1⟩ := hη
  have hη1 : 0 < η := hη0
  refine ⟨hex, fun φu Iu φs Is hu hs R hR => ?_⟩
  have h2 := h1 φu Iu φs Is hu hs
  rw [zero_div, (Main.prop_1_2_i f hm).2.1, pf_coeff_one hf, abs_of_pos hω₂] at hR
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ω₂ / g ^ 3 * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ)
    * Real.exp (-(π * ω₂ / (2 * g * √η)))) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  rw [← hZ, ← hN] at h2
  have hRZ : R = N * Z := by rw [hR, hZ, hN]; ring
  have hR0 : R ≠ 0 := by rw [hRZ]; exact mul_ne_zero hN0 hZ0.ne'
  refine ⟨hR0, ?_⟩
  rw [div_sub' hR0, abs_div, div_le_iff₀ (abs_pos.mpr hR0)]
  calc _ = |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
        - N * Real.exp (π * ω₂ * f.f0 / (4 * J * g ^ 3)) * Z| := by
        rw [hRZ]
        congr 1
        ring
    _ ≤ |N| * δ * Z := h2
    _ = _ := by rw [hRZ, abs_mul, abs_of_pos hZ0]; ring

/-- `V(α₁) + W(α₂)` does not change under `α₂ ↦ -α₂`. -/
theorem reflTP_separable {f : TrigPoly2} (hf : f.Separable) : reflTP f = f := by
  have hext : ∀ a b : TrigPoly2, a.coeff = b.coeff → a.deg = b.deg → a = b := by
    rintro ⟨c, d, _, _⟩ ⟨c', d', _, _⟩ h1 h2
    simp only at h1 h2
    subst h1
    subst h2
    rfl
  refine hext _ _ (funext fun k => ?_) rfl
  change f.coeff (k.1, -k.2) = f.coeff k
  by_cases h2 : k.2 = 0
  · rw [h2, neg_zero, ← h2]
  · by_cases h1 : k.1 = 0
    · have h3 := f.coeff_neg (0, k.2)
      have h4 : (0, k.2) = k := Prod.ext h1.symm rfl
      rw [h1]
      rw [Prod.neg_mk, neg_zero, h4] at h3
      exact h3
    · rw [hf k h1 h2, hf (k.1, -k.2) h1 (neg_ne_zero.mpr h2)]

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **The case `c = 1/2`** for the perturbations `f = V(α₁) + W(α₂)` with even trigonometric
polynomials `V`, `W`, `A_f ≠ 0`, `f̂_{0,1} ≠ 0`, for `ε' = 0`, `ω̄₂ ≠ 0` and sufficiently large `J`:
the ratio of the two sides of formula (1.7) with `ε = η^{1/2}` tends to `exp[π|ω̄₂|f̄₀/(4Jg³)]`,
`f̄₀ = Σ_j f̂_{j,0}`. Here `R` is the right-hand side of (1.7) without `o(1)`. The trajectories
exist for all angles. The exponent is that of Section 13.2, obtained there by a heuristic
argument. -/
theorem asymptotics_half_general {m : TrigPoly} (hm : m.MeanZero) {f : TrigPoly2}
    (hf : f.Separable) (hA : f.Af ≠ 0) (hf1 : f.coeff (0, 1) ≠ 0) {g ω₁ ω₂ : ℝ} (hg : 0 < g)
    (hω₂ : ω₂ ≠ 0) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ, IsWuTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ, IsWsTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φs α) (Is α)) →
        ∀ R : ℝ, R = -(8 * |ω₂| / g ^ 3) * f.Af * Gfun (dilate2 m) f.pf (0 / (J * g ^ 2))
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))) →
          R ≠ 0 ∧ |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η)
            φu φs / R - Real.exp (π * |ω₂| * f.f0 / (4 * J * g ^ 3))| ≤ δ := by
  rcases lt_or_gt_of_ne hω₂ with hneg | hpos
  swap
  · rw [abs_of_pos hpos]
    have h1 := asymptotics_half_pos hm hf hA hf1 (ω₁ := ω₁) hg hpos
    rwa [abs_of_pos hpos] at h1
  obtain ⟨J₀, hJ₀, hmain⟩ :=
    asymptotics_half_pos hm hf hA hf1 (ω₁ := ω₁) (ω₂ := -ω₂) hg (by linarith)
  refine ⟨J₀, hJ₀, fun J hJ δ hδ => ?_⟩
  filter_upwards [hmain J hJ δ hδ] with η hη
  obtain ⟨hex, h1⟩ := hη
  obtain ⟨V, hV⟩ : ∃ V, V = Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 f) (trigR m) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = omegaH ω₁ ω₂ η := ⟨_, rfl⟩
  have eV' : V ∘ reflE = V := by
    rw [hV, ← Vpert_reflTP, reflTP_separable hf]
  have eω : omegaH ω₁ (-ω₂) η = reflE ω := by rw [hω, omegaH_reflect]
  rw [← hV, eω] at hex h1
  rw [← hV, ← hω]
  have hu' : ∀ {α : ℝ × ℝ} {φ I : ℝ → ℝ}, IsWuTraj J g V ω α φ I →
      IsWuTraj J g V (reflE ω) (reflE α) φ I := fun h => by
    have := h.refl
    rwa [eV'] at this
  have hs' : ∀ {α : ℝ × ℝ} {φ I : ℝ → ℝ}, IsWsTraj J g V ω α φ I →
      IsWsTraj J g V (reflE ω) (reflE α) φ I := fun h => by
    have := h.refl
    rwa [eV'] at this
  have hu'' : ∀ {α : ℝ × ℝ} {φ I : ℝ → ℝ}, IsWuTraj J g V (reflE ω) (reflE α) φ I →
      IsWuTraj J g V ω α φ I := fun h => by
    have := h.refl
    rwa [eV', reflE_reflE, reflE_reflE] at this
  have hs'' : ∀ {α : ℝ × ℝ} {φ I : ℝ → ℝ}, IsWsTraj J g V (reflE ω) (reflE α) φ I →
      IsWsTraj J g V ω α φ I := fun h => by
    have := h.refl
    rwa [eV', reflE_reflE, reflE_reflE] at this
  refine ⟨fun α => ?_, fun φu Iu φs Is hu hs R hR => ?_⟩
  · obtain ⟨⟨φ, I, h2⟩, φ', I', h3⟩ := hex (reflE α)
    exact ⟨⟨φ, I, hu'' h2⟩, φ', I', hs'' h3⟩
  · have h2 := h1 (fun α => φu (reflE α)) (fun α => Iu (reflE α)) (fun α => φs (reflE α))
      (fun α => Is (reflE α)) (fun α => by
        have := hu' (hu (reflE α))
        rwa [reflE_reflE] at this) (fun α => by
        have := hs' (hs (reflE α))
        rwa [reflE_reflE] at this) R (by rw [hR, abs_neg])
    have h3 : splitDet V (reflE ω) (fun α => φu (reflE α)) (fun α => φs (reflE α))
        = splitDet V ω φu φs := by
      have h4 := splitDet_reflect V ω φu φs
      rwa [eV'] at h4
    rw [h3] at h2
    rw [abs_of_neg hneg]
    exact h2

/-- **The case `c = 1/2`** in the example of the problem statement, `f = cos α₁ + cos α₂`, for
`ε' = 0`, `ω̄₂ ≠ 0` and sufficiently large `J`: the ratio of the two sides of formula (1.7) with
`ε = η^{1/2}` tends to `exp[π|ω̄₂|/(4Jg³)]`. Here `R` is the right-hand side of (1.7) without
`o(1)`. The trajectories exist for all angles. -/
theorem asymptotics_half {m : TrigPoly} (hm : m.MeanZero) {g ω₁ ω₂ : ℝ} (hg : 0 < g)
    (hω₂ : ω₂ ≠ 0) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ, IsWuTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ, IsWsTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φs α) (Is α)) →
        ∀ R : ℝ, R = -(8 * |ω₂| / g ^ 3) * fEx.Af * Gfun (dilate2 m) fEx.pf (0 / (J * g ^ 2))
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * |ω₂| / (2 * g * √η)))) →
          0 < R ∧ |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η)
            φu φs / R - Real.exp (π * |ω₂| / (4 * J * g ^ 3))| ≤ δ := by
  have hf1 : fEx.coeff (0, 1) ≠ 0 := by norm_num [fEx]
  obtain ⟨J₀, hJ₀, hmain⟩ := asymptotics_half_general hm fEx_separable
    (by rw [Af_fEx]; norm_num) hf1 (ω₁ := ω₁) hg hω₂
  refine ⟨J₀, hJ₀, fun J hJ δ hδ => ?_⟩
  filter_upwards [hmain J hJ δ hδ, self_mem_nhdsWithin] with η hη hη0
  have hη1 : 0 < η := hη0
  refine ⟨hη.1, fun φu Iu φs Is hu hs R hR => ?_⟩
  have h1 := (hη.2 φu Iu φs Is hu hs R hR).2
  rw [f0_fEx, mul_one] at h1
  refine ⟨?_, h1⟩
  have hG : Gfun (dilate2 m) fEx.pf 0 = 2 * π := by
    exact_mod_cast Gfun_fEx_zero (dilate2_meanZero hm) (dilate2_periodPi m)
  rw [zero_div, hG, Af_fEx] at hR
  have h2 : 0 < |ω₂| := abs_pos.mpr hω₂
  have e : R = 8 * |ω₂| / g ^ 3 * (2 * π) * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ)
      * Real.exp (-(π * |ω₂| / (2 * g * √η)))) := by
    rw [hR]
    ring
  rw [e]
  positivity

end Separatrix.Main
