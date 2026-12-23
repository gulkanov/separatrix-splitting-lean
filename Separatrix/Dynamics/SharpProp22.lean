module

public import Separatrix.Dynamics.SharpProp21
public import Separatrix.Dynamics.Prop22Final

/-!
# Proposition 2.2 for `s, r = o(h)`

An addition to the paper. In Proposition 2.2 of the paper the two weak amplitudes satisfy
`|s|, |r| ≤ h^{3P+2}`, `P = 98`. Here the formula `F = (8 G(μ) + o(1)) s r L_h` is proved uniformly
for `|s|, |r| = o(h)`, `|r| ≥ e^{-2a/h}`, `s ≠ 0`.

* `Two.halfFam_v`: the family `c₀ + τv` with an arbitrary weak profile `v` for `half_bound_gen`.
* `Two.rough_bound_N`: Lemma 7.3 for `|τ| ≤ c₀h` and harmonics that are multiples of `N`.
* `F22_half`: `|F| ≤ C h² L_h` for `|s| + |r| ≤ c₁h`.
* `mixed_coeff_of_concl`: formula (10.10) for `∂_r ∂_s F(0, 0)` from Proposition 2.2 in the smaller
  range.
* `prop_2_2_of_bidisc`, `prop_2_2_sharp`: **Proposition 2.2 for `s, r = o(h)`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-- **The family `c₀ + τv`** with a background `c₀` and a weak profile `v`, `|v_k| ≤ b_k`, has the
properties `HalfFam`, `Φ = ‖b‖`. -/
theorem halfFam_v {M : TrigPoly} {b : ℤ × ℤ → ℝ} {R₀ : ℝ} (hM : M.MeanZero) (hb0 : ∀ k, 0 ≤ b k)
    (hbs : Summable fun k => wtS 1 k * b k) (hR₀ : 0 ≤ R₀) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h : ℝ, 0 < h → h ≤ 1 → 2 * K₀ ≤ κ → κ * h ≤ 1 → ∀ ν : ℝ,
      ∀ c₀ v : ℤ × ℤ → ℂ, (∀ k, ‖c₀ k‖ ≤ aM M R₀ k) → (∀ k, ‖v k‖ ≤ b k) →
        (∀ k, c₀ (-k) = c₀ k) → (∀ k, v (-k) = v k) →
          HalfFam C κ (nrmS 1 b) h ν (fun τ k => c₀ k + τ * v k)
            (fun τ => Kc fun k => c₀ k + τ * v k) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_gen_sol hM hb0 hbs hR₀
  refine ⟨K₀, C, hK₀, hC, fun κ h hh hh1 hκ hκh1 ν c₀ v hc₀ hv hce hve => ?_⟩
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hzero : ∀ k, aM M R₀ k = 0 → c₀ k = 0 := fun k hk => by
    have := hc₀ k
    rw [hk] at this
    exact norm_le_zero_iff.mp this
  have hprof : ∀ (τ : ℂ) (r : ℝ), ‖τ‖ ≤ r → ProfBd M R₀ b r (fun k => c₀ k + τ * v k) := by
    intro τ r hτ k
    refine (norm_add_le _ _).trans (add_le_add (hc₀ k) ?_)
    rw [norm_mul]
    exact mul_le_mul hτ (hv k) (norm_nonneg _) ((norm_nonneg _).trans hτ)
  have hcd : ∀ (τ : ℂ) k, ‖c₀ k + τ * v k - (c₀ k + 0 * v k)‖ ≤ ‖τ‖ * b k := fun τ k => by
    rw [show c₀ k + τ * v k - (c₀ k + 0 * v k) = τ * v k by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left (hv k) (norm_nonneg _)
  have hbτ : ∀ τ : ℂ, Summable fun k => wtS 1 k * (‖τ‖ * b k) := fun τ =>
    (hbs.mul_left ‖τ‖).congr fun k => by ring
  have hcs : ∀ τ : ℂ, Summable fun k => wtS 1 k * ‖c₀ k + τ * v k - (c₀ k + 0 * v k)‖ := fun τ =>
    (hbτ τ).of_nonneg_of_le (fun k => mul_nonneg (wtS_pos 1 k).le (norm_nonneg _))
      fun k => mul_le_mul_of_nonneg_left (hcd τ k) (wtS_pos 1 k).le
  refine ⟨?_, fun k hk => ?_, fun τ α => Kc_neg (fun k => by simp only [hce, hve]) α,
    fun τ => ⟨hcs τ, ?_⟩, ?_, ?_⟩
  · have h1 : aM M R₀ 0 = 0 := by
      unfold aM
      have : M.coeff 0 = 0 := hM
      simp [this]
    simp [hzero 0 h1]
  · have h1 : aM M R₀ k = 0 := by
      unfold aM
      rw [ite_eq_right hk]
    simp [hzero k h1]
  · have h1 : nrmS 1 (fun k => ‖c₀ k + τ * v k - (c₀ k + 0 * v k)‖)
        ≤ nrmS 1 (fun k => ‖τ‖ * b k) :=
      (hcs τ).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hcd τ k) (wtS_pos 1 k).le) (hbτ τ)
    rw [nrmS_smul, mul_comm] at h1
    exact h1
  · obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := hsol κ h h hh hh1 hκh hκh1 hh.le (by nlinarith) ν
    exact ⟨S, S', hnS, hnS', fun τ hτ => hone _ (hprof τ h hτ), fun k u hu =>
      hpar (ball 0 h) isOpen_ball (fun τ k => c₀ k + τ * v k)
        (fun τ hτ => hprof τ h (mem_ball_zero_iff.mp hτ).le)
        (fun k => (differentiableOn_id.mul_const _).const_add _) k u hu⟩
  · obtain ⟨S₀, S₀', hnS₀, -, hone₀, -⟩ := hsol κ h 0 hh hh1 hκh hκh1 le_rfl (by nlinarith) ν
    exact ⟨S₀, S₀', hnS₀, (hone₀ _ (hprof 0 0 (by rw [norm_zero]))).1⟩

/-- **Lemma 7.3 for `|τ| ≤ c₀h`** and profiles whose harmonics in the fast angle are multiples of
`N`: the bound of `det_bound_N` in the wider range (the proof is the same). -/
theorem rough_bound_N {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {N : ℕ} (hN : 0 < N)
    (hMN : ∀ k : ℤ, ¬(N : ℤ) ∣ k → M.coeff k = 0)
    (hfN : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → f.coeff k = 0) {R₀ ν₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ c₀ C h₁ : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ c₀ * h → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C / h ^ 2 * Real.exp (-(N * aSing / h)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM' : (scaleM M N hN).MeanZero := by
    change M.coeff ((N : ℤ) * 0) = 0
    rw [mul_zero]
    exact hM
  obtain ⟨c₀, C, h₁, hc₀, hC, hh₁, hb⟩ := rough_bound_one hM' (scaleF f N hN) (R₀ := R₀)
    (ν₀ := ν₀ * N) hR₀
  obtain ⟨e₂, h₂, C', he₂, hh₂, -, hreal⟩ := exists_real_sol hM' (scaleF f N hN) (R₀ := R₀) hR₀
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold (eventually_mul_le (c₀ / N) he₂)
  refine ⟨c₀ / N, N ^ 4 * C, min h₃ (min (N * h₁) (N * h₂)), by positivity, by positivity,
    by positivity, ?_⟩
  intro h hh hlt z τ hz hτ ν hν
  have hs2 := hsm h hh (hlt.trans_le (min_le_left _ _))
  have hlt₁ : h / N < h₁ := by
    rw [div_lt_iff₀ hN0]
    linarith [hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hlt₂ : h / N < h₂ := by
    rw [div_lt_iff₀ hN0]
    linarith [hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hhN : 0 < h / N := by positivity
  have h1 := hb (h / N) hhN hlt₁ z τ hz (hτ.trans (le_of_eq (by ring))) ν
    (hν.trans (le_of_eq (by field_simp)))
  have hτ2 : ‖τ‖ ≤ e₂ := hτ.trans hs2
  obtain ⟨S, S', -, -, hone, -⟩ := hreal (h / N) hhN hlt₂ ν
  obtain ⟨-, hIs, -⟩ := hone z τ hz hτ2
  have hG := Dsym_analyticAt hIs zero_mem_Dreal (by rw [neg_zero]; exact zero_mem_Dreal) 0
    (zero_mem_polyStrip one_pos)
  have e : Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0
      = Dsym (TF (cMf (scaleM M N hN) (scaleF f N hN) z τ) (ν, 1 / (h / N))) 0 ∘ scaleL N := by
    funext α
    obtain ⟨x, θ⟩ := α
    simp only [Function.comp_apply, scaleL_apply]
    unfold Dsym
    have h2 := TF_scaleMf hN hMN hfN z τ ν h 0 x θ
    have h3 := TF_scaleMf hN hMN hfN z τ ν h (-0) (-x) (-θ)
    have e1 : (-(x, θ) : ℂ × ℂ) = (-x, -θ) := rfl
    have e2 : (-(x, (N : ℂ) * θ) : ℂ × ℂ) = (-x, (N : ℂ) * -θ) := by
      ext
      · rfl
      · simp
    rw [e1, e2, h2, h3]
  rw [e, det_hessM_scale hG (fderiv_even_zero (Dsym_zero_neg _)) N, norm_mul, norm_pow,
    Complex.norm_natCast]
  calc (N : ℝ) ^ 2 * ‖(hessM (Dsym (TF (cMf (scaleM M N hN) (scaleF f N hN) z τ)
        (ν, 1 / (h / N))) 0) 0).det‖
      ≤ (N : ℝ) ^ 2 * (C / (h / N) ^ 2 * Real.exp (-(aSing / (h / N)))) := by gcongr
    _ = N ^ 4 * C / h ^ 2 * Real.exp (-(N * aSing / h)) := by
        have e3 : aSing / (h / N) = N * aSing / h := by field_simp
        rw [e3]
        field_simp

end Two

/-! ## The bounds of `F(s, r)` -/

/-- The background of the profile `μ cos 4θ + s cos x + r cos θ` and its weak part divided by
`t = |s| + |r|`. -/
theorem c22_split (μ s r : ℂ) {t : ℝ} (ht : t = ‖s‖ + ‖r‖) :
    (fun k => (if k.1 = 0 then μ * (TrigPoly.cos 4).coeff k.2 else 0)
        + (t : ℂ) * ((s * cosX.coeff k + r * cosTh.coeff k) / (t : ℂ))) = c22 μ s r ∧
      ∀ k, ‖(s * cosX.coeff k + r * cosTh.coeff k) / (t : ℂ)‖ ≤ b22 k := by
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  constructor
  · funext k
    unfold c22
    rw [add_assoc]
    congr 1
    rcases eq_or_lt_of_le ht0 with h2 | h2
    · have h3 : ‖s‖ = 0 := by
        have := norm_nonneg s
        have := norm_nonneg r
        linarith
      have h4 : ‖r‖ = 0 := by
        have := norm_nonneg s
        have := norm_nonneg r
        linarith
      rw [norm_eq_zero.mp h3, norm_eq_zero.mp h4]
      simp
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h2.ne')
  · intro k
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0]
    refine div_le_of_le_mul₀ ht0 (b22_nonneg k) ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ht]
    unfold b22
    have h2 := norm_nonneg s
    have h3 := norm_nonneg r
    have h4 := abs_nonneg (cosX.coeff k)
    have h5 := abs_nonneg (cosTh.coeff k)
    nlinarith [mul_nonneg h2 h5, mul_nonneg h3 h4]

/-- `𝒟(0, ·)` is analytic at `0` for small `s`, `r`. -/
theorem Dl_analyticAt (μ : ℂ) :
    ∃ e h₁ : ℝ, 0 < e ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ s ∈ ball (0 : ℂ) e,
      ∀ r ∈ ball (0 : ℂ) e, AnalyticAt ℂ (Dl μ h ν s r) 0 := by
  obtain ⟨e, h₁, C, he, hh₁, -, hreal⟩ := Two.exists_gen_real (M := TrigPoly.cos 4) (b := b22)
    (R₀ := ‖μ‖) cos4_meanZero b22_nonneg b22_summable (norm_nonneg _)
  refine ⟨e, h₁, he, hh₁, fun h hh hlt ν s hs r hr => ?_⟩
  obtain ⟨S, S', -, -, hone, -⟩ := hreal h hh hlt ν
  have h1 := (hone _ (c22_bd le_rfl (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp hr).le)).2.1
  exact Two.Dsym_analyticAt h1 Two.zero_mem_Dreal (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0
    (Two.zero_mem_polyStrip one_pos)

/-- **The bound of `F(s, r)` for `|s| + |r| ≤ c₁h`**: `|F| ≤ C h² L_h`. -/
theorem F22_half (μ : ℂ) (ν₀ : ℝ) :
    ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ s r : ℂ, ‖s‖ + ‖r‖ ≤ c₁ * h → ‖F22 μ h ν s r‖ ≤ C * h ^ 2 * Lh h := by
  obtain ⟨K₀, C, hK₀, hC, hfam⟩ := Two.halfFam_v (M := TrigPoly.cos 4) (b := b22) (R₀ := ‖μ‖)
    cos4_meanZero b22_nonneg b22_summable (norm_nonneg _)
  obtain ⟨κ, c₁, C₁, h₁, hκ, hc₁, hC₁, hh₁, hb⟩ := Two.half_bound_gen (ν₀ := ν₀) hK₀ hC
    (Two.nrmS_nonneg (σ := 1) b22_nonneg)
  obtain ⟨e, h₂, B, he, hh₂, hB, hent⟩ := entries_joint μ
  obtain ⟨e', h₄, he', hh₄, hanl⟩ := Dl_analyticAt μ
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold ((eventually_mul_le (4 * c₁) he).and
    ((eventually_mul_le 2 one_pos).and (eventually_mul_le (4 * c₁) he')))
  obtain ⟨C₂, hC₂⟩ : ∃ x, x = 2 * B / e := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨c₁, C₁ * (C₂ * c₁ + (c₁ + 1)) * (c₁ + 1), min (min h₁ h₂) (min h₃ h₄), hc₁, by positivity,
    by positivity, fun h hh hlt ν hν s r hsr => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  obtain ⟨s1, s2, s3⟩ := hsm h hh l3
  obtain ⟨hκh, hh1, hb⟩ := hb h hh l1
  obtain ⟨⟨a11, -, -⟩, hb11, hF⟩ := hent h hh l2 ν
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖s‖ + ‖r‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  have hsn := norm_nonneg s
  have hrn := norm_nonneg r
  have hse : ‖s‖ < e / 2 := by linarith
  have hsb : s ∈ ball (0 : ℂ) e := by rw [mem_ball_zero_iff]; linarith
  have hrb : r ∈ ball (0 : ℂ) e := by rw [mem_ball_zero_iff]; linarith
  -- the determinant
  obtain ⟨e1, e2⟩ := c22_split μ s r ht
  have h1 := (hb ν hν _ _ (hfam κ h hh hh1 hκ hκh ν
    (fun k => if k.1 = 0 then μ * (TrigPoly.cos 4).coeff k.2 else 0)
    (fun k => (s * cosX.coeff k + r * cosTh.coeff k) / (t : ℂ)) (fun k => ?_) e2
    (fun k => ?_) (fun k => ?_)) (t : ℂ) (by rw [htn, ht]; exact hsr)).1 (fun k hk => ?_)
  rotate_left
  · unfold Two.aM
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_zero]
  · simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, (TrigPoly.cos 4).coeff_neg]
  · simp only [cosX.coeff_neg, cosTh.coeff_neg]
  · have h2 : (TrigPoly.cos 4).coeff k.2 = 0 := cos4_coeff (by
      intro h3
      obtain ⟨m, hm⟩ := hk
      push_cast at h3
      omega)
    simp [h2]
  rw [e1, htn] at h1
  have h2 : (hessM (Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0) 0).det = F22 μ h ν s r :=
    hF s hsb r hrb
  rw [h2] at h1
  -- the entry `D₁₁`
  have han : AnalyticAt ℂ (Dl μ h ν s r) 0 := hanl h hh l4 ν s
    (by rw [mem_ball_zero_iff]; linarith) r (by rw [mem_ball_zero_iff]; linarith)
  have h3 : ‖hessM (Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0) 0 0 0‖ ≤ C₂ * (c₁ * h) := by
    have h4 : hessM (Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0) 0 0 0 = hes11 (Dl μ h ν s r) :=
      (hessM_diag han).1
    rw [h4]
    have hd : DifferentiableOn ℂ (fun s => hes11 (Dl μ h ν s r)) (ball 0 e) := fun s hs =>
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2))
        (f := fun s : ℂ => ((s, r) : ℂ × ℂ)) (x := s) (a11 (s, r) ⟨hs, hrb⟩)
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
    have h5 := Two.norm_sub_zero_le he hd (fun s hs => hb11 s hs r hrb) hse
    have h6 : hes11 (Dl μ h ν 0 r) = 0 :=
      (Two.hes_zero_of_fst (c := c22 μ 0 r) (c22_fst μ r) (ν, 1 / h)).1
    rw [h6, sub_zero] at h5
    refine h5.trans ?_
    calc 2 * ‖s‖ / e * B = C₂ * ‖s‖ := by rw [hC₂]; ring
      _ ≤ C₂ * (c₁ * h) := mul_le_mul_of_nonneg_left (by linarith) hC₂0
  have hL0 : 0 ≤ Lh h := (Lh_pos hh).le
  have hL : Lh h ≤ 1 := (Lh_le_two_mul hh).trans s2
  rw [← ht] at hsr
  have h4 : t * Lh h + h * Lh h ^ 2 ≤ (c₁ + 1) * (h * Lh h) := by
    have h5 : h * Lh h ^ 2 ≤ h * (Lh h * 1) := by
      rw [sq]
      gcongr
    have h6 : t * Lh h ≤ c₁ * h * Lh h := mul_le_mul_of_nonneg_right hsr hL0
    linarith
  have h40 : 0 ≤ t * Lh h + h * Lh h ^ 2 := by positivity
  have h5 : (c₁ + 1) * (h * Lh h) ≤ (c₁ + 1) * h := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_right hh.le hL
  calc ‖F22 μ h ν s r‖ ≤ C₁ * (‖hessM (Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0) 0 0 0‖
        + (t * Lh h + h * Lh h ^ 2)) * (t * Lh h + h * Lh h ^ 2) := h1
    _ ≤ C₁ * (C₂ * (c₁ * h) + (c₁ + 1) * h) * ((c₁ + 1) * (h * Lh h)) := by
        have h6 := h4.trans h5
        gcongr
    _ = C₁ * (C₂ * c₁ + (c₁ + 1)) * (c₁ + 1) * h ^ 2 * Lh h := by ring

/-! ## Proposition 2.2 -/

/-- **The conclusion of Proposition 2.2 in the range `|s|, |r| = o(h)`**: for `ν₀ > 0` and `ε > 0`
there are `h₀, δ > 0` such that for `0 < h < h₀`, `|ν| ≤ ν₀ h` and complex `s ≠ 0`, `r` with
`|s|, |r| ≤ δh`, `|r| ≥ e^{-2a/h}`, `|F - 8 G s r L_h| ≤ ε |s| |r| L_h`. -/
def Prop22ConclO (F : ℝ → ℝ → ℂ → ℂ → ℂ) (G : ℂ) : Prop :=
  ∀ ν₀ : ℝ, 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ δ : ℝ, 0 < h₀ ∧ 0 < δ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℂ, s ≠ 0 →
      ‖s‖ ≤ δ * h → ‖r‖ ≤ δ * h → Real.exp (-(2 * aSing / h)) ≤ ‖r‖ →
        ‖F h ν s r - 8 * G * s * r * Lh h‖ ≤ ε * ‖s‖ * ‖r‖ * Lh h

/-- **Formula (10.10) from Proposition 2.2 in a smaller range.** Let `F` be analytic for
`|s|, |r| ≤ ρ`, `F(0, r) = 0` and `|F - A s r| ≤ e |s| |r|` for `0 < |s| ≤ ρ'`, `|r| = ρ'`, where
`0 < ρ' ≤ ρ`. Then `|∂_r ∂_s F(0, 0) - A| ≤ e`. -/
theorem mixed_coeff_of_concl {F : ℂ → ℂ → ℂ} {A : ℂ} {ρ ρ' e : ℝ} (hρ' : 0 < ρ') (hρρ : ρ' ≤ ρ)
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F p.1 p.2) (closedBall 0 ρ ×ˢ closedBall 0 ρ))
    (h0 : ∀ r : ℂ, ‖r‖ ≤ ρ → F 0 r = 0)
    (hb : ∀ s r : ℂ, s ≠ 0 → ‖s‖ ≤ ρ' → ‖r‖ = ρ' → ‖F s r - A * s * r‖ ≤ e * ‖s‖ * ‖r‖) :
    ‖deriv (fun r => deriv (fun s => F s r) 0) 0 - A‖ ≤ e := by
  have hρ : 0 < ρ := lt_of_lt_of_le hρ' hρρ
  obtain ⟨b, hbd⟩ : ∃ b : ℂ → ℂ, b = fun r => deriv (fun s => F s r) 0 := ⟨_, rfl⟩
  have hbdiff : DifferentiableOn ℂ b (closedBall 0 ρ) := by
    rw [hbd]
    exact bidisc_dsF_differentiableOn hρ.le hF
  -- `|b(r) - A r| ≤ e |r|` on the circle
  have hcirc : ∀ r ∈ sphere (0 : ℂ) ρ', ‖b r - A * r‖ ≤ e * ρ' := by
    intro r hr
    have hrn : ‖r‖ = ρ' := mem_sphere_zero_iff_norm.mp hr
    have hrρ : ‖r‖ ≤ ρ := hrn.le.trans hρρ
    have hd : HasDerivAt (fun s => F s r) (b r) 0 := by
      rw [hbd]
      exact ((bidisc_slice_s hF hrρ).differentiableAt (closedBall_mem_nhds 0 hρ)).hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hlim : Tendsto (fun s => ‖slope (fun s => F s r) 0 s - A * r‖) (𝓝[≠] 0)
        (𝓝 ‖b r - A * r‖) := (hsl.sub_const _).norm
    refine le_of_tendsto hlim ?_
    have hev : ∀ᶠ s : ℂ in 𝓝[≠] 0, ‖s‖ ≤ ρ' := by
      have : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ ≤ ρ' := by
        filter_upwards [closedBall_mem_nhds (0 : ℂ) hρ'] with s hs
        exact mem_closedBall_zero_iff.mp hs
      exact this.filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hs0
    have hs0' : s ≠ 0 := hs0
    have h1 := hb s r hs0' hs hrn
    have h2 : slope (fun s => F s r) 0 s - A * r = (F s r - A * s * r) / s := by
      rw [slope_def_field, h0 r hrρ, sub_zero, sub_zero]
      field_simp
    rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.mpr hs0'), ← hrn]
    refine h1.trans (le_of_eq ?_)
    ring
  have hdc : DiffContOnCl ℂ (fun r => b r - A * r) (ball 0 ρ') :=
    ((hbdiff.sub (differentiableOn_id.const_mul A)).mono
      (closedBall_subset_closedBall hρρ)).diffContOnCl_ball subset_rfl
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le hρ' hdc hcirc
  have hb0 : DifferentiableAt ℂ b 0 := hbdiff.differentiableAt (closedBall_mem_nhds 0 hρ)
  have h2 : deriv (fun r => b r - A * r) 0 = deriv b 0 - A := by
    have h3 := hb0.hasDerivAt.sub ((hasDerivAt_id' (0 : ℂ)).const_mul A)
    rw [mul_one] at h3
    exact h3.deriv
  rw [h2, mul_div_assoc, div_self hρ'.ne', mul_one] at h1
  rw [hbd] at h1
  exact h1

/-- **Proposition 2.2 for `s, r = o(h)` from the bounds on `|s| + |r| ≤ c₁h`**: `F` is analytic
there, `F(0, r) = 0`, `|F| ≤ C h² L_h`, `|F(s, 0)| ≤ C h^{-2} e^{-4a/h}`, and the conclusion of
Proposition 2.2 holds in the smaller range `|s|, |r| ≤ h⁸`. -/
theorem prop_2_2_of_bidisc {F : ℝ → ℝ → ℂ → ℂ → ℂ} {G : ℂ}
    (hstep : ∀ ν₀ : ℝ, 0 < ν₀ → ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F h ν p.1 p.2) {p | ‖p.1‖ + ‖p.2‖ ≤ c₁ * h} ∧
        (∀ r : ℂ, ‖r‖ ≤ c₁ * h → F h ν 0 r = 0) ∧
        (∀ s r : ℂ, ‖s‖ + ‖r‖ ≤ c₁ * h → ‖F h ν s r‖ ≤ C * h ^ 2 * Lh h) ∧
        (∀ s : ℂ, ‖s‖ ≤ c₁ * h → ‖F h ν s 0‖ ≤ C / h ^ 2 * Real.exp (-(4 * aSing / h))))
    (hP : Prop22Concl F G 2) : Prop22ConclO F G := by
  intro ν₀ hν₀ ε hε
  obtain ⟨c₁, C, h₁, hc₁, hh₁, hb⟩ := hstep ν₀ hν₀
  obtain ⟨h₂, hh₂, hp⟩ := hP ν₀ hν₀ (ε / 3) (by positivity)
  obtain ⟨C', hC'⟩ : ∃ x : ℝ, x = |C| + 1 := ⟨_, rfl⟩
  have hC'pos : 0 < C' := by rw [hC']; positivity
  have hCC' : C ≤ C' := by
    have := le_abs_self C
    linarith
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold (((eventually_mul_le 1 one_pos).and
    (eventually_mul_le 1 (by positivity : 0 < c₁ / 2))).and
      ((eventually_mul_le (12 * C' / c₁) (by positivity : 0 < ε / 3)).and
        (eventually_mul_le 709 one_pos)))
  refine ⟨min (min h₁ h₂) h₃, min (c₁ / 4) (ε * c₁ ^ 3 / (384 * C')), by positivity,
    by positivity, fun h hh hlt ν hν s r hs0 hs hr hr0 => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlt
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hsm h hh l3
  obtain ⟨hA, h0, hB, hB4⟩ := hb h hh l1 ν hν
  have hp' := hp h hh l2 ν hν
  have hL := Lh_pos hh
  have hh1 : h ≤ 1 := by linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hrn : 0 < ‖r‖ := lt_of_lt_of_le (Real.exp_pos _) hr0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c₁ * h / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hsub : closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ
      ⊆ {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ ≤ c₁ * h} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_closedBall_zero_iff] at hx hy
    change ‖x‖ + ‖y‖ ≤ c₁ * h
    linarith
  have h0ρ : ∀ r : ℂ, ‖r‖ ≤ ρ → F h ν 0 r = 0 := fun r hr => h0 r (by linarith)
  -- the coefficient of `sr`
  obtain ⟨c11, hc11⟩ : ∃ c, c = deriv (fun r => deriv (fun s => F h ν s r) 0) 0 := ⟨_, rfl⟩
  have hc : ‖c11 - 8 * G * Lh h‖ ≤ ε / 3 * Lh h := by
    have h8 : h ^ 8 ≤ ρ := by
      have h9 : h ^ 7 ≤ h := by
        calc h ^ 7 = h ^ 6 * h := by ring
          _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le hh1
          _ = h := one_mul h
      calc h ^ 8 = h * h ^ 7 := by ring
        _ ≤ h * (c₁ / 2) := by gcongr; linarith
        _ = ρ := by rw [hρ]; ring
    have hexp : Real.exp (-(2 * aSing / h)) ≤ h ^ 8 := by
      have h9 := exp_neg_le_factorial_div (x := 2 * aSing / h)
        (by have := aSing_pos; positivity) 9
      refine h9.trans ?_
      have h10 : (2 / h) ^ 9 ≤ (2 * aSing / h) ^ 9 := by
        gcongr
        linarith [one_le_aSing]
      calc ((9 : ℕ).factorial : ℝ) / (2 * aSing / h) ^ 9
          ≤ ((9 : ℕ).factorial : ℝ) / (2 / h) ^ 9 := by gcongr
        _ = (362880 / 512 * h) * h ^ 8 := by
            have h11 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
            rw [h11, div_pow]
            field_simp
            norm_num
        _ ≤ 1 * h ^ 8 := by gcongr; linarith
        _ = h ^ 8 := one_mul _
    rw [hc11]
    refine mixed_coeff_of_concl (by positivity : (0 : ℝ) < h ^ 8) h8 (hA.mono hsub) h0ρ
      fun s' r' hs' h1 h2 => ?_
    have h3 := hp' s' r' hs' h1 h2.le (by rw [h2]; exact hexp)
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · congr 1
      ring
    · ring
  -- the remainder
  have hs1 : ‖s‖ ≤ c₁ / 4 * h := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hr1 : ‖r‖ ≤ c₁ / 4 * h := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hs2 : ‖s‖ ≤ ε * c₁ ^ 3 / (384 * C') * h :=
    hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
  have hr2 : ‖r‖ ≤ ε * c₁ ^ 3 / (384 * C') * h :=
    hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
  have hrem := bidisc_remainder hρ0 (hA.mono hsub)
    (fun s' r' hs' hr' => hB s' r' (by linarith)) h0ρ (by rw [hρ]; linarith : ‖s‖ ≤ ρ / 2)
    (by rw [hρ]; linarith : ‖r‖ ≤ ρ / 2)
  rw [← hc11] at hrem
  have b1 : ‖F h ν s r - F h ν s 0 - c11 * s * r‖ ≤ ε / 3 * (‖s‖ * ‖r‖ * Lh h) := by
    refine hrem.trans ?_
    calc 8 * (C * h ^ 2 * Lh h) / ρ ^ 3 * ‖s‖ * ‖r‖ * (‖s‖ + ‖r‖)
        ≤ 8 * (C' * h ^ 2 * Lh h) / ρ ^ 3 * ‖s‖ * ‖r‖
          * (2 * (ε * c₁ ^ 3 / (384 * C') * h)) := by
          gcongr
          linarith
      _ = ε / 3 * (‖s‖ * ‖r‖ * Lh h) := by
          rw [hρ]
          field_simp
          ring
  -- the value at `r = 0`
  have b2 : ‖F h ν s 0‖ ≤ ε / 3 * (‖s‖ * ‖r‖ * Lh h) := by
    have hd : DifferentiableOn ℂ (fun s' => F h ν s' 0) (ball 0 (c₁ * h)) := by
      intro x hx
      have hmem : ((x, 0) : ℂ × ℂ) ∈ {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ ≤ c₁ * h} := by
        change ‖x‖ + ‖(0 : ℂ)‖ ≤ c₁ * h
        rw [norm_zero, add_zero]
        exact (mem_ball_zero_iff.mp hx).le
      have hcomp : AnalyticAt ℂ (fun s' : ℂ => ((s', 0) : ℂ × ℂ)) x :=
        analyticAt_id.prod analyticAt_const
      exact ((hA _ hmem).comp_of_eq hcomp rfl).differentiableAt.differentiableWithinAt
    have h00 : F h ν 0 0 = 0 := h0 0 (by rw [norm_zero]; positivity)
    have hS := norm_le_of_zero_bounded (f := fun s' => F h ν s' 0) (by positivity : 0 < c₁ * h) hd
      hB4 h00 (by linarith [mul_pos hc₁ hh] : ‖s‖ ≤ c₁ * h)
    refine hS.trans ?_
    obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(aSing / h)) := ⟨_, rfl⟩
    have hX0 : 0 < X := hX ▸ Real.exp_pos _
    have e2 : Real.exp (-(2 * aSing / h)) = X ^ 2 := by
      rw [hX, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have e4 : Real.exp (-(4 * aSing / h)) = X ^ 4 := by
      rw [hX, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have eL : Lh h = X / h := by
      rw [Lh, hX]
      ring
    have hX3 : X ≤ 6 * h ^ 3 := by
      have h9 := exp_neg_le_factorial_div (x := aSing / h) (by have := aSing_pos; positivity) 3
      rw [← hX] at h9
      refine h9.trans ?_
      have h10 : (1 / h) ^ 3 ≤ (aSing / h) ^ 3 := by
        gcongr
        exact one_le_aSing
      calc ((3 : ℕ).factorial : ℝ) / (aSing / h) ^ 3 ≤ ((3 : ℕ).factorial : ℝ) / (1 / h) ^ 3 := by
            gcongr
        _ = 6 * h ^ 3 := by
            norm_num [Nat.factorial]
    rw [e2] at hr0
    rw [e4, eL]
    have h11 : 2 * C' * X / (c₁ * h ^ 2) ≤ ε / 3 := by
      calc 2 * C' * X / (c₁ * h ^ 2) ≤ 2 * C' * (6 * h ^ 3) / (c₁ * h ^ 2) := by gcongr
        _ = 12 * C' / c₁ * h := by field_simp; ring
        _ ≤ ε / 3 := s3
    calc 2 * (C / h ^ 2 * X ^ 4) / (c₁ * h) * ‖s‖ ≤ 2 * (C' / h ^ 2 * X ^ 4) / (c₁ * h) * ‖s‖ := by
          gcongr
      _ = 2 * C' * X / (c₁ * h ^ 2) * (‖s‖ * X ^ 2 * (X / h)) := by field_simp
      _ ≤ ε / 3 * (‖s‖ * ‖r‖ * (X / h)) := by gcongr
  -- assembly
  have hdec : F h ν s r - 8 * G * s * r * Lh h
      = (F h ν s r - F h ν s 0 - c11 * s * r) + F h ν s 0 + (c11 - 8 * G * Lh h) * (s * r) := by
    ring
  rw [hdec]
  refine norm_add₃_le.trans ?_
  have b3 : ‖(c11 - 8 * G * Lh h) * (s * r)‖ ≤ ε / 3 * (‖s‖ * ‖r‖ * Lh h) := by
    rw [norm_mul, norm_mul]
    calc ‖c11 - 8 * G * Lh h‖ * (‖s‖ * ‖r‖) ≤ ε / 3 * Lh h * (‖s‖ * ‖r‖) := by gcongr
      _ = _ := by ring
  have e : ε / 3 * (‖s‖ * ‖r‖ * Lh h) + ε / 3 * (‖s‖ * ‖r‖ * Lh h) + ε / 3 * (‖s‖ * ‖r‖ * Lh h)
      = ε * ‖s‖ * ‖r‖ * Lh h := by ring
  linarith

/-- **Proposition 2.2 for `s, r = o(h)`** (the paper: `|s|, |r| ≤ h^{296}`): for `M = cos 4θ`,
`V = s cos x + r cos θ`, a real `μ`, and `F = det ∂²_α 𝒟(0, 0)`: `F = (8 G(μ) + o(1)) s r L_h`,
`G = G_{cos 4θ, cos θ}`, uniformly in `|ν| ≤ ν₀ h` and in complex `s ≠ 0`, `r` with
`|s|, |r| = o(h)`, `|r| ≥ e^{-2a/h}`. -/
theorem prop_2_2_sharp (μ : ℝ) :
    Prop22ConclO (fun h ν s r => F22 μ h ν s r)
      (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ) := by
  refine prop_2_2_of_bidisc (fun ν₀ hν₀ => ?_) (prop_2_2 μ)
  obtain ⟨c₁, C₁, h₁, hc₁, hC₁, hh₁, hb₁⟩ := F22_half μ ν₀
  obtain ⟨c₂, C₂, h₂, hc₂, hC₂, hh₂, hb₂⟩ := Two.rough_bound_N cos4_meanZero cosX (N := 4)
    (by norm_num) (fun k hk => cos4_coeff hk) (fun k hk => by
      have h1 : k.2 ≠ 0 := fun h => hk (by rw [h]; exact dvd_zero _)
      simp [cosX, h1]) (R₀ := ‖(μ : ℂ)‖) (ν₀ := ν₀) (norm_nonneg _)
  obtain ⟨e, h₃, B, he, hh₃, -, hent⟩ := entries_joint μ
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ c₂ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ c₁ := hc ▸ min_le_left _ _
  have hc2 : c ≤ c₂ := hc ▸ min_le_right _ _
  obtain ⟨h₄, hh₄, hsm⟩ := exists_threshold (eventually_mul_le c (half_pos he))
  refine ⟨c, C₁ + C₂, min (min h₁ h₂) (min h₃ h₄), hc0, by positivity,
    fun h hh hlt ν hν => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  have s1 := hsm h hh l4
  obtain ⟨⟨a11, a12, a22⟩, -, hF⟩ := hent h hh l3 ν
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) e := mem_ball_self he
  have hball : ∀ z : ℂ, ‖z‖ ≤ c * h → z ∈ ball (0 : ℂ) e := fun z hz => by
    rw [mem_ball_zero_iff]
    linarith
  have hL := (Lh_pos hh).le
  refine ⟨fun p hp => ?_, fun r hr => ?_, fun s r hsr => ?_, fun s hs => ?_⟩
  · have hp' : ‖p.1‖ + ‖p.2‖ ≤ c * h := hp
    have hm : p ∈ ball (0 : ℂ) e ×ˢ ball (0 : ℂ) e :=
      ⟨hball _ (by linarith [norm_nonneg p.2]), hball _ (by linarith [norm_nonneg p.1])⟩
    exact ((a11 p hm).mul (a22 p hm)).sub ((a12 p hm).pow 2)
  · exact (F22_deriv_s he a11 a12 a22 (hball r hr)).1
  · refine (hb₁ h hh l1 ν hν s r (hsr.trans (mul_le_mul_of_nonneg_right hc1 hh.le))).trans ?_
    gcongr
    linarith
  · have h1 := hb₂ h hh l2 μ s le_rfl (hs.trans (mul_le_mul_of_nonneg_right hc2 hh.le)) ν hν
    rw [← c22_eq_s] at h1
    have h2 : (hessM (Two.Dsym (Two.TF (c22 μ s 0) (ν, 1 / h)) 0) 0).det = F22 μ h ν s 0 :=
      hF s (hball s hs) 0 h0
    rw [h2] at h1
    push_cast at h1
    refine h1.trans ?_
    gcongr
    linarith

end Separatrix.Dynamics
