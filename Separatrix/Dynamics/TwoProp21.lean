module

public import Separatrix.Dynamics.TwoInputs
public import Separatrix.Dynamics.Formula105Holo
public import Separatrix.Dynamics.Theorems23

/-!
# Proposition 2.1 for the solution with the weak term, given (E2)

The problem with the weak term, Section 10.1. For `F = det ∂²_α 𝒟(0, 0)`, where
`𝒟(0, α) = T(0, α) + T(0, -α)` is built from the solution `T` of the Hamilton–Jacobi equation (6.4)
with the weak term `τf`, the conclusion of Proposition 2.1 holds with `P = 2`.

* `IsLabelFam.mono`; `first_var_entries`: `D'(0) - D_E'(0) = ∂² firstVarO` with the bounds (10.3),
  and `D_E'(0) = diag(4A_f, 0) + O(h)` (formula (10.5)).
* `Gh92_eq_TSol`: `G_h` for every family of label trajectories; `firstVarO_nu_analytic`,
  `firstVarO_nu_zero`: the function `Φ(ν, θ) = firstVarO f W ν h μ (0, θ)` of formula (10.4).
* `formula_10_4_complex`: **formula (10.4)** for `(H_O)₂₂` and complex `z`, `|z| ≤ R₀` (cf. Remark
  10.3); `formula_10_4_TSol`: the case of a real `μ`.
* `section_10_inputs`: the other inputs of Section 10.1, for complex `z`.
* `prop_2_1_TSol`: **Proposition 2.1, given (E2)**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- A family of label trajectories restricted to a smaller set of labels. -/
theorem IsLabelFam.mono {g : TrigPoly} {R₀ σ ϱ₁ tS κ κ' h : ℝ} {W : ℂ × ℂ × ℂ → ℝ → ℂ}
    (hW : IsLabelFam g R₀ σ ϱ₁ tS κ h W) (hκ : κ ≤ κ') (hh : 0 ≤ h) :
    IsLabelFam g R₀ σ ϱ₁ tS κ' h W := by
  have h1 : κ * h ≤ κ' * h := mul_le_mul_of_nonneg_right hκ hh
  exact ⟨fun u hu => hW.1 u ⟨h1.trans hu.1, hu.2⟩, fun t ht => (hW.2 t ht).mono
    (prod_mono (fun u hu => ⟨lt_of_le_of_lt h1 hu.1, hu.2⟩) subset_rfl)⟩

namespace Two

/-! ## The derivative of the matrix at `τ = 0` -/

/-- **The derivative of `D(τ)` at `τ = 0`**: `H - H_E = ∂² firstVarO` with the bounds (10.3), and
`H_E = diag(4A_f, 0) + O(h)` (formula (10.5)); `H_E` is the derivative for the even part `f_E`. -/
theorem first_var_entries {M : TrigPoly} (hM0 : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2)
    {R₀ ν₀ : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 ≤ ν₀) :
    ∃ κ K h₁ : ℝ, 0 < κ ∧ 0 ≤ K ∧ 0 < h₁ ∧ κ * h₁ ≤ aSing ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam M (R₀ + 1) 1 1 3 κ h W ∧
        (∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℂ, ‖ν‖ ≤ 1 / (4 * ((f.deg : ℝ) + 1)) → ∀ θ : ℂ,
          ‖θ‖ ≤ 1 / 100 → ‖firstVarO f W ν h z (0, θ)‖ ≤ K * Lh h) ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
          (deriv (D11 M f h z ν) 0 - deriv (D11 M (evenPart f) h z ν) 0
              = hes11 (firstVarO f W ν h z) ∧
            deriv (D12 M f h z ν) 0 - deriv (D12 M (evenPart f) h z ν) 0
              = hes12 (firstVarO f W ν h z) ∧
            deriv (D22 M f h z ν) 0 - deriv (D22 M (evenPart f) h z ν) 0
              = hes22 (firstVarO f W ν h z)) ∧
          (‖hes11 (firstVarO f W ν h z)‖ ≤ K * Lh h ∧ ‖hes12 (firstVarO f W ν h z)‖ ≤ K * Lh h ∧
            ‖hes22 (firstVarO f W ν h z)‖ ≤ K * Lh h) ∧
          ‖deriv (D11 M (evenPart f) h z ν) 0 - 4 * (f.Af : ℂ)‖ ≤ K * h ∧
          ‖deriv (D12 M (evenPart f) h z ν) 0‖ ≤ K * h ∧
          ‖deriv (D22 M (evenPart f) h z ν) 0‖ ≤ K * h := by
  have hR1 : 0 < R₀ + 1 := by linarith
  have ha := three_half_lt_aSing
  obtain ⟨κ₀, h₉, K₁, hh₉, hκa, hK₁, hO⟩ := formula_10_3_TSol hR1 hM0 hM2 f
  obtain ⟨h₃, K₂, hh₃, hE⟩ := formula_10_5_firstVar_TSol hR₀ hM0 (σ := 1) one_pos (ϱ₁ := 1)
    one_pos (tS := 3) (by norm_num) f (r := 1 / 2) (by norm_num) (by norm_num) hν₀
  obtain ⟨h₄, hh₄, huniq⟩ := label_traj_unique_TSol hR₀ hM0 (σ := 1) one_pos (ϱ₁ := 1) one_pos
    (tS := 3) (by norm_num)
  obtain ⟨e₂, h₅, C, he₂, hh₅, -, hreal⟩ := exists_real_sol hM0 f (R₀ := R₀) hR₀.le
  obtain ⟨e₂', h₆, C', he₂', hh₆, -, hreal'⟩ := exists_real_sol hM0 (evenPart f) (R₀ := R₀) hR₀.le
  obtain ⟨h₇, hh₇, hTS⟩ := dirU_zero_eq_TSol hM0 f hR₀
  obtain ⟨h₈, hh₈, hTS'⟩ := dirU_zero_eq_TSol hM0 (evenPart f) hR₀
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max κ₀ 1 := ⟨_, rfl⟩
  have hκ1 : κ₀ ≤ κ := hκ ▸ le_max_left _ _
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos (hκ ▸ le_max_right _ _)
  obtain ⟨n, hn⟩ : ∃ x : ℝ, x = 1 / (4 * ((f.deg : ℝ) + 1)) := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  obtain ⟨h₂, hh₂, hsm⟩ := exists_threshold ((eventually_mul_le ν₀ hn0).and
    (eventually_mul_le κ (by linarith : (0 : ℝ) < 1)))
  obtain ⟨m, hm⟩ : ∃ x : ℝ, x = min (min (min h₉ h₃) (min h₄ h₅)) (min (min h₆ h₇) (min h₈ h₂)) :=
    ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  refine ⟨κ, max K₁ |K₂|, min m (aSing / κ), hκ0, le_max_of_le_left hK₁, by positivity, ?_, ?_⟩
  · calc κ * min m (aSing / κ) ≤ κ * (aSing / κ) := by gcongr; exact min_le_right _ _
      _ = aSing := by field_simp
  intro h hh hlt'
  have hlt : h < m := hlt'.trans_le (min_le_left _ _)
  rw [hm, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff]
    at hlt
  obtain ⟨⟨⟨l9, l3⟩, l4, l5⟩, ⟨l6, l7⟩, l8, l2⟩ := hlt
  obtain ⟨s1, s2⟩ := hsm h hh l2
  have hL := (Lh_pos hh).le
  have hKL : K₁ * Lh h ≤ max K₁ |K₂| * Lh h := mul_le_mul_of_nonneg_right (le_max_left _ _) hL
  have hKh : K₂ * h ≤ max K₁ |K₂| * h :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hh.le
  obtain ⟨W, hW₀, hW2⟩ := hO h hh l9
  have hW : IsLabelFam M (R₀ + 1) 1 1 3 κ h W := hW₀.mono hκ1 hh.le
  refine ⟨W, hW, fun z hz ν hν θ hθ => ?_, fun z hz ν hν => ?_⟩
  · exact ((hW2 z (by linarith) ν hν).2.1 0 θ (by simp) hθ).trans hKL
  have hνn : ‖(ν : ℂ)‖ ≤ 1 / (4 * ((f.deg : ℝ) + 1)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← hn]
    exact hν.trans s1
  obtain ⟨hOan, -, o1, o2, o3⟩ := hW2 z (by linarith) ν hνn
  have hlab : LabelFacts M h z W := labelFacts_of_family hW (by linarith) (by linarith)
  have h00 : ((0, 0) : ℂ × ℂ) ∈ closedBall (0 : ℂ) (1 / 100) ×ˢ closedBall (0 : ℂ) (1 / 100) :=
    ⟨mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩
  have hOan0 : AnalyticAt ℂ (firstVarO f W ν h z) 0 := hOan _ h00
  -- the even part
  obtain ⟨Uθ, hU1, -, hU3⟩ := hE h hh l3 z hz
  obtain ⟨hEan, e1, e2', e3⟩ := hU3 ν hν
  have hWU : ∀ θ ∈ strip 1, ∀ t ≤ (0 : ℝ), Uθ θ t = W (0, θ, z) t := by
    intro θ hθ
    obtain ⟨u1, u2, u3⟩ := hU1 θ hθ
    obtain ⟨w1, w2, w3, w4⟩ := hlab θ hθ
    exact huniq h hh l4 θ hθ z hz (Uθ θ) (W (0, θ, z)) u1.zero w1 u1.label w2
      (fun t ht => (u3 t ht).trans (by norm_num)) w3 (fun t ht => by linarith [u2 t ht])
      (fun t ht => by linarith [w4 t ht])
  have hneg : ∀ θ ∈ strip 1, -θ ∈ strip 1 := by
    intro θ hθ
    change |(-θ).im| < 1
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have hEeq : firstVarE f ν h Uθ (fun θ => Uθ (-θ))
      =ᶠ[𝓝 0] firstVarE f ν h (fun θ => W (0, θ, z)) fun θ => W (0, -θ, z) := by
    filter_upwards [(isOpen_polyStrip 1).mem_nhds (zero_mem_polyStrip one_pos)] with α hα
    unfold firstVarE
    congr 1
    · refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
      simp only
      rw [hWU α.2 hα.2 t ht]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only
      rw [hWU (-α.2) (hneg α.2 hα.2) (-t) (by linarith [mem_Ioi.mp ht])]
  have hEan0 : AnalyticAt ℂ (firstVarE f ν h Uθ fun θ => Uθ (-θ)) 0 :=
    hEan _ ⟨mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩
  have hEan1 := hEan0.congr hEeq
  obtain ⟨c1, c2, c3⟩ := hes_congr hEan0 hEeq
  obtain ⟨d1, d2, d3⟩ := deriv_entries he₂ (hreal h hh l5 ν) hz hlab (hTS h hh l7 z hz ν) hEan1
    hOan0
  obtain ⟨d1', d2', d3'⟩ := deriv_entries (f := evenPart f) he₂' (hreal' h hh l6 ν) hz hlab
    (hTS' h hh l8 z hz ν) (by rw [firstVarE_evenPart]; exact hEan1)
    (by rw [firstVarO_evenPart]; exact analyticAt_const)
  rw [firstVarE_evenPart, firstVarO_evenPart] at d1' d2' d3'
  have z1 : hes11 (fun _ : ℂ × ℂ => (0 : ℂ)) = 0 := by simp [hes11]
  have z2 : hes12 (fun _ : ℂ × ℂ => (0 : ℂ)) = 0 := by simp [hes12]
  have z3 : hes22 (fun _ : ℂ × ℂ => (0 : ℂ)) = 0 := by simp [hes22]
  rw [z1, add_zero, ← c1] at d1'
  rw [z2, add_zero, ← c2] at d2'
  rw [z3, add_zero, ← c3] at d3'
  rw [← c1] at d1
  rw [← c2] at d2
  rw [← c3] at d3
  have p1 : deriv (D11 M f h z ν) 0 = hes11 (firstVarE f ν h Uθ fun θ => Uθ (-θ))
      + hes11 (firstVarO f W ν h z) := d1
  have p2 : deriv (D12 M f h z ν) 0 = hes12 (firstVarE f ν h Uθ fun θ => Uθ (-θ))
      + hes12 (firstVarO f W ν h z) := d2
  have p3 : deriv (D22 M f h z ν) 0 = hes22 (firstVarE f ν h Uθ fun θ => Uθ (-θ))
      + hes22 (firstVarO f W ν h z) := d3
  have q1 : deriv (D11 M (evenPart f) h z ν) 0
      = hes11 (firstVarE f ν h Uθ fun θ => Uθ (-θ)) := d1'
  have q2 : deriv (D12 M (evenPart f) h z ν) 0
      = hes12 (firstVarE f ν h Uθ fun θ => Uθ (-θ)) := d2'
  have q3 : deriv (D22 M (evenPart f) h z ν) 0
      = hes22 (firstVarE f ν h Uθ fun θ => Uθ (-θ)) := d3'
  rw [p1, p2, p3, q1, q2, q3]
  exact ⟨⟨by ring, by ring, by ring⟩, ⟨o1.trans hKL, o2.trans hKL, o3.trans hKL⟩, e1.trans hKh,
    e2'.trans hKh, e3.trans hKh⟩

/-! ## Formula (10.4) -/

/-- **`G_h = ∂_r 𝒰_h(·, 0)` for every family of label trajectories** (Lemma 9.2, item 2). -/
theorem Gh92_eq_TSol {M p : TrigPoly} (hM0 : M.MeanZero) (hp : p.OddHarmonics) {R : ℝ}
    (hR : 0 < R) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ (κ : ℝ) (W : ℂ × ℂ × ℂ → ℝ → ℂ),
      κ * h < aSing → IsLabelFam M R 1 1 3 κ h W → ∀ z : ℂ, ‖z‖ ≤ R →
        Gh92 M p h z = Gh_fun p W h z := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₁, h₁, Cw, hκ₁, hh₁, hCw, hzr⟩ := exists_zrFacts hM0 (OddHarmonics.meanZero hp)
    (R₀ := R) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 3 + 1) hR one_pos one_pos (by norm_num)
  obtain ⟨κS, h₃, hh₃, hEal⟩ := Eu_along_TSol hR hM0 (σ := 1) one_pos (ϱ₁ := 1) one_pos
    (tS := 3) (by norm_num)
  obtain ⟨κ₂, h₄, C_E, -, hh₄, hCE, hCEh, hsol⟩ :=
    E1_exists hR hM0 one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κ', hκ'⟩ : ∃ x, x = max κS 1 := ⟨_, rfl⟩
  have hκ'S : κS ≤ κ' := hκ' ▸ le_max_left _ _
  have hκ'0 : 0 < κ' := lt_of_lt_of_le one_pos (hκ' ▸ le_max_right _ _)
  refine ⟨min h₁ (min (min h₃ h₄) (aSing / κ')), by positivity, fun h hh hlt κ W hκh hW z hzR => ?_⟩
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₃ : h < h₃ := (hlB.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hlt₄ : h < h₄ := (hlB.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hκ'a : κ' * h < aSing := by
    have h1 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hκ'0] at h1
    linarith
  obtain ⟨hκ₁h, H⟩ := hzr h hh hlt₁
  have h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h := UsetO_subset κ h (zero_mem_UsetO hκh)
  have h0U' : (0 : ℂ) ∈ Uset (1 / 8) κ' h := UsetO_subset κ' h (zero_mem_UsetO hκ'a)
  refine Gh92_eq H hp one_pos hh hCw one_pos (by norm_num) (by positivity) hκ₁h hW h0U hzR
    (fun θ hθ t ht => ?_) (fun u hu θ hθ => ?_)
  · obtain ⟨-, -, -, hre, htb⟩ := hW.1 0 h0U θ hθ z hzR
    refine hEal κ' hκ'S h hh hlt₃ 0 h0U' z hzR (W (0, θ, z)) (fun s hs => ?_) (fun s hs => ?_)
      (θ + t / h) ?_ t ht
    · refine (htb s hs).trans ((min_le_left _ _).trans ?_)
      have h1 : 0 ≤ dltU 0 := by
        have : dltU 0 = aSing := by simp [dltU]
        rw [this]
        exact ha0.le
      linarith [abs_nonneg s]
    · linarith [hre s hs]
    · change |(θ + (t : ℂ) / h).im| < 1
      rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
      exact hθ
  · refine ((hsol h hh hlt₄).bound_loc u hu θ hθ z hzR).trans ?_
    calc C_E * ‖z‖ * h ≤ C_E * R * h₄ := by gcongr
      _ ≤ 1 / 10 := hCEh

/-- **`Φ(ν, θ) = firstVarO f W ν h z (0, θ)` is jointly analytic in `(ν, θ)`**. -/
theorem firstVarO_nu_analytic {g : TrigPoly} {R₀ κ h : ℝ} {W : ℂ × ℂ × ℂ → ℝ → ℂ}
    (hW : IsLabelFam g R₀ 1 1 3 κ h W) (hκ0 : 0 < κ * h) (hκa : κ * h < aSing) {z : ℂ}
    (hz : ‖z‖ < R₀) (f : TrigPoly2) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => firstVarO f W q.1 h z (0, q.2))
      (closedBall 0 (1 / (8 * ((f.deg : ℝ) + 1))) ×ˢ closedBall 0 (1 / 100)) := by
  intro q hq
  have hn0 : (0 : ℝ) ≤ f.deg := Nat.cast_nonneg _
  unfold firstVarO
  refine Finset.analyticAt_fun_sum _ fun j hj => Finset.analyticAt_fun_sum _ fun ℓ _ =>
    analyticAt_const.mul ?_
  have hjb : |(j : ℝ)| ≤ f.deg := by
    rw [Finset.mem_Icc] at hj
    rw [abs_le]
    exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  have hjν : |(j : ℝ)| * (1 / (4 * ((f.deg : ℝ) + 1))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h0U := zero_mem_UsetO hκa
  have hmem : ((q.1, q.2, z) : ℂ × ℂ × ℂ)
      ∈ ball (0 : ℂ) (1 / (4 * ((f.deg : ℝ) + 1))) ×ˢ (strip 1 ×ˢ ball (0 : ℂ) R₀) := by
    refine ⟨?_, ?_, mem_ball_zero_iff.mpr hz⟩
    · have h1 : ‖q.1‖ ≤ 1 / (8 * ((f.deg : ℝ) + 1)) := by simpa using hq.1
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_lt h1 ?_
      apply one_div_lt_one_div_of_lt <;> linarith
    · have h1 : ‖q.2‖ ≤ 1 / 100 := by simpa using hq.2
      change |q.2.im| < 1
      exact lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h1) (by norm_num)
  have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ => ((q.1, q.2, z) : ℂ × ℂ × ℂ)) q :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have h1 := Pu_fun_analytic_nu one_pos (by norm_num) j ℓ hjν hκ0 hW (u := 0) (x := 0) h0U
    (by simp)
  have h2 := Ps_fun_analytic_nu one_pos (by norm_num) j ℓ hjν hκ0 hW (u := 0) (x := 0) h0U
    (by simp)
  exact (AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => Pu_fun W j ℓ q.1 h q.2.2 (0, 0, q.2.1))
      (f := fun q : ℂ × ℂ => ((q.1, q.2, z) : ℂ × ℂ × ℂ)) (x := q) (h1 _ hmem) hlin).sub
    (AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => Ps_fun W j ℓ q.1 h q.2.2 (0, 0, q.2.1))
      (f := fun q : ℂ × ℂ => ((q.1, q.2, z) : ℂ × ℂ × ℂ)) (x := q) (h2 _ hmem) hlin)

/-- **For `ν = 0` and `x = 0` the odd part is `R_{p_f}(0, θ; z)`**, `p_f` of (1.6). -/
theorem firstVarO_nu_zero (f : TrigPoly2) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (h : ℝ) (z θ : ℂ) :
    firstVarO f W 0 h z (0, θ) = Rp_fun f.pf W h (z, θ) := by
  have hP : ∀ j ℓ : ℤ, Pu_fun W j ℓ 0 h z (0, 0, θ) = Pu_fun W 0 ℓ 0 h z (0, 0, θ) := by
    intro j ℓ
    unfold Pu_fun
    simp
  have hS : ∀ j ℓ : ℤ, Ps_fun W j ℓ 0 h z (0, 0, θ) = Ps_fun W 0 ℓ 0 h z (0, 0, θ) := by
    intro j ℓ
    unfold Ps_fun
    simp
  unfold firstVarO Rp_fun
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.mem_filter] at hℓ
  have h1 : f.pf.coeff ℓ = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) := by
    change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0) = _
    rw [ite_eq_left (Int.odd_iff.mp hℓ.2)]
  rw [h1]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hP j, hS j]

theorem pf_oddHarmonics (f : TrigPoly2) : f.pf.OddHarmonics := by
  intro ℓ hℓ
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0) = 0
  rw [ite_eq_right]
  have := Int.even_iff.mp hℓ
  omega

/-- **Formula (10.4) for complex `z`**: if `G_h → G` locally uniformly (Lemma 9.2, item 3), then
`(H_O)₂₂ = -2 L_h (G(z) + o(1))` uniformly in complex `z`, `|z| ≤ R₀`, and `|ν| ≤ ν₀ h`. -/
theorem formula_10_4_complex {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    {G : ℂ → ℂ}
    (hconv : ∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (Gh92 M f.pf) G (𝓝[>] 0) (ball 0 R))
    {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖(deriv (D22 M f h z ν) 0 - deriv (D22 M (evenPart f) h z ν) 0) - (-2 * G z) * Lh h‖
        ≤ ε * Lh h := by
  have hp := pf_oddHarmonics f
  have hn0 : (0 : ℝ) ≤ f.deg := Nat.cast_nonneg _
  obtain ⟨κ, K, h₁, hκ, hK, hh₁, hκa, hmain⟩ := first_var_entries hM0 (periodN_two hM) f hR₀ hν₀.le
  obtain ⟨h₂, hh₂, hGh⟩ := Gh92_eq_TSol hM0 hp (R := R₀ + 1) (by linarith)
  -- the uniform convergence on `|z| ≤ R₀`
  have hu : TendstoUniformlyOn (Gh92 M f.pf) G (𝓝[>] 0) (closedBall 0 R₀) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      (hconv (R₀ + 1) (by linarith)) _ (closedBall_subset_ball (by linarith))
      (isCompact_closedBall 0 R₀)
  obtain ⟨n, hn⟩ : ∃ x : ℝ, x = 1 / (8 * ((f.deg : ℝ) + 1)) := ⟨_, rfl⟩
  have hn1 : 0 < n := by rw [hn]; positivity
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold (((Metric.tendstoUniformlyOn_iff.mp hu) (ε / 4)
    (by positivity)).and ((eventually_mul_le ν₀ (by positivity : 0 < n / 2)).and
      (eventually_mul_le (4 * K / ((1 / 100) ^ 2 * n) * ν₀) (by positivity : 0 < ε / 2))))
  refine ⟨min h₁ (min h₂ h₃), by positivity, fun h hh hlt z hzn ν hν => ?_⟩
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  obtain ⟨g1, g2, g3⟩ := hsm h hh (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hL := Lh_pos hh
  have hκh : κ * h < aSing := lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt₁ hκ) hκa
  obtain ⟨W, hW, hb, he⟩ := hmain h hh hlt₁
  obtain ⟨⟨-, -, e3⟩, -⟩ := he z hzn ν hν
  have hG1 := hGh h hh (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) κ W hκh hW z
    (by linarith)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ × ℂ → ℂ, Φ = fun q => firstVarO f W q.1 h z (0, q.2) := ⟨_, rfl⟩
  have hΦan : AnalyticOnNhd ℂ Φ (closedBall 0 n ×ˢ closedBall 0 (1 / 100)) := by
    rw [hΦ, hn]
    exact firstVarO_nu_analytic hW (mul_pos hκ hh) hκh (by linarith) f
  have hΦb : ∀ ν' θ : ℂ, ‖ν'‖ ≤ n → ‖θ‖ ≤ 1 / 100 → ‖Φ (ν', θ)‖ ≤ K * Lh h := by
    intro ν' θ hν' hθ
    rw [hΦ]
    refine hb z hzn ν' (hν'.trans ?_) θ hθ
    rw [hn]
    apply one_div_le_one_div_of_le <;> linarith
  have hνn : ‖(ν : ℂ)‖ ≤ ν₀ * h := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hν
  have h1 := norm_d2_snd_sub_le hn1 (by norm_num) hΦan hΦb (ν := (ν : ℂ)) (by linarith)
  -- the value at `ν = 0`
  have h2 : deriv (deriv fun θ => Φ (0, θ)) 0 = -2 * Lh h * Gh92 M f.pf h z := by
    have h3 : (fun θ => Φ (0, θ)) = fun θ => Rp_fun f.pf W h (z, θ) := by
      funext θ
      rw [hΦ]
      exact firstVarO_nu_zero f W h z θ
    have hLc : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [h3, hG1]
    unfold Gh_fun
    field_simp
  have h4 : hes22 (firstVarO f W ν h z) = deriv (deriv fun θ => Φ (ν, θ)) 0 := by
    rw [hΦ]
    rfl
  have h5 : ‖Gh92 M f.pf h z - G z‖ ≤ ε / 4 := by
    have := g1 z (mem_closedBall_zero_iff.mpr hzn)
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  rw [e3, h4]
  have e : deriv (deriv fun θ => Φ (ν, θ)) 0 - -2 * G z * (Lh h : ℂ)
      = (deriv (deriv fun θ => Φ (ν, θ)) 0 - deriv (deriv fun θ => Φ (0, θ)) 0)
        - 2 * (Lh h : ℂ) * (Gh92 M f.pf h z - G z) := by
    rw [h2]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h6 : ‖2 * (Lh h : ℂ) * (Gh92 M f.pf h z - G z)‖ ≤ ε / 2 * Lh h := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
    nlinarith
  have h7 : 4 * (K * Lh h) / ((1 / 100) ^ 2 * n) * ‖(ν : ℂ)‖ ≤ ε / 2 * Lh h := by
    calc 4 * (K * Lh h) / ((1 / 100) ^ 2 * n) * ‖(ν : ℂ)‖
        ≤ 4 * (K * Lh h) / ((1 / 100) ^ 2 * n) * (ν₀ * h) := by gcongr
      _ = 4 * K / ((1 / 100) ^ 2 * n) * ν₀ * h * Lh h := by ring
      _ ≤ ε / 2 * Lh h := by gcongr
  calc _ ≤ ε / 2 * Lh h + ε / 2 * Lh h := add_le_add (h1.trans h7) h6
    _ = ε * Lh h := by ring

/-- **Formula (10.4)**, given (E2): `(H_O)₂₂ = -2 L_h (G_{M, p_f}(μ) + o(1))` uniformly in
`μ ∈ [-R₀, R₀]`, `|ν| ≤ ν₀ h`. -/
theorem formula_10_4_TSol (hE2 : E2Statement) {M : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (f : TrigPoly2) {R₀ ν₀ ε : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖(deriv (D22 M f h μ ν) 0 - deriv (D22 M (evenPart f) h μ ν) 0)
        - (-2 * (Gfun M f.pf μ : ℂ)) * Lh h‖ ≤ ε * Lh h := by
  obtain ⟨G, -, -, hreal, -, hconv⟩ := theorem_4_item_1_TSol hE2 hM0 hM (pf_oddHarmonics f)
  obtain ⟨h₀, hh₀, H⟩ := formula_10_4_complex hM0 hM f hconv hR₀ hν₀ hε
  refine ⟨h₀, hh₀, fun h hh hlt μ hμ ν hν => ?_⟩
  rw [(hreal μ).2]
  exact H h hh hlt μ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) ν hν

/-! ## Proposition 2.1 -/

/-- The derivatives of the entry `D₁₁` at `τ = 0` are bounded uniformly in `h`. -/
theorem entries_deriv_bound {M : TrigPoly} {f : TrigPoly2} {R₀ e₂ C h ν : ℝ} (he₂ : 0 < e₂)
    (H : RealFacts M f R₀ e₂ C h ν) {z : ℂ} (hz : ‖z‖ ≤ R₀) :
    ‖deriv (D11 M f h z ν) 0‖ ≤ 128 * C / e₂ ∧
      ‖iteratedDeriv 2 (D11 M f h z ν) 0 / 2‖ ≤ 256 * C / e₂ ^ 2 := by
  obtain ⟨h11, -, -, hb⟩ := entries_tau H hz
  have hr : 0 < e₂ / 2 := by positivity
  have hd : DiffContOnCl ℂ (D11 M f h z ν) (ball 0 (e₂ / 2)) :=
    h11.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have hs : ∀ τ ∈ sphere (0 : ℂ) (e₂ / 2), ‖D11 M f h z ν τ‖ ≤ 64 * C := fun τ hτ =>
    (hb τ (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hτ]; linarith)).1
  refine ⟨(norm_deriv_le_of_forall_mem_sphere_norm_le hr hd hs).trans (le_of_eq ?_), ?_⟩
  · field_simp
    ring
  · rw [iteratedDeriv_two_eq, norm_div, Complex.norm_ofNat]
    have h1 := norm_deriv_deriv_le hr hd hs
    calc _ ≤ 2 * (64 * C) / (e₂ / 2) ^ 2 / 2 := by gcongr
      _ = 256 * C / e₂ ^ 2 := by
          field_simp
          ring

/-- `det D(τ)` through the entries. -/
theorem det_entries {M : TrigPoly} {f : TrigPoly2} {R₀ e₂ C h ν : ℝ}
    (H : RealFacts M f R₀ e₂ C h ν) {z τ : ℂ} (hz : ‖z‖ ≤ R₀) (hτ : τ ∈ ball (0 : ℂ) e₂) :
    (hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det
      = D11 M f h z ν τ * D22 M f h z ν τ - D12 M f h z ν τ ^ 2 := by
  obtain ⟨S, S', -, -, hone, -⟩ := H
  refine det_hessM_eq (Dsym_analyticAt (hone z τ hz (mem_ball_zero_iff.mp hτ).le).2.1
    zero_mem_Dreal (by rw [neg_zero]; exact zero_mem_Dreal) 0 (zero_mem_polyStrip one_pos))

/-- **The bound of `det H_E`** (Step 4 of Section 10.1): `|det H_E| ≤ C h^{-6} e^{-2a/h}`. -/
theorem detHE_bound {M : TrigPoly} (hM0 : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2)
    {R₀ ν₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ,
      |ν| ≤ ν₀ * h →
        ‖deriv (D11 M (evenPart f) h z ν) 0 * deriv (D22 M (evenPart f) h z ν) 0
          - deriv (D12 M (evenPart f) h z ν) 0 ^ 2‖
            ≤ C / h ^ (2 * 2 + 2) * Real.exp (-(2 * aSing / h)) := by
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, hC₀, hreal⟩ := exists_real_sol hM0 (evenPart f) (R₀ := R₀) hR₀.le
  obtain ⟨C₁, h₁, hC₁, hh₁, hdet⟩ := det_bound_N hM0 (evenPart f) (N := 2) two_pos
    (fun k hk => hM2 k hk) (fun k hk => evenPart_coeff f k hk) (R₀ := R₀) (ν₀ := ν₀) (A := 1)
    hR₀.le zero_le_one
  obtain ⟨C₂, h₃, hC₂, hh₃, hd0⟩ := hes22_zero hM0 hM2 (evenPart f) hR₀
  obtain ⟨h₄, hh₄, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le 2 he₂))
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = C₁ + C₂ + 256 * C₀ / e₂ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ 256 * C₀ / e₂ ^ 2 := by positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C + C ^ 2, min (min h₁ h₂) (min h₃ h₄), by positivity, by positivity,
    fun h hh hlt z hz ν hν => ?_⟩
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  obtain ⟨s1, s2⟩ := hsm h hh (hlB.trans_le (min_le_right _ _))
  have hh1 : h ≤ 1 := by linarith
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hsub : closedBall (0 : ℂ) (h ^ 2) ⊆ ball 0 e₂ := closedBall_subset_ball (by linarith)
  have H : RealFacts M (evenPart f) R₀ e₂ C₀ h ν := hreal h hh (hlA.trans_le (min_le_right _ _)) ν
  obtain ⟨d11, d12, d22, -⟩ := entries_tau H hz
  obtain ⟨z11, z12⟩ := entries_zero M (evenPart f) h z ν
  have hpos : (0 : ℝ) < h ^ 2 := by positivity
  have hbs := ball_subset_closedBall.trans hsub
  obtain ⟨-, -, hco⟩ := det_coeffs hpos (d11.mono hbs) (d12.mono hbs) (d22.mono hbs) z11 z12
  refine step4_detHE_bound (P := 2) hh hh1 hC0 (((d11.mul d22).sub (d12.pow 2)).diffContOnCl_ball
    hsub) (fun τ hτ => ?_) hco ?_ ?_
  · have hτn : ‖τ‖ = h ^ 2 := mem_sphere_zero_iff_norm.mp hτ
    have h1 := hdet h hh (hlA.trans_le (min_le_left _ _)) z τ hz (by rw [hτn, one_mul]) ν hν
    rw [det_entries H hz (hsub (sphere_subset_closedBall hτ))] at h1
    push_cast at h1
    refine h1.trans ?_
    have : C₁ ≤ C := by rw [hC]; linarith
    gcongr
  · refine (hd0 h hh (hlB.trans_le (min_le_left _ _)) z hz ν).trans ?_
    have : C₂ ≤ C := by rw [hC]; linarith
    gcongr
  · refine (entries_deriv_bound he₂ H hz).2.trans ?_
    rw [hC]
    linarith

/-- **The inputs of Section 10.1 for complex `z`**, `|z| ≤ R₀`: Lemma 7.3 with `N = 1, 2`, formulas
(10.3), (10.5) and the bound of Step 4, in the form used by `prop_2_1_of_section_10`. -/
theorem section_10_inputs {M : TrigPoly} (hM0 : M.MeanZero) (hM2 : M.PeriodN 2) (f : TrigPoly2)
    {R₀ ν₀ : ℝ} (hR₀ : 0 < R₀) (hν₀ : 0 < ν₀) :
    ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      DiffContOnCl ℂ (D11 M f h z ν) (ball 0 (h ^ 2)) ∧
      DiffContOnCl ℂ (D12 M f h z ν) (ball 0 (h ^ 2)) ∧
      DiffContOnCl ℂ (D22 M f h z ν) (ball 0 (h ^ 2)) ∧
      (∀ τ ∈ sphere (0 : ℂ) (h ^ 2), ‖D11 M f h z ν τ * D22 M f h z ν τ - D12 M f h z ν τ ^ 2‖
        ≤ C / h ^ 2 * Real.exp (-(aSing / h))) ∧
      D11 M f h z ν 0 = 0 ∧ D12 M f h z ν 0 = 0 ∧
      ‖D22 M f h z ν 0‖ ≤ C / h * Real.exp (-(2 * aSing / h)) ∧
      ‖deriv (D11 M f h z ν) 0‖ ≤ C ∧ ‖iteratedDeriv 2 (D11 M f h z ν) 0 / 2‖ ≤ C ∧
      ‖deriv (D11 M f h z ν) 0 - deriv (D11 M (evenPart f) h z ν) 0‖ ≤ C * Lh h ∧
      ‖deriv (D12 M f h z ν) 0 - deriv (D12 M (evenPart f) h z ν) 0‖ ≤ C * Lh h ∧
      ‖deriv (D22 M f h z ν) 0 - deriv (D22 M (evenPart f) h z ν) 0‖ ≤ C * Lh h ∧
      ‖deriv (D11 M (evenPart f) h z ν) 0 - 4 * f.Af‖ ≤ C * h ∧
      ‖deriv (D12 M (evenPart f) h z ν) 0‖ ≤ C * h ∧
      ‖deriv (D22 M (evenPart f) h z ν) 0‖ ≤ C * h ∧
      ‖deriv (D11 M (evenPart f) h z ν) 0 * deriv (D22 M (evenPart f) h z ν) 0
        - deriv (D12 M (evenPart f) h z ν) 0 ^ 2‖
          ≤ C / h ^ (2 * 2 + 2) * Real.exp (-(2 * aSing / h)) := by
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, hC₀, hreal⟩ := exists_real_sol hM0 f (R₀ := R₀) hR₀.le
  obtain ⟨C₁, h₁, hC₁, hh₁, hdet⟩ := det_bound_N hM0 f (N := 1) one_pos
    (fun k hk => absurd (by simp) hk) (fun k hk => absurd (by simp) hk) (R₀ := R₀) (ν₀ := ν₀)
    (A := 1) hR₀.le zero_le_one
  obtain ⟨C₂, h₃, hC₂, hh₃, hd0⟩ := hes22_zero hM0 hM2 f hR₀
  obtain ⟨C₃, h₅, hC₃, hh₅, hE⟩ := detHE_bound hM0 hM2 f (ν₀ := ν₀) hR₀
  obtain ⟨κ, K, h₆, -, hK, hh₆, -, hmain⟩ := first_var_entries hM0 hM2 f hR₀ hν₀.le
  obtain ⟨h₄, hh₄, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le 2 he₂))
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = C₁ + C₂ + C₃ + K + 128 * C₀ / e₂ + 256 * C₀ / e₂ ^ 2 := ⟨_, rfl⟩
  have hK1 : 0 ≤ 128 * C₀ / e₂ := by positivity
  have hK2 : 0 ≤ 256 * C₀ / e₂ ^ 2 := by positivity
  have c1 : C₁ ≤ C := by rw [hC]; linarith
  have c2 : C₂ ≤ C := by rw [hC]; linarith
  have c3 : C₃ ≤ C := by rw [hC]; linarith
  have c4 : K ≤ C := by rw [hC]; linarith
  have c5 : 128 * C₀ / e₂ ≤ C := by rw [hC]; linarith
  have c6 : 256 * C₀ / e₂ ^ 2 ≤ C := by rw [hC]; linarith
  refine ⟨C, min (min h₁ h₂) (min (min h₃ h₄) (min h₅ h₆)), by positivity,
    fun h hh hlt z hz ν hν => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ := hlt
  obtain ⟨s1, s2⟩ := hsm h hh l4
  have hh1 : h ≤ 1 := by linarith
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hL := (Lh_pos hh).le
  have hsub : closedBall (0 : ℂ) (h ^ 2) ⊆ ball 0 e₂ := closedBall_subset_ball (by linarith)
  have H : RealFacts M f R₀ e₂ C₀ h ν := hreal h hh l2 ν
  obtain ⟨d11, d12, d22, -⟩ := entries_tau H hz
  obtain ⟨z11, z12⟩ := entries_zero M f h z ν
  obtain ⟨b1, b2⟩ := entries_deriv_bound he₂ H hz
  obtain ⟨W, -, -, hW⟩ := hmain h hh l6
  obtain ⟨⟨e1, e2', e3⟩, ⟨o1, o2, o3⟩, p1, p2, p3⟩ := hW z hz ν hν
  refine ⟨d11.diffContOnCl_ball hsub, d12.diffContOnCl_ball hsub, d22.diffContOnCl_ball hsub,
    fun τ hτ => ?_, z11, z12, ?_, b1.trans c5, b2.trans c6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hτn : ‖τ‖ = h ^ 2 := mem_sphere_zero_iff_norm.mp hτ
    have h1 := hdet h hh l1 z τ hz (by rw [hτn, one_mul]) ν hν
    rw [det_entries H hz (hsub (sphere_subset_closedBall hτ))] at h1
    rw [Nat.cast_one, one_mul] at h1
    refine h1.trans ?_
    gcongr
  · refine (hd0 h hh l3 z hz ν).trans ?_
    gcongr
  · rw [e1]
    exact o1.trans (mul_le_mul_of_nonneg_right c4 hL)
  · rw [e2']
    exact o2.trans (mul_le_mul_of_nonneg_right c4 hL)
  · rw [e3]
    exact o3.trans (mul_le_mul_of_nonneg_right c4 hL)
  · exact p1.trans (mul_le_mul_of_nonneg_right c4 hh.le)
  · exact p2.trans (mul_le_mul_of_nonneg_right c4 hh.le)
  · exact p3.trans (mul_le_mul_of_nonneg_right c4 hh.le)
  · refine (hE h hh l5 z hz ν hν).trans ?_
    gcongr

/-- **Proposition 2.1 for the solution with the weak term, given (E2)**, with `P = 2`: for
`F(h, μ, ν, τ) = D₁₁ D₂₂ - D₁₂² = det ∂²_α 𝒟(0, 0)` and all `R₀, ν₀, ε > 0`, for small `h`,
`|μ| ≤ R₀`, `|ν| ≤ ν₀ h`, `e^{-a/(2h)} ≤ |τ| ≤ h⁸`,
`|F + 8 A_f G_{M, p_f}(μ) τ² L_h| ≤ ε |τ|² L_h`. -/
theorem prop_2_1_TSol (hE2 : E2Statement) {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi)
    (f : TrigPoly2) :
    Prop21Concl (fun h μ ν τ => D11 M f h μ ν τ * D22 M f h μ ν τ - D12 M f h μ ν τ ^ 2)
      f.Af (fun μ => (Gfun M f.pf μ : ℂ)) 2 := by
  have hM2 := periodN_two hM
  refine prop_2_1_of_section_10 (D11 := fun h μ ν τ => D11 M f h μ ν τ)
    (D12 := fun h μ ν τ => D12 M f h μ ν τ) (D22 := fun h μ ν τ => D22 M f h μ ν τ)
    (E11 := fun h μ ν => deriv (D11 M (evenPart f) h μ ν) 0)
    (E12 := fun h μ ν => deriv (D12 M (evenPart f) h μ ν) 0)
    (E22 := fun h μ ν => deriv (D22 M (evenPart f) h μ ν) 0) (fun R₀ ν₀ hR₀ hν₀ => ?_)
    (fun R₀ ν₀ hR₀ hν₀ ε hε => formula_10_4_TSol hE2 hM0 hM f hR₀ hν₀ hε)
  obtain ⟨C, h₁, hh₁, H⟩ := section_10_inputs hM0 hM2 f hR₀ hν₀
  exact ⟨C, h₁, hh₁, fun h hh hlt μ hμ ν hν => H h hh hlt μ
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hμ) ν hν⟩

end Two

end Separatrix.Dynamics
