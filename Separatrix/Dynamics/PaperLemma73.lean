module

public import Separatrix.Dynamics.PaperLemma72
public import Separatrix.Dynamics.Fourier2

/-!
# Lemma 7.3 in the paper's form

Section 7.3.

* `Straightening.Xk_zero_bound`: **item 1, estimate (7.11)**, from formula (7.8) with `S = 0`.
* `Straightening.det_eq`: **item 2**.
* `Straightening.hess_bounds`: **item 3, estimates (7.12)**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

section

variable {ρ a h κ₀ ν AE A0 εE ς η B : ℝ} {E 𝒟 : ℝ → ℂ × ℂ → ℂ} {HB : ℤ → ℝ → ℂ}
  {H1 : ℤ × ℤ → ℝ → ℂ} {W : ℝ → ℂ × ℂ → ℂ} {W₀ : ℝ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}

/-- `X(y, β) = 𝒟(y, 𝔞_y(β))` is holomorphic, periodic and bounded on `𝕋²_{ρ₂}`. -/
theorem Straightening.X_props (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞)
    (hς : 0 < ς) {S : ℝ → ℂ × ℂ → ℂ} (T : SolTr ρ (a - κ₀ * h) ν h E 𝒟 S)
    (hB : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟 y α‖ ≤ B) {y : ℝ}
    (hy : y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h)) :
    DifferentiableOn ℂ (fun β => 𝒟 y (𝔞 y β)) (polyStrip (ρ - 3 * ς)) ∧
      (∀ β ∈ polyStrip (ρ - 3 * ς), ∀ m, 𝒟 y (𝔞 y (β + angShift m)) = 𝒟 y (𝔞 y β)) ∧
      ∀ β ∈ polyStrip (ρ - 3 * ς), ‖𝒟 y (𝔞 y β)‖ ≤ B := by
  have hyI := Ioo_subset_Icc_self hy
  have h1 : ∀ α ∈ polyStrip (ρ - ς), α ∈ polyStrip ρ := fun α hα =>
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  refine ⟨(T.holo y hy).comp (H.a_analytic y hyI).differentiableOn fun β hβ =>
    h1 _ (H.a_inverse y hyI β hβ).1, fun β hβ m => ?_, fun β hβ =>
      hB y hy _ (H.a_inverse y hyI β hβ).1⟩
  rw [H.a_periodic y hyI β hβ m, T.periodic y hy _ (h1 _ (H.a_inverse y hyI β hβ).1) m]

/-- **Lemma 7.3, item 1**: `|X_k(0)| ≤ B e^{-ρ₂|k|} exp[-|λ_k| (y_* - h)]`, `y_* = a - κ₀h`, if
`|𝒟| ≤ B` and `|W₀| ≤ h` on the segment and `S = 0`. -/
theorem Straightening.Xk_zero_bound
    (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞) (hς : 0 < ς) (hςρ : 3 * ς < ρ)
    (hyS : 0 < a - κ₀ * h) (T : SolTr ρ (a - κ₀ * h) ν h E 𝒟 fun _ _ => 0)
    (hB : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟 y α‖ ≤ B)
    (hW : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖W₀ y‖ ≤ h) (k : ℤ × ℤ) :
    ‖cK (fun β => 𝒟 0 (𝔞 0 β)) k‖ ≤ B * Real.exp (-((ρ - 3 * ς) * kabs k))
      * Real.exp (-(|lamK (ν, 1 / h) k| * (a - κ₀ * h - h))) := by
  obtain ⟨yS, hyS'⟩ : ∃ yS, yS = a - κ₀ * h := ⟨_, rfl⟩
  have hX := fun (y : ℝ) (hy : y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h)) => H.X_props hς T hB hy
  have hT := (H.transport 𝒟 _ T k).2
  rw [← hyS'] at hyS hW hX hT ⊢
  -- the bound with the end point `±t`, `0 ≤ t < y_*`
  have key : ∀ t ∈ Ico 0 yS, ‖cK (fun β => 𝒟 0 (𝔞 0 β)) k‖
      ≤ B * Real.exp (-((ρ - 3 * ς) * kabs k)) * Real.exp (-(|lamK (ν, 1 / h) k| * (t - h))) := by
    intro t ht
    obtain ⟨y, hy, hyl⟩ : ∃ y ∈ Ioo (-yS) yS, lamK (ν, 1 / h) k * y
        = |lamK (ν, 1 / h) k| * t := by
      rcases le_total 0 (lamK (ν, 1 / h) k) with h0 | h0
      · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, by rw [abs_of_nonneg h0]⟩
      · exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [abs_of_nonpos h0]; ring⟩
    have h1 := hT y hy
    have h2 : ∀ v : ℝ, cK (fun β => (0 : ℂ) / (1 + E v (𝔞 v β))) k = 0 := by
      intro v
      simp only [zero_div]
      have h3 := cK_const_mul 0 (fun _ => (0 : ℂ)) k
      simpa using h3
    simp only [h2, mul_zero, intervalIntegral.integral_zero, sub_zero] at h1
    obtain ⟨p1, p2, p3⟩ := hX y hy
    exact Xk_bound h1 hyl (hW y (Ioo_subset_Icc_self hy))
      (norm_cK_le_strip (by linarith) p1 p2 p3 k)
  have hlim : Tendsto (fun t : ℝ => B * Real.exp (-((ρ - 3 * ς) * kabs k))
      * Real.exp (-(|lamK (ν, 1 / h) k| * (t - h)))) (𝓝[<] yS)
      (𝓝 (B * Real.exp (-((ρ - 3 * ς) * kabs k))
        * Real.exp (-(|lamK (ν, 1 / h) k| * (yS - h))))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : Continuous fun t : ℝ => B * Real.exp (-((ρ - 3 * ς) * kabs k))
        * Real.exp (-(|lamK (ν, 1 / h) k| * (t - h))) := by fun_prop
    exact hc.tendsto yS
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT hyS] with t ht using key t ht

/-- **Lemma 7.3, item 2**: let `∂_α 𝒟(0, 0) = 0` and `ε₀ = 18 A_E h/a + 4aη ≤ ς/8`, `4ς < ρ`. Then
for `β₀ = 𝔟₀(0)` and `X(0, β) = 𝒟(0, 𝔞₀(β))`: `|β₀| ≤ ε₀`, `‖∂_α 𝔟₀(0) - Id‖ ≤ 4ε₀/ς`,
`∂_β X(0, β₀) = 0` and `det ∂²_α 𝒟(0, 0) = (det ∂_α 𝔟₀(0))² det ∂²_β X(0, β₀)`. -/
theorem Straightening.det_eq
    (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞) (hς : 0 < ς) (hςρ : 4 * ς < ρ)
    (hyS : 0 < a - κ₀ * h) {S : ℝ → ℂ × ℂ → ℂ} (T : SolTr ρ (a - κ₀ * h) ν h E 𝒟 S)
    (hε₀ : 18 * AE * (h / a) + 4 * a * η ≤ ς / 8) (hcrit : fderiv ℂ (𝒟 0) 0 = 0) :
    ‖bMap ν h W W₀ 0 0‖ ≤ 18 * AE * (h / a) + 4 * a * η ∧
      ‖fderiv ℂ (bMap ν h W W₀ 0) 0 - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖
        ≤ 4 * (18 * AE * (h / a) + 4 * a * η) / ς ∧
      fderiv ℂ (fun β => 𝒟 0 (𝔞 0 β)) (bMap ν h W W₀ 0 0) = 0 ∧
      (hessM (𝒟 0) 0).det = (jacM (bMap ν h W W₀ 0) 0).det ^ 2
        * (hessM (fun β => 𝒟 0 (𝔞 0 β)) (bMap ν h W W₀ 0 0)).det := by
  have h0 : (0 : ℝ) ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hyS⟩
  have h0I := Ioo_subset_Icc_self h0
  obtain ⟨g, hg⟩ : ∃ g : ℂ × ℂ → ℂ × ℂ,
      g = fun α => ((ν : ℂ) * (W 0 α - W₀ 0), ((1 / h : ℝ) : ℂ) * (W 0 α - W₀ 0)) := ⟨_, rfl⟩
  have hbg : bMap ν h W W₀ 0 = fun α => α - g α := by
    rw [hg]
    rfl
  have hgb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ 18 * AE * (h / a) + 4 * a * η := by
    intro α hα
    have h1 := H.b_bound 0 h0I α hα
    rw [hbg] at h1
    have h2 : dlt a 0 = a := by simp [dlt]
    simp only [sub_sub_cancel_left, norm_neg] at h1
    rwa [h2] at h1
  have hW := (H.W_analytic 0 h0I).differentiableOn
  have hgd : DifferentiableOn ℂ g (polyStrip ρ) := by
    rw [hg]
    exact ((hW.sub_const _).const_mul _).prodMk ((hW.sub_const _).const_mul _)
  have hl : ∀ α ∈ polyStrip (ρ - ς), α - g α ∈ polyStrip (ρ - 3 * ς) → 𝔞 0 (α - g α) = α := by
    intro α hα hβ
    obtain ⟨h1, h2⟩ := H.a_inverse 0 h0I _ hβ
    refine H.b_inj 0 h0I h1 hα ?_
    rw [h2, hbg]
  have h00 : (0 : ℂ × ℂ) ∈ polyStrip ρ := by
    constructor <;> simp <;> linarith
  obtain ⟨r1, r2, r3, r4⟩ := lemma_7_3_item2 hς hε₀ hςρ
    (fun α₂ h2 => hgd.comp (f := fun w : ℂ => (w, α₂)) (by fun_prop) fun w hw => ⟨hw, h2⟩)
    (fun α₁ h1 => hgd.comp (f := fun w : ℂ => (α₁, w)) (by fun_prop) fun w hw => ⟨h1, hw⟩) hgb hl
    (H.a_analytic 0 h0I)
    (analyticOnNhd_of_differentiableOn (isOpen_polyStrip ρ) (T.holo 0 h0) 0 h00) hcrit
  rw [hbg]
  refine ⟨r3, ?_, r1, r2⟩
  have h1 : DifferentiableAt ℂ g 0 := hgd.differentiableAt ((isOpen_polyStrip ρ).mem_nhds h00)
  rw [fderiv_fun_sub differentiableAt_fun_id h1, fderiv_fun_id, sub_sub_cancel_left, norm_neg]
  exact r4

/-- **`∂_α 𝔟₀ = Id + O(h)`** on the whole strip `𝕋²_{ρ-ς}`, by Cauchy's inequality. -/
theorem Straightening.fderiv_b_sub_id
    (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞) (hς : 0 < ς)
    (hyS : 0 < a - κ₀ * h) {α : ℂ × ℂ} (hα : α ∈ polyStrip (ρ - ς)) :
    ‖fderiv ℂ (bMap ν h W W₀ 0) α - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖
      ≤ 4 * (18 * AE * (h / a) + 4 * a * η) / ς := by
  have h0I : (0 : ℝ) ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hyS.le⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ × ℂ → ℂ × ℂ,
      g = fun α => ((ν : ℂ) * (W 0 α - W₀ 0), ((1 / h : ℝ) : ℂ) * (W 0 α - W₀ 0)) := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = 18 * AE * (h / a) + 4 * a * η := ⟨_, rfl⟩
  have hbg : bMap ν h W W₀ 0 = fun α => α - g α := by
    rw [hg]
    rfl
  have hgb : ∀ α ∈ polyStrip ρ, ‖g α‖ ≤ e₀ := by
    intro α hα
    have h1 := H.b_bound 0 h0I α hα
    rw [hbg] at h1
    have h2 : dlt a 0 = a := by simp [dlt]
    simp only [sub_sub_cancel_left, norm_neg] at h1
    rwa [h2, ← he₀] at h1
  have hW := (H.W_analytic 0 h0I).differentiableOn
  have hgd : DifferentiableOn ℂ g (polyStrip ρ) := by
    rw [hg]
    exact ((hW.sub_const _).const_mul _).prodMk ((hW.sub_const _).const_mul _)
  have hαρ : α ∈ polyStrip ρ := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans (hgb α hαρ)
  have hd : DifferentiableAt ℂ g α := hgd.differentiableAt ((isOpen_polyStrip ρ).mem_nhds hαρ)
  rw [hbg, fderiv_fun_sub differentiableAt_fun_id hd, fderiv_fun_id, sub_sub_cancel_left, norm_neg,
    ← he₀]
  have hc : 0 ≤ 4 * e₀ / ς := div_nonneg (by linarith) hς.le
  have hLip : LipschitzOnWith (Real.toNNReal (4 * e₀ / ς)) g (polyStrip (ρ - ς)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hc]
    exact lipschitz_polyStrip hς
      (fun α₂ h2 => hgd.comp (f := fun w : ℂ => (w, α₂)) (by fun_prop) fun w hw => ⟨hw, h2⟩)
      (fun α₁ h1 => hgd.comp (f := fun w : ℂ => (α₁, w)) (by fun_prop) fun w hw => ⟨h1, hw⟩)
      hgb hx hy
  have h3 := hd.hasFDerivAt.le_of_lipschitzOn ((isOpen_polyStrip _).mem_nhds hα) hLip
  rwa [Real.coe_toNNReal _ hc] at h3

end

/-! ## Item 3 -/

/-- **The second derivatives of a Fourier series** at a point of `𝕋²_{r/4}`. -/
theorem dir2_dir2_eq_tsum {F : ℂ × ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (polyStrip r))
    (hper : ∀ β ∈ polyStrip r, ∀ m, F (β + angShift m) = F β)
    (hB : ∀ β ∈ polyStrip r, ‖F β‖ ≤ B) (v w : ℂ × ℂ) {β : ℂ × ℂ} (hβ : β ∈ polyStrip (r / 4)) :
    dir2 v (dir2 w F) β = ∑' k : ℤ × ℤ,
      angLin k v * (angLin k w * cK F k) * cexp (I * (k.1 * β.1 + k.2 * β.2)) := by
  have hsub : ∀ {s t : ℝ}, s ≤ t → ∀ γ ∈ polyStrip s, γ ∈ polyStrip t := fun h γ hγ =>
    ⟨hγ.1.trans_le h, hγ.2.trans_le h⟩
  have hdec := norm_cK_le_strip hr hF hper hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB β (hsub (by linarith) β hβ))
  have hs : Summable fun k => Real.exp (3 * r / 4 * kabs k) * ‖cK F k‖ := by
    have hs1 := summable_exp_abs_int (r := r / 4) (by positivity)
    refine ((hs1.mul_of_nonneg hs1 (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).mul_left B).of_nonneg_of_le (fun k => by positivity)
      fun k => ?_
    calc Real.exp (3 * r / 4 * kabs k) * ‖cK F k‖
        ≤ Real.exp (3 * r / 4 * kabs k) * (B * Real.exp (-(r * kabs k))) := by
          gcongr
          exact hdec k
      _ = B * (Real.exp (-(r / 4 * |(k.1 : ℝ)|)) * Real.exp (-(r / 4 * |(k.2 : ℝ)|))) := by
          rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
          congr 2
          unfold kabs
          ring
  -- the first derivative
  have h1 : ∀ γ ∈ polyStrip (r / 2), dir2 w F γ = ∑' k : ℤ × ℤ,
      angLin k w * cK F k * cexp (I * (k.1 * γ.1 + k.2 * γ.2)) := by
    intro γ hγ
    rw [← dir2_series (by linarith : r / 2 < 3 * r / 4) hs w hγ]
    unfold dir2
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_polyStrip r).mem_nhds (hsub (by linarith) γ hγ)] with δ hδ
    exact eq_tsum_cK hr hF hper hB hδ
  have hs2 := summable_angLin (by linarith : r / 2 < 3 * r / 4) hs w
  have h2 := dir2_series (by linarith : r / 4 < r / 2) hs2 v hβ
  rw [← h2]
  change fderiv ℂ (dir2 w F) β v = fderiv ℂ (fun β => ∑' k : ℤ × ℤ,
    angLin k w * cK F k * cexp (I * (k.1 * β.1 + k.2 * β.2))) β v
  congr 1
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_polyStrip (r / 2)).mem_nhds (hsub (by linarith) β hβ)] with δ hδ
  exact h1 δ hδ

/-- The constant of item 3. -/
def cHess (N : ℕ) (κ₀ ρ₂ : ℝ) : ℝ :=
  32 / ρ₂ ^ 2 * Real.exp (N * (κ₀ + 2)) * cConst1 (ρ₂ / 4) * cConst1 1

theorem cConst1_nonneg (r : ℝ) : 0 ≤ cConst1 r := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem cHess_nonneg (N : ℕ) (κ₀ ρ₂ : ℝ) : 0 ≤ cHess N κ₀ ρ₂ := by
  unfold cHess
  have h1 := cConst1_nonneg (ρ₂ / 4)
  have h2 := cConst1_nonneg 1
  positivity

section

variable {ρ a h κ₀ ν AE A0 εE ς η B : ℝ} {E 𝒟 : ℝ → ℂ × ℂ → ℂ} {HB : ℤ → ℝ → ℂ}
  {H1 : ℤ × ℤ → ℝ → ℂ} {W : ℝ → ℂ × ℂ → ℂ} {W₀ : ℝ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}

/-- The coefficients `X_k(0)` vanish unless `N ∣ k₂` if `E` and `𝒟(0, ·)` have the period `2π/N`
in `θ`. -/
theorem Straightening.Xk_eq_zero (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞)
    (hς : 0 < ς) (hςρ : 3 * ς < ρ) (hyS : 0 < a - κ₀ * h) {S : ℝ → ℂ × ℂ → ℂ}
    (T : SolTr ρ (a - κ₀ * h) ν h E 𝒟 S) {N : ℕ} (hN : 0 < N)
    (hEN : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      E y (α.1, α.2 + 2 * π / N) = E y α)
    (h𝒟N : ∀ α ∈ polyStrip ρ, 𝒟 0 (α.1, α.2 + 2 * π / N) = 𝒟 0 α) {k : ℤ × ℤ}
    (hk : ¬(N : ℤ) ∣ k.2) : cK (fun β => 𝒟 0 (𝔞 0 β)) k = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hyS⟩
  have h0I := Ioo_subset_Icc_self h0
  have h1 : ∀ x : ℝ × ℝ, 𝔞 0 ((x.1 : ℂ), (x.2 : ℂ)) ∈ polyStrip ρ := fun x => by
    have h2 := (H.a_inverse 0 h0I _ (real_mem_polyStrip (by linarith) x)).1
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  refine cK_eq_zero_of_shift hN (fun x => ?_) (fun x => ?_) hk
  · have h2 := H.a_periodic 0 h0I _ (real_mem_polyStrip (by linarith) x) (0, 1)
    have e : ((x.1 : ℂ), (x.2 : ℂ)) + angShift (0, 1) = ((x.1 : ℂ), (x.2 : ℂ) + 2 * π) := by
      ext <;> simp [angShift]
    rw [e] at h2
    rw [h2, T.periodic 0 h0 _ (h1 x)]
  · have h2 := H.a_shift hN hEN h0I (real_mem_polyStrip (by linarith : 0 < ρ - 3 * ς) x)
    have e : ((x.1 : ℂ), (x.2 : ℂ)) + ((0 : ℂ), 2 * (π : ℂ) / N)
        = ((x.1 : ℂ), (x.2 : ℂ) + 2 * π / N) := by
      ext <;> simp
    rw [e] at h2
    rw [h2]
    have h3 := h𝒟N _ (h1 x)
    have e2 : 𝔞 0 ((x.1 : ℂ), (x.2 : ℂ)) + ((0 : ℂ), 2 * (π : ℂ) / N)
        = ((𝔞 0 ((x.1 : ℂ), (x.2 : ℂ))).1, (𝔞 0 ((x.1 : ℂ), (x.2 : ℂ))).2 + 2 * π / N) := by
      ext <;> simp
    rw [e2, h3]

/-- **Lemma 7.3, item 3, estimates (7.12)**: if `E` and `𝒟(0, ·)` have the period `2π/N` in `θ`,
then `|∂₁∂₂X| + |∂₂²X| ≤ 2C_N B e^{-Na/h}`, `|∂₁²X| ≤ 64B/ρ₂²` at `β₀ = 𝔟₀(0)`, and
`|det ∂²_α 𝒟(0, 0)| ≤ (25/4) C_N (64/ρ₂² + C_N) B² e^{-Na/h}`, `ρ₂ = ρ - 3ς`,
`C_N = cHess N κ₀ ρ₂`. -/
theorem Straightening.hess_bounds
    (H : Straightening ρ a h κ₀ ν AE A0 εE ς η E HB H1 W W₀ 𝔞) (hh : 0 < h) (hς : 0 < ς)
    (hςρ : 4 * ς < ρ) (hyS : 0 < a - κ₀ * h) (T : SolTr ρ (a - κ₀ * h) ν h E 𝒟 fun _ _ => 0)
    (hB : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟 y α‖ ≤ B)
    (hW : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖W₀ y‖ ≤ h)
    (hε₀ : 18 * AE * (h / a) + 4 * a * η ≤ ς / 8) (hcrit : fderiv ℂ (𝒟 0) 0 = 0) {N : ℕ}
    (hN : 1 ≤ N) (hEN : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip ρ,
      E y (α.1, α.2 + 2 * π / N) = E y α)
    (h𝒟N : ∀ α ∈ polyStrip ρ, 𝒟 0 (α.1, α.2 + 2 * π / N) = 𝒟 0 α) {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀)
    (hν : |ν| ≤ ν₀ * h) (hb : h ≤ a - (κ₀ + 1) * h)
    (hr : ν₀ * h * (a - (κ₀ + 1) * h) + (18 * AE * (h / a) + 4 * a * η) ≤ (ρ - 3 * ς) / 4)
    (ha : 0 < a) :
    ‖dir2 (1, 0) (dir2 (0, 1) fun β => 𝒟 0 (𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
        + ‖dir2 (0, 1) (dir2 (0, 1) fun β => 𝒟 0 (𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
      ≤ 2 * cHess N κ₀ (ρ - 3 * ς) * B * Real.exp (-(N * a / h)) ∧
    ‖dir2 (1, 0) (dir2 (1, 0) fun β => 𝒟 0 (𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
      ≤ 64 / (ρ - 3 * ς) ^ 2 * B ∧
    ‖(hessM (𝒟 0) 0).det‖ ≤ 25 / 4 * (cHess N κ₀ (ρ - 3 * ς)
      * (64 / (ρ - 3 * ς) ^ 2 + cHess N κ₀ (ρ - 3 * ς))) * B ^ 2 * Real.exp (-(N * a / h)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hyS⟩
  obtain ⟨d1, d2, -, d4⟩ := H.det_eq hς hςρ hyS T hε₀ hcrit
  obtain ⟨p1, p2, p3⟩ := H.X_props hς T hB h0
  have hXk := H.Xk_zero_bound hς (by linarith) hyS T hB hW
  have hXz := fun (k : ℤ × ℤ) (hk : ¬(N : ℤ) ∣ k.2) =>
    H.Xk_eq_zero hς (by linarith) hyS T (by omega) hEN h𝒟N hk
  obtain ⟨X, hX⟩ : ∃ X : ℂ × ℂ → ℂ, X = fun β => 𝒟 0 (𝔞 0 β) := ⟨_, rfl⟩
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = bMap ν h W W₀ 0 0 := ⟨_, rfl⟩
  obtain ⟨ρ₂, hρ₂⟩ : ∃ x, x = ρ - 3 * ς := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀'⟩ : ∃ x, x = 18 * AE * (h / a) + 4 * a * η := ⟨_, rfl⟩
  rw [← hX, ← hβ₀, ← hρ₂]
  rw [← hX, ← hβ₀] at d4
  rw [← hβ₀] at d1
  rw [← hε₀'] at d1 d2 hr hε₀
  rw [← hρ₂] at p1 p2 p3 hXk hr
  have p1' : DifferentiableOn ℂ X (polyStrip ρ₂) := hX ▸ p1
  have p2' : ∀ β ∈ polyStrip ρ₂, ∀ m, X (β + angShift m) = X β := by rw [hX]; exact p2
  have p3' : ∀ β ∈ polyStrip ρ₂, ‖X β‖ ≤ B := by rw [hX]; exact p3
  rw [← hX] at hXk hXz
  have hρ0 : 0 < ρ₂ := by rw [hρ₂]; linarith
  have hρς : ς < ρ₂ := by rw [hρ₂]; linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (p3' 0 (by constructor <;> simpa using hρ0))
  have hε0 : 0 ≤ ε₀ := (norm_nonneg _).trans d1
  have hβim : |β₀.1.im| ≤ ε₀ ∧ |β₀.2.im| ≤ ε₀ :=
    ⟨(Complex.abs_im_le_norm _).trans ((norm_fst_le _).trans d1),
      (Complex.abs_im_le_norm _).trans ((norm_snd_le _).trans d1)⟩
  have hβ4 : β₀ ∈ polyStrip (ρ₂ / 4) := ⟨by linarith [hβim.1], by linarith [hβim.2]⟩
  -- the sum over the modes with `k₂ ≠ 0`
  obtain ⟨hs, hsum⟩ := hessian_tail_bound (X := cK X) (C₆ := B * h) (c := ε₀ / h) hN hh hρ0 hν₀ hν
    hb (by rw [div_mul_cancel₀ _ hh.ne']; exact hr) (fun k hk => by
      by_contra h1
      exact hk (hXz k h1)) (fun k => by
        have h1 := hXk k
        have e1 : lamK (ν, 1 / h) k = k.1 * ν + k.2 / h := by unfold lamK; ring
        have e2 : a - κ₀ * h - h = a - (κ₀ + 1) * h := by ring
        rw [e1, e2] at h1
        rwa [mul_div_cancel_right₀ _ hh.ne'])
  rw [div_mul_cancel₀ _ hh.ne'] at hs hsum
  rw [mul_div_cancel_right₀ _ hh.ne'] at hsum
  have hsum' : ∑' k : ℤ × ℤ, (if k.2 = 0 then 0
      else kabs k ^ 2 * ‖cK X k‖ * Real.exp (kabs k * ε₀))
      ≤ cHess N κ₀ ρ₂ * B * Real.exp (-(N * a / h)) := hsum.trans (le_of_eq (by
        unfold cHess
        ring))
  -- the mixed and the fast second derivatives
  have hmix : ∀ v w : ℂ × ℂ, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      (∀ k : ℤ × ℤ, k.2 = 0 → angLin k v * angLin k w = 0) →
        ‖dir2 v (dir2 w X) β₀‖ ≤ cHess N κ₀ ρ₂ * B * Real.exp (-(N * a / h)) := by
    intro v w hv hw hz
    rw [dir2_dir2_eq_tsum hρ0 p1' p2' p3' v w hβ4]
    have hterm : ∀ k : ℤ × ℤ, ‖angLin k v * (angLin k w * cK X k)
        * cexp (I * (k.1 * β₀.1 + k.2 * β₀.2))‖
          ≤ if k.2 = 0 then 0 else kabs k ^ 2 * ‖cK X k‖ * Real.exp (kabs k * ε₀) := by
      intro k
      split_ifs with hk
      · rw [← mul_assoc, hz k hk, zero_mul, zero_mul, norm_zero]
      · have h1 : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 → ‖angLin k v‖ ≤ kabs k := fun v hv => by
          have h2 := (angLin k).le_of_opNorm_le (norm_angLin_le k) v
          have h3 := kabs_nonneg k
          nlinarith
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖angLin k v‖ * (‖angLin k w‖ * ‖cK X k‖) * ‖cexp (I * (k.1 * β₀.1 + k.2 * β₀.2))‖
            ≤ kabs k * (kabs k * ‖cK X k‖) * Real.exp (ε₀ * kabs k) := by
              have h3 := kabs_nonneg k
              gcongr
              · exact h1 v hv
              · exact h1 w hw
              · exact norm_cexp_le hβim.1 hβim.2
          _ = _ := by
              rw [mul_comm ε₀]
              ring
    have hsn := hs.of_nonneg_of_le (fun k => norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hterm hs).trans hsum')
  have n10 : ‖((1 : ℂ), (0 : ℂ))‖ ≤ 1 := by simp [Prod.norm_def]
  have n01 : ‖((0 : ℂ), (1 : ℂ))‖ ≤ 1 := by simp [Prod.norm_def]
  have z01 : ∀ k : ℤ × ℤ, k.2 = 0 → angLin k (0, 1) = 0 := fun k hk => by
    rw [angLin_apply, hk]
    simp
  have b12 := hmix (1, 0) (0, 1) n10 n01 fun k hk => by rw [z01 k hk, mul_zero]
  have b22 := hmix (0, 1) (0, 1) n01 n01 fun k hk => by rw [z01 k hk, mul_zero]
  have b21 := hmix (0, 1) (1, 0) n01 n10 fun k hk => by rw [z01 k hk, zero_mul]
  -- the slow second derivative, by Cauchy's inequality
  have hXa := analyticOnNhd_of_differentiableOn (isOpen_polyStrip ρ₂) p1'
  have b11 : ‖dir2 (1, 0) (dir2 (1, 0) X) β₀‖ ≤ 64 / ρ₂ ^ 2 * B := by
    have c1 : ∀ α ∈ polyStrip (ρ₂ - ρ₂ / 4), ‖dir2 (1, 0) X α‖ ≤ B / (ρ₂ / 4 / 2) :=
      fun α hα => (norm_dir2_le (by positivity) hXa p3' hα).1
    have c2 : AnalyticOnNhd ℂ (dir2 (1, 0) X) (polyStrip (ρ₂ - ρ₂ / 4)) := fun α hα => by
      have h1 : AnalyticAt ℂ (fderiv ℂ X) α :=
        (hXa α ⟨by linarith [hα.1], by linarith [hα.2]⟩).fderiv
      exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp h1
    refine ((norm_dir2_le (ς := ρ₂ / 4) (by positivity) c2 c1 (α := β₀)
      ⟨by linarith [hβ4.1], by linarith [hβ4.2]⟩).1).trans (le_of_eq ?_)
    field_simp
    ring
  refine ⟨by linarith, b11, ?_⟩
  -- the determinant
  have hjac : ‖(jacM (bMap ν h W W₀ 0) 0).det‖ ≤ 5 / 2 := by
    obtain ⟨g, hg⟩ : ∃ g : ℂ × ℂ → ℂ × ℂ, g = fun α => α - bMap ν h W W₀ 0 α := ⟨_, rfl⟩
    have hbg : bMap ν h W W₀ 0 = fun α => α - g α := by
      funext α
      rw [hg]
      simp
    have h00 : (0 : ℂ × ℂ) ∈ polyStrip ρ := by
      constructor <;> simp <;> linarith
    have hWd := (H.W_analytic 0 (Ioo_subset_Icc_self h0) 0 h00).differentiableAt
    have hgd : DifferentiableAt ℂ g 0 := by
      rw [hg]
      unfold bMap
      exact differentiableAt_fun_id.fun_sub (differentiableAt_fun_id.fun_sub
        (((hWd.sub_const _).const_mul _).prodMk ((hWd.sub_const _).const_mul _)))
    rw [hbg]
    refine norm_det_jacM_le hgd ?_
    rw [hbg, fderiv_fun_sub differentiableAt_fun_id hgd, fderiv_fun_id, sub_sub_cancel_left,
      norm_neg] at d2
    refine d2.trans ?_
    rw [div_le_iff₀ hς]
    linarith
  have hXaβ : AnalyticAt ℂ X β₀ := hXa β₀ ⟨by linarith [hβ4.1], by linarith [hβ4.2]⟩
  have hdet : ‖(hessM X β₀).det‖ ≤ cHess N κ₀ ρ₂ * (64 / ρ₂ ^ 2 + cHess N κ₀ ρ₂) * B ^ 2
      * Real.exp (-(N * a / h)) := by
    have hc := cHess_nonneg N κ₀ ρ₂
    have he : Real.exp (-(N * a / h)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    have he0 := Real.exp_pos (-(N * a / h))
    rw [Matrix.det_fin_two, hessM_eq_dir2 hXaβ, hessM_eq_dir2 hXaβ, hessM_eq_dir2 hXaβ,
      hessM_eq_dir2 hXaβ]
    change ‖dir2 (1, 0) (dir2 (1, 0) X) β₀ * dir2 (0, 1) (dir2 (0, 1) X) β₀
      - dir2 (1, 0) (dir2 (0, 1) X) β₀ * dir2 (0, 1) (dir2 (1, 0) X) β₀‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖dir2 (1, 0) (dir2 (1, 0) X) β₀‖ * ‖dir2 (0, 1) (dir2 (0, 1) X) β₀‖
          + ‖dir2 (1, 0) (dir2 (0, 1) X) β₀‖ * ‖dir2 (0, 1) (dir2 (1, 0) X) β₀‖
        ≤ (64 / ρ₂ ^ 2 * B) * (cHess N κ₀ ρ₂ * B * Real.exp (-(N * a / h)))
          + (cHess N κ₀ ρ₂ * B * 1) * (cHess N κ₀ ρ₂ * B * Real.exp (-(N * a / h))) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul b11 b22 (norm_nonneg _) (by positivity)
          · refine mul_le_mul (b12.trans ?_) b21 (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  rw [d4, norm_mul, norm_pow]
  calc ‖(jacM (bMap ν h W W₀ 0) 0).det‖ ^ 2 * ‖(hessM X β₀).det‖
      ≤ (5 / 2) ^ 2 * (cHess N κ₀ ρ₂ * (64 / ρ₂ ^ 2 + cHess N κ₀ ρ₂) * B ^ 2
        * Real.exp (-(N * a / h))) := by gcongr
    _ = _ := by ring

end

end Separatrix.Dynamics
