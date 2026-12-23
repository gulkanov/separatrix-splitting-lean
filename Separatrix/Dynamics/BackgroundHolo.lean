module

public import Separatrix.Dynamics.Lemma81Sym
public import Separatrix.Dynamics.LocalAnalytic

/-!
# The background part of Lemma 7.2 depends holomorphically on a parameter

Section 8.2; the analyticity of `𝒳_h` in `z`. Let the modes `E_k(y; z)` of the background
be holomorphic in `z ∈ U` with `‖E(z)‖_{ρ,1} ≤ A_E`, and let `H(z)` be the solution of
`H = ∂_u 𝒢[-E (1 + H)]` on the segment. It is unique, so it is the limit of the iterations from
zero, which are holomorphic in `z` and converge uniformly.

* `background_contraction`: the map is a contraction with the constant `1/2`.
* `Hit`: the iterations; `normRj_Hit_sub_le`: `‖Hₙ - H‖_{ρ,1} ≤ 2^{-n} ‖H‖_{ρ,1}`.
* `gMode_holo`, `convF1_holo`: the operators applied to holomorphic families.
* `BgFam.H_holo`: **the modes `H_k(y; z)` are holomorphic in `z`**; `BgFam.W_holo`: so are the modes
  of `W - W₀` for `W = 𝒢[-E (1 + H)]`.
* `angle_holo`: the solution `θ = A(z)` of `θ - Σ_k w_k(z) e^{ikθ} = b` is holomorphic in `z`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

section

variable {ρ a h κ₀ AE : ℝ}

/-- The right-hand side `∂_u 𝒢[-E (1 + H)]` has finite norm. -/
theorem finNormj_T (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB H : ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hH : FinNormj ρ a h 1 (a - κ₀ * h) H) :
    FinNormj ρ a h 1 (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB H) ∧
      FinNormj ρ a h 1 (a - κ₀ * h)
        (dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB H)) := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hH0 := (normRj_le_weighted hh hκ0 hyS hH).1
  have h1 := FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 (prod_weighted hρ hh hκ0 hyS hEB hH0).1
  exact ⟨h1, continuous_dUgOp1 h1.cont, (lemma_7_1_ii hh hκ hyS (by norm_num) h1).2.2.1⟩

/-- **The contraction** of the background problem. -/
theorem background_contraction (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a)
    {EB H H' : ℤ → ℝ → ℂ} (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB)
    (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE) (hAκ : 20 * AE ≤ κ₀)
    (hH : FinNormj ρ a h 1 (a - κ₀ * h) H) (hH' : FinNormj ρ a h 1 (a - κ₀ * h) H') :
    normRj ρ a h 1 (a - κ₀ * h) (dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB H)
      - dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB H'))
        ≤ 1 / 2 * normRj ρ a h 1 (a - κ₀ * h) (H - H') := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hR := (finNormj_T hρ hh hκ hyS hEB hH).1
  have hR' := (finNormj_T hρ hh hκ hyS hEB hH').1
  have hEB0 := (normRj_le_weighted hh hκ0 hyS hEB).1
  have hH0 := (normRj_le_weighted hh hκ0 hyS hH).1
  have hH0' := (normRj_le_weighted hh hκ0 hyS hH').1
  have hsub := FinNormj.sub hyS0 hw hH hH'
  have hsub0 := normRj_le_weighted hh hκ0 hyS hsub
  have hdiff : (-EB - convF1 (a - κ₀ * h) EB H) - (-EB - convF1 (a - κ₀ * h) EB H')
      = -convF1 (a - κ₀ * h) EB (H - H') := by
    rw [← convF1_sub_right hρ hyS0 hEB0 hH0 hH0']
    abel
  have hp := prod_weighted hρ hh hκ0 hyS hEB hsub0.1
  have hn := FinNormj.neg hp.1
  rw [← dUgOp1_sub hR.cont hR'.cont, hdiff]
  calc normRj ρ a h 1 (a - κ₀ * h) (dUgOp1 h (a - κ₀ * h) (-convF1 (a - κ₀ * h) EB (H - H')))
      ≤ 10 * normRj ρ a h 1 (a - κ₀ * h) (-convF1 (a - κ₀ * h) EB (H - H')) :=
        (lemma_7_1_ii hh hκ hyS (by norm_num) hn.1).2.2.2
    _ = 10 * normRj ρ a h (1 + 0) (a - κ₀ * h) (convF1 (a - κ₀ * h) EB (H - H')) := by rw [hn.2]
    _ ≤ 10 * (normRj ρ a h 1 (a - κ₀ * h) EB * normRj ρ a h 0 (a - κ₀ * h) (H - H')) := by
        gcongr
        exact hp.2
    _ ≤ 10 * (AE * ((κ₀ ^ 1)⁻¹ * normRj ρ a h 1 (a - κ₀ * h) (H - H'))) := by
        have h0 := normRj_nonneg hyS0 hw hsub0.1
        have h1 := normRj_nonneg hyS0 hw hEB
        have h2 : 0 ≤ AE := h1.trans hA
        gcongr
        exact hsub0.2
    _ = 10 * AE / κ₀ * normRj ρ a h 1 (a - κ₀ * h) (H - H') := by
        rw [pow_one]
        field_simp
    _ ≤ 1 / 2 * normRj ρ a h 1 (a - κ₀ * h) (H - H') := by
        refine mul_le_mul_of_nonneg_right ?_ (normRj_nonneg hyS0 hw hsub)
        rw [div_le_iff₀ hκ0]
        linarith

/-- **The iterations from zero** of the background problem. -/
def Hit (h yS : ℝ) (EB : ℤ → ℝ → ℂ) : ℕ → ℤ → ℝ → ℂ
  | 0 => 0
  | n + 1 => dUgOp1 h yS (-EB - convF1 yS EB (Hit h yS EB n))

theorem finNormj_Hit (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) {EB : ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (n : ℕ) :
    FinNormj ρ a h 1 (a - κ₀ * h) (Hit h (a - κ₀ * h) EB n) := by
  induction n with
  | zero => exact ⟨fun _ => continuous_const, by simp [Hit, supYw]⟩
  | succ n ih => exact (finNormj_T hρ hh hκ hyS hEB ih).2

/-- **The iterations converge to the solution**: `‖Hₙ - H‖ ≤ 2^{-n} ‖H‖`. -/
theorem normRj_Hit_sub_le (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a)
    {EB HB : ℤ → ℝ → ℂ} (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB)
    (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE) (hAκ : 20 * AE ≤ κ₀)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hfix : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y) (n : ℕ) :
    normRj ρ a h 1 (a - κ₀ * h) (Hit h (a - κ₀ * h) EB n - HB)
      ≤ (1 / 2) ^ n * normRj ρ a h 1 (a - κ₀ * h) HB := by
  induction n with
  | zero =>
    have h1 : Hit h (a - κ₀ * h) EB 0 - HB = -HB := by simp [Hit]
    rw [h1, (FinNormj.neg hHB).2, pow_zero, one_mul]
  | succ n ih =>
    have h1 : normRj ρ a h 1 (a - κ₀ * h) (Hit h (a - κ₀ * h) EB (n + 1) - HB)
        = normRj ρ a h 1 (a - κ₀ * h)
          (dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB (Hit h (a - κ₀ * h) EB n))
            - dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB)) := by
      apply normRj_congr
      intro k y hy
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hfix k y hy]
      rfl
    rw [h1, pow_succ]
    refine (background_contraction hρ hh hκ hyS hEB hA hAκ (finNormj_Hit hρ hh hκ hyS hEB n)
      hHB).trans ?_
    linarith

/-- `|f_k(y)| ≤ κ₀⁻¹ e^{-ρ|k|} ‖f‖_{ρ,1}` on the segment. -/
theorem norm_le_of_normRj (hh : 0 < h) (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h 1 (a - κ₀ * h) f) (k : ℤ) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) :
    ‖f k y‖ ≤ κ₀⁻¹ * Real.exp (-(ρ * |(k : ℝ)|)) * normRj ρ a h 1 (a - κ₀ * h) f := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have h1 := le_supYw (a := a) (h := h) (j := 1) (hf.cont k) hy
  have h2 : Real.exp (ρ * |(k : ℝ)|) * supYw a h 1 (a - κ₀ * h) (f k)
      ≤ normRj ρ a h 1 (a - κ₀ * h) f :=
    hf.summable.le_tsum k fun j _ => mul_nonneg (Real.exp_pos _).le
      (supYw_nonneg' hyS0 hw (hf.cont j))
  have h3 : κ₀ ≤ (dlt a y / h) ^ 1 := by
    rw [pow_one, le_div_iff₀ hh]
    exact dlt_pos_of_mem hy
  have h4 : κ₀ * ‖f k y‖ ≤ supYw a h 1 (a - κ₀ * h) (f k) :=
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h1
  have h5 : Real.exp (ρ * |(k : ℝ)|) * (κ₀ * ‖f k y‖) ≤ normRj ρ a h 1 (a - κ₀ * h) f :=
    (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans h2
  calc ‖f k y‖ = κ₀⁻¹ * Real.exp (-(ρ * |(k : ℝ)|))
        * (Real.exp (ρ * |(k : ℝ)|) * (κ₀ * ‖f k y‖)) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end

/-! ## Holomorphic families -/

/-- **The operator `𝒢` on one mode of a holomorphic family.** -/
theorem gMode_holo {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ → ℂ} {B : ℝ} (lam yS y : ℝ)
    (hc : ∀ z ∈ U, Continuous (f z)) (hb : ∀ z ∈ U, ∀ v, ‖f z v‖ ≤ B)
    (hd : ∀ v, DifferentiableOn ℂ (fun z => f z v) U) :
    DifferentiableOn ℂ (fun z => gMode lam yS (f z) y) U := by
  have key : ∀ s t : ℝ, DifferentiableOn ℂ
      (fun z => ∫ v in Ioc s t, cexp (lam * ((y : ℂ) - v)) * f z v) U := by
    intro s t
    have hce : Continuous fun v : ℝ => cexp (lam * ((y : ℂ) - v)) := by fun_prop
    refine differentiableOn_integral_of_bound hU
      (g := fun v => ‖cexp (lam * ((y : ℂ) - v))‖ * B) (fun z hz => ?_) ?_ ?_ ?_
    · exact (hce.mul (hc z hz)).aestronglyMeasurable
    · exact ((hce.norm.mul continuous_const).integrableOn_Icc (a := s) (b := t)).mono_set
        Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun v z hz => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb z hz v) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun v => (hd v).const_mul _
  unfold gMode intervalIntegral
  exact ((key _ _).sub (key _ _)).const_mul _

/-- **The product of two holomorphic families.** -/
theorem convF1_holo {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℤ → ℝ → ℂ} {u : ℤ → ℝ} {B yS : ℝ}
    (hyS : 0 ≤ yS) (hu : Summable u)
    (hf : ∀ z ∈ U, ∀ l, ∀ y ∈ Icc (-yS) yS, ‖f z l y‖ ≤ u l)
    (hg : ∀ z ∈ U, ∀ l, ∀ y ∈ Icc (-yS) yS, ‖g z l y‖ ≤ B)
    (hfd : ∀ l, ∀ y ∈ Icc (-yS) yS, DifferentiableOn ℂ (fun z => f z l y) U)
    (hgd : ∀ l, ∀ y ∈ Icc (-yS) yS, DifferentiableOn ℂ (fun z => g z l y) U) (k : ℤ) (y : ℝ) :
    DifferentiableOn ℂ (fun z => convF1 yS (f z) (g z) k y) U ∧
      ∀ z ∈ U, ‖convF1 yS (f z) (g z) k y‖ ≤ ∑' l, u l * B := by
  have hy := clampY_mem hyS y
  have hterm : ∀ (l : ℤ), ∀ z ∈ U,
      ‖f z l (clampY yS y) * g z (k - l) (clampY yS y)‖ ≤ u l * B := fun l z hz => by
    rw [norm_mul]
    exact mul_le_mul (hf z hz l _ hy) (hg z hz _ _ hy) (norm_nonneg _)
      ((norm_nonneg _).trans (hf z hz l _ hy))
  refine ⟨?_, fun z hz => ?_⟩
  · unfold convF1
    exact differentiableOn_tsum_of_summable_norm (hu.mul_right B)
      (fun l => (hfd l _ hy).mul (hgd _ _ hy)) hU hterm
  · unfold convF1
    have hs := (hu.mul_right B).of_nonneg_of_le (fun l => norm_nonneg _) fun l => hterm l z hz
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun l => hterm l z hz)
      (hu.mul_right B))

/-- A holomorphic family of backgrounds and of the solutions of `H = ∂_u 𝒢[-E (1 + H)]`. -/
structure BgFam (ρ a h κ₀ AE : ℝ) (U : Set ℂ) (EB HB : ℂ → ℤ → ℝ → ℂ) : Prop where
  E_fin : ∀ z ∈ U, FinNormj ρ a h 1 (a - κ₀ * h) (EB z)
  E_norm : ∀ z ∈ U, normRj ρ a h 1 (a - κ₀ * h) (EB z) ≤ AE
  E_clamp : ∀ z k y, EB z k y = EB z k (clampY (a - κ₀ * h) y)
  E_holo : ∀ k y, DifferentiableOn ℂ (fun z => EB z k y) U
  H_fin : ∀ z ∈ U, FinNormj ρ a h 1 (a - κ₀ * h) (HB z)
  H_norm : ∀ z ∈ U, normRj ρ a h 1 (a - κ₀ * h) (HB z) ≤ 20 * AE
  H_fix : ∀ z ∈ U, ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
    dUgOp1 h (a - κ₀ * h) (-(EB z) - convF1 (a - κ₀ * h) (EB z) (HB z)) k y = HB z k y

section

variable {ρ a h κ₀ AE : ℝ} {U : Set ℂ} {EB HB : ℂ → ℤ → ℝ → ℂ}

/-- The right-hand side `-E(1 + G)` for a holomorphic family `G`. -/
theorem BgFam.rhs_holo (H : BgFam ρ a h κ₀ AE U EB HB) (hU : IsOpen U) (hρ : 0 < ρ) (hh : 0 < h)
    (hκ : 0 < κ₀) (hyS : κ₀ * h ≤ a) {G : ℂ → ℤ → ℝ → ℂ} {B : ℝ}
    (hGf : ∀ z ∈ U, FinNormj ρ a h 1 (a - κ₀ * h) (G z))
    (hGb : ∀ z ∈ U, normRj ρ a h 1 (a - κ₀ * h) (G z) ≤ B)
    (hGd : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), DifferentiableOn ℂ (fun z => G z k y) U)
    (k : ℤ) :
    (∀ v, DifferentiableOn ℂ
      (fun z => (-(EB z) - convF1 (a - κ₀ * h) (EB z) (G z)) k v) U) ∧
    ∃ C, ∀ z ∈ U, ∀ v, ‖(-(EB z) - convF1 (a - κ₀ * h) (EB z) (G z)) k v‖ ≤ C := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℤ → ℝ,
      u = fun l : ℤ => κ₀⁻¹ * Real.exp (-(ρ * |(l : ℝ)|)) * AE := ⟨_, rfl⟩
  have hus : Summable u := by
    rw [hu]
    exact ((summable_exp_abs_int hρ).mul_left κ₀⁻¹).mul_right AE
  have hEb : ∀ z ∈ U, ∀ l, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB z l y‖ ≤ u l := by
    intro z hz l y hy
    rw [hu]
    exact (norm_le_of_normRj hh hκ hyS (H.E_fin z hz) l hy).trans
      (mul_le_mul_of_nonneg_left (H.E_norm z hz) (by positivity))
  have hG1 : ∀ z ∈ U, ∀ l, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖G z l y‖ ≤ κ₀⁻¹ * |B| := by
    intro z hz l y hy
    have h1 := norm_le_of_normRj hh hκ hyS (hGf z hz) l hy
    have h2 : Real.exp (-(ρ * |(l : ℝ)|)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    calc ‖G z l y‖ ≤ κ₀⁻¹ * Real.exp (-(ρ * |(l : ℝ)|)) * normRj ρ a h 1 (a - κ₀ * h) (G z) := h1
      _ ≤ κ₀⁻¹ * Real.exp (-(ρ * |(l : ℝ)|)) * |B| :=
          mul_le_mul_of_nonneg_left ((hGb z hz).trans (le_abs_self B)) (by positivity)
      _ ≤ κ₀⁻¹ * 1 * |B| := by gcongr
      _ = κ₀⁻¹ * |B| := by ring
  have hc := fun v => convF1_holo hU hyS0 hus hEb hG1 (fun l y _ => H.E_holo l y) hGd k v
  refine ⟨fun v => ((H.E_holo k v).neg).sub (hc v).1, u k + ∑' l, u l * (κ₀⁻¹ * |B|),
    fun z hz v => ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, Pi.neg_apply, Pi.neg_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((hc v).2 z hz))
  rw [norm_neg, H.E_clamp]
  exact hEb z hz k _ (clampY_mem hyS0 v)

/-- The iterations are holomorphic in the parameter. -/
theorem BgFam.Hit_holo (H : BgFam ρ a h κ₀ AE U EB HB) (hU : IsOpen U) (hρ : 0 < ρ) (hh : 0 < h)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) (hAκ : 20 * AE ≤ κ₀) (n : ℕ) :
    ∀ k y, DifferentiableOn ℂ (fun z => Hit h (a - κ₀ * h) (EB z) n k y) U := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  induction n with
  | zero =>
    intro k y
    exact differentiableOn_const 0
  | succ n ih =>
    intro k y
    have hfin := fun (z : ℂ) (hz : z ∈ U) => finNormj_Hit hρ.le hh hκ hyS (H.E_fin z hz) n
    have hbd : ∀ z ∈ U, normRj ρ a h 1 (a - κ₀ * h) (Hit h (a - κ₀ * h) (EB z) n)
        ≤ 40 * AE := by
      intro z hz
      have h1 := normRj_Hit_sub_le hρ.le hh hκ hyS (H.E_fin z hz) (H.E_norm z hz) hAκ
        (H.H_fin z hz) (H.H_fix z hz) n
      have h2 := normRj_sub_le hyS0 hw (FinNormj.sub hyS0 hw (hfin z hz) (H.H_fin z hz))
        (FinNormj.neg (H.H_fin z hz)).1
      rw [(FinNormj.neg (H.H_fin z hz)).2, sub_neg_eq_add, sub_add_cancel] at h2
      have h3 := normRj_nonneg hyS0 hw (H.H_fin z hz)
      have h4 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h5 : (1 / 2 : ℝ) ^ n * normRj ρ a h 1 (a - κ₀ * h) (HB z)
          ≤ 1 * normRj ρ a h 1 (a - κ₀ * h) (HB z) := mul_le_mul_of_nonneg_right h4 h3
      linarith [H.H_norm z hz]
    obtain ⟨hF, C, hC⟩ := H.rhs_holo hU hρ hh hκ0 hyS hfin hbd (fun k y _ => ih k y) k
    have h1 := gMode_holo hU (k / h) (a - κ₀ * h) y
      (fun z hz => (finNormj_T hρ.le hh hκ hyS (H.E_fin z hz) (hfin z hz)).1.cont k) hC hF
    exact (hF y).sub (h1.const_mul _)

/-- **The solution of the background problem is holomorphic in the parameter.** -/
theorem BgFam.H_holo (H : BgFam ρ a h κ₀ AE U EB HB) (hU : IsOpen U) (hρ : 0 < ρ) (hh : 0 < h)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) (hAκ : 20 * AE ≤ κ₀) (k : ℤ) {y : ℝ}
    (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) : DifferentiableOn ℂ (fun z => HB z k y) U := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hlim : TendstoUniformlyOn (fun n z => Hit h (a - κ₀ * h) (EB z) n k y)
      (fun z => HB z k y) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have h0 : Tendsto (fun n : ℕ => κ₀⁻¹ * Real.exp (-(ρ * |(k : ℝ)|)) * ((1 / 2) ^ n * (20 * AE)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := (h1.mul_const (20 * AE)).const_mul (κ₀⁻¹ * Real.exp (-(ρ * |(k : ℝ)|)))
      simpa using h2
    filter_upwards [h0.eventually (gt_mem_nhds he)] with n hn z hz
    have hfin := finNormj_Hit hρ.le hh hκ hyS (H.E_fin z hz) n
    have h1 := norm_le_of_normRj hh hκ0 hyS (FinNormj.sub hyS0 hw hfin (H.H_fin z hz)) k hy
    have h2 := normRj_Hit_sub_le hρ.le hh hκ hyS (H.E_fin z hz) (H.E_norm z hz) hAκ
      (H.H_fin z hz) (H.H_fix z hz) n
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (h1.trans ?_) hn
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (H.H_norm z hz) (by positivity)
  exact hlim.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall fun n => H.Hit_holo hU hρ hh hκ hyS hAκ n k y) hU

/-- **The modes of `W - W₀` at `y = 0`** are holomorphic in the parameter and at most
`18 A_E h κ₀⁻¹ e^{-ρ|k|}`. -/
theorem BgFam.W_holo (H : BgFam ρ a h κ₀ AE U EB HB) (hU : IsOpen U) (hρ : 0 < ρ) (hh : 0 < h)
    (hκ : 2 ≤ κ₀) (hyS : κ₀ * h ≤ a) (hAκ : 40 * AE ≤ κ₀) (k : ℤ) :
    DifferentiableOn ℂ (fun z => gOpNZ h (a - κ₀ * h)
      (-(EB z) - convF1 (a - κ₀ * h) (EB z) (HB z)) k 0) U ∧
    ∀ z ∈ U, ‖gOpNZ h (a - κ₀ * h) (-(EB z) - convF1 (a - κ₀ * h) (EB z) (HB z)) k 0‖
      ≤ κ₀⁻¹ * Real.exp (-(ρ * |(k : ℝ)|)) * (18 * AE * h) := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hyS0⟩
  constructor
  · unfold gOpNZ
    split_ifs with hk
    · exact differentiableOn_const 0
    · rcases U.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
      · rw [he]
        exact differentiableOn_empty
      have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 (fun y hy => (wpow_pos hh hκ0 hy).le)
        (H.E_fin z₀ hz₀)).trans (H.E_norm z₀ hz₀)
      obtain ⟨hF, C, hC⟩ := H.rhs_holo hU hρ hh hκ0 hyS H.H_fin H.H_norm
        (fun k y hy => H.H_holo hU hρ hh hκ hyS (by linarith) k hy) k
      exact gMode_holo hU _ _ _ (fun z hz =>
        (finNormj_T hρ.le hh hκ hyS (H.E_fin z hz) (H.H_fin z hz)).1.cont k) hC hF
  · intro z hz
    have hWB := lemma_7_2_item_3_background hρ.le hh hκ hyS (H.E_fin z hz) (H.E_norm z hz)
      (H.H_fin z hz) (H.H_norm z hz) hAκ
    have hrB := (finNormj_T hρ.le hh hκ hyS (H.E_fin z hz) (H.H_fin z hz)).1
    have hWBc : FinNormj ρ a h 1 (a - κ₀ * h) (gOpNZ h (a - κ₀ * h)
        (-(EB z) - convF1 (a - κ₀ * h) (EB z) (HB z))) :=
      ⟨continuous_gOpNZ hrB.cont, (lemma_7_1_ii hh hκ hyS (by norm_num) hrB).1⟩
    exact (norm_le_of_normRj hh hκ0 hyS hWBc k h0).trans
      (mul_le_mul_of_nonneg_left hWB (by positivity))

end

/-! ## The equation for the angle -/

/-- **The solution `θ = A(z)` of `θ - G(z, θ) = b` is holomorphic in `z`**, where
`G(z, θ) = Σ_k w_k(z) e^{ikθ}`, `|w_k(z)| ≤ C e^{-ρ|k|}` and `|G| ≤ ε ≤ ς/8` for `|Im θ| < ρ`, and
`|Im b| < ρ - 3ς`. -/
theorem angle_holo {U : Set ℂ} (hU : IsOpen U) {w : ℂ → ℤ → ℂ} {C ρ ς ε : ℝ} (hς : 0 < ς)
    (hςρ : 3 * ς < ρ) (hw : ∀ k, DifferentiableOn ℂ (fun z => w z k) U)
    (hwb : ∀ z ∈ U, ∀ k, ‖w z k‖ ≤ C * Real.exp (-(ρ * |(k : ℝ)|))) {G : ℂ → ℂ → ℂ}
    (hG : ∀ z θ, G z θ = ∑' k : ℤ, w z k * cexp (I * (k * θ)))
    (hGb : ∀ z ∈ U, ∀ θ : ℂ, |θ.im| < ρ → ‖G z θ‖ ≤ ε) (hε : ε ≤ ς / 8) {b : ℂ}
    (hb : |b.im| < ρ - 3 * ς) {A : ℂ → ℂ}
    (hA : ∀ z ∈ U, |(A z).im| < ρ - ς ∧ A z - G z (A z) = b) : DifferentiableOn ℂ A U := by
  rcases U.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · rw [he]
    exact differentiableOn_empty
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hGb z₀ hz₀ 0 (by simpa using (by linarith : 0 < ρ)))
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hwb z₀ hz₀ 0)
    simpa using h1
  -- the terms on the strip `|Im θ| ≤ r`, `r < ρ`
  have hterm : ∀ r < ρ, ∀ (k : ℤ), ∀ z ∈ U, ∀ θ : ℂ, |θ.im| ≤ r →
      ‖w z k * cexp (I * (k * θ))‖ ≤ C * Real.exp (-((ρ - r) * |(k : ℝ)|)) := by
    intro r _ k z hz θ hθ
    have h1 : ‖cexp (I * (k * θ))‖ ≤ Real.exp (r * |(k : ℝ)|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have h2 : (I * ((k : ℂ) * θ)).re = -((k : ℝ) * θ.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [h2]
      calc -((k : ℝ) * θ.im) ≤ |(k : ℝ) * θ.im| := neg_le_abs _
        _ = |(k : ℝ)| * |θ.im| := abs_mul _ _
        _ ≤ |(k : ℝ)| * r := by gcongr
        _ = r * |(k : ℝ)| := mul_comm _ _
    rw [norm_mul]
    calc ‖w z k‖ * ‖cexp (I * (k * θ))‖
        ≤ C * Real.exp (-(ρ * |(k : ℝ)|)) * Real.exp (r * |(k : ℝ)|) :=
          mul_le_mul (hwb z hz k) h1 (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-((ρ - r) * |(k : ℝ)|)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hsum : ∀ r < ρ, Summable fun k : ℤ => C * Real.exp (-((ρ - r) * |(k : ℝ)|)) :=
    fun r hr => (summable_exp_abs_int (by linarith)).mul_left C
  -- `G(z, ·)` is holomorphic on the strip and Lipschitz with the constant `1/2`
  have hGd : ∀ z ∈ U, DifferentiableOn ℂ (G z) {θ : ℂ | |θ.im| < ρ} := by
    intro z hz θ hθ
    have hθ' : |θ.im| < ρ := hθ
    obtain ⟨r, h1, h2⟩ := exists_between hθ'
    have h3 : DifferentiableOn ℂ (G z) {θ : ℂ | |θ.im| < r} := by
      rw [show G z = fun θ => ∑' k : ℤ, w z k * cexp (I * (k * θ)) from funext (hG z)]
      exact differentiableOn_tsum_of_summable_norm (hsum r h2)
        (fun k => Differentiable.differentiableOn (by fun_prop)) (isOpen_imStrip r)
        fun k θ hθ => hterm r h2 k z hz θ (le_of_lt hθ)
    exact (h3.differentiableAt ((isOpen_imStrip r).mem_nhds h1)).differentiableWithinAt
  have hLip : ∀ z ∈ U, ∀ θ θ' : ℂ, |θ.im| < ρ - ς → |θ'.im| < ρ - ς →
      ‖G z θ - G z θ'‖ ≤ 1 / 2 * ‖θ - θ'‖ := by
    intro z hz θ θ' hθ hθ'
    have hconv : Convex ℝ {θ : ℂ | |θ.im| < ρ - ς} := by
      have e : {θ : ℂ | |θ.im| < ρ - ς} = Complex.imLm ⁻¹' Ioo (-(ρ - ς)) (ρ - ς) := by
        ext x
        simp [abs_lt]
      rw [e]
      exact (convex_Ioo _ _).linear_preimage _
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (fun x hx => ?_) (fun x hx => ?_)
      hconv hθ' hθ
    · have hx' : |x.im| < ρ := by
        have : |x.im| < ρ - ς := hx
        linarith
      exact (hGd z hz).differentiableAt ((isOpen_imStrip ρ).mem_nhds hx')
    · refine (norm_deriv_le_strip hς (hGd z hz) (hGb z hz) hx).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
  -- the iterations
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℂ → ℂ, S = fun n z => (fun θ => b + G z θ)^[n] b := ⟨_, rfl⟩
  have hS0 : ∀ z, S 0 z = b := fun z => by rw [hS]; rfl
  have hS1 : ∀ n z, S (n + 1) z = b + G z (S n z) := fun n z => by
    rw [hS]
    simp only [Function.iterate_succ_apply']
  have hSim : ∀ n, ∀ z ∈ U, |(S n z).im| ≤ ρ - 2 * ς := by
    intro n z hz
    induction n with
    | zero =>
      rw [hS0]
      linarith
    | succ n ih =>
      rw [hS1, Complex.add_im]
      have h1 := (Complex.abs_im_le_norm _).trans (hGb z hz (S n z) (by linarith))
      calc |b.im + (G z (S n z)).im| ≤ |b.im| + |(G z (S n z)).im| := abs_add_le _ _
        _ ≤ ρ - 2 * ς := by linarith
  have hSh : ∀ n, DifferentiableOn ℂ (S n) U := by
    intro n
    induction n with
    | zero => exact (differentiableOn_const b).congr fun z _ => hS0 z
    | succ n ih =>
      have h1 : DifferentiableOn ℂ (fun z => ∑' k : ℤ, w z k * cexp (I * (k * S n z))) U :=
        differentiableOn_tsum_of_summable_norm (hsum (ρ - 2 * ς) (by linarith))
          (fun k => (hw k).mul ((ih.const_mul _).const_mul _).cexp) hU
          fun k z hz => hterm (ρ - 2 * ς) (by linarith) k z hz _ (hSim n z hz)
      exact ((differentiableOn_const b).add h1).congr fun z _ => by rw [hS1, hG]; rfl
  have hconvS : ∀ n, ∀ z ∈ U, ‖S n z - A z‖ ≤ (1 / 2) ^ n * ε := by
    intro n z hz
    obtain ⟨hA1, hA2⟩ := hA z hz
    induction n with
    | zero =>
      rw [hS0, pow_zero, one_mul]
      have e : b - A z = -G z (A z) := by rw [← hA2]; ring
      rw [e, norm_neg]
      exact hGb z hz _ (by linarith)
    | succ n ih =>
      have e : S (n + 1) z - A z = G z (S n z) - G z (A z) := by
        rw [hS1]
        linear_combination (-1 : ℂ) * hA2
      rw [e, pow_succ]
      refine (hLip z hz _ _ (by linarith [hSim n z hz]) hA1).trans ?_
      linarith
  have hlim : TendstoUniformlyOn S A atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n * ε) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.mul_const ε
    filter_upwards [h0.eventually (gt_mem_nhds he)] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (hconvS n z hz).trans_lt hn
  exact hlim.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hSh) hU

end Separatrix.Dynamics
