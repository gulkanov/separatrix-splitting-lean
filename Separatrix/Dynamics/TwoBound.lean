module

public import Separatrix.Dynamics.TwoSeg

/-!
# Lemma 7.3 for the solution with the weak term

The problem with the weak term. The hypotheses of `det_of_transport` are verified for the
solution of `Dynamics/TwoSol.lean`, with constants that do not depend on `h`.

* `eventually_mul_le`, `exists_threshold`: small `h`.
* `exists_two_sol`: the solution with its modes, as `IsSol` for `K = 1 + zM + τf`.
* `EBt`, `E1t`: the background part and the weak part of `E` on the segment;
  `EBt_norm`, `E1t_norm`, `E_split`.
* `DetFam`, `det_bound_gen`: the bound of the determinant for a family of profiles `c(τ)`.
* `det_bound_one`: **Lemma 7.3 with `N = 1`**: for `|z| ≤ R₀`, `|τ| ≤ A h²`, `|ν| ≤ ν₀ h` and small
  `h`, `|det ∂²_α 𝒟(0, 0)| ≤ C h^{-2} e^{-a/h}`.

In the paper the bound holds for `|τ| ≤ h^P`, `P = Λ + 5 = 98`, because the manifolds are continued
along trajectories with a crude Gronwall estimate. For the solution constructed here `P = 2`: the
weak part of `E` on the segment is at most `η h` with a small constant `η`, which is enough for
Lemma 7.2 (`lemma_7_2_item_4_eta`, `lemma_7_2_item_5_pde_eta`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

theorem eventually_mul_le (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ h : ℝ in 𝓝[>] 0, c * h ≤ d := by
  have h1 : Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => c * h := by fun_prop
    simpa using this.tendsto 0
  exact (h1.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hd)

theorem exists_threshold {P : ℝ → Prop} (h : ∀ᶠ h : ℝ in 𝓝[>] 0, P h) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → P h := by
  obtain ⟨h₁, hh₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨h₁, hh₁, fun h h0 h1 => hsub ⟨h0, h1⟩⟩

namespace Two

/-! ## The solution as `IsSol` -/

theorem cMf_neg (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (k : ℤ × ℤ) :
    cMf M f z τ (-k) = cMf M f z τ k := by
  unfold cMf
  rw [f.coeff_neg]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, M.coeff_neg]

theorem KMf_eq (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) :
    (fun α => 1 + ∑' k, cMf M f z τ k * eK k α) = KMf M f z τ := by
  funext α
  rw [tsum_cMf]
  unfold KMf
  ring

theorem KMf_neg (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (α : ℂ × ℂ) :
    KMf M f z τ (-α) = KMf M f z τ α := by
  rw [← KMf_eq]
  simp only
  congr 1
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (fun k => cMf M f z τ k * eK k (-α))]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, eK_neg, cMf_neg]

theorem summable_cMf (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (σ : ℝ) :
    Summable fun k => wtS σ k * ‖cMf M f z τ k‖ := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos σ k).le (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (norm_cMf_le M f le_rfl le_rfl k) (wtS_pos σ k).le)
    (((summable_aM M ‖z‖ σ).add (summable_bf f ‖τ‖ σ)).congr fun k => ?_)
  ring

/-- **The solution for the profile `zM + τf`** with its modes and as a solution of the
Hamilton–Jacobi equation (6.4), `K = 1 + zM(θ) + τ f(x, θ)`. -/
theorem exists_two_sol {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ σ ϱ₁ ϱ₂ : ℝ}
    (hR₀ : 0 ≤ R₀) (hσ : 0 ≤ σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h r : ℝ, 0 < h → h ≤ 1 → 0 < κ * h → κ * h ≤ 1 → 0 ≤ r →
      K₀ * (h + r) ≤ κ * h → ∀ ν : ℝ, ∃ S S' : ℤ × ℤ → ℝ,
        nrmS σ S ≤ C * (h + r) ∧ nrmS σ S' ≤ C ∧
        (∀ z τ : ℂ, ‖z‖ ≤ R₀ → ‖τ‖ ≤ r →
          Modes (cMf M f z τ) (ν, 1 / h) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S S' ∧
          IsSol (KMf M f z τ) (ν, 1 / h) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (nrmS σ S) (nrmS σ S')
            (TF (cMf M f z τ) (ν, 1 / h)) ∧
          ∀ p ∈ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ×ˢ polyStrip σ,
            dirD (1, 0, 0) (TF (cMf M f z τ) (ν, 1 / h)) p = wF (cMf M f z τ) (ν, 1 / h) p) ∧
        (∀ τ : ℂ, ‖τ‖ ≤ r → ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          DifferentiableOn ℂ (fun z => WT (cMf M f z τ) (ν, 1 / h) k u) (ball 0 R₀) ∧
          DifferentiableOn ℂ (fun z => T1T (cMf M f z τ) (ν, 1 / h) k u) (ball 0 R₀)) ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          DifferentiableOn ℂ (fun τ => WT (cMf M f z τ) (ν, 1 / h) k u) (ball 0 r) ∧
          DifferentiableOn ℂ (fun τ => T1T (cMf M f z τ) (ν, 1 / h) k u) (ball 0 r) := by
  obtain ⟨K₀, C, hK₀, hC, hmain⟩ := exists_two_modes hM f hR₀ hσ hϱ₁ hϱ
  obtain ⟨M₁, -, hmbd⟩ := mWeight_bounded_D hϱ₁ hϱ
  obtain ⟨C₃, -, hm3⟩ := weight_m3 hϱ₁ hϱ
  refine ⟨K₀, C, hK₀, hC, ?_⟩
  intro κ h r hh hh1 hκh hκh1 hr hsm ν
  obtain ⟨S, S', hnS, hnS', hone, hz, hτ⟩ := hmain κ h r hh hh1 hκh hκh1 hr hsm ν
  refine ⟨S, S', hnS, hnS', fun z τ hz' hτ' => ?_, hz, hτ⟩
  have H := hone z τ hz' hτ'
  have h1 := H.isSol isOpen_D (hmbd κ h hκh)
    (fun u hu => cosh_ne_zero_of_D hϱ₁.le hκh.le hu) (Ct := C₃ / (κ * h)) (fun u hu => by
      have := hm3 κ h hκh hκh1 u hu
      linarith) (summable_cMf M f z τ σ)
  rw [KMf_eq] at h1
  exact ⟨H, h1.1, h1.2⟩

/-! ## The two parts of `E` on the segment -/

/-- The background part of `E` on the segment: the modes `(0, ℓ)` at `τ = 0`. -/
def EBt (c₀ : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (yS : ℝ) (ℓ : ℤ) (y : ℝ) : ℂ :=
  eMode c₀ ω (0, ℓ) ((clampY yS y : ℂ) * I)

/-- The weak part of `E` on the segment. -/
def E1t (c c₀ : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (yS : ℝ) (k : ℤ × ℤ) (y : ℝ) : ℂ :=
  eMode c ω k ((clampY yS y : ℂ) * I) - eMode c₀ ω k ((clampY yS y : ℂ) * I)

/-- `Σ_k e^{σ|k|} (S_k + S_{-k}) = 2‖S‖`. -/
theorem hasSum_wt_symm {σ : ℝ} {S : ℤ × ℤ → ℝ} (hS : Summable fun k => wtS σ k * S k) :
    HasSum (fun k => wtS σ k * (S k + S (-k))) (2 * nrmS σ S) := by
  have hw : ∀ k, wtS σ (-k) = wtS σ k := fun k => by
    unfold wtS kabs
    simp
  have h1 : HasSum (fun k => wtS σ k * S k) (nrmS σ S) := hS.hasSum
  have h2 : HasSum (fun k => wtS σ k * S (-k)) (nrmS σ S) := by
    have h3 := (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr h1
    refine h3.congr_fun fun k => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hw]
  have h4 := h1.add h2
  rw [show nrmS σ S + nrmS σ S = 2 * nrmS σ S by ring] at h4
  refine h4.congr_fun fun k => ?_
  ring

section

variable {ω : ℝ × ℝ} {D : Set ℂ} {σ h κ₀ : ℝ}

/-- The norm of the background part: `‖E_B‖_{ρ,1} ≤ 2a‖S‖/h`. -/
theorem EBt_norm {c₀ : ℤ × ℤ → ℂ} {S S' : ℤ × ℤ → ℝ} (H : Modes c₀ ω D σ S S') (hh : 0 < h)
    (hκ₀ : 0 < κ₀) (hκa : κ₀ * h < aSing)
    (hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ D)
    (hWd : ∀ k, DifferentiableOn ℂ (WT c₀ ω k) D) :
    FinNormj σ aSing h 1 (aSing - κ₀ * h) (EBt c₀ ω (aSing - κ₀ * h)) ∧
      normRj σ aSing h 1 (aSing - κ₀ * h) (EBt c₀ ω (aSing - κ₀ * h))
        ≤ 2 * aSing * nrmS σ S / h := by
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hyS1 : aSing - κ₀ * h < aSing := by
    have := mul_pos hκ₀ hh
    linarith
  have ha := aSing_pos
  have hcont : ∀ ℓ, Continuous (EBt c₀ ω (aSing - κ₀ * h) ℓ) := fun ℓ =>
    continuous_eMode_seg hyS0 hyS1 hseg hWd (0, ℓ)
  have hw : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), 0 ≤ (dlt aSing y / h) ^ 1 :=
    fun y hy => (wpow_pos hh hκ₀ hy).le
  have hb : ∀ ℓ : ℤ, supYw aSing h 1 (aSing - κ₀ * h) (EBt c₀ ω (aSing - κ₀ * h) ℓ)
      ≤ aSing / h * (S (0, ℓ) + S (-(0, ℓ))) := by
    intro ℓ
    refine supYw_le hyS0 fun y hy => ?_
    have hy1 : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
    have hy2 : |y| < aSing := lt_of_le_of_lt hy1 hyS1
    have hδ : 0 < dlt aSing y := by unfold dlt; linarith
    have h1 := norm_eMode_le H.bW (0, ℓ) hy2 (hseg y hy1) (by
      rw [neg_iy]
      exact hseg _ (by rwa [abs_neg]))
    have e : EBt c₀ ω (aSing - κ₀ * h) ℓ y = eMode c₀ ω (0, ℓ) ((y : ℂ) * I) := by
      unfold EBt
      rw [clampY_of_mem hy]
    rw [e, pow_one]
    calc dlt aSing y / h * ‖eMode c₀ ω (0, ℓ) ((y : ℂ) * I)‖
        ≤ dlt aSing y / h * (aSing / dlt aSing y * (S (0, ℓ) + S (-(0, ℓ)))) := by
          gcongr
          exact h1
      _ = aSing / h * (S (0, ℓ) + S (-(0, ℓ))) := by field_simp
  have hinj : Function.Injective fun ℓ : ℤ => ((0, ℓ) : ℤ × ℤ) := fun a b hab => by simpa using hab
  have hsym := hasSum_wt_symm H.Ss
  have hwt : ∀ ℓ : ℤ, wtS σ (0, ℓ) = Real.exp (σ * |(ℓ : ℝ)|) := fun ℓ => by
    unfold wtS kabs
    simp
  have hs1 : Summable fun ℓ : ℤ => aSing / h * (wtS σ (0, ℓ) * (S (0, ℓ) + S (-(0, ℓ)))) :=
    (hsym.summable.comp_injective hinj).mul_left _
  have hterm : ∀ ℓ : ℤ, Real.exp (σ * |(ℓ : ℝ)|)
      * supYw aSing h 1 (aSing - κ₀ * h) (EBt c₀ ω (aSing - κ₀ * h) ℓ)
      ≤ aSing / h * (wtS σ (0, ℓ) * (S (0, ℓ) + S (-(0, ℓ)))) := fun ℓ => by
    rw [hwt]
    calc _ ≤ Real.exp (σ * |(ℓ : ℝ)|) * (aSing / h * (S (0, ℓ) + S (-(0, ℓ)))) :=
          mul_le_mul_of_nonneg_left (hb ℓ) (Real.exp_pos _).le
      _ = _ := by ring
  have hs : Summable fun ℓ : ℤ => Real.exp (σ * |(ℓ : ℝ)|)
      * supYw aSing h 1 (aSing - κ₀ * h) (EBt c₀ ω (aSing - κ₀ * h) ℓ) :=
    Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (Real.exp_pos _).le
      (supYw_nonneg' hyS0 hw (hcont ℓ))) hterm hs1
  refine ⟨⟨hcont, hs⟩, ?_⟩
  have hnn : ∀ k, 0 ≤ wtS σ k * (S k + S (-k)) := fun k =>
    mul_nonneg (wtS_pos σ k).le (add_nonneg (H.S0 k) (H.S0 (-k)))
  calc normRj σ aSing h 1 (aSing - κ₀ * h) (EBt c₀ ω (aSing - κ₀ * h))
      ≤ ∑' ℓ : ℤ, aSing / h * (wtS σ (0, ℓ) * (S (0, ℓ) + S (-(0, ℓ)))) := hs.tsum_le_tsum hterm hs1
    _ = aSing / h * ∑' ℓ : ℤ, wtS σ (0, ℓ) * (S (0, ℓ) + S (-(0, ℓ))) := tsum_mul_left
    _ ≤ aSing / h * ∑' k, wtS σ k * (S k + S (-k)) := by
        gcongr
        exact tsum_comp_le_tsum_of_inj hsym.summable hnn hinj
    _ = 2 * aSing * nrmS σ S / h := by rw [hsym.tsum_eq]; ring

/-- The norm of the weak part: `‖E_1‖_ρ ≤ 2aη‖S‖/(κ₀h)` if `|W_k(τ) - W_k(0)| ≤ η m S_k`. -/
theorem E1t_norm {c c₀ : ℤ × ℤ → ℂ} {S : ℤ × ℤ → ℝ} {η : ℝ} (hh : 0 < h)
    (hκ₀ : 0 < κ₀) (hκa : κ₀ * h < aSing) (hη : 0 ≤ η) (hS0 : ∀ k, 0 ≤ S k)
    (hSs : Summable fun k => wtS σ k * S k)
    (hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ D)
    (hWd : ∀ k, DifferentiableOn ℂ (WT c ω k) D) (hWd₀ : ∀ k, DifferentiableOn ℂ (WT c₀ ω k) D)
    (hdiff : ∀ k, ∀ u ∈ D, ‖WT c ω k u - WT c₀ ω k u‖ ≤ mWeight u * (η * S k)) :
    FinNorm σ (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h)) ∧
      normR σ (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h))
        ≤ 2 * aSing * η * nrmS σ S / (κ₀ * h) := by
  have hyS0 : 0 ≤ aSing - κ₀ * h := by linarith
  have hκh := mul_pos hκ₀ hh
  have hyS1 : aSing - κ₀ * h < aSing := by linarith
  have ha := aSing_pos
  have hcont : ∀ k, Continuous (E1t c c₀ ω (aSing - κ₀ * h) k) := fun k =>
    (continuous_eMode_seg hyS0 hyS1 hseg hWd k).sub (continuous_eMode_seg hyS0 hyS1 hseg hWd₀ k)
  have hb : ∀ k, supY (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h) k)
      ≤ aSing * η / (κ₀ * h) * (S k + S (-k)) := by
    intro k
    refine supY_le hyS0 fun y hy => ?_
    have hy1 : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
    have hy2 : |y| < aSing := lt_of_le_of_lt hy1 hyS1
    have hδ : κ₀ * h ≤ dlt aSing y := dlt_pos_of_mem hy
    have h1 := norm_eMode_le (W := fun k u => WT c ω k u - WT c₀ ω k u) (S := fun k => η * S k)
      hdiff k hy2 (hseg y hy1) (by
        rw [neg_iy]
        exact hseg _ (by rwa [abs_neg]))
    have e : E1t c c₀ ω (aSing - κ₀ * h) k y
        = (WT c ω k ((y : ℂ) * I) - WT c₀ ω k ((y : ℂ) * I)
          + (WT c ω (-k) (-((y : ℂ) * I)) - WT c₀ ω (-k) (-((y : ℂ) * I))))
          / (2 * psi0 ((y : ℂ) * I) ^ 2) := by
      unfold E1t eMode
      rw [clampY_of_mem hy]
      ring
    rw [e]
    refine h1.trans ?_
    calc aSing / dlt aSing y * (η * S k + η * S (-k))
        = aSing * η * (S k + S (-k)) / dlt aSing y := by ring
      _ ≤ aSing * η * (S k + S (-k)) / (κ₀ * h) := by
          have := hS0 k
          have := hS0 (-k)
          gcongr
      _ = _ := by ring
  have hsym := hasSum_wt_symm hSs
  have hs1 := hsym.mul_left (aSing * η / (κ₀ * h))
  have hterm : ∀ k, Real.exp (σ * kabs k) * supY (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h) k)
      ≤ aSing * η / (κ₀ * h) * (wtS σ k * (S k + S (-k))) := fun k => by
    calc _ ≤ Real.exp (σ * kabs k) * (aSing * η / (κ₀ * h) * (S k + S (-k))) :=
          mul_le_mul_of_nonneg_left (hb k) (Real.exp_pos _).le
      _ = _ := by unfold wtS; ring
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le
    (supY_nonneg hyS0 (hcont k))) hterm hs1.summable
  refine ⟨⟨hcont, hs⟩, ?_⟩
  calc normR σ (aSing - κ₀ * h) (E1t c c₀ ω (aSing - κ₀ * h))
      ≤ ∑' k, aSing * η / (κ₀ * h) * (wtS σ k * (S k + S (-k))) :=
        hs.tsum_le_tsum hterm hs1.summable
    _ = 2 * aSing * η * nrmS σ S / (κ₀ * h) := by rw [hs1.tsum_eq]; ring

/-- `E_B + E_1` is the function `E`, if the modes at `τ = 0` do not depend on the slow angle. -/
theorem E_split {c c₀ : ℤ × ℤ → ℂ} {S S' : ℤ × ℤ → ℝ} (H : Modes c ω D σ S S')
    (hc₀ : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c₀ k = 0) {yS y : ℝ} (hy : y ∈ Icc (-yS) yS)
    (hyS1 : yS < aSing) (hseg : ∀ y : ℝ, |y| ≤ yS → (y : ℂ) * I ∈ D) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) :
    1 + evalF (embF (EBt c₀ ω yS) + E1t c c₀ ω yS) y α
      = (wF c ω ((y : ℂ) * I, α) + wF c ω (-((y : ℂ) * I), -α))
        / (2 * psi0 ((y : ℂ) * I) ^ 2) := by
  have hy1 : |y| ≤ yS := abs_le.mpr ⟨hy.1, hy.2⟩
  have hy2 : |y| < aSing := lt_of_le_of_lt hy1 hyS1
  rw [← tsum_eMode H (hseg y hy1) (by
    rw [neg_iy]
    exact hseg _ (by rwa [abs_neg])) (psi0_iy_ne_zero hy2) hα]
  congr 1
  unfold evalF
  refine tsum_congr fun k => ?_
  have hsup : k.1 ≠ 0 → ∀ u, eMode c₀ ω k u = 0 := by
    intro hk u
    have hcl : ∀ k l : ℤ × ℤ, l.1 = 0 → (k - l).1 = 0 → k.1 = 0 := by
      intro k l h1 h2
      rw [Prod.fst_sub, h1, sub_zero] at h2
      exact h2
    have h1 := (WT_support (P := fun k => k.1 = 0) (ω := ω) hcl hc₀ k hk u).1
    have h2 := (WT_support (P := fun k => k.1 = 0) (ω := ω) hcl hc₀ (-k) (by simpa using hk) (-u)).1
    unfold eMode
    rw [h1, h2, add_zero, zero_div]
  have e : (embF (EBt c₀ ω yS) + E1t c c₀ ω yS) k y = eMode c ω k ((y : ℂ) * I) := by
    simp only [Pi.add_apply]
    unfold E1t
    rw [clampY_of_mem hy]
    by_cases hk : k.1 = 0
    · have h1 : embF (EBt c₀ ω yS) k y = eMode c₀ ω k ((y : ℂ) * I) := by
        have h2 : k = (0, k.2) := Prod.ext hk rfl
        rw [h2, embF_zero_fst]
        unfold EBt
        rw [clampY_of_mem hy]
      rw [h1]
      ring
    · rw [embF_of_ne _ hk, hsup hk]
      simp
  rw [e]
  rfl

end

/-! ## The bound of the determinant -/

/-- The difference of a holomorphic function at `τ` and at `0`: `|f(τ) - f(0)| ≤ 2M|τ|/r` for
`|τ| < r/2` if `|f| ≤ M` for `|τ| < r`. -/
theorem norm_sub_zero_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hM : ∀ τ ∈ ball (0 : ℂ) r, ‖f τ‖ ≤ M) {τ : ℂ} (hτ : ‖τ‖ < r / 2) :
    ‖f τ - f 0‖ ≤ 2 * ‖τ‖ / r * M := by
  have hsub : ∀ w ∈ ball (0 : ℂ) (r / 2), closedBall w (r / 2) ⊆ ball (0 : ℂ) r := by
    intro w hw x hx
    rw [mem_ball_zero_iff] at hw ⊢
    rw [mem_closedBall, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - w‖ + ‖w‖ := norm_add_le _ _
      _ < r := by linarith
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := ball (0 : ℂ) (r / 2))
    (C := M / (r / 2)) (x := 0) (y := τ) (fun w hw => hf.differentiableAt
      (isOpen_ball.mem_nhds (hsub w hw (mem_closedBall_self (by positivity)))))
    (fun w hw => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hf.diffContOnCl_ball (hsub w hw)) fun x hx => hM x (hsub w hw (sphere_subset_closedBall hx)))
    (convex_ball 0 _) (mem_ball_self (by positivity)) (mem_ball_zero_iff.mpr hτ)
  rw [sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- The derivative of an even function at zero vanishes. -/
theorem fderiv_even_zero {G : ℂ × ℂ → ℂ} (hG : ∀ α, G (-α) = G α) : fderiv ℂ G 0 = 0 := by
  by_cases hd : DifferentiableAt ℂ G 0
  · have h1 : HasFDerivAt G (fderiv ℂ G 0) (-(0 : ℂ × ℂ)) := by
      rw [neg_zero]
      exact hd.hasFDerivAt
    have h2 := h1.comp (0 : ℂ × ℂ) (hasFDerivAt_id (0 : ℂ × ℂ)).neg
    have h3 : (G ∘ Neg.neg) = G := funext fun α => hG α
    rw [h3] at h2
    have h4 := h2.unique hd.hasFDerivAt
    ext
    · have h5 := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ => L (1, 0)) h4
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        map_neg] at h5
      have h6 : fderiv ℂ G 0 (1, 0) = 0 := by linear_combination (-1 / 2 : ℂ) * h5
      simpa using h6
    · have h5 := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ => L (0, 1)) h4
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        map_neg] at h5
      have h6 : fderiv ℂ G 0 (0, 1) = 0 := by linear_combination (-1 / 2 : ℂ) * h5
      simpa using h6
  · exact fderiv_zero_of_not_differentiableAt hd

theorem Dsym_zero_neg (F : ℂ × ℂ × ℂ → ℂ) (α : ℂ × ℂ) : Dsym F 0 (-α) = Dsym F 0 α := by
  unfold Dsym
  rw [neg_zero, neg_neg, add_comm]

/-- The solution is `2π`-periodic in the fast angle. -/
theorem TF_add_two_pi (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (u x θ : ℂ) :
    TF c ω (u, x, θ + 2 * π) = TF c ω (u, x, θ) := by
  unfold TF
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  unfold eK
  have e : I * (k.1 * x + k.2 * (θ + 2 * π))
      = I * (k.1 * x + k.2 * θ) + (k.2 : ℂ) * (2 * π * I) := by
    ring
  change cexp (I * (k.1 * x + k.2 * (θ + 2 * π))) = cexp (I * (k.1 * x + k.2 * θ))
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The modes `W_k` are holomorphic on `D`. -/
theorem Modes.holoW {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ : ℝ} {S S' : ℤ × ℤ → ℝ}
    (H : Modes c ω D σ S S') (hD : IsOpen D) (k : ℤ × ℤ) : DifferentiableOn ℂ (WT c ω k) D := by
  have h1 : DifferentiableOn ℂ (T1T c ω k) D := fun v hv =>
    (H.dT k v hv).differentiableAt.differentiableWithinAt
  exact (h1.deriv hD).congr fun v hv => (H.dT k v hv).deriv.symm

section

variable {c : ℂ → ℤ × ℤ → ℂ} {K : ℂ × ℂ → ℂ} {τ : ℂ} {ν h κ₀ C : ℝ} {D : Set ℂ}
  {S S' S₀ S₀' : ℤ × ℤ → ℝ}

/-- **The hypotheses of Lemma 7.2 for the solution on the segment**: `‖E_B‖_{ρ,1} ≤ 2aC`,
`‖E_1‖_ρ ≤ ηh`, `|⟨E_B⟩| ≤ 2a²C² (h/δ)²`, for a one-parameter family of profiles `c(τ)`. -/
theorem seg_hyp {A η : ℝ} (hh : 0 < h) (hD : IsOpen D) (hκ₀ : 1 ≤ κ₀) (hκa : κ₀ * h < aSing)
    (hC : 0 < C) (hA : 0 ≤ A) (hc00 : c 0 0 = 0) (hsA : 8 * aSing * C * A ≤ η * κ₀)
    (hτ : ‖τ‖ ≤ A * h ^ 2) (hτ2 : ‖τ‖ < h / 2) (hnS : nrmS 1 S ≤ C * (h + h))
    (hnS₀ : nrmS 1 S₀ ≤ C * (h + 0))
    (hone : ∀ τ' : ℂ, ‖τ'‖ ≤ h → Modes (c τ') (ν, 1 / h) D 1 S S')
    (H₀ : Modes (c 0) (ν, 1 / h) D 1 S₀ S₀')
    (hhol : ∀ k, ∀ u ∈ D,
      DifferentiableOn ℂ (fun τ => WT (c τ) (ν, 1 / h) k u) (ball 0 h))
    (hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ D) :
    (FinNormj 1 aSing h 1 (aSing - κ₀ * h)
        (EBt (c 0) (ν, 1 / h) (aSing - κ₀ * h)) ∧
      normRj 1 aSing h 1 (aSing - κ₀ * h)
        (EBt (c 0) (ν, 1 / h) (aSing - κ₀ * h)) ≤ 2 * aSing * C) ∧
    (FinNorm 1 (aSing - κ₀ * h)
        (E1t (c τ) (c 0) (ν, 1 / h) (aSing - κ₀ * h)) ∧
      normR 1 (aSing - κ₀ * h)
        (E1t (c τ) (c 0) (ν, 1 / h) (aSing - κ₀ * h)) ≤ η * h) ∧
    ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      ‖EBt (c 0) (ν, 1 / h) (aSing - κ₀ * h) 0 v‖
        ≤ 2 * aSing ^ 2 * C ^ 2 * (h / dlt aSing v) ^ 2 := by
  have ha := aSing_pos
  have hκ0 : 0 < κ₀ := by linarith
  have hyS1 : aSing - κ₀ * h < aSing := by
    have := mul_pos hκ0 hh
    linarith
  have H := hone τ (by linarith)
  have hSn0 : 0 ≤ nrmS 1 S := nrmS_nonneg H.S0
  have hSn₀ : 0 ≤ nrmS 1 S₀ := nrmS_nonneg H₀.S0
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hEB, hEBn⟩ := EBt_norm H₀ hh hκ0 hκa hseg (H₀.holoW hD)
    refine ⟨hEB, hEBn.trans ?_⟩
    rw [div_le_iff₀ hh]
    calc 2 * aSing * nrmS 1 S₀ ≤ 2 * aSing * (C * (h + 0)) := by gcongr
      _ = 2 * aSing * C * h := by ring
  · have hdiff : ∀ k, ∀ u ∈ D,
        ‖WT (c τ) (ν, 1 / h) k u - WT (c 0) (ν, 1 / h) k u‖
          ≤ mWeight u * (2 * ‖τ‖ / h * S k) := by
      intro k u hu
      refine (norm_sub_zero_le (f := fun τ => WT (c τ) (ν, 1 / h) k u) (r := h)
        (M := mWeight u * S k) hh (hhol k u hu) (fun τ' hτ' =>
          (hone τ' (mem_ball_zero_iff.mp hτ').le).bW k u hu) hτ2).trans (le_of_eq ?_)
      ring
    obtain ⟨hE1, hE1n⟩ := E1t_norm (c := c τ) (c₀ := c 0) (ω := (ν, 1 / h))
      (σ := 1) (S := S) (η := 2 * ‖τ‖ / h) hh hκ0 hκa (by positivity) H.S0 H.Ss hseg
      (H.holoW hD) (H₀.holoW hD) hdiff
    refine ⟨hE1, hE1n.trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    calc 2 * aSing * (2 * ‖τ‖ / h) * nrmS 1 S
        ≤ 2 * aSing * (2 * (A * h ^ 2) / h) * (C * (h + h)) := by gcongr
      _ = (8 * aSing * C * A) * h ^ 2 := by field_simp; ring
      _ ≤ (η * κ₀) * h ^ 2 := by gcongr
      _ = η * h * (κ₀ * h) := by ring
  · intro v hv
    have hv1 : |v| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hv.1, hv.2⟩
    have h1 := norm_eMode_zero_le H₀ zero_le_one hc00 (lt_of_le_of_lt hv1 hyS1) (hseg v hv1) (by
      rw [neg_iy]
      exact hseg _ (by rwa [abs_neg]))
    have hδ : 0 < dlt aSing v := lt_of_lt_of_le (by positivity) (dlt_pos_of_mem hv)
    unfold EBt
    rw [clampY_of_mem hv]
    refine h1.trans ?_
    calc 2 * aSing ^ 2 * nrmS 1 S₀ ^ 2 / dlt aSing v ^ 2
        ≤ 2 * aSing ^ 2 * (C * (h + 0)) ^ 2 / dlt aSing v ^ 2 := by gcongr
      _ = 2 * aSing ^ 2 * C ^ 2 * (h / dlt aSing v) ^ 2 := by field_simp; ring

/-- **The transport equation and the bound of `𝒟`** on the segment for the solution. -/
theorem seg_transport (hh : 0 < h) (hh1 : h ≤ 1) (hκ₀ : 1 ≤ κ₀) (hC : 0 < C)
    (hc0 : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c 0 k = 0) (hKn : ∀ α, K (-α) = K α)
    (hnS : nrmS 1 S ≤ C * (h + h)) (hnS' : nrmS 1 S' ≤ C)
    (H : Modes (c τ) (ν, 1 / h) D 1 S S')
    (hIs : IsSol (K) (ν, 1 / h) D 1 (nrmS 1 S) (nrmS 1 S')
      (TF (c τ) (ν, 1 / h)))
    (hwF : ∀ p ∈ D ×ˢ polyStrip 1, dirD (1, 0, 0) (TF (c τ) (ν, 1 / h)) p
      = wF (c τ) (ν, 1 / h) p)
    (hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ D) {y : ℝ}
    (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip 1) :
    (HasFDerivAt (fun p : ℝ × (ℂ × ℂ) =>
        Dsym (TF (c τ) (ν, 1 / h)) ((p.1 : ℂ) * I) p.2)
        (fderiv ℝ (fun p : ℝ × (ℂ × ℂ) =>
          Dsym (TF (c τ) (ν, 1 / h)) ((p.1 : ℂ) * I) p.2) (y, α)) (y, α) ∧
      HasFDerivAt (Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I))
        (fderiv ℂ (Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I)) α) α ∧
      (1 + evalF (embF (EBt (c 0) (ν, 1 / h) (aSing - κ₀ * h))
          + E1t (c τ) (c 0) (ν, 1 / h) (aSing - κ₀ * h)) y α)
          * (-I * fderiv ℝ (fun p : ℝ × (ℂ × ℂ) =>
            Dsym (TF (c τ) (ν, 1 / h)) ((p.1 : ℂ) * I) p.2) (y, α) (1, 0))
        + fderiv ℂ (Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I)) α
          ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0) ∧
    ‖Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I) α‖
      ≤ (8 * C + 32 * aSing ^ 3 * C) / h := by
  have ha := aSing_pos
  have hκ0 : 0 < κ₀ := by linarith
  have hyS1 : aSing - κ₀ * h < aSing := by
    have := mul_pos hκ0 hh
    linarith
  have hy1 : |y| ≤ aSing - κ₀ * h := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
  have hyD := hseg y hy1
  have hyD' : -((y : ℂ) * I) ∈ D := by
    rw [neg_iy]
    exact hseg _ (by rwa [abs_neg])
  constructor
  · obtain ⟨L, Dα, hL, hDα, -, heq⟩ := transport_seg hIs hKn (lt_of_le_of_lt hy1 hyS1) hyD hyD' hα
    rw [hL.fderiv, hDα.fderiv, E_split H hc0 (Ioo_subset_Icc_self hy) hyS1 hseg hα,
      ← hwF _ ⟨hyD, hα⟩,
      ← hwF _ ⟨hyD', neg_mem_polyStrip hα⟩]
    exact ⟨hL, hDα, heq⟩
  · have hδ : κ₀ * h ≤ dlt aSing y := dlt_pos_of_mem (Ioo_subset_Icc_self hy)
    have hn0 : 0 ≤ nrmS 1 S := nrmS_nonneg H.S0
    have h1 := norm_Dsym_seg_le hIs hKn hn0 (by positivity : 0 < κ₀ * h)
      (lt_of_le_of_lt hy1 hyS1) (fun v hv => hseg v (hv.trans hy1)) hδ hα
    refine h1.trans ?_
    have h2 : 1 ≤ κ₀ ^ 2 := by nlinarith
    have h3 : 8 * C ≤ 8 * C / h := by
      rw [le_div_iff₀ hh]
      nlinarith
    calc 8 * nrmS 1 S' + 16 * aSing ^ 3 * nrmS 1 S / (κ₀ * h) / dlt aSing y
        ≤ 8 * C + 16 * aSing ^ 3 * (C * (h + h)) / (κ₀ * h) / (κ₀ * h) := by gcongr
      _ = 8 * C + 32 * aSing ^ 3 * C / (κ₀ ^ 2 * h) := by field_simp; ring
      _ ≤ 8 * C / h + 32 * aSing ^ 3 * C / (1 * h) := by gcongr
      _ = (8 * C + 32 * aSing ^ 3 * C) / h := by ring

end

/-- `𝒟(u, ·)` is `2π`-periodic in the fast angle. -/
theorem Dsym_TF_periodic (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (u : ℂ) (α : ℂ × ℂ) :
    Dsym (TF c ω) u (α.1, α.2 + 2 * π) = Dsym (TF c ω) u α := by
  unfold Dsym
  have h1 : -((α.1, α.2 + 2 * π) : ℂ × ℂ) = (-α.1, -α.2 - 2 * π) := by
    ext
    · simp
    · simp only [Prod.snd_neg]
      ring
  have h2 := TF_add_two_pi c ω (-u) (-α.1) (-α.2 - 2 * π)
  rw [sub_add_cancel] at h2
  rw [h1, TF_add_two_pi, ← h2]
  rfl

/-- The conditions on `κ₀`, `η` and `h` in `det_of_transport`. -/
theorem small_conditions {AE A0 κ₀ ν₀ h ν η : ℝ} (hh : 0 < h) (hh4 : 4 * h ≤ 1) (hη0 : 0 < η)
    (hη : 512 * aSing * η ≤ 1) (hη4 : η ≤ 1 / 4)
    (hκ2 : 2304 * AE ≤ κ₀) (hκ4 : 3 ≤ κ₀) (hν : |ν| ≤ ν₀ * h)
    (hs5 : ν₀ * (aSing + 1) * h ≤ 5 / 16)
    (hs7 : 18 * AE / aSing * h ≤ 4 / 128) (hs8 : (3 + κ₀) * h ≤ aSing)
    (hs9 : ν₀ * h ≤ 1) (hκ3 : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) :
    AE / κ₀ + η * h ≤ 1 / 8 ∧ |ν| ≤ 1 / h ∧ 18 * AE / κ₀ + 4 * aSing * η ≤ 1 / 8 / 8 ∧
      2 * (A0 + 20 * AE ^ 2) ≤ κ₀ ∧ 8 * aSing * η ≤ 1 ∧
      |ν| * (aSing + h) ≤ (1 - 3 * (1 / 8)) / 2 ∧
      18 * AE * (h / aSing) + 4 * aSing * η ≤ (1 - 3 * (1 / 8)) / 16 ∧
      (1 - 3 * (1 / 8)) / 2 + 2 ≤ (aSing - κ₀ * h) / h := by
  have ha := aSing_pos
  have hκ0 : 0 < κ₀ := by linarith
  have haη : 0 < aSing * η := mul_pos ha hη0
  refine ⟨?_, ?_, ?_, hκ3, by nlinarith, ?_, ?_, ?_⟩
  · have h1 : AE / κ₀ ≤ 1 / 40 := by
      rw [div_le_div_iff₀ hκ0 (by norm_num)]
      linarith
    nlinarith
  · refine hν.trans (hs9.trans ?_)
    rw [le_div_iff₀ hh]
    linarith
  · have h1 : 18 * AE / κ₀ ≤ 1 / 128 := by
      rw [div_le_div_iff₀ hκ0 (by norm_num)]
      linarith
    linarith
  · have h1 : |ν| * (aSing + h) ≤ ν₀ * h * (aSing + 1) := by
      refine mul_le_mul hν (by linarith) (by positivity) ((abs_nonneg ν).trans hν)
    have h2 : ν₀ * h * (aSing + 1) = ν₀ * (aSing + 1) * h := by ring
    rw [h2] at h1
    linarith
  · have h1 : 18 * AE * (h / aSing) = 18 * AE / aSing * h := by ring
    rw [h1]
    linarith
  · rw [le_div_iff₀ hh]
    nlinarith

/-- The facts about a one-parameter family of profiles `c(τ)`, `|τ| ≤ h`, used in the bound of the
determinant: `c(0)` has zero mean and does not depend on the slow angle, `K(τ, ·)` is even, and the
solutions with the profiles `c(τ)` have the bounds of `exists_two_sol` with `κ = 2K₀`. -/
structure DetFam (C K₀ h ν : ℝ) (c : ℂ → ℤ × ℤ → ℂ) (K : ℂ → ℂ × ℂ → ℂ) : Prop where
  mean : c 0 0 = 0
  zero_fst : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c 0 k = 0
  even : ∀ τ α, K τ (-α) = K τ α
  sol : ∃ S S' : ℤ × ℤ → ℝ, nrmS 1 S ≤ C * (h + h) ∧ nrmS 1 S' ≤ C ∧
    (∀ τ : ℂ, ‖τ‖ ≤ h → Modes (c τ) (ν, 1 / h) (Dloc 1 ∪ Dout 2 (2 * K₀) h) 1 S S' ∧
      IsSol (K τ) (ν, 1 / h) (Dloc 1 ∪ Dout 2 (2 * K₀) h) 1 (nrmS 1 S) (nrmS 1 S')
        (TF (c τ) (ν, 1 / h)) ∧
      ∀ p ∈ (Dloc 1 ∪ Dout 2 (2 * K₀) h) ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (c τ) (ν, 1 / h)) p = wF (c τ) (ν, 1 / h) p) ∧
    ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 (2 * K₀) h,
      DifferentiableOn ℂ (fun τ => WT (c τ) (ν, 1 / h) k u) (ball 0 h)
  sol₀ : ∃ S₀ S₀' : ℤ × ℤ → ℝ, nrmS 1 S₀ ≤ C * (h + 0) ∧
    Modes (c 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 (2 * K₀) h) 1 S₀ S₀'

/-- **Lemma 7.3 with `N = 1` for a family of profiles**: there are `C'` and `h₁ > 0`, depending only
on the constants `K₀`, `C`, `ν₀`, `A`, such that for `0 < h < h₁`, `|ν| ≤ ν₀ h`, every family with
the properties `DetFam` and `|τ| ≤ A h²` the Hessian determinant of `𝒟(0, α) = T(0, α) + T(0, -α)`
at `α = 0` is at most `C' h^{-2} e^{-a/h}`. The weak part of `E` is of order `|τ|/(κ₀h)`, and
Lemma 7.2 is used with `‖E_1‖ ≤ ηh`, `η = 1/(512a)`. -/
theorem det_bound_gen {K₀ C ν₀ A : ℝ} (hK₀ : 1 ≤ K₀) (hC : 0 < C) (hA : 0 ≤ A) :
    ∃ C' h₁ : ℝ, 0 ≤ C' ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ (c : ℂ → ℤ × ℤ → ℂ) (K : ℂ → ℂ × ℂ → ℂ), DetFam C K₀ h ν c K → ∀ τ : ℂ,
        ‖τ‖ ≤ A * h ^ 2 → ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C' / h ^ 2 * Real.exp (-(aSing / h)) := by
  have ha := aSing_pos
  have ha1 : 1 ≤ aSing := one_le_aSing
  -- the constants
  obtain ⟨η, hη⟩ : ∃ x, x = 1 / (512 * aSing) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηa : 512 * aSing * η ≤ 1 := by
    rw [hη]
    field_simp
    exact le_rfl
  have hη4 : η ≤ 1 / 4 := by nlinarith
  obtain ⟨AE, hAE⟩ : ∃ x, x = 2 * aSing * C := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ x, x = 2 * aSing ^ 2 * C ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ x, x = 2 * K₀ + 3 + 2304 * AE + 2 * (A0 + 20 * AE ^ 2)
      + 8 * aSing * C * A / η := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ x, x = 8 * C + 32 * aSing ^ 3 * C := ⟨_, rfl⟩
  have hAE0 : 0 ≤ AE := by rw [hAE]; positivity
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hP1 : 0 ≤ 2304 * AE := by positivity
  have hP2 : 0 ≤ 2 * (A0 + 20 * AE ^ 2) := by positivity
  have hP3 : 0 ≤ 8 * aSing * C * A / η := by positivity
  have hκ1 : 2 * K₀ + 1 ≤ κ₀ := by linarith
  have hκ2 : 2304 * AE ≤ κ₀ := by linarith
  have hκ3 : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀ := by linarith
  have hκ4 : 3 ≤ κ₀ := by linarith
  have hκ5 : 8 * aSing * C * A ≤ η * κ₀ := by
    have h1 : 8 * aSing * C * A / η ≤ κ₀ := by linarith
    rw [div_le_iff₀ hη0] at h1
    linarith
  have hκ0 : 0 < κ₀ := by linarith
  -- small `h`
  obtain ⟨h₁, hh₁, hsmall⟩ := exists_threshold (((eventually_mul_le 4 one_pos).and
    (eventually_mul_le (4 * A) one_pos)).and ((eventually_mul_le (ν₀ * (aSing + 1))
      (by norm_num : (0 : ℝ) < 5 / 16)).and
      ((eventually_mul_le (18 * AE / aSing) (by norm_num : (0 : ℝ) < 4 / 128)).and
        ((eventually_mul_le (3 + κ₀) ha).and (eventually_mul_le ν₀ one_pos)))))
  refine ⟨25 / 4 * cDet (5 / 8) * CB ^ 2 * Real.exp κ₀, h₁, by
    have := cDet_nonneg (5 / 8)
    positivity, hh₁, ?_⟩
  intro h hh hlt ν hν c K H τ hτ
  obtain ⟨⟨hs1, hs4⟩, hs5, hs7, hs8, hs9⟩ := hsmall h hh hlt
  have hh4 : h ≤ 1 / 4 := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hκa : κ₀ * h < aSing := by nlinarith
  obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := H.sol
  obtain ⟨S₀, S₀', hnS₀, H₀⟩ := H.sol₀
  have hτ2 : ‖τ‖ < h / 2 := by
    refine lt_of_le_of_lt hτ ?_
    calc A * h ^ 2 = (4 * A * h) * (h / 4) := by ring
      _ ≤ 1 * (h / 4) := by gcongr
      _ < h / 2 := by linarith
  obtain ⟨Hτ, hIs, hwF⟩ := hone τ (by linarith)
  -- the segment
  have hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ Dloc 1 ∪ Dout 2 (2 * K₀) h := by
    intro y hy
    refine seg_mem_D two_pos (lt_of_le_of_lt hy ?_)
    have : (2 * K₀ + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ1 hh.le
    linarith
  obtain ⟨⟨hEB, hEBn⟩, ⟨hE1, hE1n⟩, hmean⟩ := seg_hyp hh isOpen_D (by linarith) hκa hC hA H.mean hκ5
    hτ hτ2 hnS hnS₀ (fun τ' hτ' => (hone τ' hτ').1) H₀ hpar hseg
  have hTr := fun (y : ℝ) (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) (α : ℂ × ℂ)
      (hα : α ∈ polyStrip (1 - 1 / 8)) =>
    seg_transport hh hh1 (by linarith) hC H.zero_fst (H.even τ) hnS hnS' Hτ hIs hwF hseg hy
      (polyStrip_mono (by norm_num) hα)
  rw [← hAE] at hEBn
  rw [← hA0] at hmean
  rw [← hCB] at hTr
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := small_conditions hh hs1 hη0 hηa hη4 hκ2 hκ4 hν hs5 hs7
    hs8 hs9 hκ3
  have h0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  have hdet := det_of_transport (B := CB / h) zero_le_one hh hh4 hη4 (by linarith) hκa hEB hEBn hE1
    hE1n (by linarith) c1 le_rfl c2 (by norm_num) c3 (by norm_num) hA00 hmean c4 c5 c6 c7 c8
    (fun y hy α hα => (hTr y hy α hα).1) (fun y hy α hα => (hTr y hy α hα).2)
    (fun y _ α _ => Dsym_TF_periodic _ _ _ α)
    (by
      rw [h0]
      exact fderiv_even_zero (Dsym_zero_neg _))
  rw [h0] at hdet
  refine hdet.trans (le_of_eq ?_)
  have e1 : (1 : ℝ) - 3 * (1 / 8) = 5 / 8 := by norm_num
  have e2 : -((aSing - κ₀ * h) / h) = κ₀ + -(aSing / h) := by field_simp; ring
  rw [e1, e2, Real.exp_add]
  field_simp

/-- **Lemma 7.3 with `N = 1` for the solution with the weak term**: there are `C` and `h₁ > 0` such
that for `0 < h < h₁`, `|z| ≤ R₀`, `|τ| ≤ A h²`, `|ν| ≤ ν₀ h` the Hessian determinant of
`𝒟(0, α) = T(0, α) + T(0, -α)` at `α = 0` is at most `C h^{-2} e^{-a/h}`. -/
theorem det_bound_one {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ ν₀ A : ℝ}
    (hR₀ : 0 ≤ R₀) (hA : 0 ≤ A) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ z τ : ℂ, ‖z‖ ≤ R₀ →
      ‖τ‖ ≤ A * h ^ 2 → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖(hessM (Dsym (TF (cMf M f z τ) (ν, 1 / h)) 0) 0).det‖
          ≤ C / h ^ 2 * Real.exp (-(aSing / h)) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol hM f (R₀ := R₀) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 2)
    hR₀ zero_le_one one_pos one_lt_two
  obtain ⟨C', h₁, hC', hh₁, hb⟩ := det_bound_gen (ν₀ := ν₀) hK₀ hC hA
  obtain ⟨h₂, hh₂, hsmall⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le (2 * K₀) one_pos))
  refine ⟨C', min h₁ h₂, hC', lt_min hh₁ hh₂, fun h hh hlt z τ hz hτ ν hν => ?_⟩
  obtain ⟨hh1, hκh1⟩ := hsmall h hh (hlt.trans_le (min_le_right _ _))
  have hκh : 0 < 2 * K₀ * h := by positivity
  refine hb h hh (hlt.trans_le (min_le_left _ _)) ν hν (fun τ => cMf M f z τ)
    (fun τ => KMf M f z τ) ⟨?_, fun k hk => ?_, fun τ α => KMf_neg M f z τ α, ?_, ?_⟩ τ hτ
  · unfold cMf
    have h1 : M.coeff 0 = 0 := hM
    simp [h1]
  · unfold cMf
    rw [ite_eq_right hk]
    simp
  · obtain ⟨S, S', hnS, hnS', hone, -, hpar⟩ := hsol (2 * K₀) h h hh (by linarith) hκh hκh1 hh.le
      (by linarith) ν
    exact ⟨S, S', hnS, hnS', fun τ hτ => hone z τ hz hτ, fun k u hu => (hpar z hz k u hu).1⟩
  · obtain ⟨S₀, S₀', hnS₀, -, hone₀, -, -⟩ := hsol (2 * K₀) h 0 hh (by linarith) hκh hκh1 le_rfl
      (by nlinarith) ν
    exact ⟨S₀, S₀', hnS₀, (hone₀ z 0 hz (by rw [norm_zero])).1⟩

end Two

end Separatrix.Dynamics
