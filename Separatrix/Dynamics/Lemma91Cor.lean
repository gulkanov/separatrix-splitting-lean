module

public import Separatrix.Dynamics.Lemma91TSol
public import Separatrix.Dynamics.Lemma92Item1

/-!
# Corollaries of Lemma 9.1 for the solution of (E1): Lemma 9.2, item 1, and formula (10.3)

* `lemma_9_1_finite`: Lemma 9.1 with common constants for the harmonics `|j|, |ℓ| ≤ n`, `ℓ` odd.
* `Pu_fun_analytic_nu`, `Ps_fun_analytic_nu`: `𝒫^b(u, x, θ; ν, z)` is analytic in `(ν, θ, z)`.
* `Rp_fun`, `Gh_fun`: `R_p(0, θ; z) = Σ_ℓ p̂_ℓ R_{e^{iℓθ}}(0, θ; z)` over odd `ℓ` and
  `G_h(z) = -∂²_θ R_p(0, θ; z)|_{θ = 0}/(2 L_h)` (formula (9.8)).
* `lemma_9_2_item1_TSol`: **Lemma 9.2, item 1**: `G_h` is analytic and `|G_h| ≤ C₁₀` on `|z| < R₀`.
* `firstVarO`: the odd part `R_O(x, θ) = Σ_{j, ℓ odd} f̂_{j,ℓ} R_{e^{i(jx + ℓθ)}}(0, x, θ)` of the
  first variation (Section 10.1, Step 2).
* `formula_10_3_TSol`: **formula (10.3)**: `R_O` is analytic near zero and `|H_O| ≤ C L_h`,
  `H_O = ∂²_α R_O(0, 0)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **Lemma 9.1 with common constants** for finitely many harmonics `e^{i(jx + ℓθ)}`, `|j| ≤ n`,
`|ℓ| ≤ n`, `ℓ` odd, and `n ν₁ ≤ 1/4`. -/
theorem lemma_9_1_finite {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS)
    {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) (n : ℕ) {ν₁ : ℝ}
    (hν₁0 : 0 ≤ ν₁) (hν₁ : (n : ℝ) * ν₁ ≤ 1 / 4) :
    ∃ κS : ℝ, ∀ κ : ℝ, κS ≤ κ → ∃ h₉ C₉ : ℝ, 0 < h₉ ∧ 0 ≤ C₉ ∧ ∀ h : ℝ, 0 < h → h < h₉ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ σ ϱ₁ tS κ h W → ∀ z : ℂ, ‖z‖ < R₀ →
        ∀ ν : ℂ, ‖ν‖ ≤ ν₁ → ∀ j ∈ Finset.Icc (-(n : ℤ)) n, ∀ ℓ ∈ Finset.Icc (-(n : ℤ)) n, Odd ℓ →
          ∀ x θ : ℂ, |x.im| < (ρ - 3 * ς) / 8 → |θ.im| < (ρ - 3 * ς) / 8 →
            ‖Pu_fun W j ℓ ν h z (0, x, θ) - Ps_fun W j ℓ ν h z (0, x, θ)‖ ≤ C₉ * Lh h := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), S = Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n :=
    ⟨_, rfl⟩
  have hall : ∀ q : ℤ × ℤ, ∃ κS : ℝ, ∀ κ : ℝ, κS ≤ κ → ∃ h₉ C₉ : ℝ, 0 < h₉ ∧ 0 ≤ C₉ ∧
      (q ∈ S → Odd q.2 → ∀ h : ℝ, 0 < h → h < h₉ → ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        IsLabelFam g R₀ σ ϱ₁ tS κ h W → ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          ∀ x θ : ℂ, |x.im| < (ρ - 3 * ς) / 8 → |θ.im| < (ρ - 3 * ς) / 8 →
            ‖Pu_fun W q.1 q.2 ν h z (0, x, θ) - Ps_fun W q.1 q.2 ν h z (0, x, θ)‖
              ≤ C₉ * Lh h) := by
    intro q
    by_cases hq : q ∈ S ∧ Odd q.2
    · have hq1 : |(q.1 : ℝ)| ≤ n := by
        have h1 := hq.1
        rw [hS, Finset.mem_product, Finset.mem_Icc] at h1
        rw [abs_le]
        exact ⟨by exact_mod_cast h1.1.1, by exact_mod_cast h1.1.2⟩
      obtain ⟨κS, h1⟩ := lemma_9_1_of_W hR₀ hg hg2 hσ hϱ₁ htS hρσ hς hςρ q.1 q.2 hq.2
        (ν₁ := ν₁) ((mul_le_mul_of_nonneg_right hq1 hν₁0).trans hν₁)
      refine ⟨κS, fun κ hκ => ?_⟩
      obtain ⟨h₉, C₉, hh₉, hC₉, h2⟩ := h1 κ hκ
      exact ⟨h₉, C₉, hh₉, hC₉, fun _ _ => h2⟩
    · exact ⟨0, fun κ _ => ⟨1, 0, one_pos, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩⟩
  choose κS hκS using hall
  refine ⟨∑ q ∈ S, |κS q|, fun κ hκ => ?_⟩
  have hle : ∀ q : S, κS q ≤ κ := fun q => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun q => |κS q|) (fun i _ => abs_nonneg _) q.property).trans hκ)
  have hall2 := fun q : S => hκS q κ (hle q)
  choose h₉ C₉ hh₉ hC₉ hb using hall2
  have hsum : 0 ≤ ∑ q : S, 1 / h₉ q :=
    Finset.sum_nonneg fun q _ => (one_div_pos.mpr (hh₉ q)).le
  refine ⟨1 / (1 + ∑ q : S, 1 / h₉ q), ∑ q : S, C₉ q, by positivity,
    Finset.sum_nonneg fun q _ => hC₉ q, ?_⟩
  intro h hh hlt W hW z hz ν hν j hj ℓ hℓ hodd x θ hx hθ
  obtain ⟨q, hq⟩ : ∃ q : S, (q : ℤ × ℤ) = (j, ℓ) :=
    ⟨⟨(j, ℓ), by rw [hS]; exact Finset.mk_mem_product hj hℓ⟩, rfl⟩
  have hlq : h < h₉ q := by
    refine hlt.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / h₉ q ≤ ∑ q : S, 1 / h₉ q := Finset.single_le_sum (f := fun q : S => 1 / h₉ q)
      (fun i _ => (one_div_pos.mpr (hh₉ i)).le) (Finset.mem_univ q)
    have h2 := mul_le_mul_of_nonneg_left h1 (hh₉ q).le
    rw [mul_one_div_cancel (hh₉ q).ne'] at h2
    linarith [hh₉ q]
  have h3 := hb q q.property (by rw [hq]; exact hodd) h hh hlq W hW z hz ν hν x θ hx hθ
  rw [hq] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Lh_pos hh).le)
  exact Finset.single_le_sum (f := C₉) (fun i _ => hC₉ i) (Finset.mem_univ q)

/-- **`𝒫^u(u, x, θ; ν, z)` is analytic in `(ν, θ, z)`** for `|j||ν| < 1/4`, `θ ∈ 𝕋_σ`, `|z| < R₀`
at a fixed `u ∈ 𝒰°_κ` and `|Im x| ≤ σ`. -/
theorem Pu_fun_analytic_nu {R₀ : ℝ} {g : TrigPoly} {σ ϱ₁ tS : ℝ} (hϱ₁ : 0 < ϱ₁)
    (htS0 : 0 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) {κ h : ℝ}
    (hκh : 0 < κ * h) {W : ℂ × ℂ × ℂ → ℝ → ℂ} (hW : IsLabelFam g R₀ σ ϱ₁ tS κ h W)
    {u x : ℂ} (hu : u ∈ UsetO κ h) (hx : |x.im| ≤ σ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => Pu_fun W j ℓ q.1 h q.2.2 (u, x, q.2.1))
      (ball (0 : ℂ) ν₁ ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ y : ℝ, y = Real.exp ((|(j : ℝ)| + |(ℓ : ℝ)|) * σ + tS / 4) := ⟨_, rfl⟩
  have hΦ0 : 0 < Φ := by rw [hΦ]; exact Real.exp_pos _
  have huU := UsetO_subset κ h hu
  have hδ : 0 < dltU u := lt_of_lt_of_le hκh huU.1
  have hU3 : IsOpen (ball (0 : ℂ) ν₁ ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀)) :=
    isOpen_ball.prod ((isOpen_strip σ).prod isOpen_ball)
  -- the trajectories avoid the zeros of `cosh`
  have hcosh : ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ t ≤ (0 : ℝ),
      Complex.cosh (W (u, θ, z) t) ≠ 0 := by
    intro θ hθ z hz t ht
    obtain ⟨-, -, -, hre, htb⟩ := hW.1 u huU θ hθ z hz
    rcases le_or_gt (-tS) t with h1 | h1
    · refine cosh_ne_zero_of_D (ϱ₁ := ϱ₁) (ϱ₂ := 2 * tS + 1) (κ := 0) (h := h) hϱ₁.le
        (by simp) (Or.inr ?_)
      have htb' : ‖W (u, θ, z) t - u - t‖ ≤ (dltU u + |t|) / 8 := by
        have := (htb t ⟨h1, ht⟩).trans (min_le_left _ _)
        linarith [abs_nonneg t]
      have := lemma_5_1_step1 (κ₁ := 0) (ξ := W (u, θ, z) t - u - t) huU hκh
        (by rw [zero_mul]; positivity) ht h1 htb'
      rwa [show u + (t : ℂ) + (W (u, θ, z) t - u - t) = W (u, θ, z) t by ring] at this
    · exact cosh_ne_zero_of_re_ne (by linarith [hre t h1.le])
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
      if t ≤ -tS then 25 / 2 * Φ * Real.exp (31 / 20 * (t + tS))
      else Φ * (8 * (aSing + tS)) ^ 2 / 2 / (κ * h - t) ^ 2 := ⟨_, rfl⟩
  have hGi : IntegrableOn G (Iic 0) := by
    rw [hG]
    exact integrableOn_step1_majorant hκh htS0
  unfold Pu_fun
  refine analyticOnNhd_integral3 hU3 measurableSet_Iic (fun t ht => ?_) (fun q hq => ?_) hGi
    (fun q hq t ht => ?_)
  · have ht0 : t ≤ 0 := ht
    intro q hq
    have hzR : ‖q.2.2‖ < R₀ := by simpa using hq.2.2
    have hc := hcosh q.2.1 hq.2.1 q.2.2 hzR.le t ht0
    have hmem : ((u, q.2.1, q.2.2) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀) :=
      ⟨hu, hq.2.1, hq.2.2⟩
    have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => ((u, q.2.1, q.2.2) : ℂ × ℂ × ℂ)) q :=
      analyticAt_const.prod ((analyticAt_fst.comp analyticAt_snd).prod
        (analyticAt_snd.comp analyticAt_snd))
    have hWq : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => W (u, q.2.1, q.2.2) t) q :=
      AnalyticAt.comp (g := fun p => W p t)
        (f := fun q : ℂ × ℂ × ℂ => ((u, q.2.1, q.2.2) : ℂ × ℂ × ℂ)) (x := q)
        (hW.2 t ht0 _ hmem) hlin
    have hcos : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => cosq0 (W (u, q.2.1, q.2.2) t)) q :=
      AnalyticAt.comp (g := cosq0) (f := fun q : ℂ × ℂ × ℂ => W (u, q.2.1, q.2.2) t) (x := q)
        (analyticAt_cosq0 hc) hWq
    have ha1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1) q := analyticAt_fst
    have ha2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) q := analyticAt_fst.comp analyticAt_snd
    have hlinE : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ =>
        I * (j * (x + q.1 * t) + ℓ * (q.2.1 + t / h))) q :=
      analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add
        (ha1.mul analyticAt_const))).add (analyticAt_const.mul (ha2.add analyticAt_const)))
    exact hlinE.cexp.mul (analyticAt_const.sub hcos)
  · have hzR : ‖q.2.2‖ < R₀ := by simpa using hq.2.2
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Iic
    have hc := hcosh q.2.1 hq.2.1 q.2.2 hzR.le t ht
    have h1 : ContinuousAt (W (u, q.2.1, q.2.2)) t :=
      ((hW.1 u huU q.2.1 hq.2.1 q.2.2 hzR.le).2.1 t ht).continuousAt
    have h2 : ContinuousAt (fun t => cosq0 (W (u, q.2.1, q.2.2) t)) t :=
      (differentiableAt_cosq0 hc).continuousAt.comp h1
    have h3 : ContinuousAt (fun t : ℝ =>
        cexp (I * (j * (x + q.1 * t) + ℓ * (q.2.1 + t / h)))) t := by
      fun_prop
    exact (h3.mul (continuousAt_const.sub h2)).continuousWithinAt
  · have ht0 : t ≤ 0 := ht
    have hzR : ‖q.2.2‖ < R₀ := by simpa using hq.2.2
    have hν : ‖q.1‖ ≤ ν₁ := by
      have : ‖q.1‖ < ν₁ := by simpa using hq.1
      exact this.le
    obtain ⟨-, -, hψ, hre, -⟩ := hW.1 u huU q.2.1 hq.2.1 q.2.2 hzR.le
    have hθ : |q.2.1.im| ≤ σ := le_of_lt hq.2.1
    have h1 := step1_integrand_le j ℓ (h := h) hx hθ hν hν₁ hϱ₁ hΦ hψ hre hδ ht0
    refine h1.trans ?_
    rw [hG]
    rcases le_or_gt t (-tS) with h2 | h2
    · simp only [h2, ↓reduceIte, le_refl]
    · simp only [not_le.mpr h2, ↓reduceIte]
      have hkt : 0 < κ * h - t := by linarith
      have hle : (κ * h - t) ^ 2 ≤ (dltU u - t) ^ 2 := by
        have : κ * h - t ≤ dltU u - t := by linarith [huU.1]
        exact pow_le_pow_left₀ hkt.le this 2
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

/-- `𝒫^s(u, x, θ; ν, z)` is analytic in `(ν, θ, z)` (by the reflection `Ps_fun_eq`). -/
theorem Ps_fun_analytic_nu {R₀ : ℝ} {g : TrigPoly} {σ ϱ₁ tS : ℝ} (hϱ₁ : 0 < ϱ₁)
    (htS0 : 0 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) {κ h : ℝ}
    (hκh : 0 < κ * h) {W : ℂ × ℂ × ℂ → ℝ → ℂ} (hW : IsLabelFam g R₀ σ ϱ₁ tS κ h W)
    {u x : ℂ} (hu : u ∈ UsetO κ h) (hx : |x.im| ≤ σ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => Ps_fun W j ℓ q.1 h q.2.2 (u, x, q.2.1))
      (ball (0 : ℂ) ν₁ ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀)) := by
  have h1 := Pu_fun_analytic_nu hϱ₁ htS0 j (-ℓ) hν₁ hκh hW (neg_mem_UsetO hu) hx
  intro q hq
  have hmem : ((-q.1, -q.2.1, q.2.2) : ℂ × ℂ × ℂ)
      ∈ ball (0 : ℂ) ν₁ ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀) := by
    refine ⟨?_, ?_, hq.2.2⟩
    · have : ‖q.1‖ < ν₁ := by simpa using hq.1
      simpa using this
    · have h2 : |q.2.1.im| < σ := hq.2.1
      change |(-q.2.1).im| < σ
      rwa [Complex.neg_im, abs_neg]
  have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => ((-q.1, -q.2.1, q.2.2) : ℂ × ℂ × ℂ)) q :=
    analyticAt_fst.neg.prod ((analyticAt_fst.comp analyticAt_snd).neg.prod
      (analyticAt_snd.comp analyticAt_snd))
  have h3 := AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => Pu_fun W j (-ℓ) q.1 h q.2.2 (-u, x, q.2.1))
    (f := fun q : ℂ × ℂ × ℂ => ((-q.1, -q.2.1, q.2.2) : ℂ × ℂ × ℂ)) (x := q) (h1 _ hmem) hlin
  have e : (fun q : ℂ × ℂ × ℂ => Ps_fun W j ℓ q.1 h q.2.2 (u, x, q.2.1))
      = fun q => -((fun q : ℂ × ℂ × ℂ => Pu_fun W j (-ℓ) q.1 h q.2.2 (-u, x, q.2.1))
        ∘ fun q : ℂ × ℂ × ℂ => ((-q.1, -q.2.1, q.2.2) : ℂ × ℂ × ℂ)) q := by
    funext q
    rw [Ps_fun_eq]
    rfl
  rw [e]
  exact h3.neg

/-! ## Lemma 9.2, item 1 -/

/-- `R_p(0, θ; z) = Σ_ℓ p̂_ℓ R_{e^{iℓθ}}(0, θ; z)` over odd `|ℓ| ≤ deg p` (here `j = 0` and
`ν = 0`). -/
def Rp_fun (p : TrigPoly) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (h : ℝ) (q : ℂ × ℂ) : ℂ :=
  ∑ ℓ ∈ (Finset.Icc (-(p.deg : ℤ)) p.deg).filter Odd,
    (p.coeff ℓ : ℂ) * (Pu_fun W 0 ℓ 0 h q.1 (0, 0, q.2) - Ps_fun W 0 ℓ 0 h q.1 (0, 0, q.2))

/-- `G_h(z) = -∂²_θ R_p(0, θ; z)|_{θ = 0}/(2 L_h)` (formula (9.8)). -/
def Gh_fun (p : TrigPoly) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (h : ℝ) (z : ℂ) : ℂ :=
  -deriv (deriv fun θ => Rp_fun p W h (z, θ)) 0 / (2 * Lh h)

/-- The point `u = 0` lies in `𝒰°_κ` for `κ h < a`. -/
theorem zero_mem_UsetO {κ h : ℝ} (hκh : κ * h < aSing) : (0 : ℂ) ∈ UsetO κ h := by
  have hd : dltU 0 = aSing := by simp [dltU]
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  refine ⟨by rwa [hd], ?_⟩
  rw [hd, Complex.zero_re, abs_zero]
  positivity

/-- **Lemma 9.2, item 1, for the solution of (E1)**: for a background `zg`, `g` of period `π`, and
an even real trigonometric polynomial `p` (its odd harmonics enter) there are `κ`, `h₉ > 0`, `C₁₀`
such that for `0 < h < h₉` the background label trajectories exist and `G_h` is analytic with
`|G_h(z)| ≤ C₁₀` on `|z| < R₀`. -/
theorem lemma_9_2_item1_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) (p : TrigPoly) :
    ∃ κ h₉ C₁₀ : ℝ, 0 < h₉ ∧ κ * h₉ ≤ aSing ∧ 0 ≤ C₁₀ ∧ ∀ h : ℝ, 0 < h → h < h₉ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ 1 1 3 κ h W ∧
        DifferentiableOn ℂ (Gh_fun p W h) (ball 0 R₀) ∧
          ∀ z : ℂ, ‖z‖ < R₀ → ‖Gh_fun p W h z‖ ≤ C₁₀ := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ1, h₁, hh₁, hex⟩ := label_traj_analytic_TSol hR₀ hg (σ := 1) one_pos (ϱ₁ := 1) one_pos
    (tS := 3) (by norm_num)
  obtain ⟨κ2, hb⟩ := lemma_9_1_finite hR₀ hg hg2 (σ := 1) one_pos (ϱ₁ := 1) one_pos (tS := 3)
    (by norm_num) (ρ := 1 / 4) (ς := 1 / 32) (by norm_num) (by norm_num) (by norm_num) p.deg
    (ν₁ := 0) le_rfl (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max (max κ1 κ2) 1 := ⟨_, rfl⟩
  have hκ1 : κ1 ≤ κ := hκ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hκ2 : κ2 ≤ κ := hκ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκ3 : 1 ≤ κ := hκ ▸ le_max_right _ _
  obtain ⟨h₂, C₉, hh₂, hC₉, hb'⟩ := hb κ hκ2
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = ∑ ℓ ∈ (Finset.Icc (-(p.deg : ℤ)) p.deg).filter Odd,
      |p.coeff ℓ| := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Finset.sum_nonneg fun ℓ _ => abs_nonneg _
  refine ⟨κ, min (min h₁ h₂) (aSing / κ), P * C₉ / (1 / 100) ^ 2, by positivity,
    mul_min_div_le (by linarith), by positivity, fun h hh hlt => ?_⟩
  obtain ⟨W, hW1, hW2⟩ := hex κ hκ1 h hh
    (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hW : IsLabelFam g R₀ 1 1 3 κ h W := ⟨hW1, hW2⟩
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκa : κ * h < aSing := by
    have := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have h0U := zero_mem_UsetO hκa
  have hθ : ∀ θ : ℂ, ‖θ‖ ≤ 1 / 100 → |θ.im| < (1 / 4 - 3 * (1 / 32)) / 8 := fun θ hθ =>
    lt_of_le_of_lt ((Complex.abs_im_le_norm θ).trans hθ) (by norm_num)
  -- the analyticity of `R_p(0, θ; z)` in `(z, θ)`
  have hRan : AnalyticOnNhd ℂ (Rp_fun p W h) (ball 0 R₀ ×ˢ closedBall 0 (1 / 100)) := by
    intro q hq
    unfold Rp_fun
    refine Finset.analyticAt_fun_sum _ fun ℓ _ => analyticAt_const.mul ?_
    have hmem : (((0 : ℂ), q.2, q.1) : ℂ × ℂ × ℂ)
        ∈ ball (0 : ℂ) 1 ×ˢ (strip 1 ×ˢ ball (0 : ℂ) R₀) := by
      refine ⟨by simp, ?_, hq.1⟩
      have h1 : ‖q.2‖ ≤ 1 / 100 := by simpa using hq.2
      change |q.2.im| < 1
      exact lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h1) (by norm_num)
    have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ => (((0 : ℂ), q.2, q.1) : ℂ × ℂ × ℂ)) q :=
      analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)
    have h1 := Pu_fun_analytic_nu one_pos (by norm_num) 0 ℓ (ν₁ := 1) (by simp) hκh hW
      (u := 0) (x := 0) h0U (by simp)
    have h2 := Ps_fun_analytic_nu one_pos (by norm_num) 0 ℓ (ν₁ := 1) (by simp) hκh hW
      (u := 0) (x := 0) h0U (by simp)
    exact (AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => Pu_fun W 0 ℓ q.1 h q.2.2 (0, 0, q.2.1))
        (f := fun q : ℂ × ℂ => (((0 : ℂ), q.2, q.1) : ℂ × ℂ × ℂ)) (x := q) (h1 _ hmem) hlin).sub
      (AnalyticAt.comp (g := fun q : ℂ × ℂ × ℂ => Ps_fun W 0 ℓ q.1 h q.2.2 (0, 0, q.2.1))
        (f := fun q : ℂ × ℂ => (((0 : ℂ), q.2, q.1) : ℂ × ℂ × ℂ)) (x := q) (h2 _ hmem) hlin)
  have hRb : ∀ z θ : ℂ, ‖z‖ < R₀ → ‖θ‖ ≤ 1 / 100 →
      ‖Rp_fun p W h (z, θ)‖ ≤ P * C₉ * Lh h := by
    intro z θ hz hθ1
    unfold Rp_fun
    refine (norm_sum_le _ _).trans ?_
    rw [hP, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    rw [Finset.mem_filter] at hℓ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact hb' h hh hlt₂ W hW z hz 0 (by simp) 0 (by simp) ℓ hℓ.1 hℓ.2 0 θ (by simp; norm_num)
      (hθ θ hθ1)
  obtain ⟨h3, h4⟩ := lemma_9_2_item1 (r := 1 / 100) (by norm_num) (Lh_pos hh) hRan hRb
  exact ⟨W, hW, h3, h4⟩

/-! ## Formula (10.3) -/

/-- **The odd part of the first variation** on `u = 0` (Section 10.1, Step 2):
`R_O(x, θ) = Σ_{j, ℓ odd} f̂_{j,ℓ} R_{e^{i(jx + ℓθ)}}(0, x, θ)`. -/
def firstVarO (f : TrigPoly2) (W : ℂ × ℂ × ℂ → ℝ → ℂ) (ν : ℂ) (h : ℝ) (z : ℂ) (q : ℂ × ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd,
    (f.coeff (j, ℓ) : ℂ) * (Pu_fun W j ℓ ν h z (0, q.1, q.2) - Ps_fun W j ℓ ν h z (0, q.1, q.2))

/-- **Formula (10.3) for the solution of (E1)**: for a background `zg`, `g` of period `π`, and `f`
there are `κ`, `h₉ > 0`, `K` such that for `0 < h < h₉` the background label trajectories exist
and for `|z| < R₀` and complex `|ν| ≤ 1/(4 (deg f + 1))` the odd part `R_O` of the first variation
is analytic on the closed bidisc of radius `1/100` and bounded there by `K L_h`, and the entries of
`H_O = ∂²_α R_O(0, 0)` are at most `K L_h`. -/
theorem formula_10_3_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) (f : TrigPoly2) :
    ∃ κ h₉ K : ℝ, 0 < h₉ ∧ κ * h₉ ≤ aSing ∧ 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h < h₉ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ 1 1 3 κ h W ∧ ∀ z : ℂ, ‖z‖ < R₀ →
        ∀ ν : ℂ, ‖ν‖ ≤ 1 / (4 * ((f.deg : ℝ) + 1)) →
          AnalyticOnNhd ℂ (firstVarO f W ν h z) (closedBall 0 (1 / 100) ×ˢ closedBall 0 (1 / 100)) ∧
          (∀ x θ : ℂ, ‖x‖ ≤ 1 / 100 → ‖θ‖ ≤ 1 / 100 → ‖firstVarO f W ν h z (x, θ)‖ ≤ K * Lh h) ∧
          ‖hes11 (firstVarO f W ν h z)‖ ≤ K * Lh h ∧ ‖hes12 (firstVarO f W ν h z)‖ ≤ K * Lh h ∧
          ‖hes22 (firstVarO f W ν h z)‖ ≤ K * Lh h := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have hn0 : (0 : ℝ) ≤ f.deg := Nat.cast_nonneg _
  have hν₁0 : (0 : ℝ) ≤ 1 / (4 * ((f.deg : ℝ) + 1)) := by positivity
  have hν₁ : (f.deg : ℝ) * (1 / (4 * ((f.deg : ℝ) + 1))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨κ1, h₁, hh₁, hex⟩ := label_traj_analytic_TSol hR₀ hg (σ := 1) one_pos (ϱ₁ := 1) one_pos
    (tS := 3) (by norm_num)
  obtain ⟨κ2, hb⟩ := lemma_9_1_finite hR₀ hg hg2 (σ := 1) one_pos (ϱ₁ := 1) one_pos (tS := 3)
    (by norm_num) (ρ := 1 / 4) (ς := 1 / 32) (by norm_num) (by norm_num) (by norm_num) f.deg
    hν₁0 hν₁
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max (max κ1 κ2) 1 := ⟨_, rfl⟩
  have hκ1 : κ1 ≤ κ := hκ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hκ2 : κ2 ≤ κ := hκ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκ3 : 1 ≤ κ := hκ ▸ le_max_right _ _
  obtain ⟨h₂, C₉, hh₂, hC₉, hb'⟩ := hb κ hκ2
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
      ∑ ℓ ∈ (Finset.Icc (-(f.deg : ℤ)) f.deg).filter Odd, |f.coeff (j, ℓ)| := ⟨_, rfl⟩
  have hP0 : 0 ≤ P :=
    hP ▸ Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ℓ _ => abs_nonneg _
  refine ⟨κ, min (min h₁ h₂) (aSing / κ), 2 * (P * C₉) / (1 / 100) ^ 2, by positivity,
    mul_min_div_le (by linarith), by positivity, fun h hh hlt => ?_⟩
  obtain ⟨W, hW1, hW2⟩ := hex κ hκ1 h hh
    (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hW : IsLabelFam g R₀ 1 1 3 κ h W := ⟨hW1, hW2⟩
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκa : κ * h < aSing := by
    have := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have h0U := zero_mem_UsetO hκa
  have hLh := Lh_pos hh
  refine ⟨W, hW, fun z hz ν hν => ?_⟩
  have him : ∀ θ : ℂ, ‖θ‖ ≤ 1 / 100 → |θ.im| < (1 / 4 - 3 * (1 / 32)) / 8 := fun θ hθ =>
    lt_of_le_of_lt ((Complex.abs_im_le_norm θ).trans hθ) (by norm_num)
  have hbd : ∀ x θ : ℂ, ‖x‖ ≤ 1 / 100 → ‖θ‖ ≤ 1 / 100 →
      ‖firstVarO f W ν h z (x, θ)‖ ≤ P * C₉ * Lh h := by
    intro x θ hx hθ
    unfold firstVarO
    refine (norm_sum_le _ _).trans ?_
    rw [hP, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    rw [Finset.mem_filter] at hℓ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb' h hh hlt₂ W hW z hz ν hν j hj ℓ hℓ.1 hℓ.2 x θ (him x hx)
      (him θ hθ)) (abs_nonneg _)
  have han : AnalyticOnNhd ℂ (firstVarO f W ν h z)
      (closedBall 0 (1 / 100) ×ˢ closedBall 0 (1 / 100)) := by
    intro q hq
    have h1 : ‖q.1‖ ≤ 1 / 100 := by simpa using hq.1
    have h2 : ‖q.2‖ ≤ 1 / 100 := by simpa using hq.2
    unfold firstVarO
    refine Finset.analyticAt_fun_sum _ fun j hj => Finset.analyticAt_fun_sum _ fun ℓ _ =>
      analyticAt_const.mul ?_
    have hj1 : |(j : ℝ)| * (1 / (4 * ((f.deg : ℝ) + 1))) ≤ 1 / 4 := by
      have hj2 : |(j : ℝ)| ≤ f.deg := by
        rw [Finset.mem_Icc] at hj
        rw [abs_le]
        exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
      exact (mul_le_mul_of_nonneg_right hj2 hν₁0).trans hν₁
    have hs : ∀ θ : ℂ, ‖θ‖ ≤ 1 / 100 → θ ∈ strip 1 := fun θ hθ => by
      change |θ.im| < 1
      exact lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans hθ) (by norm_num)
    have hmem : (((0 : ℂ), q.1, q.2) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip 1 ×ˢ strip 1) :=
      ⟨h0U, hs _ h1, hs _ h2⟩
    have hmem' : ((-(0 : ℂ), q.1, -q.2) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip 1 ×ˢ strip 1) :=
      ⟨by rwa [neg_zero], hs _ h1, hs _ (by rwa [norm_neg])⟩
    have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ => (((0 : ℂ), q.1, q.2) : ℂ × ℂ × ℂ)) q :=
      analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
    have hlin' : AnalyticAt ℂ (fun q : ℂ × ℂ => ((-(0 : ℂ), q.1, -q.2) : ℂ × ℂ × ℂ)) q :=
      analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd.neg)
    have hPu : AnalyticOnNhd ℂ (Pu_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip 1 ×ˢ strip 1)) :=
      lemma_9_1_P_analytic_of_W one_pos (by norm_num) j ℓ hj1 hκh hW.1 hW.2 hz hν
    have hPs : AnalyticOnNhd ℂ (Pu_fun W j (-ℓ) (-ν) h z) (UsetO κ h ×ˢ (strip 1 ×ˢ strip 1)) :=
      lemma_9_1_P_analytic_of_W one_pos (by norm_num) j (-ℓ) hj1 hκh hW.1 hW.2 hz
        (by rwa [norm_neg])
    have e1 := AnalyticAt.comp (g := Pu_fun W j ℓ ν h z)
      (f := fun q : ℂ × ℂ => (((0 : ℂ), q.1, q.2) : ℂ × ℂ × ℂ)) (x := q) (hPu _ hmem) hlin
    have e2 := AnalyticAt.comp (g := Pu_fun W j (-ℓ) (-ν) h z)
      (f := fun q : ℂ × ℂ => ((-(0 : ℂ), q.1, -q.2) : ℂ × ℂ × ℂ)) (x := q) (hPs _ hmem') hlin'
    have e3 : (fun q : ℂ × ℂ => Ps_fun W j ℓ ν h z (0, q.1, q.2))
        = fun q => -(Pu_fun W j (-ℓ) (-ν) h z
          ∘ fun q : ℂ × ℂ => ((-(0 : ℂ), q.1, -q.2) : ℂ × ℂ × ℂ)) q := by
      funext q
      rw [Ps_fun_eq]
      rfl
    have e4 : AnalyticAt ℂ (fun q : ℂ × ℂ => Ps_fun W j ℓ ν h z (0, q.1, q.2)) q := by
      rw [e3]
      exact e2.neg
    exact e1.sub e4
  obtain ⟨c1, c2, c3⟩ := formula_10_3 (r := 1 / 100) (by norm_num) han hbd
  have hK : P * C₉ * Lh h ≤ 2 * (P * C₉) / (1 / 100) ^ 2 * Lh h := by
    refine mul_le_mul_of_nonneg_right ?_ hLh.le
    have : 0 ≤ P * C₉ := by positivity
    norm_num
    linarith
  have hK2 : 2 * (P * C₉ * Lh h) / (1 / 100) ^ 2 = 2 * (P * C₉) / (1 / 100) ^ 2 * Lh h := by ring
  rw [hK2] at c1 c2 c3
  exact ⟨han, fun x θ hx hθ => (hbd x θ hx hθ).trans hK, c1, c2, c3⟩

end Separatrix.Dynamics
