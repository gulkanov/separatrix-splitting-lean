module

public import Separatrix.Dynamics.NoParity
public import Separatrix.Dynamics.VitaliReal
public import Separatrix.Dynamics.SharpProp22
public import Separatrix.Dynamics.PaperSec89

/-!
# `G_{M,p}` is the derivative of the Stokes constant (Remark 9.3)

Remark 9.3 of the paper says that `G_{M,p}(μ) = ∂_r χ[μM + rp]|_{r = 0}` would follow if the Stokes
constant `χ` were jointly analytic in the coefficients of the profile, and that the proof does not
use this. Here the formula is proved. For the complex profiles `μM + rp`, `|r| < r₁`, the
normalized fast entry is holomorphic in `r` and bounded uniformly in `h` (the bound of
`Dynamics/NoParity.lean`), so its Taylor remainder of order two in `r` is bounded uniformly in `h`,
and one can pass to the limit `h → 0`. The joint analyticity of `χ` itself is proved in
`Dynamics/StokesEntire.lean`.

* `linTP`, `absTP`, `liftTP`: the polynomials `μM + rp`, `|M| + |p|` and `p(α₂)`.
* `D22_lift_bound`: the bound of the fast entry for complex `r`.
* `hes22_eq_Uh`, `D22_lift_eq_Uh`: for a real profile `g` the fast entry is `-2L_h U_h(g)`.
* `Main.remark_9_3`: **`G_{M,p}(μ) = ∂_r χ[μM + rp]|_{r = 0}`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The real trigonometric polynomial `μM + rp`. -/
def linTP (M p : TrigPoly) (μ r : ℝ) : TrigPoly where
  coeff n := μ * M.coeff n + r * p.coeff n
  deg := max M.deg p.deg
  coeff_neg n := by rw [M.coeff_neg, p.coeff_neg]
  coeff_eq_zero n hn := by
    have h1 : (M.deg : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) hn
    have h2 : (p.deg : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) hn
    rw [M.coeff_eq_zero n h1, p.coeff_eq_zero n h2, mul_zero, mul_zero, add_zero]

/-- The polynomial with the coefficients `|M̂_n| + |p̂_n|`. -/
def absTP (M p : TrigPoly) : TrigPoly where
  coeff n := |M.coeff n| + |p.coeff n|
  deg := max M.deg p.deg
  coeff_neg n := by rw [M.coeff_neg, p.coeff_neg]
  coeff_eq_zero n hn := by
    have h1 : (M.deg : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) hn
    have h2 : (p.deg : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) hn
    rw [M.coeff_eq_zero n h1, p.coeff_eq_zero n h2, abs_zero, add_zero]

/-- The polynomial `p(α₂)` of two angles. -/
def liftTP (p : TrigPoly) : TrigPoly2 where
  coeff k := if k.1 = 0 then p.coeff k.2 else 0
  deg := p.deg
  coeff_neg k := by simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, p.coeff_neg]
  coeff_eq_zero k hk := by
    split_ifs with h
    · rcases hk with h1 | h1
      · rw [h, abs_zero] at h1
        omega
      · exact p.coeff_eq_zero _ h1
    · rfl

theorem pf_liftTP {p : TrigPoly} (hp : p.OddHarmonics) : (liftTP p).pf = p := by
  refine trigPoly_ext (fun ℓ => ?_) rfl
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-((p.deg : ℕ) : ℤ)) (p.deg : ℤ),
    (if j = 0 then p.coeff ℓ else 0) else 0) = p.coeff ℓ
  split_ifs with h
  · rw [Finset.sum_ite_eq' (Finset.Icc (-((p.deg : ℕ) : ℤ)) (p.deg : ℤ)) 0 fun _ => p.coeff ℓ]
    refine ite_eq_left ?_
    rw [Finset.mem_Icc]
    omega
  · exact (hp ℓ (Int.even_iff.mpr (by omega))).symm

/-- The profile `μM + rp` as a profile of two angles. -/
theorem cMf_lift (M p : TrigPoly) (μ r : ℝ) (f : TrigPoly2) :
    Two.cMf M (liftTP p) μ r = Two.cMf (linTP M p μ r) f 1 0 := by
  funext k
  unfold Two.cMf liftTP linTP
  simp only
  split_ifs
  · push_cast
    ring
  · push_cast
    ring

/-- **The bound of the fast entry for the complex profiles `μM + rp`**: `|∂²_θ 𝒟(0, 0)| ≤ C L_h` for
`|r| < r₁`, and it is holomorphic in `r`. -/
theorem D22_lift_bound {M p : TrigPoly} (hM0 : M.MeanZero) (hp0 : p.MeanZero) (μ : ℝ) :
    ∃ C r₁ h₁ : ℝ, 0 ≤ C ∧ 0 < r₁ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      DifferentiableOn ℂ (Two.D22 M (liftTP p) h μ 0) (ball 0 r₁) ∧
      ∀ r ∈ ball (0 : ℂ) r₁, ‖Two.D22 M (liftTP p) h μ 0 r‖ ≤ C * Lh h := by
  have hA : (absTP M p).MeanZero := by
    change |M.coeff 0| + |p.coeff 0| = 0
    rw [show M.coeff 0 = 0 from hM0, show p.coeff 0 = 0 from hp0, abs_zero, add_zero]
  have hμ0 : 0 ≤ |μ| + 1 := by positivity
  obtain ⟨K₀, C, hK₀, hC, hfam⟩ := Two.halfFam_v (M := absTP M p) (b := fun _ => 0)
    (R₀ := |μ| + 1) hA (fun _ => le_rfl) (by simp) hμ0
  obtain ⟨κ, c₀, C', h₁, hκ, hc₀, hC', hh₁, hnp⟩ := Two.half_bound_np (ν₀ := 1) hK₀ hC
    (Two.nrmS_nonneg (σ := 1) (s := fun _ => (0 : ℝ)) fun _ => le_rfl)
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, -, hreal⟩ := Two.exists_real_sol hM0 (liftTP p) (R₀ := |μ|)
    (abs_nonneg μ)
  have hμn : ‖(μ : ℂ)‖ ≤ |μ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨C', min e₂ 1, min h₁ h₂, hC', by positivity, by positivity, fun h hh hlt => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have H : Two.RealFacts M (liftTP p) |μ| e₂ C₀ h 0 := hreal h hh l2 0
  obtain ⟨-, -, d22, -⟩ := Two.entries_tau H hμn
  refine ⟨d22.mono (ball_subset_ball (min_le_left _ _)), fun r hr => ?_⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hr
  obtain ⟨c, hc⟩ : ∃ c, c = Two.cMf M (liftTP p) μ r := ⟨_, rfl⟩
  have hck : ∀ k : ℤ × ℤ, c k = if k.1 = 0 then μ * (M.coeff k.2 : ℂ) + r * p.coeff k.2 else 0 := by
    intro k
    rw [hc]
    unfold Two.cMf liftTP
    simp only
    split_ifs
    · rfl
    · simp
  have hcb : ∀ k, ‖c k‖ ≤ Two.aM (absTP M p) (|μ| + 1) k := by
    intro k
    rw [hck]
    unfold Two.aM absTP
    simp only
    split_ifs
    · have h3 : 0 ≤ |M.coeff k.2| + |p.coeff k.2| := by positivity
      rw [abs_of_nonneg h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h4 : ‖r‖ * |p.coeff k.2| ≤ 1 * |p.coeff k.2| :=
        mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg _)
      have h5 : 0 ≤ |μ| * |p.coeff k.2| := by positivity
      have h6 := abs_nonneg (M.coeff k.2)
      linarith
    · rw [norm_zero]
  obtain ⟨hκh, hh1, hb⟩ := hnp h hh l1
  have h3 := (hb 0 (by rw [abs_zero]; positivity) _ _ (hfam κ h hh hh1 hκ hκh 0 c (fun _ => 0) hcb
    (fun _ => by rw [norm_zero]) (fun k => by
      rw [hck, hck]
      simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, M.coeff_neg, p.coeff_neg])
    (fun _ => rfl)) 0 (by rw [norm_zero]; positivity)).2
  have e : (fun k => c k + 0 * 0) = c := by
    funext k
    ring
  simp only [e] at h3
  obtain ⟨S, S', -, -, hone, -⟩ := H
  have han : AnalyticAt ℂ (Two.Dsym (Two.TF c (0, 1 / h)) 0) 0 := by
    rw [hc]
    exact Two.Dsym_analyticAt (hone μ r hμn hr.1.le).2.1 Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos)
  obtain ⟨a1, a2⟩ := hessM_diag han
  rw [a1, a2, (Two.hes_zero_of_fst (c := c) (fun k hk => by rw [hck, ite_eq_right hk]) _).1,
    norm_zero, zero_add] at h3
  unfold Two.D22
  rw [← hc]
  exact h3

/-- **The fast entry for the profile `zg`**: `∂²_θ 𝒟(0, 0) = -2L_h U_h(zg)` for small `h`. -/
theorem hes22_eq_Uh {g : TrigPoly} (hg : g.MeanZero) (f₂ : TrigPoly2) (z : ℂ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      hes22 (Two.Dsym (Two.TF (Two.cMf g f₂ z 0) (0, 1 / h)) 0) = -2 * Lh h * Uh g h z := by
  have hR₀ : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨h₁, hh₁, hth⟩ := Two.dirTh_zero_eq_TSol hg f₂ hR₀
  obtain ⟨κ₁, h₂, C_E, hκ₁, hh₂, -, -, hE1⟩ :=
    E1_exists hR₀ hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨min h₁ (min h₂ (1 / κ₁)), by positivity, fun h hh hlt => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨l1, l2, l3⟩ := hlt
  have hκh : κ₁ * h < aSing := by
    rw [lt_div_iff₀ (by linarith)] at l3
    linarith [three_half_lt_aSing]
  have hT := hE1 h hh l2
  have hz : ‖z‖ ≤ ‖z‖ + 1 := by linarith
  have hz1 : ‖z‖ < ‖z‖ + 1 + 1 := by linarith
  have hDS := d2theta_DS_eq hT two_pos hκh one_pos hz1
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun θ => TSol g h 0 θ z := ⟨_, rfl⟩
  rw [← hf] at hDS
  have h0 : |((0 : ℂ)).im| < 1 := by simp
  have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    have := seg_mem_D (ϱ₁ := 1) (ϱ₂ := 2) (κ₁ := κ₁) (h := h) two_pos (y := 0) (by simpa using hκh)
    simpa using this
  have hfan : ∀ θ : ℂ, |θ.im| < 1 → AnalyticAt ℂ f θ := by
    intro θ hθ
    rw [hf]
    exact AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => TSol g h p.1 p.2.1 p.2.2)
      (f := fun θ : ℂ => (((0 : ℂ), θ, z) : ℂ × ℂ × ℂ)) (x := θ)
      (hT.analytic (0, θ, z) ⟨h0D, hθ, mem_ball_zero_iff.mpr hz1⟩)
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  -- the function `θ ↦ 𝒟(0, 0, θ)`
  obtain ⟨t, ht⟩ : ∃ t : ℂ → ℂ,
      t = fun θ => Two.TF (Two.cMf g f₂ z 0) (0, 1 / h) (0, 0, θ) := ⟨_, rfl⟩
  have htd : ∀ θ : ℂ, |θ.im| < 1 → HasDerivAt t (deriv f θ) θ := by
    intro θ hθ
    rw [ht, hf]
    exact hth h hh l1 z hz 0 θ hθ
  have hE : (fun θ => Two.Dsym (Two.TF (Two.cMf g f₂ z 0) (0, 1 / h)) 0 (0, θ))
      = fun θ => t θ + t (-θ) := by
    funext θ
    rw [ht]
    unfold Two.Dsym
    simp only [neg_zero, Prod.neg_mk]
  have h2 : (deriv fun θ => Two.Dsym (Two.TF (Two.cMf g f₂ z 0) (0, 1 / h)) 0 (0, θ))
      =ᶠ[𝓝 0] fun θ => deriv f θ - deriv f (-θ) := by
    rw [hE]
    filter_upwards [(isOpen_strip 1).mem_nhds h0] with θ hθ
    have hθ' : |(-θ).im| < 1 := by rwa [Complex.neg_im, abs_neg]
    have h3 := (htd θ hθ).add (HasDerivAt.comp θ (htd (-θ) hθ') (hasDerivAt_neg θ))
    refine h3.deriv.trans ?_
    ring
  have hd := (hfan 0 h0).deriv.differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun θ => deriv f (-θ)) (deriv (deriv f) 0 * -1) 0 :=
    HasDerivAt.comp_of_eq (h₂ := deriv f) 0 hd (hasDerivAt_neg 0) (by simp)
  unfold hes22 Uh
  rw [h2.deriv_eq, (hd.fun_sub hd').deriv, hDS]
  have hL : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Lh_pos hh).ne'
  field_simp
  ring

/-- **For real `r`** the fast entry of the profile `μM + rp` is `-2L_h U_h(μM + rp)`. -/
theorem D22_lift_eq_Uh {M p : TrigPoly} (hM0 : M.MeanZero) (hp0 : p.MeanZero) (μ r : ℝ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      Two.D22 M (liftTP p) h μ 0 r = -2 * Lh h * Uh (linTP M p μ r) h 1 := by
  have hg : (linTP M p μ r).MeanZero := by
    change μ * M.coeff 0 + r * p.coeff 0 = 0
    rw [show M.coeff 0 = 0 from hM0, show p.coeff 0 = 0 from hp0, mul_zero, mul_zero, add_zero]
  obtain ⟨h₁, hh₁, H⟩ := hes22_eq_Uh hg (liftTP p) 1
  refine ⟨h₁, hh₁, fun h hh hlt => ?_⟩
  unfold Two.D22
  rw [cMf_lift M p μ r (liftTP p)]
  exact H h hh hlt

/-- **The quadratic bound**: `|χ[μM + rp] - χ[μM] - G_{M,p}(μ) r| ≤ C r²` for small real `r`. -/
theorem chi_quadratic {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics)
    (μ : ℝ) :
    ∃ C r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, |r| < r₁ → ‖chiStokes (linTP M p μ r) 1
      - chiStokes (linTP M p μ 0) 1 - Gfun M p μ * r‖ ≤ C * |r| ^ 2 := by
  have hp0 : p.MeanZero := hp 0 (by decide)
  obtain ⟨C, r₁, h₁, hC, hr₁, hh₁, hb⟩ := D22_lift_bound hM0 hp0 μ
  refine ⟨4 * C / r₁ ^ 2, r₁, hr₁, fun r hr => ?_⟩
  have hlin : ∀ r : ℝ, (linTP M p μ r).MeanZero := fun r => by
    change μ * M.coeff 0 + r * p.coeff 0 = 0
    rw [show M.coeff 0 = 0 from hM0, show p.coeff 0 = 0 from hp0, mul_zero, mul_zero, add_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ → ℂ, φ = fun h r => Two.D22 M (liftTP p) h μ 0 r / (-2 * Lh h) :=
    ⟨_, rfl⟩
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hsmall : ∀ {b : ℝ}, 0 < b → ∀ᶠ h : ℝ in 𝓝[>] 0, h < b := fun hb =>
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
  -- the limits for real `r`
  have hlim : ∀ r : ℝ, Tendsto (fun h => φ h r) (𝓝[>] 0) (𝓝 (chiStokes (linTP M p μ r) 1)) := by
    intro r
    obtain ⟨h₂, hh₂, hU⟩ := D22_lift_eq_Uh hM0 hp0 μ r
    refine (Main.def_8_4 (hlin r) 1).2.congr' ?_
    filter_upwards [hpos, hsmall hh₂] with h hh hlt
    have hL : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Lh_pos hh).ne'
    rw [hφ]
    simp only
    rw [hU h hh hlt]
    field_simp
  -- the limit of the derivative
  have hev : ∀ h : ℝ, deriv (Two.D22 M (Two.evenPart (liftTP p)) h μ 0) 0 = 0 := by
    intro h
    have h2 : Two.D22 M (Two.evenPart (liftTP p)) h μ 0
        = fun _ => Two.D22 M (Two.evenPart (liftTP p)) h μ 0 0 := by
      funext τ
      have h3 : Two.cMf M (Two.evenPart (liftTP p)) μ τ
          = Two.cMf M (Two.evenPart (liftTP p)) μ 0 := by
        funext k
        have h4 : (Two.evenPart (liftTP p)).coeff k = 0 := by
          by_cases h5 : ((2 : ℕ) : ℤ) ∣ k.2
          · have h6 : (liftTP p).coeff k = 0 := by
              unfold liftTP
              simp only
              rw [hp k.2 (even_iff_two_dvd.mpr (by exact_mod_cast h5)), ite_self]
            unfold Two.evenPart
            simp [h6]
          · exact Two.evenPart_coeff _ k h5
        unfold Two.cMf
        rw [h4]
        simp
      unfold Two.D22
      rw [h3]
    rw [h2]
    exact deriv_const _ _
  have hder : Tendsto (fun h => deriv (Two.D22 M (liftTP p) h μ 0) 0 / (-2 * Lh h)) (𝓝[>] 0)
      (𝓝 (Gfun M p μ : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨h₂, hh₂, hf⟩ := Two.formula_10_4_TSol E2_holds hM0 hM (liftTP p) (R₀ := |μ| + 1)
      (by positivity) one_pos hε
    filter_upwards [hpos, hsmall hh₂] with h hh hlt
    have h3 := hf h hh hlt μ ⟨by linarith [neg_abs_le μ], by linarith [le_abs_self μ]⟩ 0
      (by rw [abs_zero]; positivity)
    rw [hev, sub_zero, pf_liftTP hp] at h3
    have hL := Lh_pos hh
    have hL' : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have e : deriv (Two.D22 M (liftTP p) h μ 0) 0 / (-2 * Lh h) - Gfun M p μ
        = (deriv (Two.D22 M (liftTP p) h μ 0) 0 - -2 * (Gfun M p μ : ℂ) * Lh h)
          / (-2 * Lh h) := by
      field_simp
      ring
    have e2 : ‖(-2 * Lh h : ℂ)‖ = 2 * Lh h := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [dist_eq_norm, e, norm_div, e2, div_lt_iff₀ (by positivity)]
    have : 0 < ε * Lh h := by positivity
    linarith
  -- the inequality for fixed `h`
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) r₁ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hineq : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖φ h r - φ h 0
      - deriv (Two.D22 M (liftTP p) h μ 0) 0 / (-2 * Lh h) * r‖ ≤ 4 * C / r₁ ^ 2 * |r| ^ 2 := by
    filter_upwards [hpos, hsmall hh₁] with h hh hlt
    obtain ⟨hd, hbd⟩ := hb h hh hlt
    have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) r₁ := mem_ball_self hr₁
    have hL := Lh_pos hh
    have hL' : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have h3 := second_order_le hr₁ (φ := fun r => Two.D22 M (liftTP p) h μ 0 r
        - Two.D22 M (liftTP p) h μ 0 0) (B := 2 * (C * Lh h)) (hd.sub_const _) (fun z hz => by
      have := norm_sub_le (Two.D22 M (liftTP p) h μ 0 z) (Two.D22 M (liftTP p) h μ 0 0)
      linarith [hbd z hz, hbd 0 hm0]) (sub_self _)
      ((hd.differentiableAt (isOpen_ball.mem_nhds hm0)).hasDerivAt.sub_const _) hrb
    have e : φ h r - φ h 0 - deriv (Two.D22 M (liftTP p) h μ 0) 0 / (-2 * Lh h) * r
        = (Two.D22 M (liftTP p) h μ 0 r - Two.D22 M (liftTP p) h μ 0 0
          - deriv (Two.D22 M (liftTP p) h μ 0) 0 * r) / (-2 * Lh h) := by
      rw [hφ]
      ring
    have e2 : ‖(-2 * Lh h : ℂ)‖ = 2 * Lh h := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [e, norm_div, e2, div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    ring
  have h0' : Tendsto (fun h => φ h 0) (𝓝[>] 0) (𝓝 (chiStokes (linTP M p μ 0) 1)) := by
    have := hlim 0
    rwa [Complex.ofReal_zero] at this
  exact le_of_tendsto (((hlim r).sub h0').sub (hder.mul_const (r : ℂ))).norm hineq

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Remark 9.3 without its assumption**: `G_{M,p}(μ) = ∂_r χ[μM + rp]|_{r = 0}` for every real
`μ`. Here `χ[g] = chiStokes g 1` is the Stokes constant of Definition 8.4 for the real profile
`g = μM + rp` (`linTP M p μ r`), and `G_{M,p}` is the function of Definition 1.1. -/
theorem remark_9_3 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics)
    (μ : ℝ) :
    HasDerivAt (fun r : ℝ => chiStokes (linTP M p μ r) 1) (Gfun M p μ : ℂ) 0 := by
  obtain ⟨C, r₁, hr₁, hb⟩ := chi_quadratic hM0 hM hp μ
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun r : ℝ => chiStokes (linTP M p μ (0 + r)) 1 - chiStokes (linTP M p μ 0) 1
      - r • (Gfun M p μ : ℂ)) =O[𝓝 0] fun r : ℝ => ‖r‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) hr₁] with r hr
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
    have h2 := hb r hr
    rw [zero_add, Complex.real_smul, mul_comm (r : ℂ), Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs]
    exact h2
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

end Separatrix.Main
