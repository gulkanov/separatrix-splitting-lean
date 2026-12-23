module

public import Separatrix.Dynamics.CylSlowC

/-!
# S1. The solution of (6.4) with a slow part of fixed size

The profile is `μM(θ) + τ·(slow part of f) + z·(fast part of f)`, `|τ| ≤ s₀`, where `s₀` does not
depend on `h`.

* `s1aSF`: a common majorant of the Fourier coefficients of the profiles `cSF` and `cFr`;
  `s1_profLe_cSF`, `s1_profLe_cFr`: the hypotheses of `s1_slowModes_gen` for these profiles.
* `s1_lamK_ge`: `|λ_k| ≥ 1/(2h)` for the fast harmonics of the profile and small `h`.
* `exists_slowModes`: **the bounds of the modes** and their holomorphic dependence on `z`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The majorant of the profiles -/

/-- The majorant of the frozen fast part: `Σ_j |f̂_{j,k₂}|` for `k₁ = 0`. -/
def s1aFr (f : TrigPoly2) (k : ℤ × ℤ) : ℝ :=
  if k.1 = 0 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, |f.coeff (j, k.2)| else 0

/-- A common majorant of the coefficients of `cSF` and `cFr` for `|μ| ≤ R`, `|z| ≤ 1` (for the slow
harmonics of `cSF` with the factor `|τ|`). -/
def s1aSF (M : TrigPoly) (f : TrigPoly2) (R : ℝ) (k : ℤ × ℤ) : ℝ :=
  Two.aM M R k + Two.bf f 1 k + s1aFr f k

theorem s1aFr_nonneg (f : TrigPoly2) (k : ℤ × ℤ) : 0 ≤ s1aFr f k := by
  unfold s1aFr
  split_ifs
  · exact Finset.sum_nonneg fun j _ => abs_nonneg _
  · exact le_rfl

theorem s1_aM_nonneg (M : TrigPoly) {R : ℝ} (hR : 0 ≤ R) (k : ℤ × ℤ) : 0 ≤ Two.aM M R k := by
  unfold Two.aM
  split_ifs
  · positivity
  · exact le_rfl

theorem s1_bf_nonneg (f : TrigPoly2) (k : ℤ × ℤ) : 0 ≤ Two.bf f 1 k := by
  unfold Two.bf
  positivity

theorem s1aSF_nonneg (M : TrigPoly) (f : TrigPoly2) {R : ℝ} (hR : 0 ≤ R) (k : ℤ × ℤ) :
    0 ≤ s1aSF M f R k :=
  add_nonneg (add_nonneg (s1_aM_nonneg M hR k) (s1_bf_nonneg f k)) (s1aFr_nonneg f k)

theorem s1_summable_aFr (f : TrigPoly2) (σ : ℝ) : Summable fun k => Two.wtS σ k * s1aFr f k := by
  apply summable_of_ne_finset_zero (s := {0} ×ˢ Finset.Icc (-(f.deg : ℤ)) f.deg)
  intro k hk
  unfold s1aFr
  split_ifs with h
  · have h1 : k.2 ∉ Finset.Icc (-(f.deg : ℤ)) f.deg := fun h2 =>
      hk (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, h2⟩)
    rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
    rw [Two.coeff2_support f (j, k.2) fun h2 => h1 (Finset.mem_product.mp h2).2, abs_zero]
  · rw [mul_zero]

theorem s1_summable_aSF (M : TrigPoly) (f : TrigPoly2) (R σ : ℝ) :
    Summable fun k => Two.wtS σ k * s1aSF M f R k := by
  refine (((Two.summable_aM M R σ).add (Two.summable_bf f 1 σ)).add
    (s1_summable_aFr f σ)).congr fun k => ?_
  unfold s1aSF
  ring

/-- The harmonics of the profiles satisfy `|k₁| ≤ deg f`. -/
theorem s1aSF_support (M : TrigPoly) (f : TrigPoly2) (R : ℝ) {k : ℤ × ℤ} (hk : s1aSF M f R k ≠ 0) :
    |(k.1 : ℝ)| ≤ f.deg := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (f.deg : ℤ) < |k.1| := by exact_mod_cast hc
  have h0 : k.1 ≠ 0 := by
    intro h
    rw [h, abs_zero] at h1
    omega
  apply hk
  unfold s1aSF Two.aM Two.bf s1aFr
  rw [ite_eq_right h0, ite_eq_right h0, f.coeff_eq_zero k (Or.inl h1)]
  simp

/-- The profile `cSF`: the slow harmonics are bounded by `|τ| a_k`, the fast ones by `a_k`. -/
theorem s1_profLe_cSF {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R : ℝ} {μ τ z : ℂ}
    (hμ : ‖μ‖ ≤ R) (hz : ‖z‖ ≤ 1) : S1ProfLe ‖τ‖ (s1aSF M f R) (cSF M f μ τ z) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hμ
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have e : cSF M f μ τ z k = τ * f.coeff k := by
      unfold cSF
      rw [ite_eq_left hk, hk, show M.coeff 0 = 0 from hM]
      simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := s1_aM_nonneg M hR k
    have h2 := s1aFr_nonneg f k
    unfold s1aSF Two.bf
    linarith
  · have h2 := s1aFr_nonneg f k
    unfold cSF s1aSF Two.aM Two.bf
    rw [ite_eq_right hk]
    have b1 : ‖if k.1 = 0 then μ * (M.coeff k.2 : ℂ) else 0‖
        ≤ if k.1 = 0 then R * |M.coeff k.2| else 0 := by
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
      · rw [norm_zero]
    have b2 : ‖z * (f.coeff k : ℂ)‖ ≤ 1 * |f.coeff k| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    have := (norm_add_le _ _).trans (add_le_add b1 b2)
    linarith

/-- The frozen profile `cFr`: there are no slow harmonics, the fast ones are bounded by `a_k`. -/
theorem s1_profLe_cFr (M : TrigPoly) (f : TrigPoly2) {R : ℝ} {μ z : ℂ} (hμ : ‖μ‖ ≤ R)
    (hz : ‖z‖ ≤ 1) : S1ProfLe 0 (s1aSF M f R) (cFr M f μ z) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hμ
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have e : cFr M f μ z k = 0 := by
      unfold cFr
      rw [ite_eq_right fun h => h.2 hk]
    rw [e, norm_zero, zero_mul]
  · by_cases h1 : k.1 = 0
    · have b0 := s1_bf_nonneg f k
      unfold cFr s1aSF Two.aM s1aFr
      rw [ite_eq_left ⟨h1, hk⟩, ite_eq_left h1, ite_eq_left h1]
      have b1 : ‖μ * (M.coeff k.2 : ℂ)‖ ≤ R * |M.coeff k.2| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
      have b2 : ‖z * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (f.coeff (j, k.2) : ℂ)‖
          ≤ 1 * ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, |f.coeff (j, k.2)| := by
        rw [norm_mul]
        refine mul_le_mul hz ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _) zero_le_one
        exact Finset.sum_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs]
      have := (norm_add_le _ _).trans (add_le_add b1 b2)
      linarith
    · have e : cFr M f μ z k = 0 := by
        unfold cFr
        rw [ite_eq_right fun h => h1 h.1]
      rw [e, norm_zero]
      exact s1aSF_nonneg M f hR k

/-- **The frequencies of the fast harmonics**: `|λ_k| ≥ 1/(2h)` for `ω = (ν, 1/h)`, `k₂ ≠ 0`,
`|k₁| ≤ d`, `|ν| ≤ ν₀h` and small `h`. -/
theorem s1_lamK_ge {h ν ν₀ d : ℝ} (hh : 0 < h) (hν : |ν| ≤ ν₀ * h) (hν₀ : 0 ≤ ν₀) (hd : 0 ≤ d)
    (hsm : 2 * (d * ν₀ + 1) * h ≤ 1) {k : ℤ × ℤ} (hk : k.2 ≠ 0) (hk1 : |(k.1 : ℝ)| ≤ d) :
    1 ≤ 2 * (|lamK (ν, 1 / h) k| * h) := by
  have h1 : (1 : ℝ) ≤ |(k.2 : ℝ)| := by
    have h4 : (1 : ℤ) ≤ |k.2| := Int.one_le_abs hk
    exact_mod_cast h4
  have hh1 : h ≤ 1 := by
    have : 0 ≤ d * ν₀ * h := by positivity
    nlinarith
  have e : |lamK (ν, 1 / h) k| * h = |k.1 * ν * h + k.2| := by
    rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh]
    unfold lamK
    congr 1
    field_simp
  have h2 : |(k.1 : ℝ) * ν * h| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hh]
    have h3 : |(k.1 : ℝ)| * |ν| ≤ d * (ν₀ * h) := mul_le_mul hk1 hν (abs_nonneg _) hd
    have h4 : 0 ≤ d * ν₀ := by positivity
    calc |(k.1 : ℝ)| * |ν| * h ≤ d * (ν₀ * h) * h := mul_le_mul_of_nonneg_right h3 hh.le
      _ = d * ν₀ * h * h := by ring
      _ ≤ d * ν₀ * h * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
      _ ≤ 1 / 2 := by nlinarith
  have h3 : |(k.2 : ℝ)| ≤ |k.1 * ν * h + k.2| + |(k.1 : ℝ) * ν * h| := by
    have := abs_sub (k.1 * ν * h + k.2 : ℝ) (k.1 * ν * h)
    rwa [add_sub_cancel_left] at this
  rw [e]
  linarith

/-- **The solution with a slow part of fixed size.** For `M` with zero mean and any `f` there are
`C, κ₀, s₀` such that for `κ ≥ κ₀`, small `h`, `|ν| ≤ ν₀h`, `|μ| ≤ R₀`, `|τ| ≤ s₀` (not only
`|τ| ≤ ch`!), `|z| ≤ 1` the modes for the profiles `cSF` and `cFr` satisfy `SlowModes`; they are
holomorphic in `z`. -/
theorem exists_slowModes {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ ν₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hν₀ : 0 ≤ ν₀) :
    ∃ C κ₀ s₀ : ℝ, 0 < C ∧ 1 ≤ κ₀ ∧ 0 < s₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        (∀ μ τ z : ℂ, ‖μ‖ ≤ R₀ → ‖τ‖ ≤ s₀ → ‖z‖ ≤ 1 →
          SlowModes C κ h ‖τ‖ (ν, 1 / h) (cSF M f μ τ z) ∧
          SlowModes C κ h 0 (ν, 1 / h) (cFr M f μ z)) ∧
        ∀ μ τ : ℂ, ‖μ‖ ≤ R₀ → ‖τ‖ ≤ s₀ → ∀ k, ∀ u ∈ Two.Drho (κ * h),
          DifferentiableOn ℂ (fun z => Two.WT (cSF M f μ τ z) (ν, 1 / h) k u) (ball 0 1) ∧
          DifferentiableOn ℂ (fun z => Two.T1T (cSF M f μ τ z) (ν, 1 / h) k u) (ball 0 1) ∧
          DifferentiableOn ℂ (fun z => Two.WT (cFr M f μ z) (ν, 1 / h) k u) (ball 0 1) ∧
          DifferentiableOn ℂ (fun z => Two.T1T (cFr M f μ z) (ν, 1 / h) k u) (ball 0 1) := by
  obtain ⟨K₀, C, hK₀, hC, hmain⟩ := s1_slowModes_gen
  obtain ⟨N, hN⟩ : ∃ N, N = Two.nrmS 2 (s1aSF M f R₀) := ⟨_, rfl⟩
  have ha0 := s1aSF_nonneg M f hR₀
  have has := s1_summable_aSF M f R₀ 2
  have hN0 : 0 ≤ N := hN ▸ Two.nrmS_nonneg ha0
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = 2 * K₀ * (N + 1) := ⟨_, rfl⟩
  have hκ₀1 : 1 ≤ κ₀ := by rw [hκ₀]; nlinarith
  have hκ₀0 : 0 < κ₀ := by linarith
  refine ⟨C * (N + 1), κ₀, 1 / κ₀, by positivity, hκ₀1, by positivity, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := by linarith
  refine ⟨min (1 / κ) (1 / (2 * (f.deg * ν₀ + 1))), by positivity, fun h hh hh₀ ν hν => ?_⟩
  have hκh : κ * h ≤ 1 := by
    have h1 := (hh₀.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ hκ0] at h1
    linarith
  have hdh : 2 * (f.deg * ν₀ + 1) * h ≤ 1 := by
    have h1 := (hh₀.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hlam : ∀ k : ℤ × ℤ, k.2 ≠ 0 → s1aSF M f R₀ k ≠ 0 → 1 ≤ 2 * (|lamK (ν, 1 / h) k| * h) :=
    fun k hk hak => s1_lamK_ge hh hν hν₀ (Nat.cast_nonneg _) hdh hk (s1aSF_support M f R₀ hak)
  -- the smallness condition for `s ≤ 1/κ₀`
  have hsm : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / κ₀ → K₀ * ((s + 1 / κ) * Two.nrmS 2 (s1aSF M f R₀)) ≤ 1 := by
    intro s hs hs1
    rw [← hN]
    have h1 : 1 / κ ≤ 1 / κ₀ := one_div_le_one_div_of_le hκ₀0 hκ
    calc K₀ * ((s + 1 / κ) * N) ≤ K₀ * ((1 / κ₀ + 1 / κ₀) * (N + 1)) := by
          have : 0 < 1 / κ := by positivity
          gcongr
          linarith
      _ = 2 * K₀ * (N + 1) / κ₀ := by ring
      _ = 1 := by rw [← hκ₀, div_self hκ₀0.ne']
  have m1 := fun (τ : ℂ) (hτ : ‖τ‖ ≤ 1 / κ₀) => hmain κ h ‖τ‖ hh hκ0 hκh (norm_nonneg _) (ν, 1 / h)
    (s1aSF M f R₀) ha0 has (hsm ‖τ‖ (norm_nonneg _) hτ) hlam
  have m2 := hmain κ h 0 hh hκ0 hκh le_rfl (ν, 1 / h) (s1aSF M f R₀) ha0 has
    (hsm 0 le_rfl (by positivity)) hlam
  rw [← hN] at m1 m2
  refine ⟨fun μ τ z hμ hτ hz => ⟨(m1 τ hτ).1 _ (s1_profLe_cSF hM f hμ hz),
    m2.1 _ (s1_profLe_cFr M f hμ hz)⟩, fun μ τ hμ hτ k u hu => ?_⟩
  have p1 := (m1 τ hτ).2 (ball 0 1) isOpen_ball (fun z => cSF M f μ τ z)
    (fun z hz => s1_profLe_cSF hM f hμ (mem_ball_zero_iff.mp hz).le) (fun k => by
      unfold cSF
      split_ifs
      · exact differentiableOn_const _
      · exact (differentiableOn_id.mul_const _).const_add _
      · exact differentiableOn_const _
      · exact (differentiableOn_id.mul_const _).const_add _) k u hu
  have p2 := m2.2 (ball 0 1) isOpen_ball (fun z => cFr M f μ z)
    (fun z hz => s1_profLe_cFr M f hμ (mem_ball_zero_iff.mp hz).le) (fun k => by
      unfold cFr
      split_ifs
      · exact (differentiableOn_id.mul_const _).const_add _
      · exact differentiableOn_const _) k u hu
  exact ⟨p1.1, p1.2, p2.1, p2.2⟩

end Separatrix.Dynamics.Cyl
