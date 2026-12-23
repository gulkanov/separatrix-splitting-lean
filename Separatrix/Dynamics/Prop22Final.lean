module

public import Separatrix.Dynamics.OsgoodProd
public import Separatrix.Dynamics.TwoAmp
public import Separatrix.Dynamics.Prop22Remainder
public import Separatrix.Dynamics.TheoremTwoThree
public import Separatrix.Dynamics.E2Proof

/-!
# Proposition 2.2: two independent weak amplitudes

Section 10.2. For the profile `K = 1 + μ cos 4θ + s cos x + r cos θ` with independent
complex amplitudes `s`, `r` of the slow and the fast harmonic.

* `cosX`, `cosTh`: `cos x`, `cos θ`; `c22`: the Fourier coefficients of the profile; `Dl`: the
  function `𝒟(0, ·)`; `F22`: the determinant of its Hessian at `0`.
* `entries_joint`: the entries of the Hessian are analytic in `(s, r)` near `0` with a bound
  independent of `h`.
* `det22_bound`: `|F| ≤ C h^{-2} e^{-a/h}` for `|s| + |r| ≤ h²` (Step 3).
* `F22_deriv_s`, `Kfun_props`: formulas (10.8), (10.9).
* `prop_2_2_complex`: Proposition 2.2 with `P = 2` for complex `μ` (Remark 10.3); `prop_2_2`:
  **Proposition 2.2** for real `μ` (no hypotheses are used).
* `prop_2_2_splitDet`: for real `s`, `r` the function `F` is the splitting determinant (2.5).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ComplexConjugate

/-! ## The profile -/

/-- `cos α₁`. -/
def cosX : TrigPoly2 where
  coeff k := if k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1) then 1 / 2 else 0
  deg := 1
  coeff_neg k := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  coeff_eq_zero k hk := by
    have hk' : 1 < k.1 ∨ 1 < -k.1 ∨ 1 < k.2 ∨ 1 < -k.2 := by
      simp only [Nat.cast_one, lt_abs] at hk
      tauto
    split_ifs
    · exfalso
      omega
    · rfl

/-- `cos α₂`. -/
def cosTh : TrigPoly2 where
  coeff k := if k.1 = 0 ∧ (k.2 = 1 ∨ k.2 = -1) then 1 / 2 else 0
  deg := 1
  coeff_neg k := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  coeff_eq_zero k hk := by
    have hk' : 1 < k.1 ∨ 1 < -k.1 ∨ 1 < k.2 ∨ 1 < -k.2 := by
      simp only [Nat.cast_one, lt_abs] at hk
      tauto
    split_ifs
    · exfalso
      omega
    · rfl

theorem Af_cosX : cosX.Af = -1 := by
  have hI : Finset.Icc (-((cosX.deg : ℕ) : ℤ)) (cosX.deg : ℤ) = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  rw [TrigPoly2.Af, hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [cosX]

theorem pf_cosTh : cosTh.pf = TrigPoly.cos 1 := by
  refine trigPoly_ext (fun ℓ => ?_) rfl
  have hI : Finset.Icc (-((cosTh.deg : ℕ) : ℤ)) (cosTh.deg : ℤ) = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-((cosTh.deg : ℕ) : ℤ)) (cosTh.deg : ℤ),
    cosTh.coeff (j, ℓ) else 0) = (TrigPoly.cos 1).coeff ℓ
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cosTh, TrigPoly.cos, Nat.cast_one]
  by_cases h1 : ℓ = 1
  · subst h1
    norm_num
  · by_cases h2 : ℓ = -1
    · subst h2
      norm_num
    · simp [h1, h2]

theorem cos4_meanZero : (TrigPoly.cos 4).MeanZero := by
  change (TrigPoly.cos 4).coeff 0 = 0
  simp [TrigPoly.cos]

theorem cos4_coeff {k : ℤ} (hk : ¬((4 : ℕ) : ℤ) ∣ k) : (TrigPoly.cos 4).coeff k = 0 := by
  have h1 : k ≠ 4 := fun h => hk (by rw [h]; norm_num)
  have h2 : k ≠ -4 := fun h => hk (by rw [h]; norm_num)
  simp [TrigPoly.cos, h1, h2]

theorem cos4_periodPi : (TrigPoly.cos 4).PeriodPi := fun k hk => cos4_coeff (by
  have := Int.odd_iff.mp hk
  push_cast
  omega)

/-- The profile `μ cos 4θ + s cos x + r cos θ`. -/
def c22 (μ s r : ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then μ * (TrigPoly.cos 4).coeff k.2 else 0) + s * cosX.coeff k
    + r * cosTh.coeff k

/-- The majorant of the weak part. -/
def b22 (k : ℤ × ℤ) : ℝ := |cosX.coeff k| + |cosTh.coeff k|

theorem b22_nonneg (k : ℤ × ℤ) : 0 ≤ b22 k := by unfold b22; positivity

theorem b22_summable : Summable fun k : ℤ × ℤ => Two.wtS 1 k * b22 k := by
  have h1 := Two.summable_bf cosX 1 1
  have h2 := Two.summable_bf cosTh 1 1
  refine (h1.add h2).congr fun k => ?_
  unfold Two.bf b22
  ring

theorem c22_eq_s (μ s : ℂ) : c22 μ s 0 = Two.cMf (TrigPoly.cos 4) cosX μ s := by
  funext k
  unfold c22 Two.cMf
  ring

theorem c22_eq_r (μ r : ℂ) : c22 μ 0 r = Two.cMf (TrigPoly.cos 4) cosTh μ r := by
  funext k
  unfold c22 Two.cMf
  ring

theorem c22_neg (μ s r : ℂ) (k : ℤ × ℤ) : c22 μ s r (-k) = c22 μ s r k := by
  unfold c22
  rw [cosX.coeff_neg, cosTh.coeff_neg]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, (TrigPoly.cos 4).coeff_neg]

theorem c22_bd {R₀ e : ℝ} {μ s r : ℂ} (hμ : ‖μ‖ ≤ R₀) (hs : ‖s‖ ≤ e) (hr : ‖r‖ ≤ e) :
    Two.ProfBd (TrigPoly.cos 4) R₀ b22 e (c22 μ s r) := by
  intro k
  unfold c22 b22 Two.aM
  rw [add_assoc, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
    · rw [norm_zero]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

theorem c22_fst (μ r : ℂ) (k : ℤ × ℤ) (hk : k.1 ≠ 0) : c22 μ 0 r k = 0 := by
  unfold c22
  have h1 : cosTh.coeff k = 0 := by simp [cosTh, hk]
  rw [ite_eq_right hk, h1]
  simp

/-- `𝒟(0, ·)` for the profile `c22`. -/
def Dl (μ : ℂ) (h ν : ℝ) (s r : ℂ) : ℂ × ℂ → ℂ := Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0

/-- **The determinant** `F(s, r) = D₁₁D₂₂ - D₁₂²` for the profile `μ cos 4θ + s cos x + r cos θ`. -/
def F22 (μ : ℂ) (h ν : ℝ) (s r : ℂ) : ℂ :=
  hes11 (Dl μ h ν s r) * hes22 (Dl μ h ν s r) - hes12 (Dl μ h ν s r) ^ 2

/-- **The entries are analytic in `(s, r)`** near `0`, with a bound independent of `h`, `ν`; the
determinant is `F22`. -/
theorem entries_joint (μ : ℂ) :
    ∃ e h₁ B : ℝ, 0 < e ∧ 0 < h₁ ∧ 0 < B ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      (AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes12 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes22 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e)) ∧
      (∀ s ∈ ball (0 : ℂ) e, ∀ r ∈ ball (0 : ℂ) e, ‖hes11 (Dl μ h ν s r)‖ ≤ B) ∧
      ∀ s ∈ ball (0 : ℂ) e, ∀ r ∈ ball (0 : ℂ) e,
        (hessM (Dl μ h ν s r) 0).det = F22 μ h ν s r := by
  obtain ⟨e, h₁, C, he, hh₁, hC, hreal⟩ := Two.exists_gen_real (M := TrigPoly.cos 4) (b := b22)
    (R₀ := ‖μ‖) cos4_meanZero b22_nonneg b22_summable (norm_nonneg _)
  refine ⟨e, h₁, 64 * C, he, hh₁, by positivity, fun h hh hlt ν => ?_⟩
  obtain ⟨S, S', -, hnS', hone, hpar⟩ := hreal h hh hlt ν
  have hle : ∀ z ∈ ball (0 : ℂ) e, ‖z‖ ≤ e := fun z hz => (mem_ball_zero_iff.mp hz).le
  have hbd : ∀ s ∈ ball (0 : ℂ) e, ∀ r ∈ ball (0 : ℂ) e,
      Two.ProfBd (TrigPoly.cos 4) ‖μ‖ b22 e (c22 μ s r) := fun s hs r hr =>
    c22_bd le_rfl (hle s hs) (hle r hr)
  have hsol := fun s hs r hr => hone _ (hbd s hs r hr)
  -- the families in `s` and in `r`
  have hS := fun r (hr : r ∈ ball (0 : ℂ) e) => Two.gen_entries (c := fun s => c22 μ s r) hnS'
    isOpen_ball (fun s hs => ⟨(hsol s hs r hr).1, (hsol s hs r hr).2.1⟩)
    (fun k u hu => (hpar _ isOpen_ball (fun s => c22 μ s r) (fun s hs => hbd s hs r hr)
      (fun k => ((differentiableOn_id.mul_const _).const_add _).add_const _) k u hu).2)
  have hR := fun s (hs : s ∈ ball (0 : ℂ) e) => Two.gen_entries (c := fun r => c22 μ s r) hnS'
    isOpen_ball (fun r hr => ⟨(hsol s hs r hr).1, (hsol s hs r hr).2.1⟩)
    (fun k u hu => (hpar _ isOpen_ball (fun r => c22 μ s r) (fun r hr => hbd s hs r hr)
      (fun k => (differentiableOn_id.mul_const _).const_add _) k u hu).2)
  have hU : IsOpen (ball (0 : ℂ) e ×ˢ ball (0 : ℂ) e) := isOpen_ball.prod isOpen_ball
  refine ⟨⟨?_, ?_, ?_⟩, fun s hs r hr => ((hS r hr).2.2.2 s hs).1, fun s hs r hr => ?_⟩
  · exact osgood2_of_bounded (f := fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) hU
      (fun p hp => ((hS p.2 hp.2).2.2.2 p.1 hp.1).1)
      (fun p hp => (hS p.2 hp.2).1.differentiableAt (isOpen_ball.mem_nhds hp.1))
      (fun p hp => (hR p.1 hp.1).1.differentiableAt (isOpen_ball.mem_nhds hp.2))
  · exact osgood2_of_bounded (f := fun p : ℂ × ℂ => hes12 (Dl μ h ν p.1 p.2)) hU
      (fun p hp => ((hS p.2 hp.2).2.2.2 p.1 hp.1).2.1)
      (fun p hp => (hS p.2 hp.2).2.1.differentiableAt (isOpen_ball.mem_nhds hp.1))
      (fun p hp => (hR p.1 hp.1).2.1.differentiableAt (isOpen_ball.mem_nhds hp.2))
  · exact osgood2_of_bounded (f := fun p : ℂ × ℂ => hes22 (Dl μ h ν p.1 p.2)) hU
      (fun p hp => ((hS p.2 hp.2).2.2.2 p.1 hp.1).2.2)
      (fun p hp => (hS p.2 hp.2).2.2.1.differentiableAt (isOpen_ball.mem_nhds hp.1))
      (fun p hp => (hR p.1 hp.1).2.2.1.differentiableAt (isOpen_ball.mem_nhds hp.2))
  · exact Two.det_hessM_eq (Two.Dsym_analyticAt (hsol s hs r hr).2.1 Two.zero_mem_Dreal
      (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos))

/-- **Step 3 of Section 10.2**: `|det ∂²_α 𝒟(0, 0)| ≤ C h^{-2} e^{-a/h}` for `|s| + |r| ≤ h²`. -/
theorem det22_bound (μ : ℂ) (ν₀ : ℝ) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℂ,
      ‖s‖ + ‖r‖ ≤ h ^ 2 →
        ‖(hessM (Dl μ h ν s r) 0).det‖ ≤ C / h ^ 2 * Real.exp (-(aSing / h)) := by
  obtain ⟨C, h₁, hC, hh₁, hb⟩ := Two.det_bound_v (M := TrigPoly.cos 4) (b := b22) (R₀ := ‖μ‖)
    (ν₀ := ν₀) (A := 1) cos4_meanZero b22_nonneg b22_summable (norm_nonneg _) zero_le_one
  refine ⟨C, h₁, hC, hh₁, fun h hh hlt ν hν s r hsr => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖s‖ + ‖r‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 := hb h hh hlt ν hν
    (fun k => if k.1 = 0 then μ * (TrigPoly.cos 4).coeff k.2 else 0)
    (fun k => (s * cosX.coeff k + r * cosTh.coeff k) / (t : ℂ)) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) (fun k => ?_) (t : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0, one_mul, ht]
      exact hsr)
  · have e : (fun k => (if k.1 = 0 then μ * (TrigPoly.cos 4).coeff k.2 else 0)
        + (t : ℂ) * ((s * cosX.coeff k + r * cosTh.coeff k) / (t : ℂ))) = c22 μ s r := by
      funext k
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
    rw [e] at h1
    exact h1
  · unfold Two.aM
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_zero]
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0]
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
  · simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, (TrigPoly.cos 4).coeff_neg]
  · simp only [cosX.coeff_neg, cosTh.coeff_neg]

/-! ## Proposition 2.2 -/

/-- `∂_s F(0, r) = ∂_s D₁₁(0, r) D₂₂(0, r)` (formula (10.8)): `D₁₁ = D₁₂ = 0` for `s = 0`. -/
theorem F22_deriv_s {μ : ℂ} {h ν e : ℝ} (he : 0 < e)
    (h11 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e))
    (h12 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes12 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e))
    (h22 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes22 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e))
    {r : ℂ} (hr : r ∈ ball (0 : ℂ) e) :
    F22 μ h ν 0 r = 0 ∧ deriv (fun s => F22 μ h ν s r) 0
      = deriv (fun s => hes11 (Dl μ h ν s r)) 0 * hes22 (Dl μ h ν 0 r) := by
  obtain ⟨z1, z2⟩ := Two.hes_zero_of_fst (c := c22 μ 0 r) (c22_fst μ r) (ν, 1 / h)
  have z1' : hes11 (Dl μ h ν 0 r) = 0 := z1
  have z2' : hes12 (Dl μ h ν 0 r) = 0 := z2
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) e := mem_ball_self he
  have hline : ∀ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 e ×ˢ ball 0 e) →
      HasDerivAt (fun s => f (s, r)) (deriv (fun s => f (s, r)) 0) 0 := fun f hf =>
    (AnalyticAt.comp (g := f) (f := fun s : ℂ => ((s, r) : ℂ × ℂ)) (x := 0) (hf (0, r) ⟨h0, hr⟩)
      (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have d1 := hline _ h11
  have d2 := hline _ h12
  have d3 := hline _ h22
  simp only at d1 d2 d3
  constructor
  · unfold F22
    rw [z1', z2']
    ring
  · have h1 := (d1.mul d3).sub (d2.pow 2)
    have h2 : (fun s => F22 μ h ν s r) = ((fun s => hes11 (Dl μ h ν s r))
        * fun s => hes22 (Dl μ h ν s r)) - (fun s => hes12 (Dl μ h ν s r)) ^ 2 := rfl
    rw [h2, h1.deriv, z1', z2']
    ring

/-- The function `𝒦_h(r) = -∂_s D₁₁(0, r)` of formula (10.9) is holomorphic near `0` with a bound
independent of `h`. -/
theorem Kfun_props {μ : ℂ} {h ν e B : ℝ} (he : 0 < e)
    (h11 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (ball 0 e ×ˢ ball 0 e))
    (hb11 : ∀ s ∈ ball (0 : ℂ) e, ∀ r ∈ ball (0 : ℂ) e, ‖hes11 (Dl μ h ν s r)‖ ≤ B) :
    DifferentiableOn ℂ (fun r => -deriv (fun s => hes11 (Dl μ h ν s r)) 0) (ball 0 e) ∧
      ∀ r ∈ ball (0 : ℂ) e, ‖-deriv (fun s => hes11 (Dl μ h ν s r)) 0‖ ≤ B / (e / 4) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) e := mem_ball_self he
  have hdS : ∀ r ∈ ball (0 : ℂ) e, deriv (fun s => hes11 (Dl μ h ν s r)) 0
      = dir2 (1, 0) (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (0, r) := fun r hr =>
    (hasDerivAt_dir2_fst (f := fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (x := 0) (θ := r)
      (h11 (0, r) ⟨h0, hr⟩).differentiableAt).deriv
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h1 : AnalyticAt ℂ (fun r => dir2 (1, 0)
        (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (0, r)) r :=
      AnalyticAt.comp (g := dir2 (1, 0) (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)))
        (f := fun r : ℂ => ((0, r) : ℂ × ℂ)) (x := r)
        (analyticAt_dir2 (h11 (0, r) ⟨h0, hr⟩) (1, 0)) (analyticAt_const.prod analyticAt_id)
    have h2 : (fun r => -deriv (fun s => hes11 (Dl μ h ν s r)) 0) =ᶠ[𝓝 r]
        fun r => -dir2 (1, 0) (fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2)) (0, r) := by
      filter_upwards [isOpen_ball.mem_nhds hr] with r' hr'
      rw [hdS r' hr']
    exact (h1.neg.differentiableAt.congr_of_eventuallyEq h2).differentiableWithinAt
  · rw [norm_neg]
    have hds : DifferentiableOn ℂ (fun s => hes11 (Dl μ h ν s r)) (ball 0 e) := fun s hs =>
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => hes11 (Dl μ h ν p.1 p.2))
        (f := fun s : ℂ => ((s, r) : ℂ × ℂ)) (x := s) (h11 (s, r) ⟨hs, hr⟩)
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
    have hcl : closedBall (0 : ℂ) (e / 4) ⊆ ball 0 e := closedBall_subset_ball (by linarith)
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hds.diffContOnCl_ball hcl) (fun s hs => hb11 s (hcl (sphere_subset_closedBall hs)) r hr)

theorem Lh_le_two_mul {h : ℝ} (hh : 0 < h) : Lh h ≤ 2 * h := by
  unfold Lh
  have h3 : Real.exp (-(aSing / h)) ≤ 2 * h ^ 2 := by
    have h4 : 0 < aSing / h := div_pos aSing_pos hh
    have h5 := Real.quadratic_le_exp_of_nonneg h4.le
    have h6 : 1 / h ≤ aSing / h := by
      gcongr
      exact one_le_aSing
    have h7 : (1 / h) ^ 2 / 2 ≤ Real.exp (aSing / h) := by
      have h8 : (1 / h) ^ 2 ≤ (aSing / h) ^ 2 := by gcongr
      linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h7
    field_simp
  calc h⁻¹ * Real.exp (-(aSing / h)) ≤ h⁻¹ * (2 * h ^ 2) := by gcongr
    _ = 2 * h := by field_simp

/-- **Proposition 2.2 for complex `μ`** (Remark 10.3), `P = 2`: for `M = cos 4θ`,
`V = s cos x + r cos θ`, a complex `μ`, and `F = det ∂²_α 𝒟(0, 0)`: `F = (8 G(μ) + o(1)) s r L_h`
uniformly in `|ν| ≤ ν₀ h` and in complex `s ≠ 0`, `r` with `|s|, |r| ≤ h⁸`, `|r| ≥ e^{-2a/h}`, where
`G` is the locally uniform limit of the functions `G_h` of (9.8) (Lemma 9.2, item 3). -/
theorem prop_2_2_complex (μ : ℂ) {G : ℂ → ℂ} (hconv : ∀ R : ℝ, 0 < R →
      TendstoLocallyUniformlyOn (Gh92 (TrigPoly.cos 4) (TrigPoly.cos 1)) G (𝓝[>] 0) (ball 0 R)) :
    Prop22Concl (fun h ν s r => F22 μ h ν s r) (G μ) 2 := by
  have hM := cos4_meanZero
  have hM2 := periodN_two cos4_periodPi
  have hR : (0 : ℝ) < ‖μ‖ + 1 := by positivity
  have hμR : ‖μ‖ ≤ ‖μ‖ + 1 := by linarith
  obtain ⟨e, h₁, B, he, hh₁, hB, hent⟩ := entries_joint μ
  refine prop_2_2_of_section_10_2 (P := 2)
    (K := fun h ν r => -deriv (fun s => hes11 (Dl μ h ν s r)) 0)
    (D := fun h ν r => hes22 (Dl μ h ν 0 r))
    (Gh := fun h ν => -deriv (fun r => hes22 (Dl μ h ν 0 r)) 0 / (2 * Lh h))
    (fun ν₀ hν₀ => ?_) (fun ν₀ hν₀ ε hε => ?_)
  · obtain ⟨C₁, h₂, hC₁, hh₂, hdet⟩ := det22_bound μ ν₀
    obtain ⟨C₄, h₃, hC₄, hh₃, hdet4⟩ := Two.det_bound_N hM cosX (N := 4) (by norm_num)
      (fun k hk => cos4_coeff hk) (fun k hk => by
        have h1 : k.2 ≠ 0 := fun h => hk (by rw [h]; exact dvd_zero _)
        simp [cosX, h1]) (R₀ := ‖μ‖ + 1) (ν₀ := ν₀) (A := 1) hR.le zero_le_one
    obtain ⟨C₅, h₄, hC₅, hh₄, hd0⟩ := Two.hes22_zero_N hM (N := 4) (by norm_num)
      (fun k hk => cos4_coeff hk) cosTh hR
    obtain ⟨κ, K₁, h₅, -, hK₁, hh₅, -, hvar⟩ := Two.first_var_entries hM hM2 cosX hR hν₀.le
    obtain ⟨h₆, hh₆, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
      (eventually_mul_le (4 / e) one_pos))
    obtain ⟨C, hC⟩ : ∃ x : ℝ, x = C₁ + C₄ + C₅ + 3 * K₁ + B / (e / 4) / (e / 4) := ⟨_, rfl⟩
    have hBe : 0 ≤ B / (e / 4) / (e / 4) := by positivity
    have c1 : C₁ ≤ C := by rw [hC]; linarith
    have c4 : C₄ ≤ C := by rw [hC]; linarith
    have c5 : C₅ ≤ C := by rw [hC]; linarith
    have c6 : 3 * K₁ ≤ C := by rw [hC]; linarith
    have c7 : B / (e / 4) / (e / 4) ≤ C := by rw [hC]; linarith
    refine ⟨C, min (min h₁ h₂) (min (min h₃ h₄) (min h₅ h₆)), by positivity,
      fun h hh hlt ν hν => ?_⟩
    rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hlt
    obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ := hlt
    obtain ⟨s1, s2⟩ := hsm h hh l6
    have hh1 : h ≤ 1 := by linarith
    have hhe : h ≤ e / 4 := by
      rw [div_mul_eq_mul_div, div_le_one he] at s2
      linarith
    have hh2 : h ^ 2 ≤ h := by nlinarith
    obtain ⟨⟨a11, a12, a22⟩, hb11, hF⟩ := hent h hh l1 ν
    have hball : ∀ z : ℂ, ‖z‖ ≤ h ^ 2 → z ∈ ball (0 : ℂ) e := fun z hz => by
      rw [mem_ball_zero_iff]
      linarith
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) e := mem_ball_self he
    obtain ⟨hKd, hKb⟩ := Kfun_props he a11 hb11
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hp' : ‖p.1‖ + ‖p.2‖ ≤ h ^ 2 := hp
      have hm : p ∈ ball (0 : ℂ) e ×ˢ ball (0 : ℂ) e :=
        ⟨hball _ (by linarith [norm_nonneg p.2]), hball _ (by linarith [norm_nonneg p.1])⟩
      exact ((a11 p hm).mul (a22 p hm)).sub ((a12 p hm).pow 2)
    · intro r hr
      exact (F22_deriv_s he a11 a12 a22 (hball r hr)).1
    · intro s r hsr
      have hs := hball s (by linarith [norm_nonneg r])
      have hr := hball r (by linarith [norm_nonneg s])
      have h1 := hdet h hh l2 ν hν s r hsr
      rw [hF s hs r hr] at h1
      refine h1.trans ?_
      gcongr
    · intro s hs
      have h1 := hdet4 h hh l3 μ s hμR (by rw [one_mul]; exact hs) ν hν
      rw [← c22_eq_s] at h1
      have h2 : (hessM (Two.Dsym (Two.TF (c22 μ s 0) (ν, 1 / h)) 0) 0).det = F22 μ h ν s 0 :=
        hF s (hball s hs) 0 h0
      rw [h2] at h1
      push_cast at h1
      refine h1.trans ?_
      gcongr
    · filter_upwards [isOpen_ball.mem_nhds h0] with r hr
      rw [(F22_deriv_s he a11 a12 a22 hr).2]
      ring
    · exact hKd.differentiableAt (isOpen_ball.mem_nhds h0)
    · exact (AnalyticAt.comp (g := fun p : ℂ × ℂ => hes22 (Dl μ h ν p.1 p.2))
        (f := fun r : ℂ => ((0, r) : ℂ × ℂ)) (x := 0) (a22 (0, 0) ⟨h0, h0⟩)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    · have h1 := hd0 h hh l4 μ hμR ν
      have h2 : Two.D22 (TrigPoly.cos 4) cosTh h μ ν 0 = hes22 (Dl μ h ν 0 0) := by
        unfold Two.D22 Dl
        rw [c22_eq_r]
      rw [h2] at h1
      push_cast at h1
      refine h1.trans ?_
      gcongr
    · have hcl : closedBall (0 : ℂ) (e / 4) ⊆ ball 0 e := closedBall_subset_ball (by linarith)
      exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        (hKd.diffContOnCl_ball hcl)
        (fun r hr => hKb r (hcl (sphere_subset_closedBall hr)))).trans c7
    · obtain ⟨W, -, -, hW⟩ := hvar h hh l5
      obtain ⟨⟨e1, -, -⟩, ⟨o1, -, -⟩, p1, -, -⟩ := hW μ hμR ν hν
      have h2 : deriv (fun s => hes11 (Dl μ h ν s 0)) 0
          = deriv (Two.D11 (TrigPoly.cos 4) cosX h μ ν) 0 := by
        congr 1
        funext s
        unfold Two.D11 Dl
        rw [c22_eq_s]
      have hLh := Lh_le_two_mul hh
      rw [h2]
      have h9 : -deriv (Two.D11 (TrigPoly.cos 4) cosX h μ ν) 0 - 4
          = -((deriv (Two.D11 (TrigPoly.cos 4) (Two.evenPart cosX) h μ ν) 0
            - 4 * ((cosX.Af : ℝ) : ℂ)) + hes11 (firstVarO cosX W ν h μ)) := by
        rw [← e1, Af_cosX]
        push_cast
        ring
      rw [h9, norm_neg]
      calc _ ≤ K₁ * h + K₁ * Lh h := (norm_add_le _ _).trans (add_le_add p1 o1)
        _ ≤ K₁ * h + K₁ * (2 * h) := by gcongr
        _ = 3 * K₁ * h := by ring
        _ ≤ C * h := by gcongr
    · have hL : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Lh_pos hh).ne'
      field_simp
  · obtain ⟨h₀, hh₀, hG⟩ := Two.formula_10_4_complex hM cos4_periodPi cosTh
      (by rw [pf_cosTh]; exact hconv) hR hν₀ hε
    refine ⟨h₀, hh₀, fun h hh hlt ν hν => ?_⟩
    have h1 := hG h hh hlt μ hμR ν hν
    -- the even part of `cos θ` vanishes
    have h2 : ∀ k, (Two.evenPart cosTh).coeff k = 0 := by
      intro k
      change (if Even k.2 then cosTh.coeff k else 0) = 0
      split_ifs with hk
      · have h3 : k.2 ≠ 1 ∧ k.2 ≠ -1 :=
          ⟨fun h => by rw [h] at hk; exact absurd hk (by decide),
            fun h => by rw [h] at hk; exact absurd hk (by decide)⟩
        simp [cosTh, h3.1, h3.2]
      · rfl
    have h3 : deriv (Two.D22 (TrigPoly.cos 4) (Two.evenPart cosTh) h μ ν) 0 = 0 := by
      have h4 : Two.D22 (TrigPoly.cos 4) (Two.evenPart cosTh) h μ ν
          = fun _ => Two.D22 (TrigPoly.cos 4) (Two.evenPart cosTh) h μ ν 0 := by
        funext τ
        unfold Two.D22
        have h5 : Two.cMf (TrigPoly.cos 4) (Two.evenPart cosTh) μ τ
            = Two.cMf (TrigPoly.cos 4) (Two.evenPart cosTh) μ 0 := by
          funext k
          unfold Two.cMf
          rw [h2]
          simp
        rw [h5]
      rw [h4, deriv_const]
    have h6 : deriv (fun r => hes22 (Dl μ h ν 0 r)) 0
        = deriv (Two.D22 (TrigPoly.cos 4) cosTh h μ ν) 0 := by
      congr 1
      funext r
      unfold Two.D22 Dl
      rw [c22_eq_r]
    rw [h3, sub_zero] at h1
    have hL := Lh_pos hh
    have hLc : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [h6]
    have h7 : -deriv (Two.D22 (TrigPoly.cos 4) cosTh h μ ν) 0 / (2 * (Lh h : ℂ))
        - G μ = -(deriv (Two.D22 (TrigPoly.cos 4) cosTh h μ ν) 0 - -2 * G μ * (Lh h : ℂ))
            / (2 * (Lh h : ℂ)) := by
      field_simp
      ring
    rw [h7, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hL.le, div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    nlinarith [mul_pos hε hL]

theorem cos1_oddHarmonics : (TrigPoly.cos 1).OddHarmonics := pf_cosTh ▸ Two.pf_oddHarmonics cosTh

/-- **Proposition 2.2** with `P = 2`: for `M = cos 4θ`, `V = s cos x + r cos θ`, a real `μ`, and
`F = det ∂²_α 𝒟(0, 0)`: `F = (8 G(μ) + o(1)) s r L_h`, `G = G_{cos 4θ, cos θ}`, uniformly in
`|ν| ≤ ν₀ h` and in complex `s ≠ 0`, `r` with `|s|, |r| ≤ h⁸`, `|r| ≥ e^{-2a/h}`
(formulas (2.11), (2.12)). -/
theorem prop_2_2 (μ : ℝ) :
    Prop22Concl (fun h ν s r => F22 μ h ν s r)
      (Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ : ℂ) 2 := by
  obtain ⟨G, -, -, hreal, -, hconv⟩ := theorem_4_item_1_TSol E2_holds cos4_meanZero cos4_periodPi
    cos1_oddHarmonics
  rw [(hreal μ).2]
  exact prop_2_2_complex μ hconv

/-! ## The splitting determinant for real amplitudes -/

/-- `s cos α₁ + r cos α₂` for real `s`, `r`. -/
def combTP (s r : ℝ) : TrigPoly2 where
  coeff k := s * cosX.coeff k + r * cosTh.coeff k
  deg := 1
  coeff_neg k := by rw [cosX.coeff_neg, cosTh.coeff_neg]
  coeff_eq_zero k hk := by
    rw [cosX.coeff_eq_zero k hk, cosTh.coeff_eq_zero k hk]
    ring

theorem c22_real (μ s r : ℝ) :
    c22 μ s r = Two.cMf (TrigPoly.cos 4) (combTP s r) μ ((1 : ℝ) : ℂ) := by
  funext k
  unfold c22 Two.cMf combTP
  push_cast
  ring

theorem Kc_c22 (μ s r : ℝ) :
    Two.Kc (c22 μ s r) = Two.KMf (dilate2 (TrigPoly.cos 2)) (combTP s r) μ ((1 : ℝ) : ℂ) := by
  rw [dilate2_cos_two, ← Two.KMf_eq, ← c22_real]
  rfl

theorem trigR2_combTP (s r : ℝ) (α : ℝ × ℝ) :
    trigR2 (combTP s r) α = s * Real.cos α.1 + r * Real.cos α.2 := by
  have hI : Finset.Icc (-(((combTP s r).deg : ℕ) : ℤ)) ((combTP s r).deg : ℤ) = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  unfold trigR2
  rw [hI]
  simp only [Finset.sum_insert (show (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) by decide),
    Finset.sum_insert (show (0 : ℤ) ∉ ({1} : Finset ℤ) by decide), Finset.sum_singleton, combTP,
    cosX, cosTh]
  norm_num
  ring

/-- The potential `s cos α₁ + r cos α₂ + μ cos 4α₂`. -/
def V22 (μ s r : ℝ) (α : ℝ × ℝ) : ℝ :=
  s * Real.cos α.1 + r * Real.cos α.2 + μ * Real.cos (4 * α.2)

theorem Vpert_combTP (μ s r : ℝ) :
    Vpert 1 μ (trigR2 (combTP s r)) (trigR (TrigPoly.cos 2)) = V22 μ s r := by
  funext α
  unfold Vpert V22
  have h := trigR_cos 2 two_pos (2 * α.2)
  push_cast at h
  rw [trigR2_combTP, h, one_mul, ← mul_assoc]
  norm_num

/-- **Proposition 2.2 for the splitting determinant (2.5)**: for the equation
`q'' = [1 + s cos α₁(t) + r cos α₂(t) + μ cos 4α₂(t)] sin q`, `α(t) = α + (ν, 1/h) t`, with real
amplitudes, small `h`, `|ν| ≤ ν₀ h`, `s ≠ 0`, `|s|, |r| ≤ h⁸`, `|r| ≥ e^{-2a/h}`, the trajectories
of the unstable and stable manifolds with given angles on the section `q = π` exist and are unique,
the action integrals converge, and `F = (8 G(μ) + o(1)) s r L_h`, `G = G_{cos 4θ, cos θ}`
(`SplitAtDim`). -/
theorem prop_2_2_splitDet (μ : ℝ) {ν₀ ε : ℝ} (hν₀ : 0 < ν₀) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ s r : ℝ, s ≠ 0 →
      |s| ≤ h ^ 8 → |r| ≤ h ^ 8 → Real.exp (-(2 * aSing / h)) ≤ |r| →
        SplitAtDim (V22 μ s r) (ν, 1 / h)
          (8 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) μ * s * r * Lh h) (ε * |s| * |r| * Lh h) := by
  obtain ⟨h₁, hh₁, hmain⟩ := prop_2_2 μ ν₀ hν₀ ε hε
  obtain ⟨h₂, hh₂, hsmall⟩ := Two.exists_gen_small (M := TrigPoly.cos 4) (b := b22)
    (R₀ := ‖(μ : ℂ)‖) cos4_meanZero b22_nonneg b22_summable (norm_nonneg _)
  obtain ⟨e, h₃, B, he, hh₃, -, hent⟩ := entries_joint μ
  obtain ⟨h₄, hh₄, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le 2 he))
  refine ⟨min (min h₁ h₂) (min h₃ h₄), by positivity, fun h hh hlt ν hν s r hs0 hs hr hr0 => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hlt
  obtain ⟨s1, s2⟩ := hsm h hh l4
  have hh8 : h ^ 8 ≤ h := by
    calc h ^ 8 = h ^ 7 * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ hh.le (by linarith)
      _ = h := one_mul h
  have ns : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have nr : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have H := hsmall h hh l2 ν (c22 μ s r) (c22_bd le_rfl (by rw [ns]; linarith)
    (by rw [nr]; linarith))
  have hKe := Kc_c22 μ s r
  have hKV : ∀ β, Two.Kc (c22 μ s r) (Two.toC β) = ((1 + V22 μ s r β : ℝ) : ℂ) := by
    intro β
    rw [hKe, Two.KMf_real, Vpert_combTP]
  have hKan : AnalyticOnNhd ℂ (Two.Kc (c22 μ s r)) (polyStrip 1) := by
    rw [hKe]
    exact Two.analyticOnNhd_KMf _ _ _ _ _
  have hKb := Two.norm_KMf_le (dilate2 (TrigPoly.cos 2)) (combTP s r) μ ((1 : ℝ) : ℂ)
  rw [← hKe] at hKb
  have hK : ∀ α ∈ polyStrip 1, conj (Two.Kc (c22 μ s r) (conj α.1, conj α.2))
      = Two.Kc (c22 μ s r) α := fun α _ => by
    rw [hKe]
    exact Two.conj_KMf _ _ _ _ _
  have hVe : ∀ β, V22 μ s r (-β) = V22 μ s r β := fun β => by
    rw [← Vpert_combTP]
    exact Two.Vpert_neg _ _ _ _ _
  refine H.splitAtDim hKan hKb hK hKV hVe ?_
  have h3 : (hessM (Two.Dsym (Two.TF (c22 μ s r) (ν, 1 / h)) 0) 0).det = F22 μ h ν s r :=
    (hent h hh l3 ν).2.2 s (by rw [mem_ball_zero_iff, ns]; linarith) r
      (by rw [mem_ball_zero_iff, nr]; linarith)
  have h4 := hmain h hh l1 ν hν (s : ℂ) (r : ℂ) (Complex.ofReal_ne_zero.mpr hs0)
    (by rw [ns]; exact hs) (by rw [nr]; exact hr) (by rw [nr]; exact hr0)
  simp only at h4
  rw [ns, nr, ← h3] at h4
  refine le_trans (le_of_eq ?_) h4
  congr 1
  push_cast
  ring

end Separatrix.Dynamics
