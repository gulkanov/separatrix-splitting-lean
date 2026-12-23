module

public import Separatrix.Laplace.PaperFormalNewtonA

/-!
# The formal solution of equation (1.13), second part: uniqueness and existence

For `Y = ξ - x` equation (1.13), multiplied by `1/ξ`, is the equation `EqN` in the ring of the
series whose coefficients are power series in `1/ξ`:
`𝖣²Y = ξ⁻¹ (2𝖣Y + zM + Y 𝖣²Y - (𝖣Y)²)`.

* `eq_zero_of_order`: the key lemma for the uniqueness; in the lowest order `ξ^{-k}` the modes
  `n ≠ 0` give `n² p_n = 0`, and the mode `0` gives `k(k + 3) p_0 = 0`.
* `EqN.constantCoeff_eq_zero`: a solution `Y = O(1/ξ)` has no terms of order `z⁰`.
* `EqN.unique`: **uniqueness**.
* `deriv_sq_mul_YC`: the mode identity `∂_s[(n - s)² Ŷ] = Q̂ + 2(n - s) Ŷ` near `s = 0` for every
  `M` (in `Laplace/YCmode.lean` it is proved for the frequencies in `Nℤ`, `N ≥ 2`).
* `Ysol`, `eqN_Ysol`: **existence**: `Y = Σ_j z^j Σ_n e^{inθ} bInv Ŷ^{[n]}_{(j)}` is a solution if
  `M` has zero mean.
-/

@[expose] public section

noncomputable section

namespace Separatrix.FormalNewton

open Complex Filter Topology Set PowerSeries Separatrix.Borel Separatrix.Laplace Separatrix.Formal
open scoped Real

/-! ## The order in `1/ξ` -/

theorem coeff_sum_single {A : Type*} [CommRing A] (S : Finset ℤ) (g : ℤ → A) (n : ℤ) :
    (∑ m ∈ S, AddMonoidAlgebra.single m (g m) : TP A).coeff n = if n ∈ S then g n else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_ite_eq' S n g

/-- `w = 1/ξ` as a finite sum with the single mode `0`. -/
def Wt : TP PS := AddMonoidAlgebra.single 0 X

theorem Wt_pow (k : ℕ) : Wt ^ k = AddMonoidAlgebra.single 0 (X ^ k) := by
  unfold Wt
  rw [AddMonoidAlgebra.single_pow, smul_zero]

/-- The divisibility by `w^k` is checked on the modes. -/
theorem Wt_pow_dvd_iff {k : ℕ} {P : TP PS} : Wt ^ k ∣ P ↔ ∀ n, (X : PS) ^ k ∣ P.coeff n := by
  rw [Wt_pow]
  constructor
  · rintro ⟨Q, rfl⟩ n
    rw [AddMonoidAlgebra.coeff_single_zero_mul]
    exact dvd_mul_right _ _
  · intro h
    choose q hq using h
    refine ⟨∑ n ∈ P.coeff.support, AddMonoidAlgebra.single n (q n),
      AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)⟩
    rw [AddMonoidAlgebra.coeff_single_zero_mul, coeff_sum_single]
    split_ifs with hn
    · exact hq n
    · rw [mul_zero]
      exact Finsupp.notMem_support_iff.mp hn

theorem X_pow_succ_dvd_dPS {k : ℕ} {a : PS} (h : (X : PS) ^ k ∣ a) :
    (X : PS) ^ (k + 1) ∣ dPS a := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rcases m with _ | m
  · exact coeff_zero_dPS a
  · rw [coeff_succ_dPS, h m (by omega), mul_zero]

theorem X_pow_dvd_Dn {k : ℕ} {a : PS} (c : ℂ) (h : (X : PS) ^ k ∣ a) : (X : PS) ^ k ∣ Dn c a := by
  unfold Dn
  rw [smul_eq_C_mul]
  exact dvd_add ((pow_dvd_pow X (Nat.le_succ k)).trans (X_pow_succ_dvd_dPS h)) (h.mul_left _)

theorem coeff_Dn_of_dvd {k : ℕ} {a : PS} (c : ℂ) (h : (X : PS) ^ k ∣ a) :
    coeff k (Dn c a) = c * coeff k a := by
  unfold Dn
  rw [map_add, map_smul, smul_eq_mul,
    X_pow_dvd_iff.mp (X_pow_succ_dvd_dPS h) k (Nat.lt_succ_self k), zero_add]

theorem Dn_zero (a : PS) : Dn 0 a = dPS a := by
  unfold Dn
  rw [zero_smul, add_zero]

/-- `𝖣` on the coefficients of the powers of `z`. -/
def tD (P : TP PS) : TP PS := dXi dPS P - algebraMap ℂ (TP PS) I * dTheta PS P

theorem coeff_sD (F : ZS PS) (j : ℕ) : coeff j (sD dPS F) = tD (coeff j F) := by
  unfold sD calD tD
  rw [map_sub, coeff_C_mul, coeff_liftD, coeff_liftD]

theorem coeff_tD (P : TP PS) (n : ℤ) : (tD P).coeff n = Dn n (P.coeff n) := by
  have h1 := cf_sD dPS (C P) 0 n
  unfold cf at h1
  rw [coeff_sD, coeff_zero_C] at h1
  exact h1

theorem tD_zero : tD 0 = 0 := by
  unfold tD
  rw [map_zero, map_zero, mul_zero, sub_zero]

/-- **The key lemma**: a solution `P = O(1/ξ)` of `𝖣²P = ξ⁻¹(2𝖣P + N)` vanishes if the source `N`
is of higher order than `P`. In the lowest order `w^k` of `P` the modes `n ≠ 0` give `n² p_n = 0`,
and then the mode `0` gives `k(k + 3) p_0 = 0`. -/
theorem eq_zero_of_order {P N : TP PS} (h1 : Wt ^ 1 ∣ P)
    (heq : tD (tD P) = Wt * (2 * tD P + N))
    (hN1 : ∀ k, 1 ≤ k → Wt ^ k ∣ P → Wt ^ k ∣ N)
    (hN2 : ∀ k, 1 ≤ k → Wt ^ k ∣ P → Wt ^ (k + 1) ∣ tD P → Wt ^ (k + 1) ∣ tD (tD P) →
      Wt ^ (k + 2) ∣ N) : P = 0 := by
  have hstep : ∀ k, 1 ≤ k → Wt ^ k ∣ P → Wt ^ (k + 1) ∣ P := by
    intro k hk hP
    have hPn := Wt_pow_dvd_iff.mp hP
    have hDP : Wt ^ k ∣ tD P := Wt_pow_dvd_iff.mpr fun n => by
      rw [coeff_tD]
      exact X_pow_dvd_Dn _ (hPn n)
    have hDD : Wt ^ (k + 1) ∣ tD (tD P) := by
      rw [heq, pow_succ']
      exact mul_dvd_mul_left _ (dvd_add (hDP.mul_left 2) (hN1 k hk hP))
    -- from `coeff k = 0` to the divisibility
    have hup : ∀ n : ℤ, coeff k (P.coeff n) = 0 → (X : PS) ^ (k + 1) ∣ P.coeff n := by
      intro n h0
      rw [X_pow_dvd_iff]
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · exact X_pow_dvd_iff.mp (hPn n) m h
      · rw [h, h0]
    -- the modes `n ≠ 0`
    have hne : ∀ n : ℤ, n ≠ 0 → (X : PS) ^ (k + 1) ∣ P.coeff n := by
      intro n hn
      refine hup n ?_
      have h2 := X_pow_dvd_iff.mp (Wt_pow_dvd_iff.mp hDD n) k (Nat.lt_succ_self k)
      rw [coeff_tD, coeff_tD, coeff_Dn_of_dvd _ (X_pow_dvd_Dn _ (hPn n)),
        coeff_Dn_of_dvd _ (hPn n)] at h2
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      exact ((mul_eq_zero.mp h2).resolve_left hn' |> mul_eq_zero.mp).resolve_left hn'
    -- the mode `0`
    have hD1 : Wt ^ (k + 1) ∣ tD P := Wt_pow_dvd_iff.mpr fun n => by
      rw [coeff_tD]
      by_cases hn : n = 0
      · rw [hn, Int.cast_zero, Dn_zero]
        exact X_pow_succ_dvd_dPS (hPn 0)
      · exact X_pow_dvd_Dn _ (hne n hn)
    have hN := X_pow_dvd_iff.mp (Wt_pow_dvd_iff.mp (hN2 k hk hP hD1 hDD) 0) (k + 1) (by omega)
    have h3 := congrArg (fun Q : TP PS => coeff (k + 1 + 1) (Q.coeff 0)) heq
    have h4 : (Wt * (2 * tD P + N)).coeff 0
        = X * ((tD P).coeff 0 + (tD P).coeff 0 + N.coeff 0) := by
      unfold Wt
      rw [AddMonoidAlgebra.coeff_single_zero_mul, two_mul, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
    simp only [h4, coeff_tD, Int.cast_zero, Dn_zero, coeff_succ_X_mul, map_add, hN,
      coeff_succ_dPS] at h3
    have h5 : ((k : ℂ) * (k + 3)) * coeff k (P.coeff 0) = 0 := by
      push_cast at h3
      linear_combination h3
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk3 : (k : ℂ) + 3 ≠ 0 := by
      have : ((k + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this
      exact this
    have h6 := (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hk0 hk3)
    refine Wt_pow_dvd_iff.mpr fun n => ?_
    by_cases hn : n = 0
    · rw [hn]
      exact hup 0 h6
    · exact hne n hn
  have hall : ∀ k, 1 ≤ k → Wt ^ k ∣ P := fun k hk =>
    Nat.le_induction h1 (fun k hk ih => hstep k hk ih) k hk
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => PowerSeries.ext fun m => ?_)
  have h2 := X_pow_dvd_iff.mp (Wt_pow_dvd_iff.mp (hall (m + 1) (by omega)) n) m (Nat.lt_succ_self m)
  rw [h2]
  simp

/-! ## Uniqueness of the solution of the equation in the ring of the power series in `1/ξ` -/

/-- `Y = O(1/ξ)`: the coefficients are power series in `1/ξ` without constant term. -/
def Small (Y : ZS PS) : Prop := ∀ j n, constantCoeff (cf j n Y) = 0

/-- Equation (1.13) for `Y = ξ - x`, multiplied by `1/ξ`:
`𝖣²Y = ξ⁻¹ (2𝖣Y + zM + Y 𝖣²Y - (𝖣Y)²)`. -/
def EqN (M : TrigPoly) (Y : ZS PS) : Prop :=
  sD dPS (sD dPS Y) = C Wt * (2 * sD dPS Y
    + (X * C (mT PS M) + (Y * sD dPS (sD dPS Y) - sD dPS Y ^ 2)))

theorem Small.dvd {Y : ZS PS} (hY : Small Y) (j : ℕ) : Wt ^ 1 ∣ coeff j Y :=
  Wt_pow_dvd_iff.mpr fun n => by
    rw [pow_one, X_dvd_iff]
    exact hY j n

theorem constantCoeff_sD (F : ZS PS) :
    constantCoeff (sD dPS F) = tD (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_sD]

/-- **The order `z⁰` of a solution vanishes.** -/
theorem EqN.constantCoeff_eq_zero {M : TrigPoly} {Y : ZS PS} (hs : Small Y) (hY : EqN M Y) :
    constantCoeff Y = 0 := by
  have h := congrArg (constantCoeff (R := TP PS)) hY
  simp only [map_mul, map_add, map_sub, map_pow, constantCoeff_sD, constantCoeff_C,
    constantCoeff_X, zero_mul, zero_add, map_ofNat] at h
  have hP := hs.dvd 0
  rw [coeff_zero_eq_constantCoeff_apply] at hP
  generalize constantCoeff Y = P at h hP
  refine eq_zero_of_order hP h (fun k _ hk => ?_) fun k hk hk1 hk2 hk3 => ?_
  · have hDP : Wt ^ k ∣ tD P := Wt_pow_dvd_iff.mpr fun n => by
      rw [coeff_tD]
      exact X_pow_dvd_Dn _ (Wt_pow_dvd_iff.mp hk n)
    exact dvd_sub (hk.mul_right _) (hDP.trans (dvd_pow_self _ two_ne_zero))
  · refine dvd_sub ?_ ?_
    · have h1 := mul_dvd_mul hk1 hk3
      rw [← pow_add] at h1
      exact (pow_dvd_pow Wt (by omega)).trans h1
    · have h1 := mul_dvd_mul hk2 hk2
      rw [← pow_add, ← sq] at h1
      exact (pow_dvd_pow Wt (by omega)).trans h1

theorem X_pow_dvd_sD {k : ℕ} {F : ZS PS} (h : (X : ZS PS) ^ k ∣ F) :
    (X : ZS PS) ^ k ∣ sD dPS F := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_sD, h m hm, tD_zero]

theorem sD_sub {A : Type*} [CommRing A] [Algebra ℂ A] (d : Derivation ℂ A A) (F G : ZS A) :
    sD d (F - G) = sD d F - sD d G :=
  cf_ext fun j n => by
    rw [cf_sD, cf_sub, cf_sub, cf_sD, cf_sD, map_sub, smul_sub]
    abel

/-- **Uniqueness**: two solutions `Y = O(1/ξ)` coincide. The orders in `z` are compared one by one;
in the lowest order in which the solutions differ the difference satisfies the linear equation. -/
theorem EqN.unique {M : TrigPoly} {F G : ZS PS} (hF : Small F) (hG : Small G) (eF : EqN M F)
    (eG : EqN M G) : F = G := by
  have hF0 : (X : ZS PS) ^ 1 ∣ F := by
    rw [pow_one, X_dvd_iff]
    exact eF.constantCoeff_eq_zero hF
  have hG0 : (X : ZS PS) ^ 1 ∣ G := by
    rw [pow_one, X_dvd_iff]
    exact eG.constantCoeff_eq_zero hG
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = F - G := ⟨_, rfl⟩
  have hsm : ∀ j, Wt ^ 1 ∣ coeff j Δ := fun j => by
    rw [hΔ, map_sub]
    exact dvd_sub (hF.dvd j) (hG.dvd j)
  have hD1 : sD dPS Δ = sD dPS F - sD dPS G := by rw [hΔ, sD_sub]
  have hD2 : sD dPS (sD dPS Δ) = sD dPS (sD dPS F) - sD dPS (sD dPS G) := by rw [hD1, sD_sub]
  have hdiff : sD dPS (sD dPS Δ) = C Wt * (2 * sD dPS Δ + (F * sD dPS (sD dPS Δ)
      + Δ * sD dPS (sD dPS G) - sD dPS Δ * (sD dPS F + sD dPS G))) := by
    unfold EqN at eF eG
    rw [hD2, hD1, hΔ]
    linear_combination eF - eG
  have key : ∀ j : ℕ, (X : ZS PS) ^ j ∣ Δ := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      exact one_dvd _
    | succ j ih =>
      have hE : coeff j (F * sD dPS (sD dPS Δ) + Δ * sD dPS (sD dPS G)
          - sD dPS Δ * (sD dPS F + sD dPS G)) = 0 := by
        refine (X_pow_dvd_iff (n := j + 1)).mp ?_ j (Nat.lt_succ_self j)
        have a1 := mul_dvd_mul hF0 (X_pow_dvd_sD (X_pow_dvd_sD ih))
        have a2 := mul_dvd_mul ih (X_pow_dvd_sD (X_pow_dvd_sD hG0))
        have a3 := mul_dvd_mul (X_pow_dvd_sD ih) (dvd_add (X_pow_dvd_sD hF0) (X_pow_dvd_sD hG0))
        rw [← pow_add] at a1 a2 a3
        rw [add_comm 1 j] at a1
        exact dvd_sub (dvd_add a1 a2) a3
      have h := congrArg (coeff j) hdiff
      rw [coeff_sD, coeff_sD, coeff_C_mul, map_add, hE, two_mul, map_add, coeff_sD, ← two_mul] at h
      have h0 : coeff j Δ = 0 := eq_zero_of_order (N := 0) (hsm j) h
        (fun k _ _ => dvd_zero _) fun k _ _ _ _ => dvd_zero _
      rw [X_pow_dvd_iff]
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h1 | h1
      · exact X_pow_dvd_iff.mp ih m h1
      · rw [h1, h0]
  have hz : Δ = 0 := PowerSeries.ext fun j => by
    rw [X_pow_dvd_iff.mp (key (j + 1)) j (Nat.lt_succ_self j), map_zero]
  rw [hΔ] at hz
  exact sub_eq_zero.mp hz

/-! ## The functions of Definition 1.1 near `s = 0` -/

theorem periodN_one (M : TrigPoly) : M.PeriodN 1 := fun k hk => absurd (by simp) hk

theorem ball_subset_Omega (N : ℝ) : Metric.ball (0 : ℂ) N ⊆ Omega N := fun s hs _ =>
  (abs_re_le_norm s).trans_lt (mem_ball_zero_iff.mp hs)

theorem analyticAt_of_classA {N : ℕ} (hN : 0 < N) {f : ℂ → ℂ} (hf : ClassA N f) :
    AnalyticAt ℂ f 0 :=
  hf.diff.analyticAt ((isOpen_Omega N).mem_nhds (ball_subset_Omega N
    (Metric.mem_ball_self (Nat.cast_pos.mpr hN))))

theorem analyticAt_YC (M : TrigPoly) (j : ℕ) (n : ℤ) : AnalyticAt ℂ (YC M j n) 0 :=
  analyticAt_of_classA one_pos (classA_YC one_pos (periodN_one M) j n)

theorem analyticAt_QC (M : TrigPoly) (j : ℕ) (n : ℤ) : AnalyticAt ℂ (QC M j n) 0 :=
  analyticAt_of_classA one_pos ((classA_YC_QC one_pos (periodN_one M) j).1 n)

theorem analyticAt_YpowC (M : TrigPoly) (r j : ℕ) (n : ℤ) : AnalyticAt ℂ (YpowC M r j n) 0 :=
  analyticAt_of_classA one_pos (classA_YpowC one_pos (periodN_one M) r j n)

theorem intZero_eq_convA (G : ℂ → ℂ) : intZero G = convA (fun _ => 1) G := by
  funext s
  unfold intZero convA
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun τ : ℝ => G ((τ : ℂ) * s)) 1
  rw [sub_self, sub_zero] at h
  simp only [one_mul]
  exact h.symm

/-- `∂_s ∫₀ˢ G = G(s)` near zero. -/
theorem hasDerivAt_intZero_ball {r : ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 r))
    {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) r) : HasDerivAt (intZero G) (G s) s := by
  rw [intZero_eq_convA]
  refine (hasDerivAt_convA (differentiableOn_const 1) hG hs).congr_deriv ?_
  rw [deriv_const', one_mul]
  simp [convA]

/-- If `(c - s)⁴ f = I` and `I' = (c - s)² q`, then `((c - s)² f)' = q + 2(c - s) f`. -/
theorem hasDerivAt_sq_mul {c : ℂ} {f q I : ℂ → ℂ} {s : ℂ} (hne : c - s ≠ 0)
    (hf : ∀ᶠ t in 𝓝 s, (c - t) ^ 4 * f t = I t) (hI : HasDerivAt I ((c - s) ^ 2 * q s) s) :
    HasDerivAt (fun t => (c - t) * ((c - t) * f t)) (q s + 2 * ((c - s) * f s)) s := by
  have hd := hasDerivAt_sub_sq c s
  have h := hI.div hd (pow_ne_zero 2 hne)
  have hev : (fun t => (c - t) * ((c - t) * f t)) =ᶠ[𝓝 s] fun t => I t / (c - t) ^ 2 := by
    have hc : ∀ᶠ t in 𝓝 s, c - t ≠ 0 :=
      (continuous_const.sub continuous_id).continuousAt.eventually_ne hne
    filter_upwards [hf, hc] with t ht hct
    rw [← ht]
    field_simp
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← hf.self_of_nhds]
  field_simp
  ring

/-- The formulas (1.8), (1.9) in the form `(n - s)⁴ Ŷ = I`, `I' = (n - s)² Q̂`, near zero. -/
theorem exists_primitive (M : TrigPoly) (j : ℕ) (n : ℤ) : ∃ I : ℂ → ℂ,
    ∀ s ∈ Metric.ball (0 : ℂ) 1, s ≠ 0 → (n : ℂ) - s ≠ 0 ∧
      ((n : ℂ) - s) ^ 4 * YC M j n s = I s ∧ HasDerivAt I (((n : ℂ) - s) ^ 2 * QC M j n s) s := by
  have hne : ∀ s ∈ Metric.ball (0 : ℂ) 1, s ≠ 0 → (n : ℂ) - s ≠ 0 := by
    intro s hs hs0 h
    have h1 : (n : ℂ) = s := sub_eq_zero.mp h
    have hn0 : n ≠ 0 := fun h0 => hs0 (by rw [← h1, h0, Int.cast_zero])
    have h2 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hn0
    rw [h1] at h2
    exact absurd (mem_ball_zero_iff.mp hs) (not_lt.mpr h2)
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · refine ⟨fun _ => 0, fun s hs hs0 => ⟨hne s hs hs0, ?_, ?_⟩⟩
      · rw [YC_zero_ord, mul_zero]
      · have hQ : QC M 0 n s = 0 := by
          rw [QC_eq']
          simp
        rw [hQ, mul_zero]
        exact hasDerivAt_const s 0
    · refine ⟨fun _ => (n : ℂ) ^ 2 * (M.coeff n : ℂ), fun s hs hs0 => ⟨hne s hs hs0, ?_, ?_⟩⟩
      · have h1 := hne s hs hs0
        by_cases hn0 : n = 0
        · rw [YC]
          simp [hn0]
        · rw [YC]
          simp only [one_ne_zero, ↓reduceIte, hn0]
          field_simp
      · have hQ : QC M 1 n s = 0 := by
          rw [QC_eq', show Finset.Ioo 0 1 = (∅ : Finset ℕ) by decide]
          simp
        rw [hQ, mul_zero]
        exact hasDerivAt_const s _
  · have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hQd : DifferentiableOn ℂ (QC M j n) (Metric.ball 0 1) := by
      have h := ((classA_YC_QC one_pos (periodN_one M) j).1 n).diff
      rw [Nat.cast_one] at h
      exact h.mono (ball_subset_Omega 1)
    have hG : DifferentiableOn ℂ (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) (Metric.ball 0 1) :=
      (((differentiable_const _).sub differentiable_id).pow 2).differentiableOn.mul hQd
    refine ⟨intZero fun t => ((n : ℂ) - t) ^ 2 * QC M j n t, fun s hs hs0 =>
      ⟨hne s hs hs0, ?_, hasDerivAt_intZero_ball hG hs⟩⟩
    have h1 := hne s hs hs0
    by_cases hn0 : n = 0
    · subst hn0
      have h2 : YC M j 0 s = intZero (fun t => t ^ 2 * QC M j 0 t) s / s ^ 4 := by
        rw [YC]
        simp only [hj0, hj1, ↓reduceIte]
        exact avg_dslope_eq' (QC_zero M j 0) hs0
      have h3 : (fun t => (((0 : ℤ) : ℂ) - t) ^ 2 * QC M j 0 t) = fun t => t ^ 2 * QC M j 0 t := by
        funext t
        push_cast
        ring
      rw [h2, h3, Int.cast_zero, zero_sub, show (-s) ^ 4 = s ^ 4 by ring,
        mul_div_cancel₀ _ (pow_ne_zero 4 hs0)]
    · have h2 : YC M j n s
          = intZero (fun t => ((n : ℂ) - t) ^ 2 * QC M j n t) s / ((n : ℂ) - s) ^ 4 := by
        rw [YC]
        simp only [hj0, hj1, hn0, ↓reduceIte]
      rw [h2, mul_div_cancel₀ _ (pow_ne_zero 4 h1)]

/-- **The mode identity near zero** `∂_s[(n - s)² Ŷ] = Q̂ + 2(n - s) Ŷ`, for every `M`. -/
theorem deriv_sq_mul_YC (M : TrigPoly) (j : ℕ) (n : ℤ) :
    deriv (fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s)) =ᶠ[𝓝 0]
      fun s => QC M j n s + 2 * (((n : ℂ) - s) * YC M j n s) := by
  have hf := analyticAt_YC M j n
  have h1 := analyticAt_sub_mul hf (n : ℂ)
  have h2 := analyticAt_sub_mul h1 (n : ℂ)
  have hr : AnalyticAt ℂ (fun s => QC M j n s + 2 * (((n : ℂ) - s) * YC M j n s)) 0 :=
    (analyticAt_QC M j n).add (analyticAt_const.mul h1)
  refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h2.deriv.continuousAt
    hr.continuousAt).mp ?_
  obtain ⟨I, hI⟩ := exists_primitive M j n
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs hs0
  obtain ⟨a1, -, a3⟩ := hI s hs hs0
  refine (hasDerivAt_sq_mul a1 ?_ a3).deriv
  filter_upwards [Metric.isOpen_ball.mem_nhds hs, isOpen_ne.mem_nhds hs0] with t ht ht0
  exact (hI t ht ht0).2.1

/-- **The equation of the mode `e^{inθ}` in the order `z^j`** for `y = bInv Ŷ^{[n]}_{(j)}`:
`(∂_ξ + n)² y = ξ⁻¹ (M̂_n δ_{j1} + bInv Q̂^{[n]}_{(j)} + 2(∂_ξ + n) y)`. -/
theorem mode_eq (M : TrigPoly) (hM0 : M.MeanZero) (j : ℕ) (n : ℤ) :
    Dn n (Dn n (bInv (YC M j n))) = X * (C (if j = 1 then (M.coeff n : ℂ) else 0)
      + (bInv (QC M j n) + (2 : ℂ) • Dn n (bInv (YC M j n)))) := by
  have hf := analyticAt_YC M j n
  have h1 := analyticAt_sub_mul hf (n : ℂ)
  have h0 := sq_mul_YC_zero M hM0 j n
  have h2 : AnalyticAt ℂ (fun s => 2 * (((n : ℂ) - s) * YC M j n s)) 0 := analyticAt_const.mul h1
  rw [← bInv_sub_mul hf, ← bInv_sub_mul h1,
    bInv_eq_X_mul fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s),
    bInv_congr (deriv_sq_mul_YC M j n), bInv_add (analyticAt_QC M j n) h2, bInv_const_mul, ← h0]
  congr 3
  ring

/-! ## The quadratic term -/

theorem dPS_smul (c : ℂ) (a : PS) : dPS (c • a) = c • dPS a := Derivation.map_smul dPS c a

/-- **The convolution with the kernel of (1.10)** corresponds to the bilinear form
`f 𝖣²g + g 𝖣²f - 2 𝖣f 𝖣g` on the modes `a`, `b`. -/
theorem bInv_kconv {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (a b : ℂ) :
    bInv (kconv (a - b) f g) = bInv f * Dn b (Dn b (bInv g)) + Dn a (Dn a (bInv f)) * bInv g
      - 2 * (Dn a (bInv f) * Dn b (bInv g)) := by
  have g1 : AnalyticAt ℂ (fun u => u * g u) 0 := analyticAt_id.mul hg
  have g2 : AnalyticAt ℂ (fun u => u * (u * g u)) 0 := analyticAt_id.mul g1
  have f1 := analyticAt_sub_mul hf (a - b)
  have f2 := analyticAt_sub_mul f1 (a - b)
  have hk : kconv (a - b) f g = fun t =>
      (convA (fun u => (a - b - u) * ((a - b - u) * f u)) g t
        + 2 * convA (fun u => (a - b - u) * f u) (fun u => u * g u) t)
        + convA f (fun u => u * (u * g u)) t := by
    have e1 : (fun u => (a - b - u) ^ 2 * f u) = fun u => (a - b - u) * ((a - b - u) * f u) := by
      funext u
      ring
    have e2 : (fun u => u ^ 2 * g u) = fun u => u * (u * g u) := by
      funext u
      ring
    funext t
    unfold kconv
    rw [e1, e2]
  have c1 := analyticAt_convA f2 hg
  have c2 : AnalyticAt ℂ
      (fun t => 2 * convA (fun u => (a - b - u) * f u) (fun u => u * g u) t) 0 :=
    analyticAt_const.mul (analyticAt_convA f1 g1)
  have c3 : AnalyticAt ℂ (fun t => convA (fun u => (a - b - u) * ((a - b - u) * f u)) g t
      + 2 * convA (fun u => (a - b - u) * f u) (fun u => u * g u) t) 0 := c1.add c2
  rw [hk, bInv_add c3 (analyticAt_convA hf g2), bInv_add c1 c2, bInv_const_mul,
    bInv_convA f2 hg, bInv_convA f1 g1, bInv_convA hf g2, bInv_sub_mul f1, bInv_sub_mul hf,
    bInv_id_mul g1, bInv_id_mul hg]
  unfold Dn
  simp only [map_add, map_neg, dPS_smul]
  simp only [smul_eq_C_mul, map_sub, map_ofNat]
  ring

/-- `2 bInv Q̂^{[n]}_{(j)}` as a sum over the antidiagonal. -/
theorem two_smul_bInv_QC (M : TrigPoly) (j : ℕ) (n : ℤ) :
    (2 : ℂ) • bInv (QC M j n) = ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ ints (j * M.deg),
      bInv (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ)) (fun u => YC M p.1 m u)
        (fun u => YC M p.2 (n - m) u)) := by
  have hY : ∀ i m, ClassA ((1 : ℕ) : ℝ) (YC M i m) := fun i m =>
    classA_YC one_pos (periodN_one M) i m
  have hk : ∀ a b : ℕ, ∀ m : ℤ, AnalyticAt ℂ (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ))
      (fun u => YC M a m u) (fun u => YC M b (n - m) u)) 0 := fun a b m =>
    analyticAt_of_classA one_pos (ClassA.kconv (by norm_num) (hY a m) (hY b (n - m)) _)
  have e : QC M j n = fun t => 1 / 2 * ∑ j₁ ∈ Finset.Ioo 0 j, ∑ m ∈ ints (j * M.deg),
      kconv ((m : ℂ) - ((n - m : ℤ) : ℂ)) (fun u => YC M j₁ m u)
        (fun u => YC M (j - j₁) (n - m) u) t := funext (QC_eq' M j n)
  rw [e, bInv_const_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
    bInv_sum _ fun j₁ _ => Finset.analyticAt_fun_sum _ fun m _ => hk j₁ (j - j₁) m]
  rw [sum_antidiagonal_eq_sum_Ioo (fun a b => ∑ m ∈ ints (j * M.deg),
    bInv (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ)) (fun u => YC M a m u)
      (fun u => YC M b (n - m) u))) j]
  · exact Finset.sum_congr rfl fun j₁ _ => bInv_sum _ fun m _ => hk j₁ (j - j₁) m
  · intro b
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [show (fun u => YC M 0 m u) = fun _ => 0 from YC_zero_ord M m, kconv_zero_left, bInv_zero]
  · intro a
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [show (fun u => YC M 0 (n - m) u) = fun _ => 0 from YC_zero_ord M (n - m),
      kconv_zero_right, bInv_zero]

/-! ## The solution -/

/-- **The solution** `Y = Σ_j z^j Σ_n e^{inθ} bInv Ŷ^{[n]}_{(j)}`. -/
def Ysol (M : TrigPoly) : ZS PS := PowerSeries.mk fun j =>
  ∑ n ∈ ints (j * M.deg), AddMonoidAlgebra.single n (bInv (YC M j n))

theorem cf_Ysol (M : TrigPoly) (j : ℕ) (n : ℤ) : cf j n (Ysol M) = bInv (YC M j n) := by
  unfold cf Ysol
  rw [coeff_mk, coeff_sum_single]
  split_ifs with hn
  · rfl
  · rw [show YC M j n = fun _ => 0 from funext (YC_QC_eq_zero M j n hn).2, bInv_zero]

/-- The modes of a product. -/
theorem cf_mul {A : Type*} [CommRing A] [Algebra ℂ A] (F G : ZS A) {j : ℕ} (n : ℤ) {S : Finset ℤ}
    (hS : ∀ i ≤ j, ∀ m ∉ S, cf i m F = 0) :
    cf j n (F * G) = ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ S, cf p.1 m F * cf p.2 (n - m) G := by
  unfold cf at hS ⊢
  rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p.1 ≤ j := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  have hsub : (coeff p.1 F).coeff.support ⊆ S := fun m hm => by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hm) (hS p.1 hp1 m h)
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_of_support_subset _ hsub
    (fun h r => r * (coeff p.2 G).coeff (-h + n)) fun m _ => zero_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [neg_add_eq_sub]

theorem cf_sD_PS (F : ZS PS) (j : ℕ) (n : ℤ) : cf j n (sD dPS F) = Dn n (cf j n F) :=
  cf_sD dPS F j n

/-- **The quadratic term**: `Y 𝖣²Y - (𝖣Y)²` has the coefficients `bInv Q̂^{[n]}_{(j)}`. -/
theorem cf_quad (M : TrigPoly) (j : ℕ) (n : ℤ) :
    cf j n (Ysol M * sD dPS (sD dPS (Ysol M)) - sD dPS (Ysol M) ^ 2) = bInv (QC M j n) := by
  have h0 : ∀ i ≤ j, ∀ m ∉ ints (j * M.deg), cf i m (Ysol M) = 0 := by
    intro i hi m hm
    have hm' : m ∉ ints (i * M.deg) := fun h => hm (ints_mono (Nat.mul_le_mul_right _ hi) h)
    rw [cf_Ysol, show YC M i m = fun _ => 0 from funext (YC_QC_eq_zero M i m hm').2, bInv_zero]
  have hD : ∀ {F : ZS PS}, (∀ i ≤ j, ∀ m ∉ ints (j * M.deg), cf i m F = 0) →
      ∀ i ≤ j, ∀ m ∉ ints (j * M.deg), cf i m (sD dPS F) = 0 := fun {F} hF i hi m hm => by
    rw [cf_sD_PS, hF i hi m hm]
    unfold Dn
    rw [map_zero, smul_zero, add_zero]
  have h1 := hD h0
  have h2 := hD h1
  have hsum : (2 : ℂ) • bInv (QC M j n)
      = (2 : ℂ) • cf j n (Ysol M * sD dPS (sD dPS (Ysol M)) - sD dPS (Ysol M) ^ 2) := by
    have e : (2 : ℂ) • cf j n (Ysol M * sD dPS (sD dPS (Ysol M)) - sD dPS (Ysol M) ^ 2)
        = cf j n (Ysol M * sD dPS (sD dPS (Ysol M))) + cf j n (sD dPS (sD dPS (Ysol M)) * Ysol M)
          - 2 * cf j n (sD dPS (Ysol M) * sD dPS (Ysol M)) := by
      rw [cf_sub, mul_comm (sD dPS (sD dPS (Ysol M))) (Ysol M), sq, smul_eq_C_mul, map_ofNat]
      ring
    rw [e, two_smul_bInv_QC, cf_mul _ _ n h0, cf_mul _ _ n h2, cf_mul _ _ n h1, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [bInv_kconv (analyticAt_YC M p.1 m) (analyticAt_YC M p.2 (n - m))]
    simp only [cf_sD_PS, cf_Ysol]
  exact (smul_right_injective PS (two_ne_zero (α := ℂ)) hsum).symm

/-- **The series `Ysol M` satisfies the equation.** -/
theorem eqN_Ysol (M : TrigPoly) (hM0 : M.MeanZero) : EqN M (Ysol M) := by
  unfold EqN
  refine cf_ext fun j n => ?_
  have hW : (C Wt : ZS PS) = C (AddMonoidAlgebra.single 0 X) := rfl
  have hX : cf j n (X * C (mT PS M)) = C (if j = 1 then (M.coeff n : ℂ) else 0) := by
    unfold cf
    rw [coeff_X_mul_C]
    split_ifs
    · rw [coeff_mT]
      rfl
    · rw [map_zero]
      rfl
  rw [hW, cf_C_single_mul, cf_add, cf_add, cf_quad, hX, two_mul, cf_add, cf_sD_PS, cf_sD_PS,
    cf_Ysol, mode_eq M hM0, two_smul]
  ring

theorem small_Ysol (M : TrigPoly) : Small (Ysol M) := fun j n => by
  rw [cf_Ysol, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_bInv]

end Separatrix.FormalNewton
