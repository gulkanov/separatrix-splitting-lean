module

public import Separatrix.Laplace.PaperFormalNewtonB

/-!
# The formal solution of equation (1.13) and the origin of Definition 1.1

The paragraph after Definition 1.1 of the paper: `x = ξ - Y(ξ, θ)`, `Y = O(1/ξ)`, is the formal
solution of `(𝖣x)² - x 𝖣²x = 1 + zM(θ)`, `𝖣 = ∂_ξ - i∂_θ`; `Ŷ^{[n]}_{(j)}` is the Borel transform
of the coefficient of `z^j e^{inθ}` in `Y`, and `Ê^{[n]}_{(j)}` is the same transform for `x⁻²`. The
Borel transform takes `ξ^{-k-1}` to `s^k/k!`.

* `IsFormalSol M Y`: `Y` is a formal series in `z`, whose coefficients are finite sums
  `Σ_n a_n(ξ) e^{inθ}` with formal power series `a_n` in `1/ξ` without constant term, and
  `x = ξ - Y` satisfies (1.13) in the ring of the series with coefficients in the Laurent series
  in `1/ξ`.
* `IsFormalSol.unique`: **the formal solution is unique**, for every trigonometric polynomial `M`.
  It has no terms of order `z⁰` (`IsFormalSol.constantCoeff_eq_zero`).
* `existsUnique_formalSol_iff`: **a formal solution exists if and only if `M` has zero mean.** The
  period `π` is not needed.
* `IsFormalSol.isBorel_YC`, `IsFormalSol.isBorel_EhatC`: the Borel transforms of the coefficients
  of `Y` and of `x⁻²` are `Ŷ^{[n]}_{(j)}` and `Ê^{[n]}_{(j)}` (the complex functions `YC`, `EhatC`)
  in the disc `|s| < N`, if the frequencies of `M` are multiples of `N ≥ 1`.
* `formal_newton`: **the paragraph of the paper**, for `M` of period `π` and the real functions
  `Yhat`, `Ehat` of Definition 1.1.
-/

@[expose] public section

noncomputable section

namespace Separatrix.FormalNewton

open Complex Filter Topology Set PowerSeries Separatrix.Borel Separatrix.Laplace Separatrix.Formal
open scoped Real

/-! ## The series `x⁻²` -/

/-- The powers of `Y`: the coefficients of `Y^{r+1}` are the formal inverse Borel transforms of the
convolution powers `Ŷ^{*(r+1)}`. -/
theorem cf_Ysol_pow (M : TrigPoly) (r j : ℕ) (n : ℤ) :
    cf j n (Ysol M ^ (r + 1)) = bInv (YpowC M (r + 1) j n) := by
  induction r generalizing j n with
  | zero => rw [zero_add, pow_one, cf_Ysol, YpowC_one]
  | succ r ih =>
    have h0 : ∀ i ≤ j, ∀ m ∉ ints (j * M.deg), cf i m (Ysol M) = 0 := by
      intro i hi m hm
      have hm' : m ∉ ints (i * M.deg) := fun h => hm (ints_mono (Nat.mul_le_mul_right _ hi) h)
      rw [cf_Ysol, show YC M i m = fun _ => 0 from funext (YC_QC_eq_zero M i m hm').2, bInv_zero]
    have hk : ∀ a b : ℕ, ∀ m : ℤ,
        AnalyticAt ℂ (convA (YC M a m) (YpowC M (r + 1) b (n - m))) 0 := fun a b m =>
      analyticAt_convA (analyticAt_YC M a m) (analyticAt_YpowC M (r + 1) b (n - m))
    rw [pow_succ', cf_mul _ _ n h0, YpowC_succ_succ,
      bInv_sum _ fun j₁ _ => Finset.analyticAt_fun_sum _ fun m _ => hk j₁ (j - j₁) m]
    simp only [ih, cf_Ysol]
    rw [sum_antidiagonal_eq_sum_Ioo (fun a b => ∑ m ∈ ints (j * M.deg),
      bInv (YC M a m) * bInv (YpowC M (r + 1) b (n - m))) j]
    · refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [bInv_sum _ fun m _ => hk j₁ (j - j₁) m]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [bInv_convA (analyticAt_YC M j₁ m) (analyticAt_YpowC M (r + 1) (j - j₁) (n - m))]
    · intro b
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [YC_zero_ord, bInv_zero, zero_mul]
    · intro a
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [YpowC_zero_ord, bInv_zero, mul_zero]

/-- `s^k/c` corresponds to `(k!/c) ξ^{-k-1}`. -/
theorem bInv_pow_div (k : ℕ) (c : ℂ) :
    bInv (fun t => t ^ k / c) = ((k.factorial : ℂ) / c) • (X : PS) ^ (k + 1) :=
  bInv_eq_of (by rw [map_smul, coeff_X_pow]; simp) fun i => by
    rw [map_smul, coeff_X_pow, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero, smul_eq_mul]
    by_cases h : i = k
    · simp [h]
    · simp [h]

/-- `ξ⁻² Σ_r (r + 1) (Y/ξ)^r`, the series of `x⁻² = (ξ - Y)⁻²`. -/
def Esol (M : TrigPoly) : ZS PS :=
  C (Wt ^ 2) * evZ (C Wt * Ysol M) (fun m => ((m + 1 : ℕ) : ZS PS))

theorem coeff_Wt_pow_mul (k : ℕ) (P : TP PS) (n : ℤ) :
    (Wt ^ k * P).coeff n = X ^ k * P.coeff n := by
  rw [Wt_pow, AddMonoidAlgebra.coeff_single_zero_mul]

theorem coeff_natCast_mul (k : ℕ) (P : TP PS) (n : ℤ) :
    ((k : TP PS) * P).coeff n = (k : PS) * P.coeff n := by
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single_zero_mul]

theorem cf_Esol_sum (M : TrigPoly) (j : ℕ) (n : ℤ) :
    cf j n (Esol M) = ∑ m ∈ Finset.range (j + 1),
      X ^ 2 * (((m + 1 : ℕ) : PS) * (X ^ m * cf j n (Ysol M ^ m))) := by
  have h : coeff j (Esol M) = ∑ m ∈ Finset.range (j + 1),
      Wt ^ 2 * (((m + 1 : ℕ) : TP PS) * (Wt ^ m * coeff j (Ysol M ^ m))) := by
    rw [Esol, coeff_C_mul, evZ, coeff_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have e : (C Wt * Ysol M) ^ m * ((m + 1 : ℕ) : ZS PS)
        = C (((m + 1 : ℕ) : TP PS) * Wt ^ m) * Ysol M ^ m := by
      rw [mul_pow, map_mul, map_pow, map_natCast]
      ring
    rw [e, coeff_C_mul, mul_assoc]
  unfold cf
  rw [h, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_Wt_pow_mul, coeff_natCast_mul, coeff_Wt_pow_mul]

theorem cf_one (j : ℕ) (n : ℤ) : cf j n (1 : ZS PS) = if j = 0 ∧ n = 0 then 1 else 0 := by
  classical
  unfold cf
  rw [coeff_one]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hn : n = 0
    · simp [hj, hn]
    · simp [hn, Ne.symm hn]
  · simp [hj]

/-- **The coefficients of `x⁻²` are the formal inverse Borel transforms of `Ê^{[n]}_{(j)}`.** -/
theorem cf_Esol (M : TrigPoly) (j : ℕ) (n : ℤ) : cf j n (Esol M) = bInv (EhatC M j n) := by
  rw [cf_Esol_sum, Finset.sum_range_succ', pow_zero (Ysol M), cf_one]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [Finset.range_zero, Finset.sum_empty, zero_add]
    by_cases hn : n = 0
    · subst hn
      rw [EhatC_zero_zero, bInv_pow_div]
      simp
    · rw [EhatC_zero_ne M hn, bInv_zero]
      simp [hn]
  · have hj0 : j ≠ 0 := hj.ne'
    simp only [hj0, false_and, ↓reduceIte, mul_zero, add_zero]
    have hp : ∀ r, AnalyticAt ℂ (fun t : ℂ => t ^ (r + 1) / (r.factorial : ℂ)) 0 := fun r =>
      (analyticAt_id.pow (r + 1)).div_const
    rw [EhatC_pos M hj0, bInv_sum _ fun r _ => analyticAt_convA (hp r) (analyticAt_YpowC M r j n),
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [bInv_convA (hp _) (analyticAt_YpowC M _ j n), bInv_pow_div, add_comm 1 m, cf_Ysol_pow]
    have hf : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have e : ((m + 1 + 1).factorial : ℂ) / ((m + 1).factorial : ℂ) = ((m + 1 + 1 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ (m + 1)]
      push_cast
      field_simp
    rw [e, smul_eq_C_mul, map_natCast]
    ring

/-! ## Equation (1.13) in the ring that contains `ξ` -/

/-- The inclusion of the series with coefficients in `ℂ⟦1/ξ⟧` into the series with coefficients in
the Laurent series. -/
def toLS : ZS PS →+* ZS LS :=
  PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ (algebraMap PS LS))

theorem cf_toLS (F : ZS PS) (j : ℕ) (n : ℤ) : cf j n (toLS F) = algebraMap PS LS (cf j n F) := by
  unfold cf toLS
  rw [PowerSeries.coeff_map, AddMonoidAlgebra.coeff_mapRingHom]

theorem toLS_injective : Function.Injective toLS := fun F G h => cf_ext fun j n => by
  have h1 := congrArg (cf j n) h
  rw [cf_toLS, cf_toLS] at h1
  exact IsFractionRing.injective PS LS h1

theorem sD_toLS (F : ZS PS) : sD dLS (toLS F) = toLS (sD dPS F) := cf_ext fun j n => by
  rw [cf_sD, cf_toLS, cf_toLS, cf_sD, dLS_algebraMap, map_add, Algebra.smul_def, Algebra.smul_def,
    map_mul, ← IsScalarTower.algebraMap_apply ℂ PS LS]

theorem cf_C_single {A : Type*} [CommRing A] [Algebra ℂ A] (a : A) (j : ℕ) (n : ℤ) :
    cf j n (C (AddMonoidAlgebra.single 0 a) : ZS A) = if j = 0 ∧ n = 0 then a else 0 := by
  classical
  unfold cf
  rw [coeff_C]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hn : n = 0
    · simp [hj, hn]
    · simp [hn, Ne.symm hn]
  · simp [hj]

theorem sD_C_single {A : Type*} [CommRing A] [Algebra ℂ A] (d : Derivation ℂ A A) (a : A) :
    sD d (C (AddMonoidAlgebra.single 0 a) : ZS A) = C (AddMonoidAlgebra.single 0 (d a)) :=
  cf_ext fun j n => by
    rw [cf_sD, cf_C_single, cf_C_single]
    by_cases h : j = 0 ∧ n = 0
    · rw [ite_eq_left h, ite_eq_left h, h.2, Int.cast_zero, zero_smul, add_zero]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, smul_zero, add_zero]

/-- **The variable `ξ`** as a series in `z` (of order `z⁰`, with the single mode `0`). -/
def xiZ : ZS LS := C (AddMonoidAlgebra.single 0 xiL)

/-- `𝖣ξ = 1`. -/
theorem sD_xiZ : sD dLS xiZ = 1 := by
  rw [xiZ, sD_C_single, dLS_xiL, ← AddMonoidAlgebra.one_def, map_one]

theorem sD_one : sD dLS (1 : ZS LS) = 0 := by
  have h := sD_C_single dLS (1 : LS)
  rw [Derivation.map_one_eq_zero, ← AddMonoidAlgebra.one_def, map_one, AddMonoidAlgebra.single_zero,
    map_zero] at h
  exact h

/-- `ξ · ξ⁻¹ = 1`. -/
theorem xiZ_mul_toLS_Wt : xiZ * toLS (C Wt) = 1 := by
  unfold xiZ toLS Wt
  rw [PowerSeries.map_C, AddMonoidAlgebra.mapRingHom_single, ← map_mul,
    AddMonoidAlgebra.single_mul_single, zero_add, xiL_mul_X, ← AddMonoidAlgebra.one_def, map_one]

theorem toLS_X_mul_C (M : TrigPoly) : toLS (X * C (mT PS M)) = X * C (mT LS M) := by
  unfold toLS
  rw [map_mul, PowerSeries.map_X, PowerSeries.map_C]
  congr 2
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_mT, coeff_mT,
    ← IsScalarTower.algebraMap_apply ℂ PS LS]

/-- **A formal solution of equation (1.13)**: a formal series `Y` in `z`, whose coefficients are
finite sums `Σ_n a_n(ξ) e^{inθ}` with formal power series `a_n` in `1/ξ` without constant term
(`Y = O(1/ξ)`), such that `x = ξ - Y` satisfies `(𝖣x)² - x 𝖣²x = 1 + zM(θ)`,
`𝖣 = ∂_ξ - i∂_θ`. -/
structure IsFormalSol (M : TrigPoly) (Y : ZS PS) : Prop where
  small : ∀ (j : ℕ) (n : ℤ), constantCoeff (cf j n Y) = 0
  eq : sD dLS (xiZ - toLS Y) ^ 2 - (xiZ - toLS Y) * sD dLS (sD dLS (xiZ - toLS Y))
    = 1 + X * C (mT LS M)

/-- Equation (1.13) for `x = ξ - Y` is equivalent to the equation `EqN` for `Y`. -/
theorem eq_iff_eqN (M : TrigPoly) (Y : ZS PS) :
    sD dLS (xiZ - toLS Y) ^ 2 - (xiZ - toLS Y) * sD dLS (sD dLS (xiZ - toLS Y))
      = 1 + X * C (mT LS M) ↔ EqN M Y := by
  have h1 : sD dLS (xiZ - toLS Y) = 1 - toLS (sD dPS Y) := by rw [sD_sub, sD_xiZ, sD_toLS]
  have h2 : sD dLS (sD dLS (xiZ - toLS Y)) = -toLS (sD dPS (sD dPS Y)) := by
    rw [h1, sD_sub, sD_one, sD_toLS, zero_sub]
  have hw := xiZ_mul_toLS_Wt
  have hm := toLS_X_mul_C M
  rw [map_mul] at hm
  rw [h2, h1]
  constructor
  · intro h
    apply toLS_injective
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    rw [hm]
    linear_combination toLS (C Wt) * h - toLS (sD dPS (sD dPS Y)) * hw
  · intro h
    have h' := congrArg toLS h
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at h'
    rw [hm] at h'
    linear_combination xiZ * h' + (2 * toLS (sD dPS Y) + (X * C (mT LS M)
      + (toLS Y * toLS (sD dPS (sD dPS Y)) - toLS (sD dPS Y) ^ 2))) * hw

theorem isFormalSol_iff {M : TrigPoly} {Y : ZS PS} : IsFormalSol M Y ↔ Small Y ∧ EqN M Y :=
  ⟨fun h => ⟨h.small, (eq_iff_eqN M Y).mp h.eq⟩, fun h => ⟨h.1, (eq_iff_eqN M Y).mpr h.2⟩⟩

/-! ## Existence and uniqueness -/

/-- **Uniqueness of the formal solution of (1.13)**, for every trigonometric polynomial `M`. -/
theorem IsFormalSol.unique {M : TrigPoly} {Y Y' : ZS PS} (h : IsFormalSol M Y)
    (h' : IsFormalSol M Y') : Y = Y' :=
  (isFormalSol_iff.mp h).2.unique h.small h'.small (isFormalSol_iff.mp h').2

/-- **The formal solution has no terms of order `z⁰`.** This is a consequence of the equation and
of `Y = O(1/ξ)`, not an assumption. -/
theorem IsFormalSol.constantCoeff_eq_zero {M : TrigPoly} {Y : ZS PS} (h : IsFormalSol M Y) :
    constantCoeff Y = 0 :=
  (isFormalSol_iff.mp h).2.constantCoeff_eq_zero h.small

/-- **Existence of the formal solution of (1.13)** for every `M` with zero mean. -/
theorem isFormalSol_Ysol {M : TrigPoly} (hM0 : M.MeanZero) : IsFormalSol M (Ysol M) :=
  isFormalSol_iff.mpr ⟨small_Ysol M, eqN_Ysol M hM0⟩

/-- The zero mean of `M` is necessary for the existence of a formal solution. -/
theorem IsFormalSol.meanZero {M : TrigPoly} {Y : ZS PS} (h : IsFormalSol M Y) : M.MeanZero := by
  have hY := (isFormalSol_iff.mp h).2
  have h0 : (X : ZS PS) ^ 1 ∣ Y := by
    rw [pow_one, X_dvd_iff]
    exact h.constantCoeff_eq_zero
  have h1 := X_pow_dvd_sD h0
  have h2 := X_pow_dvd_sD h1
  have hN : cf 1 0 (Y * sD dPS (sD dPS Y) - sD dPS Y ^ 2) = 0 := by
    have a1 := mul_dvd_mul h0 h2
    have a2 := mul_dvd_mul h1 h1
    rw [← pow_add] at a1 a2
    rw [← sq] at a2
    unfold cf
    rw [X_pow_dvd_iff.mp (dvd_sub a1 a2) 1 (by norm_num)]
    simp
  have h3 := congrArg (fun F => coeff 1 (cf 1 0 F)) hY
  have hW : (C Wt : ZS PS) = C (AddMonoidAlgebra.single 0 X) := rfl
  have hX : cf 1 0 (X * C (mT PS M)) = C (M.coeff 0 : ℂ) := by
    unfold cf
    rw [coeff_X_mul_C, ite_eq_left rfl, coeff_mT]
    rfl
  simp only [hW, cf_C_single_mul, cf_add, hN, hX, two_mul, cf_sD_PS, Int.cast_zero, Dn_zero,
    add_zero] at h3
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_dPS, coeff_succ_X_mul, map_add, map_add,
    coeff_zero_dPS, coeff_zero_C, Nat.cast_zero, neg_zero, zero_mul, add_zero, zero_add] at h3
  exact_mod_cast h3.symm

/-- **Equation (1.13) has a formal solution `x = ξ - Y`, `Y = O(1/ξ)`, if and only if `M` has zero
mean, and then the solution is unique.** -/
theorem existsUnique_formalSol_iff (M : TrigPoly) : (∃! Y, IsFormalSol M Y) ↔ M.MeanZero :=
  ⟨fun ⟨_, h, _⟩ => h.meanZero, fun h => ⟨Ysol M, isFormalSol_Ysol h, fun _ h' =>
    h'.unique (isFormalSol_Ysol h)⟩⟩

/-! ## The origin of Definition 1.1 -/

/-- **The Borel transform** takes `ξ^{-k-1}` to `s^k/k!`: `f(s) = Σ_k a_k s^k/k!` for `|s| < r`,
where `a = Σ_k a_k ξ^{-k-1}` is a power series in `1/ξ` without constant term. -/
def IsBorel (a : PS) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  constantCoeff a = 0 ∧ ∀ s : ℂ, ‖s‖ < r →
    HasSum (fun k : ℕ => coeff (k + 1) a * (s ^ k / (k.factorial : ℂ))) (f s)

/-- A holomorphic function is the Borel transform of `bInv f`. -/
theorem isBorel_bInv {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    IsBorel (bInv f) r f := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_bInv], fun s hs => ?_⟩
  refine (Complex.hasSum_taylorSeries_on_ball hf (mem_ball_zero_iff.mpr hs)).congr_fun
    fun k => ?_
  rw [coeff_succ_bInv, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- **`Ŷ^{[n]}_{(j)}` is the Borel transform of the coefficient of `z^j e^{inθ}` in the formal
solution `Y`**, in the disc `|s| < N`, if the frequencies of `M` are multiples of `N`. -/
theorem IsFormalSol.isBorel_YC {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N) {Y : ZS PS}
    (h : IsFormalSol M Y) (j : ℕ) (n : ℤ) : IsBorel (cf j n Y) N (YC M j n) := by
  rw [h.unique (isFormalSol_Ysol h.meanZero), cf_Ysol]
  exact isBorel_bInv ((classA_YC hN hM j n).diff.mono (ball_subset_Omega N))

/-- The coefficient of `ξ^{-k-1} z^j e^{inθ}` in the formal solution `Y` is the derivative of order
`k` of `Ŷ^{[n]}_{(j)}` at `s = 0`. -/
theorem IsFormalSol.coeff_succ_cf {M : TrigPoly} {Y : ZS PS} (h : IsFormalSol M Y) (j : ℕ) (n : ℤ)
    (k : ℕ) : coeff (k + 1) (cf j n Y) = iteratedDeriv k (YC M j n) 0 := by
  rw [h.unique (isFormalSol_Ysol h.meanZero), cf_Ysol, coeff_succ_bInv]

/-- `ξ⁻² Σ_r (r + 1)(Y/ξ)^r` is `x⁻²`. -/
theorem toLS_Esol_mul_sq (M : TrigPoly) (hM0 : M.MeanZero) :
    toLS (Esol M) * (xiZ - toLS (Ysol M)) ^ 2 = 1 := by
  have hU : constantCoeff (C Wt * Ysol M) = 0 := by
    rw [map_mul, (isFormalSol_Ysol hM0).constantCoeff_eq_zero, mul_zero]
  have h1 := congrArg toLS (evZ_succ_mul_sq hU)
  have hw := xiZ_mul_toLS_Wt
  rw [map_mul, map_pow, map_sub, map_one, map_mul] at h1
  have h2 : toLS (Esol M) = toLS (C Wt) ^ 2
      * toLS (evZ (C Wt * Ysol M) fun m => ((m + 1 : ℕ) : ZS PS)) := by
    rw [Esol, map_mul, map_pow, map_pow]
  have h3 : xiZ - toLS (Ysol M) = xiZ * (1 - toLS (C Wt) * toLS (Ysol M)) := by
    linear_combination toLS (Ysol M) * hw
  rw [h2, h3]
  linear_combination (xiZ * toLS (C Wt)) ^ 2 * h1 + (xiZ * toLS (C Wt) + 1) * hw

/-- **The function `x⁻²`**: for the formal solution `x = ξ - Y` there is exactly one series `E` with
`E x² = 1`; its coefficients are power series in `1/ξ`, and `Ê^{[n]}_{(j)}` is the Borel transform
of the coefficient of `z^j e^{inθ}` in `E`. -/
theorem IsFormalSol.isBorel_EhatC {M : TrigPoly} {N : ℕ} (hN : 0 < N) (hM : M.PeriodN N)
    {Y : ZS PS} (h : IsFormalSol M Y) : ∃ e : ZS PS,
      toLS e * (xiZ - toLS Y) ^ 2 = 1 ∧
      (∀ E : ZS LS, E * (xiZ - toLS Y) ^ 2 = 1 → E = toLS e) ∧
      ∀ (j : ℕ) (n : ℤ), IsBorel (cf j n e) N (EhatC M j n) := by
  have hY := h.unique (isFormalSol_Ysol h.meanZero)
  have h1 := toLS_Esol_mul_sq M h.meanZero
  rw [← hY] at h1
  refine ⟨Esol M, h1, fun E hE => ?_, fun j n => ?_⟩
  · linear_combination toLS (Esol M) * hE - E * h1
  · rw [cf_Esol]
    exact isBorel_bInv ((classA_EhatC hN hM j n).diff.mono (ball_subset_Omega N))

/-- **The paragraph after Definition 1.1**: let `M` have zero mean and period `π`. Equation (1.13)
has exactly one formal solution `x = ξ - Y`, `Y = O(1/ξ)`. For `n ∈ 2ℤ` the function
`Ŷ^{[n]}_{(j)}` of Definition 1.1 is the Borel transform of the coefficient of `z^j e^{inθ}` in `Y`,
and `Ê^{[n]}_{(j)}` is the same transform for `x⁻²`; the coefficients with odd `n` vanish. The real
functions of Definition 1.1 are considered on `(0, 2)`. -/
theorem formal_newton {M : TrigPoly} (hM0 : M.MeanZero) (hMπ : M.PeriodPi) :
    ∃ Y e : ZS PS, IsFormalSol M Y ∧ (∀ Y', IsFormalSol M Y' → Y' = Y) ∧
      toLS e * (xiZ - toLS Y) ^ 2 = 1 ∧
      (∀ (j : ℕ) (n : ℤ), ¬Even n → cf j n Y = 0 ∧ cf j n e = 0) ∧
      ∀ (j : ℕ) (n : ℤ), Even n → constantCoeff (cf j n Y) = 0 ∧ constantCoeff (cf j n e) = 0 ∧
        ∀ s : ℝ, 0 < s → s < 2 →
          HasSum (fun k : ℕ => coeff (k + 1) (cf j n Y) * ((s : ℂ) ^ k / (k.factorial : ℂ)))
            (Yhat M j n s : ℂ) ∧
          HasSum (fun k : ℕ => coeff (k + 1) (cf j n e) * ((s : ℂ) ^ k / (k.factorial : ℂ)))
            (Ehat M j n s : ℂ) := by
  have hM2 : M.PeriodN 2 := fun k hk => hMπ k (Int.not_even_iff_odd.mp fun he =>
    hk (by exact_mod_cast he.two_dvd))
  have hY := isFormalSol_Ysol hM0
  refine ⟨Ysol M, Esol M, hY, fun Y' h' => h'.unique hY, toLS_Esol_mul_sq M hM0,
    fun j n hn => ?_, fun j n hn => ?_⟩
  · have hn2 : ¬(((2 : ℕ) : ℤ) ∣ n) := fun h => hn (even_iff_two_dvd.mpr (by exact_mod_cast h))
    obtain ⟨-, -, h1⟩ := prop_11_1_analytic two_pos hM2 j n
    obtain ⟨h2, h3⟩ := h1 hn2
    rw [cf_Ysol, cf_Esol, h2, h3, bInv_zero]
    exact ⟨rfl, rfl⟩
  · have hB1 := isBorel_bInv ((classA_YC two_pos hM2 j n).diff.mono (ball_subset_Omega (2 : ℕ)))
    have hB2 := isBorel_bInv ((classA_EhatC two_pos hM2 j n).diff.mono
      (ball_subset_Omega (2 : ℕ)))
    rw [cf_Ysol, cf_Esol]
    refine ⟨hB1.1, hB2.1, fun s hs0 hs2 => ?_⟩
    have hs : ‖(s : ℂ)‖ < ((2 : ℕ) : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      exact_mod_cast hs2
    obtain ⟨h1, h2⟩ := YC_EhatC_ofReal hMπ j hn hs0 hs2
    rw [← h1, ← h2]
    exact ⟨hB1.2 s hs, hB2.2 s hs⟩

end Separatrix.FormalNewton
