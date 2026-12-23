module

public import Separatrix.Dynamics.StokesEntire

/-!
# The coefficient of the asymptotics is the differential of the Stokes constant

An addition to the paper. Let `X` be the entire function of `Dynamics/StokesEntire.lean`, whose
values are the Stokes constants `χ`. For a profile of period `π` one has `χ = 0`, so the
derivatives of `X` at `μM` in the directions of the even harmonics vanish. Therefore for every
direction `q`, without a condition on its harmonics, `dX(μM̂)[q̂] = G_{M, q_odd}(μ)`. For
`q = f(0, ·)` the odd part is `p_f`. Thus the coefficient of formula (1.7) is
`-(8|ω̄₂|/g³) A_f dχ_{μM}[f(0, ·)]`.

* `chiStokes_periodPi`: `χ[zg] = 0` for a profile of period `π`.
* `pf_eq_oddTP`: `p_f` is the odd part of `f(0, ·)`.
* `Main.chi_differential`: **`dχ_{μM}[q] = G_{M, q_odd}(μ)`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `χ[zg] = 0` for a profile of period `π`: then `U_h(zg) = O(e^{-a/h})`. -/
theorem chiStokes_periodPi {g : TrigPoly} (hg : g.MeanZero) (hg2 : g.PeriodPi) (z : ℂ) :
    chiStokes g z = 0 := by
  obtain ⟨C, h₁, hC, hh₁, hb⟩ := Two.hes22_zero_N hg two_pos (periodN_two hg2) (liftTP g)
    (R₀ := ‖z‖ + 1) (by positivity)
  obtain ⟨h₂, hh₂, H⟩ := hes22_eq_Uh hg (liftTP g) z
  refine tendsto_nhds_unique (Main.def_8_4 hg z).2 (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have h3 : Tendsto (fun h : ℝ => C * h) (𝓝[>] 0) (𝓝 0) := by
    have h4 : Tendsto (fun h : ℝ => C * h) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ {b : ℝ}, 0 < b → ∀ᶠ h : ℝ in 𝓝[>] 0, h < b := fun hb =>
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) ?_ h3
  filter_upwards [self_mem_nhdsWithin, hsmall hh₁, hsmall hh₂, hsmall one_pos] with h hh l1 l2 l3
  have hh : 0 < h := hh
  have h4 := hb h hh l1 z (by linarith) 0
  unfold Two.D22 at h4
  have hL := Lh_pos hh
  have hL2 := Lh_le_two_mul hh
  have e1 : ‖(-2 * Lh h : ℂ)‖ = 2 * Lh h := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have e2 : C / h * Real.exp (-(((2 : ℕ) : ℝ) * aSing / h)) = C * h * Lh h * Lh h := by
    have e3 : Real.exp (-(((2 : ℕ) : ℝ) * aSing / h))
        = Real.exp (-(aSing / h)) * Real.exp (-(aSing / h)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e3, Lh]
    field_simp
  rw [H h hh l2, norm_mul, e1, e2] at h4
  have h5 : 2 * ‖Uh g h z‖ ≤ C * h * Lh h := by
    refine le_of_mul_le_mul_right ?_ hL
    linarith
  have h6 : C * h * Lh h ≤ C * h * (2 * 1) := by
    gcongr
    linarith
  linarith

/-- The odd harmonics of a polynomial. -/
def oddTP (q : TrigPoly) : TrigPoly where
  coeff n := if Odd n then q.coeff n else 0
  deg := q.deg
  coeff_neg n := by simp only [odd_neg, q.coeff_neg]
  coeff_eq_zero n hn := by rw [q.coeff_eq_zero n hn, ite_self]

/-- The even harmonics of a polynomial. -/
def evenTP (q : TrigPoly) : TrigPoly where
  coeff n := if Odd n then 0 else q.coeff n
  deg := q.deg
  coeff_neg n := by simp only [odd_neg, q.coeff_neg]
  coeff_eq_zero n hn := by rw [q.coeff_eq_zero n hn, ite_self]

theorem oddTP_odd (q : TrigPoly) : (oddTP q).OddHarmonics := fun _ hk =>
  ite_eq_right (Int.not_odd_iff_even.mpr hk)

theorem evenTP_periodPi (q : TrigPoly) : (evenTP q).PeriodPi := fun _ hn => ite_eq_left hn

/-- The function `f(0, ·)` without its mean. -/
def TrigPoly2.atZero (f : TrigPoly2) : TrigPoly where
  coeff ℓ := if ℓ = 0 then 0 else ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ)
  deg := f.deg
  coeff_neg ℓ := by
    simp only [neg_eq_zero]
    split_ifs
    · rfl
    · refine Finset.sum_nbij' (fun j => -j) (fun j => -j) (fun j hj => ?_) (fun j hj => ?_)
        (fun j _ => neg_neg j) (fun j _ => neg_neg j) (fun j _ => ?_)
      · rw [Finset.mem_Icc] at hj ⊢
        constructor <;> omega
      · rw [Finset.mem_Icc] at hj ⊢
        constructor <;> omega
      · simpa using f.coeff_neg (-j, ℓ)
  coeff_eq_zero ℓ hℓ := by
    split_ifs
    · rfl
    · exact Finset.sum_eq_zero fun j _ => f.coeff_eq_zero _ (Or.inr hℓ)

/-- **`p_f` is the odd part of `f(0, ·)`** (formula (1.6)). -/
theorem pf_eq_oddTP (f : TrigPoly2) : f.pf = oddTP f.atZero := by
  refine trigPoly_ext (fun ℓ => ?_) rfl
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0)
    = if Odd ℓ then (if ℓ = 0 then 0
      else ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ)) else 0
  by_cases h : ℓ % 2 = 1
  · rw [ite_eq_left h, ite_eq_left (Int.odd_iff.mpr h), ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Int.odd_iff.mp h'))]

/-- The derivative of `X` at `μM` in the direction of even harmonics is zero, for real `μ`. -/
theorem chi_deriv_even {d : ℕ} {X : (Fin d → ℂ) → ℂ} (hX : AnalyticOnNhd ℂ X univ)
    (hval : ∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
      X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (hp0 : p.MeanZero) (hp : p.PeriodPi)
    (hMd : ∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0)
    (hpd : ∀ n : ℤ, (d : ℤ) < |n| → p.coeff n = 0) (μ : ℝ) :
    fderiv ℂ X (fun j => (μ : ℂ) * (M.coeff (j + 1) : ℂ)) (fun j => (p.coeff (j + 1) : ℂ)) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℂ, m = fun j : Fin d => (μ : ℂ) * (M.coeff (j + 1) : ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin d → ℂ, q = fun j : Fin d => (p.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  rw [← hm, ← hq]
  have h1 : HasDerivAt (fun r : ℂ => X (m + r • q)) (fderiv ℂ X m q) ((0 : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun r : ℂ => m + r • q) q ((0 : ℝ) : ℂ) := by
      have h3 := ((hasDerivAt_id ((0 : ℝ) : ℂ)).smul_const q).const_add m
      simpa using h3
    refine HasFDerivAt.comp_hasDerivAt_of_eq _ ?_ h2 rfl
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    exact (hX m (mem_univ _)).differentiableAt.hasFDerivAt
  have h4 := h1.comp_ofReal
  have h5 : (fun r : ℝ => X (m + (r : ℂ) • q)) = fun _ => 0 := by
    funext r
    have h0 : (linTP M p μ r).MeanZero := by
      change μ * M.coeff 0 + r * p.coeff 0 = 0
      rw [show M.coeff 0 = 0 from hM0, show p.coeff 0 = 0 from hp0, mul_zero, mul_zero, add_zero]
    have h6 := hval (linTP M p μ r) h0 (fun n hn => by
      change μ * M.coeff n + r * p.coeff n = 0
      rw [hMd n hn, hpd n hn, mul_zero, mul_zero, add_zero]) 1
    rw [chiStokes_periodPi h0 (fun n hn => by
      change μ * M.coeff n + r * p.coeff n = 0
      rw [hM n hn, hp n hn, mul_zero, mul_zero, add_zero])] at h6
    rw [← h6]
    congr 1
    funext j
    rw [hm, hq]
    change (μ : ℂ) * (M.coeff (j + 1) : ℂ) + (r : ℂ) * (p.coeff (j + 1) : ℂ)
      = 1 * ((μ * M.coeff (j + 1) + r * p.coeff (j + 1) : ℝ) : ℂ)
    push_cast
    ring
  rw [h5] at h4
  exact h4.unique (hasDerivAt_const _ _)

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **The response of the splitting is the differential of the Stokes constant.** For every `d`
there is an entire function `X` on `ℂ^d` with `X(zĝ₁, …, zĝ_d) = χ[zg]` for all real polynomials `g`
of zero mean and degree at most `d` and all complex `z`, such that for all `M` as in Theorem 4 and
all `q` of zero mean, both of degree at most `d`, with `q_odd` the sum of the odd harmonics of `q`:

* `dX(μM̂)[q̂] = Σ_j 4π G_j(M, q_odd) μ^j` for all complex `μ`;
* `dX(μM̂)[q̂] = G_{M, q_odd}(μ)` for all real `μ`.

For `q = f(0, ·)` one has `q_odd = p_f` (`pf_eq_oddTP`), so the coefficient of formula (1.7) is
`-(8|ω̄₂|/g³) A_f dχ_{μM}[f(0, ·)]`. -/
theorem chi_differential (d : ℕ) :
    ∃ X : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ X univ ∧
      (∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
        X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) ∧
      ∀ M q : TrigPoly, M.MeanZero → M.PeriodPi → q.MeanZero →
        (∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0) → (∀ n : ℤ, (d : ℤ) < |n| → q.coeff n = 0) →
        (∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M (oddTP q) j : ℂ)))
          (fderiv ℂ X (fun j => μ * (M.coeff (j + 1) : ℂ)) fun j => (q.coeff (j + 1) : ℂ))) ∧
        ∀ μ : ℝ, fderiv ℂ X (fun j => (μ : ℂ) * (M.coeff (j + 1) : ℂ))
          (fun j => (q.coeff (j + 1) : ℂ)) = (Gfun M (oddTP q) μ : ℂ) := by
  obtain ⟨X, hX, -, hval⟩ := exists_chi_entire d
  refine ⟨X, hX, hval, fun M q hM0 hM hq0 hMd hqd => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin d → ℂ, v = fun j : Fin d => (q.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  have hsplit : v = (fun j : Fin d => ((oddTP q).coeff (j + 1) : ℂ))
      + fun j : Fin d => ((evenTP q).coeff (j + 1) : ℂ) := by
    funext j
    rw [hv]
    change (q.coeff (j + 1) : ℂ) = ((if Odd ((j : ℤ) + 1) then q.coeff (j + 1) else 0 : ℝ) : ℂ)
      + ((if Odd ((j : ℤ) + 1) then 0 else q.coeff (j + 1) : ℝ) : ℂ)
    split_ifs <;> simp
  have hreal : ∀ μ : ℝ, fderiv ℂ X (fun j => (μ : ℂ) * (M.coeff (j + 1) : ℂ)) v
      = (Gfun M (oddTP q) μ : ℂ) := by
    intro μ
    have h1 := chi_entire_deriv_real hX hval hM0 hM (oddTP_odd q) hMd (fun n hn => by
      change (if Odd n then q.coeff n else 0) = 0
      rw [hqd n hn, ite_self]) μ
    have h2 := chi_deriv_even hX hval hM0 hM (p := evenTP q) (by
      change (if Odd (0 : ℤ) then 0 else q.coeff 0) = 0
      rw [show q.coeff 0 = 0 from hq0, ite_self]) (evenTP_periodPi q) hMd (fun n hn => by
      change (if Odd n then 0 else q.coeff n) = 0
      rw [hqd n hn, ite_self]) μ
    rw [hsplit, map_add, h1, h2, add_zero]
  rw [← hv]
  refine ⟨fun μ => ?_, hreal⟩
  obtain ⟨G, hG, hsum, hGr, -⟩ := theorem_4_item_1_TSol E2_holds hM0 hM (oddTP_odd q)
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℂ, m = fun j : Fin d => (M.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  have e : ∀ μ : ℂ, (fun j : Fin d => μ * (M.coeff (j + 1) : ℂ)) = μ • m := fun μ => by
    rw [hm]
    rfl
  -- two entire functions that coincide on the real axis
  have h1 : AnalyticOnNhd ℂ (fun μ : ℂ => fderiv ℂ X (μ • m) v) univ := by
    intro μ _
    have h2 : AnalyticAt ℂ (fun μ : ℂ => μ • m) μ := analyticAt_id.smul analyticAt_const
    have h3 : AnalyticAt ℂ (fun μ : ℂ => fderiv ℂ X (μ • m)) μ :=
      AnalyticAt.comp (g := fderiv ℂ X) (hX (μ • m) (mem_univ _)).fderiv h2
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h3
  have h4 : (fun μ : ℂ => fderiv ℂ X (μ • m) v) = G := by
    refine h1.eq_of_frequently_eq (z₀ := 0) (fun μ _ => hG.analyticAt μ) ?_
    have h5 : ∃ᶠ t : ℝ in 𝓝[≠] 0, fderiv ℂ X ((t : ℂ) • m) v = G t := by
      refine Eventually.frequently (Eventually.of_forall fun t => ?_)
      rw [← (hGr t).2, ← e]
      exact hreal t
    have h6 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr ht
    exact h6.frequently h5
  rw [e, congrFun h4 μ]
  exact hsum μ

end Separatrix.Main
