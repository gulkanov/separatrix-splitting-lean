module

public import Separatrix.Borel.Lemma122

/-!
# Lemma 12.3: minimality of `H`

The proof follows the paper. The iterates `Φⁿ[0]` are
series in powers of `|μ|`; on the coefficients (`PhiG`) they increase to a fixed point `a*` of
`PhiG` (monotone convergence). The coefficients `ĥ_j` of `H` satisfy the same equations
(`PhiG_grHZ`, from Lemma 12.1). In the order `j` the equation has the form
`x_j = L x_j + (terms of lower orders)` (`PhiG_eq`, `RestG_eq`), and `L` is of Volterra type
(`Lop_le`): if `0 ≤ g ≤ C s`, then `L g ≤ (C/2) s`. Since `ĥ_j = O(s)` (`gr_HZ_le`), induction on
`j` gives `a* = ĥ`, and `Φⁿ[0] ↑ H`.

The paper writes `ĥ_j` as the sum of the series `Σ_m L^m G_j`; here the same estimate is used to
show that the difference `ĥ_j - a*_j`, which satisfies `d = L d`, vanishes.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn Filter Topology
open scoped ENNReal

/-! ## Monotone limits -/

theorem tsum_iSup_of_monotone {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {f : ℕ → ι → ℝ≥0∞} (hf : Monotone f) :
    ∑' i, ⨆ n, f n i = ⨆ n, ∑' i, f n i := by
  calc ∑' i, ⨆ n, f n i = ∫⁻ i, ⨆ n, f n i ∂Measure.count := (lintegral_count _).symm
    _ = ⨆ n, ∫⁻ i, f n i ∂Measure.count :=
        lintegral_iSup (fun n => measurable_of_countable _) hf
    _ = ⨆ n, ∑' i, f n i := by simp_rw [lintegral_count]

theorem fmul_zero_left (B : Fam) : fmul (fun _ _ => 0) B = fun _ _ => 0 := by
  funext k s
  simp only [fmul]
  exact (tsum_congr fun k₁ => econv_zero_left _ s).trans tsum_zero

theorem fmul_iSup {A B : ℕ → Fam} (hA : ∀ n, FamMeas (A n)) (hB : ∀ n, FamMeas (B n))
    (hAm : Monotone A) (hBm : Monotone B) :
    fmul (⨆ n, A n) (⨆ n, B n) = ⨆ n, fmul (A n) (B n) := by
  funext k s
  simp only [fmul, iSup_apply]
  have h1 : ∀ k₁, econv (⨆ n, A n k₁) (⨆ n, B n (k - k₁)) s
      = ⨆ n, econv (A n k₁) (B n (k - k₁)) s := fun k₁ =>
    econv_iSup (fun n => hA n k₁) (fun n => hB n _) (fun _ _ h => hAm h k₁)
      (fun _ _ h => hBm h _) s
  simp_rw [h1]
  exact tsum_iSup_of_monotone fun _ _ h k₁ => econv_mono (hAm h k₁) (hBm h _) s

theorem gmul_iSup {a b : ℕ → GFam} (ha : ∀ n, GMeas (a n)) (hb : ∀ n, GMeas (b n))
    (ham : Monotone a) (hbm : Monotone b) :
    gmul (⨆ n, a n) (⨆ n, b n) = ⨆ n, gmul (a n) (b n) := by
  funext j k s
  simp only [gmul, iSup_apply]
  have h1 : ∀ p : ℕ × ℕ, fmul (⨆ n, a n p.1) (⨆ n, b n p.2) k s
      = ⨆ n, fmul (a n p.1) (b n p.2) k s := by
    intro p
    rw [fmul_iSup (fun n => ha n p.1) (fun n => hb n p.2) (fun _ _ h => ham h p.1)
      (fun _ _ h => hbm h p.2), iSup_apply, iSup_apply]
  simp_rw [h1]
  exact ENNReal.finsetSum_iSup_of_monotone fun p _ _ h => fmul_mono (ham h p.1) (hbm h p.2) k s

theorem sPowG_iSup {a : ℕ → GFam} (ha : ∀ n, GMeas (a n)) (ham : Monotone a) (r : ℕ) :
    sPowG (⨆ n, a n) r = ⨆ n, sPowG (a n) r := by
  induction r with
  | zero => exact iSup_const.symm
  | succ r ih =>
    simp only [sPowG]
    rw [ih, gmul_iSup (fun n => (ha n).sPowG r) ha (fun _ _ h => sPowG_mono (ham h) r) ham]

theorem calEG_iSup {a : ℕ → GFam} (ha : ∀ n, GMeas (a n)) (ham : Monotone a) :
    calEG (⨆ n, a n) = ⨆ n, calEG (a n) := by
  funext j k s
  simp only [calEG, iSup_apply, sPowG_iSup ha ham, ENNReal.mul_iSup]
  exact tsum_iSup_of_monotone fun _ _ h r => mul_le_mul' le_rfl (sPowG_mono (ham h) r j k s)

theorem calEplusG_iSup {a : ℕ → GFam} (ha : ∀ n, GMeas (a n)) (ham : Monotone a) :
    calEplusG (⨆ n, a n) = ⨆ n, calEplusG (a n) := by
  funext j k s
  simp only [calEplusG, iSup_apply, sPowG_iSup ha ham, ENNReal.mul_iSup]
  exact tsum_iSup_of_monotone fun _ _ h r =>
    mul_le_mul' le_rfl (sPowG_mono (ham h) (r + 1) j k s)

theorem PhiG_iSup {a : ℕ → GFam} (ha : ∀ n, GMeas (a n)) (ham : Monotone a) :
    PhiG (⨆ n, a n) = ⨆ n, PhiG (a n) := by
  funext j k s
  rw [iSup_apply, iSup_apply, iSup_apply]
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [PhiG, indicator_of_mem hs, calEG_iSup ha ham, calEplusG_iSup ha ham, iSup_apply]
    have hmE : ∀ i k', Monotone fun n => calEG (a n) i k' s :=
      fun i k' _ _ h => calEG_mono (ham h) i k' s
    have hmP : Monotone fun n => calEplusG (a n) j k s :=
      fun _ _ h => calEplusG_mono (ham h) j k s
    rw [← ENNReal.iSup_div]
    congr 1
    split_ifs with hj
    · simp only [add_zero, ENNReal.mul_iSup]
    · rw [ENNReal.mul_iSup, ENNReal.iSup_add_iSup_of_monotone (hmE _ _) (hmE _ _),
        ENNReal.iSup_add_iSup_of_monotone (fun _ _ h => mul_le_mul' le_rfl (hmP h))
          (fun _ _ h => add_le_add (hmE _ _ h) (hmE _ _ h))]
  · simp [PhiG, indicator_of_notMem hs]

/-! ## The top order -/

/-- The part of `Φ` linear in the top order: `(L g)_k = 2 (s * g_k) / (k - s)²` on `(0, 1]`. -/
def Lop (g : Fam) : Fam := fun k s =>
  (Ioc (0 : ℝ) 1).indicator
    (fun s => 2 * econv (sFam 0) (g k) s / ENNReal.ofReal (((k : ℝ) - s) ^ 2)) s

/-- The rest of `PhiG a` in the order `j`; it depends only on the orders below `j`
(`RestG_eq`). -/
def RestG (a : GFam) (j : ℕ) : Fam := fun k s =>
  (Ioc (0 : ℝ) 1).indicator (fun s =>
    (2 * ∑' r, (((r + 1 + 1).factorial : ℝ≥0∞))⁻¹ * sPowG a (r + 1 + 1) j k s
      + (if j = 0 then 0 else calEG a (j - 1) (k - 2) s + calEG a (j - 1) (k + 2) s))
      / ENNReal.ofReal (((k : ℝ) - s) ^ 2)) s

theorem sPowG_one (a : GFam) (j : ℕ) (k : ℤ) (s : ℝ) :
    sPowG a 1 j k s = econv (sFam 0) (a j k) s := by
  simp only [sPowG, gmul]
  rw [Finset.sum_eq_single (0, j)]
  · simp only [sG, ↓reduceIte, fmul]
    rw [tsum_eq_single 0]
    · rw [sub_zero]
    · intro k₁ hk₁
      have h : sFam k₁ = fun _ => 0 := by
        funext t
        simp [sFam, hk₁]
      rw [h, econv_zero_left]
  · intro p hp hp0
    have h1 : p.1 ≠ 0 := by
      intro h
      apply hp0
      have := Finset.mem_antidiagonal.mp hp
      ext <;> simp_all
    simp only [sG, h1, ↓reduceIte]
    exact congrFun (congrFun (fmul_zero_left _) k) s
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

theorem PhiG_eq (a : GFam) (j : ℕ) (k : ℤ) (s : ℝ) :
    PhiG a j k s = Lop (a j) k s + RestG a j k s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [PhiG, Lop, RestG, indicator_of_mem hs, calEplusG]
    rw [← ENNReal.add_div, tsum_eq_zero_add' CompleteLattice.summable]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, sPowG_one, mul_add,
      add_assoc]
  · simp only [PhiG, Lop, RestG, indicator_of_notMem hs, add_zero]

theorem sPowG_eq_of_lt {a b : GFam} {j : ℕ} (hab : ∀ i < j, a i = b i) (r : ℕ) :
    ∀ i < j, sPowG a r i = sPowG b r i := by
  induction r with
  | zero => intro i _; rfl
  | succ r ih =>
    intro i hi
    funext k s
    simp only [sPowG, gmul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), hab p.2 (by omega)]

theorem sPowG_top_eq {a b : GFam} (ha0 : a 0 = fun _ _ => 0) (hb0 : b 0 = fun _ _ => 0)
    {j : ℕ} (hab : ∀ i < j, a i = b i) (r : ℕ) :
    sPowG a (r + 1 + 1) j = sPowG b (r + 1 + 1) j := by
  funext k s
  change gmul (sPowG a (r + 1)) a j k s = gmul (sPowG b (r + 1)) b j k s
  simp only [gmul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 = 0
  · rw [h1, sPowG_succ_zero ha0, sPowG_succ_zero hb0, fmul_zero_left, fmul_zero_left]
  by_cases h2 : p.2 = 0
  · rw [h2, ha0, hb0, fmul_zero_right, fmul_zero_right]
  rw [sPowG_eq_of_lt hab (r + 1) p.1 (by omega), hab p.2 (by omega)]

theorem RestG_eq {a b : GFam} (ha0 : a 0 = fun _ _ => 0) (hb0 : b 0 = fun _ _ => 0) {j : ℕ}
    (hab : ∀ i < j, a i = b i) : RestG a j = RestG b j := by
  funext k s
  simp only [RestG, sPowG_top_eq ha0 hb0 hab]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · simp [hj]
  · have h1 : calEG a (j - 1) = calEG b (j - 1) := by
      funext k' s'
      simp only [calEG]
      congr 1
      funext r
      rw [sPowG_eq_of_lt hab r (j - 1) (by omega)]
    rw [h1]

theorem econv_add_right {f g₁ g₂ : ℝ → ℝ≥0∞} (hf : Measurable f) (hg₁ : Measurable g₁)
    (s : ℝ) : econv f (fun t => g₁ t + g₂ t) s = econv f g₁ s + econv f g₂ s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [econv_of_mem _ _ hs, mul_add]
    exact lintegral_add_left (measurable_mul_sub hf hg₁ s) _
  · simp only [econv_of_notMem _ _ hs, add_zero]

theorem Lop_add {f g : Fam} (hf : FamMeas f) (k : ℤ) (s : ℝ) :
    Lop (fun k s => f k s + g k s) k s = Lop f k s + Lop g k s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [Lop, indicator_of_mem hs]
    rw [econv_add_right (famMeas_sFam 0) (hf k), mul_add, ENNReal.add_div]
  · simp only [Lop, indicator_of_notMem hs, add_zero]

/-! ## The Volterra estimate -/

theorem sq_le_sub_sq_of_even {k : ℤ} (hk : Even k) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ^ 2 ≤ ((k : ℝ) - s) ^ 2 := by
  rcases le_or_gt k 0 with h0 | h0
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast h0
    nlinarith [mul_nonneg (neg_nonneg.mpr hk0) (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s - k)]
  · obtain ⟨r, hr⟩ := hk
    have h2 : 2 ≤ k := by omega
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h2
    nlinarith [mul_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ k - 2 * s)
      (by linarith : (0 : ℝ) ≤ k)]

/-- `L` is of Volterra type: if `g ≤ C s` on `(0, 1]`, then `L g ≤ (C/2) s` in the even modes. -/
theorem Lop_le {g : Fam} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, g k s ≤ ENNReal.ofReal (C * s)) {k : ℤ} (hk : Even k)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Lop g k s ≤ ENNReal.ofReal (C / 2 * s) := by
  have hconv : econv (sFam 0) (g k) s ≤ ENNReal.ofReal (C * s ^ 2 / 4) * ENNReal.ofReal s := by
    rw [econv_of_mem _ _ hs]
    calc ∫⁻ t in Ioo 0 s, sFam 0 t * g k (s - t)
        ≤ ∫⁻ _ in Ioo 0 s, ENNReal.ofReal (C * s ^ 2 / 4) := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs.2⟩
          have ht2 : s - t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
          have hsF : sFam 0 t = ENNReal.ofReal t := by
            simp [sFam, indicator_of_mem ht1]
          rw [hsF]
          calc ENNReal.ofReal t * g k (s - t)
              ≤ ENNReal.ofReal t * ENNReal.ofReal (C * (s - t)) :=
                mul_le_mul' le_rfl (hg k _ ht2)
            _ = ENNReal.ofReal (t * (C * (s - t))) := (ENNReal.ofReal_mul ht.1.le).symm
            _ ≤ ENNReal.ofReal (C * s ^ 2 / 4) :=
                ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hC (sq_nonneg (s - 2 * t))])
      _ = ENNReal.ofReal (C * s ^ 2 / 4) * ENNReal.ofReal s := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  have hden : ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (((k : ℝ) - s) ^ 2) :=
    ENNReal.ofReal_le_ofReal (sq_le_sub_sq_of_even hk hs)
  have hC4 : 0 ≤ C * s ^ 2 / 4 := div_nonneg (mul_nonneg hC (sq_nonneg s)) (by norm_num)
  rw [Lop, indicator_of_mem hs]
  calc 2 * econv (sFam 0) (g k) s / ENNReal.ofReal (((k : ℝ) - s) ^ 2)
      ≤ 2 * (ENNReal.ofReal (C * s ^ 2 / 4) * ENNReal.ofReal s) / ENNReal.ofReal (s ^ 2) :=
        ENNReal.div_le_div (mul_le_mul' le_rfl hconv) hden
    _ = ENNReal.ofReal (C / 2 * s) := by
        rw [← ENNReal.ofReal_mul hC4, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity [hs.1])]
        congr 1
        have hs0 : s ≠ 0 := hs.1.ne'
        field_simp
        ring

/-- A solution of `g = L g` with `0 ≤ g ≤ C s` and zero odd modes vanishes on `(0, 1]`. -/
theorem eq_zero_of_eq_Lop {g : Fam} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, g k s ≤ ENNReal.ofReal (C * s))
    (hodd : ∀ k, ¬Even k → ∀ s, g k s = 0)
    (hL : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, g k s = Lop g k s) :
    ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, g k s = 0 := by
  have hm : ∀ m : ℕ, ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, g k s ≤ ENNReal.ofReal (C / 2 ^ m * s) := by
    intro m
    induction m with
    | zero => simpa using hg
    | succ m ih =>
      intro k s hs
      by_cases hk : Even k
      · rw [hL k s hs]
        calc Lop g k s ≤ ENNReal.ofReal (C / 2 ^ m / 2 * s) :=
              Lop_le (div_nonneg hC (by positivity)) ih hk hs
          _ = ENNReal.ofReal (C / 2 ^ (m + 1) * s) := by rw [pow_succ, div_div]
      · rw [hodd k hk s]
        exact zero_le
  intro k s hs
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (C / 2 ^ m * s)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (C * s)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
    ring
  exact le_antisymm (ge_of_tendsto' ht fun m => hm m k s hs) (zero_le)

/-! ## The coefficients `ĥ_j` of `H` -/

/-- A bound for the coefficient functions of `x : CM`, uniform in the mode. -/
theorem exists_bound_coeff (x : CM) : ∃ K, 0 ≤ K ∧ ∀ k t, |(x.coeff k).snd t| ≤ K := by
  classical
  choose K hK0 hK using fun k => (x.coeff k).snd.exists_bound
  refine ⟨∑ k ∈ x.coeff.support, K k, Finset.sum_nonneg fun k _ => hK0 k, fun k t => ?_⟩
  by_cases hk : k ∈ x.coeff.support
  · exact (hK k t).trans (Finset.single_le_sum (fun i _ => hK0 i) hk)
  · rw [Finsupp.notMem_support_iff.mp hk]
    simp only [Unitization.snd_zero, ConvFn.coe_zero, Pi.zero_apply, abs_zero]
    exact Finset.sum_nonneg fun k _ => hK0 k

/-- `Ĥ^{[k]}_{(j)}(s) = O(s)` on `(0, 1]`, uniformly in `k`. -/
theorem exists_linBound_HZ (M : TrigPoly) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, |((coeff j (HZ M)).coeff k).snd s| ≤ C * s := by
  have hfac : ∀ ℓ : ℕ, aZ M ^ (ℓ + 1) = ιZ (powF 0) * (YZ M * aZ M ^ ℓ) := by
    intro ℓ
    rw [pow_succ, aZ, ← e0Z_eq]
    ring
  have hG0 : ∀ ℓ j k, ((coeff j (YZ M * aZ M ^ ℓ)).coeff k).fst = 0 := fun ℓ =>
    fst_coeff_coeff_mul (fun j k => by rw [coeff_coeff_YZ, Unitization.fst_inr]) _
  have hpow : ∀ ℓ, ∃ K, 0 ≤ K ∧ ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1,
      |((coeff j (aZ M ^ (ℓ + 1))).coeff k).snd s| ≤ K * s := by
    intro ℓ
    obtain ⟨K, hK0, hK⟩ := exists_bound_coeff (coeff j (YZ M * aZ M ^ ℓ))
    refine ⟨K, hK0, fun k s hs => ?_⟩
    rw [hfac, coeff_coeff_ιZ_mul,
      snd_mul_of_fst_eq_zero (Unitization.fst_inr ℝ (powF 0)) (hG0 ℓ j k),
      Unitization.snd_inr, mul_comm]
    exact abs_mul_powF_zero_le _ hs fun t _ => hK k t
  choose K hK0 hK using hpow
  refine ⟨∑ ℓ ∈ Finset.range j, 2 / ((ℓ : ℝ) + 1) * K ℓ,
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (hK0 ℓ), fun k s hs => ?_⟩
  rw [coeff_HZ, coeff_sum_smul, snd_finset_sum, ConvFn.sum_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [Unitization.snd_smul, ConvFn.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ((ℓ : ℝ) + 1)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK ℓ k s hs) (by positivity)

theorem gr_HZ_le (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1,
    gr (HZ (TrigPoly.cos 2)) j k s ≤ ENNReal.ofReal (C * s) := by
  obtain ⟨C, hC0, hC⟩ := exists_linBound_HZ (TrigPoly.cos 2) j
  exact ⟨C, hC0, fun k s hs => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC k s hs))⟩

theorem gr_HZ_ne_top (j : ℕ) (k : ℤ) (s : ℝ) : gr (HZ (TrigPoly.cos 2)) j k s ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- The coefficients of `H` form a fixed point of `PhiG`: Lemma 12.1 order by order. -/
theorem PhiG_grHZ : PhiG (gr (HZ (TrigPoly.cos 2))) = gr (HZ (TrigPoly.cos 2)) := by
  have hM := cos_two_coeff_nonneg
  have he : ∀ i k' s', 0 ≤ ((coeff i (EZ (TrigPoly.cos 2))).coeff k').snd s' :=
    fun i k' s' => (posZ_EZ hM).2 i k' s'
  have hEG : calEG (gr (HZ (TrigPoly.cos 2))) = gr (EZ (TrigPoly.cos 2)) := (gr_EZ hM).symm
  funext j k s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  swap
  · simp only [PhiG, indicator_of_notMem hs, gr]
    rw [ConvFn.eq_zero _ hs, ENNReal.ofReal_zero]
  rcases j with _ | i
  · rw [gr_HZ_zero]
    simp only [PhiG, indicator_of_mem hs, calEplusG_zero gr_HZ_zero, ↓reduceIte, mul_zero,
      add_zero, ENNReal.zero_div]
  have hplus : calEplusG (gr (HZ (TrigPoly.cos 2))) (i + 1) k s
      = gr (EZ (TrigPoly.cos 2)) (i + 1) k s := by
    rw [← hEG, calEG_eq]
    simp [sG]
  simp only [PhiG, indicator_of_mem hs, hplus, hEG, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel]
  by_cases hk : Even k
  · have hc0 : ENNReal.ofReal (((k : ℝ) - s) ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact sub_sq_pos_of_even hk hs
    symm
    rw [ENNReal.eq_div_iff hc0 ENNReal.ofReal_ne_top, gr, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have h := lemma_12_1_b_snd i k s
    rw [Hhat] at h
    rw [h, ENNReal.ofReal_add (by linarith [he (i + 1) k s, he i (k - 2) s]) (he _ _ _),
      ENNReal.ofReal_add (by linarith [he (i + 1) k s]) (he _ _ _),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [gr]
    ring
  · have hk2 : ¬Even (k - 2) := fun h => hk (by simpa using h.add even_two)
    have hk2' : ¬Even (k + 2) := fun h => hk (by simpa using h.sub even_two)
    rw [gr_eq_zero_of_EvenZ (evenZ_EZ _) _ hk, gr_eq_zero_of_EvenZ (evenZ_EZ _) _ hk2,
      gr_eq_zero_of_EvenZ (evenZ_EZ _) _ hk2', gr_eq_zero_of_EvenZ (evenZ_HZ _) _ hk]
    simp

/-! ## The iterates on the coefficients -/

/-- The iterates `PhiGⁿ[0]`. -/
def itG (n : ℕ) : GFam := PhiG^[n] fun _ _ _ => 0

theorem itG_succ (n : ℕ) : itG (n + 1) = PhiG (itG n) := by
  rw [itG, itG, Function.iterate_succ_apply']

theorem gMeas_itG (n : ℕ) : GMeas (itG n) := by
  induction n with
  | zero => exact fun _ _ => measurable_const
  | succ n ih => rw [itG_succ]; exact ih.PhiG

theorem itG_zero_order (n : ℕ) : itG n 0 = fun _ _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [itG_succ]
    funext k s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · simp only [PhiG, indicator_of_mem hs, calEplusG_zero ih, ↓reduceIte, mul_zero, add_zero,
        ENNReal.zero_div]
    · simp only [PhiG, indicator_of_notMem hs]

theorem itG_mono : Monotone itG := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact fun _ _ _ => zero_le
  | succ n ih => rw [itG_succ, itG_succ]; exact PhiG_mono ih

theorem itG_le (n : ℕ) : itG n ≤ gr (HZ (TrigPoly.cos 2)) := by
  induction n with
  | zero => exact fun _ _ _ => zero_le
  | succ n ih => rw [itG_succ, ← PhiG_grHZ]; exact PhiG_mono ih

/-- The uniqueness argument: a fixed point `a ≤ h` of `PhiG` without the order `0` coincides with
the fixed point `h`, if `h` is finite, `O(s)` in each order, and vanishes in the odd modes and
outside `(0, 1]`. -/
theorem eq_of_PhiG_fixed {a h : GFam} (ha : GMeas a) (hfa : PhiG a = a) (hfh : PhiG h = h)
    (ha0 : a 0 = fun _ _ => 0) (hh0 : h 0 = fun _ _ => 0) (hle : a ≤ h)
    (hfin : ∀ j k s, h j k s ≠ ∞)
    (hC : ∀ j, ∃ C, 0 ≤ C ∧ ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, h j k s ≤ ENNReal.ofReal (C * s))
    (hodd : ∀ j k, ¬Even k → ∀ s, h j k s = 0)
    (hout : ∀ j k s, s ∉ Ioc (0 : ℝ) 1 → h j k s = 0) : a = h := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hR : RestG a j = RestG h j := RestG_eq ha0 hh0 ih
    obtain ⟨C, hC0, hCb⟩ := hC j
    let d : Fam := fun k s => h j k s - a j k s
    have hsum : ∀ k s, h j k s = a j k s + d k s := fun k s =>
      (add_tsub_cancel_of_le (hle j k s)).symm
    have hdL : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, d k s = Lop d k s := by
      intro k s hs
      have h1 : h j k s = Lop (h j) k s + RestG h j k s := by
        rw [← PhiG_eq h j k s, hfh]
      have h2 : a j k s = Lop (a j) k s + RestG h j k s := by
        rw [← hR, ← PhiG_eq a j k s, hfa]
      have h3 : Lop (h j) k s = Lop (a j) k s + Lop d k s := by
        have e : h j = fun k s => a j k s + d k s := by
          funext k s
          exact hsum k s
        rw [e, Lop_add (ha j)]
      have hne : a j k s ≠ ∞ := ne_top_of_le_ne_top (hfin j k s) (hle j k s)
      have h4 : a j k s + d k s = a j k s + Lop d k s := by
        rw [← hsum, h1, h3, h2]
        ring
      exact (ENNReal.add_right_inj hne).mp h4
    have hd0 := eq_zero_of_eq_Lop hC0 (fun k s hs => tsub_le_self.trans (hCb k s hs))
      (fun k hk s => by simp only [hodd j k hk s, zero_tsub]) hdL
    funext k s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · have hdz : d k s = 0 := hd0 k s hs
      rw [hsum k s, hdz, add_zero]
    · rw [hout j k s hs]
      exact le_antisymm ((hle j k s).trans (hout j k s hs).le) zero_le

/-- **Lemma 12.3 for the coefficients**: `PhiGⁿ[0] ↑ ĥ`. -/
theorem iSup_itG : ⨆ n, itG n = gr (HZ (TrigPoly.cos 2)) := by
  have hmeas : GMeas (⨆ n, itG n) := fun j k => by
    have e : (⨆ n, itG n) j k = fun s => ⨆ n, itG n j k s := by
      funext s
      simp only [iSup_apply]
    rw [e]
    exact Measurable.iSup fun n => gMeas_itG n j k
  have hfix : PhiG (⨆ n, itG n) = ⨆ n, itG n := by
    rw [PhiG_iSup gMeas_itG itG_mono]
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
    · rw [← itG_succ]
      exact le_iSup itG (n + 1)
    · exact (itG_mono (Nat.le_succ n)).trans
        (by rw [itG_succ]; exact le_iSup (fun n => PhiG (itG n)) n)
  have ha0 : (⨆ n, itG n) 0 = fun _ _ => 0 := by
    funext k s
    simp only [iSup_apply, itG_zero_order, iSup_const]
  refine eq_of_PhiG_fixed hmeas hfix PhiG_grHZ ha0 gr_HZ_zero (iSup_le itG_le) gr_HZ_ne_top
    gr_HZ_le (fun j k hk s => gr_eq_zero_of_EvenZ (evenZ_HZ _) j hk s) fun j k s hs => ?_
  simp only [gr]
  rw [ConvFn.eq_zero _ hs, ENNReal.ofReal_zero]

/-! ## Lemma 12.3 -/

theorem ev_zero (ε : ℝ≥0∞) : ev ε (fun _ _ _ => 0) = fun _ _ => 0 := by
  funext k s
  simp [ev]

theorem Phi_iter_eq (ε : ℝ≥0∞) (n : ℕ) : (Phi ε)^[n] (fun _ _ => 0) = ev ε (itG n) := by
  induction n with
  | zero => exact (ev_zero ε).symm
  | succ n ih => rw [Function.iterate_succ_apply', ih, itG_succ, ev_PhiG ε (gMeas_itG n)]

theorem iSup_Phi_iter (ε : ℝ≥0∞) (k : ℤ) (s : ℝ) :
    ⨆ n, (Phi ε)^[n] (fun _ _ => 0) k s = Hsum ε k s := by
  simp only [Phi_iter_eq, ev]
  rw [← tsum_iSup_of_monotone (f := fun n j => ε ^ j * itG n j k s)
    fun _ _ h j => mul_le_mul' le_rfl (itG_mono h j k s)]
  rw [Hsum_eq_ev, ev, ← iSup_itG]
  congr 1
  funext j
  rw [iSup_apply, iSup_apply, iSup_apply, ENNReal.mul_iSup]

/-- **Lemma 12.3** (minimality). The sequence `Φⁿ[0]` is nondecreasing and converges to `H`
pointwise (outside `(0, 1]` all terms vanish); consequently, if `0 ≤ A ≤ H` on `(0, 1]`, then
`Φⁿ[A] → H` on `(0, 1]`. Here `ε = |μ| = 2√2 λ`. -/
theorem lemma_12_3 (ε : ℝ≥0∞) :
    (∀ k s, Monotone fun n => (Phi ε)^[n] (fun _ _ => 0) k s)
      ∧ (∀ k s, Tendsto (fun n => (Phi ε)^[n] (fun _ _ => 0) k s) atTop (𝓝 (Hsum ε k s)))
      ∧ ∀ A : Fam, (∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, A k s ≤ Hsum ε k s) →
          ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1,
            Tendsto (fun n => (Phi ε)^[n] A k s) atTop (𝓝 (Hsum ε k s)) := by
  have hmono : ∀ k s, Monotone fun n => (Phi ε)^[n] (fun _ _ => 0) k s := by
    intro k s a b hab
    simp only [Phi_iter_eq]
    exact ev_mono ε (itG_mono hab) k s
  have htend : ∀ k s, Tendsto (fun n => (Phi ε)^[n] (fun _ _ => 0) k s) atTop
      (𝓝 (Hsum ε k s)) := by
    intro k s
    rw [← iSup_Phi_iter]
    exact tendsto_atTop_iSup (hmono k s)
  refine ⟨hmono, htend, fun A hA k s hs => ?_⟩
  have hPm : Monotone (Phi ε) := fun _ _ h => Phi_mono ε h
  have hfix : Phi ε (Hsum ε) = Hsum ε := (lemma_12_2_a ε).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (htend k s) tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · exact (hPm.iterate n) (fun _ _ => zero_le) k s
  · rcases n with _ | n
    · exact hA k s hs
    · calc (Phi ε)^[n + 1] A k s = (Phi ε)^[n] (Phi ε A) k s := by
            rw [Function.iterate_succ_apply]
        _ ≤ (Phi ε)^[n] (Phi ε (Hsum ε)) k s := (hPm.iterate n) (Phi_mono_on ε hA) k s
        _ = Hsum ε k s := by rw [hfix, Function.iterate_fixed hfix]

end Separatrix.Borel
