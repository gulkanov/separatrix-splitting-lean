module

public import Separatrix.Borel.FamBridge

/-!
# Lemma 12.2(a)

For `M = cos 2θ` and `ε = |μ|` (in the paper
`|μ| = 2√2 λ`):

* `Hsum ε`, `Esum ε`: the sums `H_k`, `E_k` of (12.4), in `[0, +∞]`;
* `lemma_12_2_a`: `E = ℰ[H]` (in the even modes on `(0, 1]`) and `H = Φ[H]`.

The proof is the one of the paper: the identities (12.3) are multiplied by `|μ|^j` and summed over
`j`; all terms are nonnegative.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn
open scoped ENNReal

/-- The second identity (12.3) for the coefficients of the series, in all modes and for all `s`. -/
theorem lemma_12_1_b_snd (j : ℕ) (n : ℤ) (s : ℝ) :
    ((n : ℝ) - s) ^ 2 * Hhat (TrigPoly.cos 2) (j + 1) n s
      = 2 * ((coeff (j + 1) (EZ (TrigPoly.cos 2))).coeff n).snd s
        + ((coeff j (EZ (TrigPoly.cos 2))).coeff (n - 2)).snd s
        + ((coeff j (EZ (TrigPoly.cos 2))).coeff (n + 2)).snd s := by
  have h := lemma_12_1_b_CZ (TrigPoly.cos 2) cos_two_meanZero cos_two_periodPi
  rw [two_mul, two_mul, two_mul, mul_assoc] at h
  have hc := congrArg (fun F : CZ => ((coeff (j + 1) F).coeff n).snd s) h
  simp only [coeff_DZ, coeff_dM, snd_dU, map_add, map_sub, coeff_succ_X_mul, coeff_C_mul,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, Unitization.snd_add, snd_sub', coeff_MZ_mul_cos_two, coe_add, coe_sub,
    coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have he1 : ((coeff (j + 1) e1Z).coeff n).snd = 0 := by
    simp [e1Z, ιZ]
  rw [he1, coe_zero, Pi.zero_apply, add_zero, sub_zero] at hc
  rw [mulLin_apply, mulLin_apply, ← mul_assoc, ← sq] at hc
  rw [Hhat]
  linear_combination hc

theorem cos_two_coeff_nonneg : ∀ n, 0 ≤ (TrigPoly.cos 2).coeff n := by
  intro n
  simp only [TrigPoly.cos]
  split_ifs <;> norm_num

theorem sub_sq_pos_of_even {k : ℤ} (hk : Even k) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < ((k : ℝ) - s) ^ 2 := by
  have hne : (k : ℝ) - s ≠ 0 := by
    intro h
    rcases le_or_gt k 0 with h0 | h0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith [hs.1]
    · obtain ⟨r, hr⟩ := hk
      have h2 : 2 ≤ k := by omega
      have : (2 : ℝ) ≤ k := by exact_mod_cast h2
      linarith [hs.2]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))

/-! ## The sums (12.4) -/

/-- `H_k(s) = Σ_{j ≥ 1} |μ|^j Ĥ^{[k]}_{(j)}(s)`, formula (12.4) for `M = cos 2θ`, with
`ε = |μ|`. -/
def Hsum (ε : ℝ≥0∞) : Fam := fun k s =>
  ∑' j, ε ^ (j + 1) * ENNReal.ofReal (Hhat (TrigPoly.cos 2) (j + 1) k s)

/-- `E_k(s) = Σ_{j ≥ 0} |μ|^j Ê^{[k]}_{(j)}(s)`, formula (12.4) for `M = cos 2θ`, with
`ε = |μ|`. -/
def Esum (ε : ℝ≥0∞) : Fam := fun k s =>
  ∑' j, ε ^ j * ENNReal.ofReal (Ehat (TrigPoly.cos 2) j k s)

theorem gr_HZ_zero : gr (HZ (TrigPoly.cos 2)) 0 = fun _ _ => 0 := by
  funext k s
  simp [gr, coeff_zero_eq_constantCoeff_apply, constantCoeff_HZ]

theorem Hsum_eq_ev (ε : ℝ≥0∞) : Hsum ε = ev ε (gr (HZ (TrigPoly.cos 2))) := by
  funext k s
  rw [ev, tsum_eq_zero_add' CompleteLattice.summable, congrFun (congrFun gr_HZ_zero k) s,
    mul_zero, zero_add]
  rfl

theorem calE_Hsum (ε : ℝ≥0∞) : calE (Hsum ε) = ev ε (gr (EZ (TrigPoly.cos 2))) := by
  rw [Hsum_eq_ev, gr_EZ cos_two_coeff_nonneg, ev_calEG ε (gMeas_gr _)]

theorem calEplus_Hsum (ε : ℝ≥0∞) (k : ℤ) (s : ℝ) :
    calEplus (Hsum ε) k s = ∑' j, ε ^ (j + 1) * gr (EZ (TrigPoly.cos 2)) (j + 1) k s := by
  rw [Hsum_eq_ev, ← ev_calEplusG ε (gMeas_gr _), ev, tsum_eq_zero_add' CompleteLattice.summable,
    calEplusG_zero gr_HZ_zero, mul_zero, zero_add]
  congr 1
  funext j
  rw [gr_EZ cos_two_coeff_nonneg, calEG_eq]
  simp [sG]

/-- **Lemma 12.2(a)**: `E = ℰ[H]` (in the even modes, on `(0, 1]`) and `H = Φ[H]`. Here
`ε = |μ| = 2√2 λ`. -/
theorem lemma_12_2_a (ε : ℝ≥0∞) :
    (∀ k : ℤ, Even k → ∀ s ∈ Ioc (0 : ℝ) 1, Esum ε k s = calE (Hsum ε) k s)
      ∧ Phi ε (Hsum ε) = Hsum ε := by
  have hM := cos_two_coeff_nonneg
  have he : ∀ i k' s', 0 ≤ ((coeff i (EZ (TrigPoly.cos 2))).coeff k').snd s' :=
    fun i k' s' => (posZ_EZ hM).2 i k' s'
  refine ⟨fun k hk s hs => ?_, ?_⟩
  · rw [calE_Hsum, Esum, ev]
    congr 1
    funext j
    rw [gr, EZ_apply _ j hk hs]
  · funext k s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    swap
    · rw [Phi, indicator_of_notMem hs, Hsum]
      symm
      refine (tsum_congr fun j => ?_).trans tsum_zero
      rw [Hhat, ConvFn.eq_zero _ hs, ENNReal.ofReal_zero, mul_zero]
    have hEodd : ∀ k', ¬Even k' → calE (Hsum ε) k' s = 0 := by
      intro k' hk'
      rw [calE_Hsum, ev]
      exact (tsum_congr fun j => by rw [gr_eq_zero_of_EvenZ (evenZ_EZ _) j hk', mul_zero]).trans
        tsum_zero
    by_cases hk : Even k
    swap
    · have h0 : Hsum ε k s = 0 := by
        rw [Hsum_eq_ev, ev]
        exact (tsum_congr fun j => by
          rw [gr_eq_zero_of_EvenZ (evenZ_HZ _) j hk, mul_zero]).trans tsum_zero
      have hplus : calEplus (Hsum ε) k s = 0 := by
        have h := calE_eq (Hsum ε) k s
        rw [hEodd k hk] at h
        exact (add_eq_zero.mp h.symm).2
      have hk2 : ¬Even (k - 2) := fun h => hk (by simpa using h.add even_two)
      have hk2' : ¬Even (k + 2) := fun h => hk (by simpa using h.sub even_two)
      rw [Phi, indicator_of_mem hs, h0, hplus, hEodd _ hk2, hEodd _ hk2']
      simp
    -- even modes: the identity (12.3) summed over the orders
    have hc0 : ENNReal.ofReal (((k : ℝ) - s) ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact sub_sq_pos_of_even hk hs
    set A : ℕ → ℝ≥0∞ := fun j => ε ^ (j + 1) * gr (EZ (TrigPoly.cos 2)) (j + 1) k s with hA
    set B : ℕ → ℝ≥0∞ := fun j => ε ^ j * gr (EZ (TrigPoly.cos 2)) j (k - 2) s with hB
    set C : ℕ → ℝ≥0∞ := fun j => ε ^ j * gr (EZ (TrigPoly.cos 2)) j (k + 2) s with hC
    have hL : ENNReal.ofReal (((k : ℝ) - s) ^ 2) * Hsum ε k s
        = 2 * ∑' j, A j + ε * (∑' j, B j + ∑' j, C j) := by
      have hterm : ∀ j, ENNReal.ofReal (((k : ℝ) - s) ^ 2)
          * (ε ^ (j + 1) * ENNReal.ofReal (Hhat (TrigPoly.cos 2) (j + 1) k s))
          = 2 * A j + ε * B j + ε * C j := by
        intro j
        rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _), lemma_12_1_b_snd j k s,
          ENNReal.ofReal_add (by linarith [he (j + 1) k s, he j (k - 2) s]) (he _ _ _),
          ENNReal.ofReal_add (by linarith [he (j + 1) k s]) (he _ _ _),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        simp only [hA, hB, hC, gr]
        ring
      rw [Hsum, ← ENNReal.tsum_mul_left]
      simp_rw [hterm]
      rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_left, mul_add, add_assoc]
    have hN : 2 * calEplus (Hsum ε) k s + ε * (calE (Hsum ε) (k - 2) s + calE (Hsum ε) (k + 2) s)
        = 2 * ∑' j, A j + ε * (∑' j, B j + ∑' j, C j) := by
      rw [calEplus_Hsum, calE_Hsum, ev, ev]
    rw [Phi, indicator_of_mem hs, hN]
    symm
    rw [ENNReal.eq_div_iff hc0 ENNReal.ofReal_ne_top, hL]

end Separatrix.Borel
