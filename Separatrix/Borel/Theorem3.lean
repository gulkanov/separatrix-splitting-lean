module

public import Separatrix.Borel.CertBridge
public import Separatrix.Borel.Positivity

/-!
# Lemma 12.2(b), Lemma 12.6 and the bounds (1.17) of Theorem 3

* Parity (`Ehat_cos_two_eq_zero`): for `M = cos 2θ` a term of order `j` contains only the modes
  `n ≡ 2j (mod 4)`, so `Ê^{[0]}_{(j)} = 0` for odd `j` and `Ê^{[2]}_{(j)} = 0` for even `j`.
* `Esum_one_ne_top`: `E₀(1)`, `E₂(1)` are finite for every `μ ≠ 0`. The paper takes this from
  Theorem 4 (in the proof of Lemma 12.2(b)); here it comes from Proposition 12.9 and the
  certificate.
* `GB_summable`: the series (1.16) for `G_B` converges absolutely for every real `μ`.
* `lemma_12_2_b`: Lemma 12.2(b) for `μ < 0`.
* `lemma_12_6`: Lemma 12.6.
* `theorem_3_bounds`: the bounds (1.17) of Theorem 3 and `G_B > 0` on the real axis.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set Real
open scoped ENNReal

/-! ## Parity of the modes -/

/-- For `M = cos 2θ`, `Ŷ^{[n]}_{(j)} = 0` unless `n ≡ 2j (mod 4)`. -/
theorem Yhat_cos_two_eq_zero :
    ∀ (j : ℕ) (n : ℤ), ¬ (4 : ℤ) ∣ n - 2 * j → ∀ s, Yhat (TrigPoly.cos 2) j n s = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn s
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · exact Yhat_zero _ n s
      · have h2 : n ≠ 2 := by
          rintro rfl
          exact hn (by norm_num)
        have hm2 : n ≠ -2 := by
          rintro rfl
          exact hn (by norm_num)
        rw [Yhat_one]
        simp [TrigPoly.cos, h2, hm2]
    · have hQ : ∀ t, Qhat (TrigPoly.cos 2) j n t = 0 := by
        intro t
        rw [Qhat_eq]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ hj₁ => ?_)
        refine Finset.sum_eq_zero fun n₁ _ => ?_
        have hj₁' := Finset.mem_Ioo.mp hj₁
        by_cases h1 : (4 : ℤ) ∣ n₁ - 2 * (j₁ : ℤ)
        · have h2 : ¬ (4 : ℤ) ∣ (n - n₁) - 2 * ((j - j₁ : ℕ) : ℤ) := by
            intro h2
            have hc : ((j - j₁ : ℕ) : ℤ) = (j : ℤ) - j₁ := by omega
            rw [hc] at h2
            exact hn (by convert dvd_add h1 h2 using 1; ring)
          simp [ih (j - j₁) (by omega) (n - n₁) h2]
        · simp [ih j₁ hj₁'.2 n₁ h1]
      rw [Yhat_of_two_le _ hj]
      simp [hQ]

/-- For `M = cos 2θ`, `(Ŷ^{*(r+1)})^{[n]}_{(j)} = 0` unless `n ≡ 2j (mod 4)`. -/
theorem Ypow_cos_two_eq_zero (r : ℕ) :
    ∀ (j : ℕ) (n : ℤ), ¬ (4 : ℤ) ∣ n - 2 * j → ∀ s, Ypow (TrigPoly.cos 2) (r + 1) j n s = 0 := by
  induction r with
  | zero => exact fun j n hn s => Yhat_cos_two_eq_zero j n hn s
  | succ r ih =>
    intro j n hn s
    change Ypow (TrigPoly.cos 2) (r + 2) j n s = 0
    rw [Ypow]
    refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun n₁ _ => ?_
    have hj₁' := Finset.mem_Ioo.mp hj₁
    by_cases h1 : (4 : ℤ) ∣ n₁ - 2 * (j₁ : ℤ)
    · have h2 : ¬ (4 : ℤ) ∣ (n - n₁) - 2 * ((j - j₁ : ℕ) : ℤ) := by
        intro h2
        have hc : ((j - j₁ : ℕ) : ℤ) = (j : ℤ) - j₁ := by omega
        rw [hc] at h2
        exact hn (by convert dvd_add h1 h2 using 1; ring)
      have hz : Ypow (TrigPoly.cos 2) (r + 1) (j - j₁) (n - n₁) = fun _ => 0 :=
        funext (ih (j - j₁) (n - n₁) h2)
      simp [hz, conv]
    · have hz : Yhat (TrigPoly.cos 2) j₁ n₁ = fun _ => 0 := funext (Yhat_cos_two_eq_zero j₁ n₁ h1)
      simp [hz, conv]

/-- For `M = cos 2θ`, `Ê^{[n]}_{(j)} = 0` unless `n ≡ 2j (mod 4)`. -/
theorem Ehat_cos_two_eq_zero {j : ℕ} {n : ℤ} (h : ¬ (4 : ℤ) ∣ n - 2 * j) (s : ℝ) :
    Ehat (TrigPoly.cos 2) j n s = 0 := by
  rw [Ehat]
  split_ifs with hj hn0
  · subst hj
    subst hn0
    exact absurd (by norm_num) h
  · rfl
  · refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    have hz : Ypow (TrigPoly.cos 2) (r' + 1) j n = fun _ => 0 :=
      funext (Ypow_cos_two_eq_zero r' j n h)
    simp [hz, conv]

theorem Ehat_zero_of_odd {j : ℕ} (hj : Odd j) (s : ℝ) : Ehat (TrigPoly.cos 2) j 0 s = 0 :=
  Ehat_cos_two_eq_zero (by obtain ⟨k, rfl⟩ := hj; omega) s

theorem Ehat_two_of_even {j : ℕ} (hj : Even j) (s : ℝ) : Ehat (TrigPoly.cos 2) j 2 s = 0 :=
  Ehat_cos_two_eq_zero (by obtain ⟨k, rfl⟩ := hj; omega) s

/-! ## Convergence of the series (1.16) -/

theorem two_sqrt_two_mul_div_sqrt_eight (x : ℝ) : 2 * √2 * (x / √8) = x := by
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [h8]
  field_simp

/-- `E₀(1)` and `E₂(1)` are finite for every `μ ≠ 0`: by Proposition 12.9 with the certificate. -/
theorem Esum_one_ne_top {μ : ℝ} (hμ : μ ≠ 0) :
    Esum (ENNReal.ofReal |μ|) 0 1 ≠ ∞ ∧ Esum (ENNReal.ofReal |μ|) 2 1 ≠ ∞ := by
  have hlam : 0 < |μ| / √8 := div_pos (abs_pos.mpr hμ) (by positivity)
  have h := (prop_12_9 certHyp hlam).2.2.2.1
  rw [two_sqrt_two_mul_div_sqrt_eight] at h
  exact ⟨(h 0 ⟨0, rfl⟩ 1 ⟨one_pos, le_rfl⟩).2, (h 2 even_two 1 ⟨one_pos, le_rfl⟩).2⟩

/-- The real value of `E_k(1)` is the sum of the real series. -/
theorem Esum_toReal (μ : ℝ) (k : ℤ) :
    (Esum (ENNReal.ofReal |μ|) k 1).toReal = ∑' j : ℕ, |μ| ^ j * Ehat (TrigPoly.cos 2) j k 1 := by
  rw [show Esum (ENNReal.ofReal |μ|) k 1
      = ∑' j : ℕ, ENNReal.ofReal |μ| ^ j * ENNReal.ofReal (Ehat (TrigPoly.cos 2) j k 1) from rfl,
    ENNReal.tsum_toReal_eq fun j =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top]
  congr 1
  funext j
  rw [← ENNReal.ofReal_pow (abs_nonneg μ), ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg μ) j),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (abs_nonneg μ) j)
      (Ehat_nonneg _ cos_two_coeff_nonneg j k zero_le_one))]

theorem summable_Ehat {μ : ℝ} {k : ℤ} (hk : Esum (ENNReal.ofReal |μ|) k 1 ≠ ∞) :
    Summable fun j : ℕ => |μ| ^ j * Ehat (TrigPoly.cos 2) j k 1 := by
  have hk' : ∑' j : ℕ, ENNReal.ofReal |μ| ^ j * ENNReal.ofReal (Ehat (TrigPoly.cos 2) j k 1)
      ≠ ∞ := hk
  refine (ENNReal.summable_toReal hk').congr fun j => ?_
  rw [← ENNReal.ofReal_pow (abs_nonneg μ), ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg μ) j),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (abs_nonneg μ) j)
      (Ehat_nonneg _ cos_two_coeff_nonneg j k zero_le_one))]

theorem Gterm_cos_two (μ : ℝ) (j : ℕ) :
    μ ^ j * Gterm (TrigPoly.cos 2) (TrigPoly.cos 1) j
      = μ ^ j * (Ehat (TrigPoly.cos 2) j 0 1 + Ehat (TrigPoly.cos 2) j 2 1) / 2 := by
  have hIcc : Finset.Icc (-((TrigPoly.cos 1).deg : ℤ)) ((TrigPoly.cos 1).deg : ℤ)
      = {-1, 0, 1} := by
    change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
    decide
  rw [Gterm, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [TrigPoly.cos]
  norm_num
  ring

/-- **The series (1.16) for `G_B` converges absolutely for every real `μ`.** The paper takes this
from Theorem 4; here it follows from Proposition 12.9 with the certificate. -/
theorem GB_summable (μ : ℝ) : GSummable (TrigPoly.cos 2) (TrigPoly.cos 1) μ := by
  unfold GSummable
  simp_rw [Gterm_cos_two]
  rcases eq_or_ne μ 0 with rfl | hμ
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    simp [zero_pow hj0]
  · obtain ⟨h0, h2⟩ := Esum_one_ne_top hμ
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (((summable_Ehat h0).add (summable_Ehat h2)).div_const 2))
    have e0 := Ehat_nonneg _ cos_two_coeff_nonneg j 0 zero_le_one
    have e2 := Ehat_nonneg _ cos_two_coeff_nonneg j 2 zero_le_one
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (add_nonneg e0 e2),
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact le_of_eq (by ring)

/-! ## Lemma 12.2(b) -/

/-- **Lemma 12.2(b)** for `μ < 0`: the numbers `E₀(1)`, `E₂(1)` are finite and
`G_B(μ)/2π = E₀(1) - E₂(1)`, formula (12.6). The finiteness comes from Proposition 12.9 and the
certificate (`Esum_one_ne_top`), not from Theorem 4 as in the paper. -/
theorem lemma_12_2_b {μ : ℝ} (hμ : μ < 0) :
    Esum (ENNReal.ofReal |μ|) 0 1 ≠ ∞ ∧ Esum (ENNReal.ofReal |μ|) 2 1 ≠ ∞ ∧
      GB μ / (2 * π)
        = (Esum (ENNReal.ofReal |μ|) 0 1).toReal - (Esum (ENNReal.ofReal |μ|) 2 1).toReal := by
  obtain ⟨h0, h2⟩ := Esum_one_ne_top hμ.ne
  refine ⟨h0, h2, ?_⟩
  rw [GB_eq, Esum_toReal, Esum_toReal, ← (summable_Ehat h0).tsum_sub (summable_Ehat h2),
    mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  congr 1
  funext j
  rcases Nat.even_or_odd j with he | ho
  · rw [Ehat_two_of_even he, he.pow_abs]
    ring
  · have hp : μ ^ j = -|μ| ^ j := by rw [abs_of_neg hμ, ho.neg_pow, neg_neg]
    rw [Ehat_zero_of_odd ho, hp]
    ring

/-! ## Lemma 12.6 -/

theorem fF_mono {lam : ℝ} (hlam : 0 ≤ lam) {s t : ℝ} (hst : s ≤ t) : fF lam s ≤ fF lam t := by
  unfold fF
  have : Real.exp (-2 * lam * t) ≤ Real.exp (-2 * lam * s) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- `(f * g)(1) ≤ f(1) ∫₀¹ g`, since `f` is increasing. -/
theorem econv_eF_le {lam : ℝ} (hlam : 0 ≤ lam) (g : ℝ → ℝ≥0∞) :
    econv (eF lam) g 1 ≤ eF lam 1 * ∫⁻ t in Ioc (0 : ℝ) 1, g t := by
  rw [econv_comm, econv_of_mem _ _ ⟨one_pos, le_rfl⟩]
  calc ∫⁻ t in Ioo 0 1, g t * eF lam (1 - t)
      ≤ ∫⁻ t in Ioo 0 1, g t * eF lam 1 :=
        setLIntegral_mono' measurableSet_Ioo fun t ht =>
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (fF_mono hlam (by linarith [ht.1])))
    _ = (∫⁻ t in Ioo 0 1, g t) * eF lam 1 := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (∫⁻ t in Ioc 0 1, g t) * eF lam 1 := mul_le_mul' (lintegral_mono_set Ioo_subset_Ioc_self)
        le_rfl
    _ = eF lam 1 * ∫⁻ t in Ioc (0 : ℝ) 1, g t := mul_comm _ _

theorem sinh_div_eq {lam : ℝ} (hlam : 0 < lam) :
    Real.sinh lam / lam = fF lam 1 / (lam * Real.exp (-lam * 1)) := by
  have hx : Real.exp (-2 * lam * 1) = Real.exp (-lam * 1) * Real.exp (-lam * 1) := by
    rw [← Real.exp_add]
    ring_nf
  rw [fF, hx, Real.sinh_eq, mul_one, Real.exp_neg]
  have hl : lam ≠ 0 := hlam.ne'
  have he : Real.exp lam ≠ 0 := (Real.exp_pos lam).ne'
  field_simp

/-- **Lemma 12.6** (sufficient condition): if the remainder `U` of `H` satisfies
`∫₀¹ U₂ ≤ m` with `m ≥ 0`, then `G_B(μ)/2π ≥ (1 - m) sinh λ/λ`, `λ = |μ|/√8`. -/
theorem lemma_12_6 {μ : ℝ} (hμ : μ < 0) {m : ℝ} (hm : 0 ≤ m)
    (hU : ∫⁻ s in Ioc (0 : ℝ) 1, remU (|μ| / √8) (Hsum (ENNReal.ofReal |μ|)) 2 s
      ≤ ENNReal.ofReal m) :
    (1 - m) * (Real.sinh (|μ| / √8) / (|μ| / √8)) ≤ GB μ / (2 * π) := by
  obtain ⟨h0, h2, hGB⟩ := lemma_12_2_b hμ
  have hlam : 0 < |μ| / √8 := div_pos (abs_pos.mpr hμ.ne) (by positivity)
  set lam := |μ| / √8 with hlamdef
  have hε : ENNReal.ofReal (2 * √2 * lam) = ENNReal.ofReal |μ| := by
    rw [hlamdef, two_sqrt_two_mul_div_sqrt_eight]
  set H := Hsum (ENNReal.ofReal |μ|) with hHdef
  have hHH : ∀ k, ∀ s ∈ Ioc (0 : ℝ) 1, H0 lam k s ≤ H k s := fun k s hs => by
    have h := H0_le_Hsum hlam k hs
    rwa [hε] at h
  have hC8 := (lemma_12_5 hlam (famMeas_Hsum _) hHH).1
  have hE := (lemma_12_2_a (ENNReal.ofReal |μ|)).1
  have hs1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have e0 : ENNReal.ofReal lam * eexp (-lam) 1 * Esum (ENNReal.ofReal |μ|) 0 1
      = eF lam 1 + econv (eF lam) (remU lam H 0) 1 := by
    rw [hE 0 ⟨0, rfl⟩ 1 hs1]
    simpa using hC8 0 1 hs1
  have e2 : ENNReal.ofReal lam * eexp (-lam) 1 * Esum (ENNReal.ofReal |μ|) 2 1
      = econv (eF lam) (remU lam H 2) 1 := by
    rw [hE 2 even_two 1 hs1]
    simpa using hC8 2 1 hs1
  have hc : 0 < lam * Real.exp (-lam * 1) := mul_pos hlam (Real.exp_pos _)
  have hf1 : 0 ≤ fF lam 1 := fF_nonneg hlam.le zero_le_one
  have hL0 : ENNReal.ofReal lam * eexp (-lam) 1 * Esum (ENNReal.ofReal |μ|) 0 1 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (eexp_ne_top _ _)) h0
  have hX0 : econv (eF lam) (remU lam H 0) 1 ≠ ∞ := (ENNReal.add_ne_top.mp (e0 ▸ hL0)).2
  have r0 : lam * Real.exp (-lam * 1) * (Esum (ENNReal.ofReal |μ|) 0 1).toReal
      = fF lam 1 + (econv (eF lam) (remU lam H 0) 1).toReal := by
    have h := congrArg ENNReal.toReal e0
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, eexp,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, eF,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hX0, ENNReal.toReal_ofReal hf1] at h
  have r2 : lam * Real.exp (-lam * 1) * (Esum (ENNReal.ofReal |μ|) 2 1).toReal
      = (econv (eF lam) (remU lam H 2) 1).toReal := by
    have h := congrArg ENNReal.toReal e2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, eexp,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  have hX2 : (econv (eF lam) (remU lam H 2) 1).toReal ≤ fF lam 1 * m := by
    have hle : econv (eF lam) (remU lam H 2) 1 ≤ ENNReal.ofReal (fF lam 1 * m) :=
      calc econv (eF lam) (remU lam H 2) 1
          ≤ eF lam 1 * ∫⁻ t in Ioc (0 : ℝ) 1, remU lam H 2 t := econv_eF_le hlam.le _
        _ ≤ eF lam 1 * ENNReal.ofReal m := mul_le_mul' le_rfl hU
        _ = ENNReal.ofReal (fF lam 1 * m) := by rw [eF, ENNReal.ofReal_mul hf1]
    calc (econv (eF lam) (remU lam H 2) 1).toReal
        ≤ (ENNReal.ofReal (fF lam 1 * m)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = fF lam 1 * m := ENNReal.toReal_ofReal (mul_nonneg hf1 hm)
  have hX0nn := ENNReal.toReal_nonneg (a := econv (eF lam) (remU lam H 0) 1)
  rw [hGB, sinh_div_eq hlam, ← mul_div_assoc, div_le_iff₀ hc]
  nlinarith

/-! ## Theorem 3 -/

/-- **Theorem 3, the bounds (1.17).** The series (1.16) for `G_B` converges for every real `μ`;
`G_B(μ) ≥ 2π` for `μ ≥ 0`; `G_B(μ) ≥ κ₀ · 2π · sinh λ/λ` with `λ = |μ|/√8` for `μ < 0`; and
consequently `G_B(μ) > 0` for every real `μ`. The asymptotic formula of Theorem 3 (which rests on
Theorems 1 and 4) is not part of this statement. -/
theorem theorem_3_bounds :
    (∀ μ : ℝ, GSummable (TrigPoly.cos 2) (TrigPoly.cos 1) μ) ∧
    (∀ μ : ℝ, 0 ≤ μ → 2 * π ≤ GB μ) ∧
    (∀ μ : ℝ, μ < 0 →
      Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8)) ≤ GB μ) ∧
    (∀ μ : ℝ, 0 < GB μ) := by
  have hp : ∀ k, 0 ≤ (TrigPoly.cos 1).coeff k := fun k => by
    simp only [TrigPoly.cos]
    split_ifs <;> norm_num
  have hnonneg : ∀ μ : ℝ, 0 ≤ μ → 2 * π ≤ GB μ := by
    intro μ hμ
    have h := Gfun_ge (TrigPoly.cos 2) (TrigPoly.cos 1) (μ := μ)
      (fun n => mul_nonneg hμ (cos_two_coeff_nonneg n)) hp (GB_summable μ)
    have hc1 : (TrigPoly.cos 1).coeff 1 = 1 / 2 := by simp [TrigPoly.cos]
    rw [hc1] at h
    unfold GB
    linarith
  have hneg : ∀ μ : ℝ, μ < 0 →
      Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8)) ≤ GB μ := by
    intro μ hμ
    have hlam : 0 < |μ| / √8 := div_pos (abs_pos.mpr hμ.ne) (by positivity)
    have hU := (prop_12_9 certHyp hlam).2.2.2.2
    rw [lintegral_cUb_one, two_sqrt_two_mul_div_sqrt_eight] at hU
    have h := lemma_12_6 hμ (by norm_num [Certificate.kappa0]) hU
    rw [sub_sub_cancel, le_div_iff₀ (by positivity)] at h
    linarith [show Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8))
      = Certificate.kappa0 * (Real.sinh (|μ| / √8) / (|μ| / √8)) * (2 * π) by ring]
  refine ⟨GB_summable, hnonneg, hneg, fun μ => ?_⟩
  rcases le_or_gt 0 μ with hμ | hμ
  · linarith [hnonneg μ hμ, Real.pi_pos]
  · have hlam : 0 < |μ| / √8 := div_pos (abs_pos.mpr hμ.ne) (by positivity)
    have hsinh : 0 < Real.sinh (|μ| / √8) := by
      rw [Real.sinh_eq]
      have := Real.exp_lt_exp.mpr (show -(|μ| / √8) < |μ| / √8 by linarith)
      linarith
    have hs : 0 < Real.sinh (|μ| / √8) / (|μ| / √8) := div_pos hsinh hlam
    have hk : (0 : ℝ) < Certificate.kappa0 := by norm_num [Certificate.kappa0]
    have hpos : 0 < Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8)) :=
      mul_pos (mul_pos hk (by positivity)) hs
    linarith [hneg μ hμ]

end Separatrix.Borel
