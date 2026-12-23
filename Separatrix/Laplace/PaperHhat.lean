module

public import Separatrix.Borel.Lemma122
public import Separatrix.Laplace.PositivityN
public import Separatrix.Laplace.SeriesE
public import Separatrix.Laplace.Theorem4

/-!
# The functions `Ĥ` of Section 12.1 and Lemma 12.1 in the domain `Ω₂`

Section 12.1 of the paper introduces the series `Ĥ = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^{*ℓ}/ℓ` (formula (12.2))
and claims that its coefficients `Ĥ^{[n]}_{(j)}` belong to the class `𝔸₂`, are nonnegative on
`[0, 2)` and are `O(s)` at zero. Lemma 12.1 states the identities (12.3). In `Borel/Lemma121Fun` the
functions `Ĥ` are defined and (12.3) is proved on `(0, 1]`, the interval used in Section 12. Here
the functions are defined for all complex `s` and for real `s ∈ [0, 2)`, and all these statements
are proved.

Main results (`M = cos 2θ`, the positive background from which Section 12 builds all functions):

* `Hhat_class`: **the paragraph "The functions `Ĥ`"**: `Ĥ^{[n]}_{(j)} ∈ 𝔸₂`, these functions are
  real and nonnegative on `[0, 2)`, and `Ĥ^{[n]}_{(j)}(s) = O(s)` at zero.
* `lemma_12_1_Omega`: **Lemma 12.1** for all `s ∈ Ω₂ = ℂ ∖ {s ∈ ℝ : |s| ≥ 2}`.
* `lemma_12_1_Ico`: **Lemma 12.1** on `[0, 2)` for the functions of a real variable.

The functions:

* `famPowC`, `famPowR`: the convolution powers of a series `Σ_{j ≥ 1} z^j Σ_n a_{j,n}(s) e^{inθ}`.
* `HhatC`, `HhatR`: `Ĥ^{[n]}_{(j)}` for complex and for real `s`; `sExpHC`, `sExpHR`: the
  coefficients of `s * exp_* Ĥ`.
* `hasSum_HhatC`, `hasSum_sExpHC`, `famPowC_succ_succ_tsum`: the finite sums in these definitions
  are the full sums over `ℓ ≥ 1`, `r ≥ 0` and over all the modes.
* `HhatC_ofReal`, `HhatR_eq_Hhat`, `HhatC_eq_Hhat`: `HhatC = HhatR` on `[0, 2)`, and both are the
  function `Hhat` of `Borel/Lemma121Fun` on `(0, 1]`.
* `HhatC_eq_YpowC`: `Ĥ^{[n]}_{(j)} = 2 Σ_{ℓ=1}^{j} (s^{ℓ-1}/ℓ!) * (Ŷ^{*ℓ})^{[n]}_{(j)}`, the form of
  (1.11).

For every background of period `π`: `classA_HhatC`, `HhatC_isBigO`, `HhatC_nonneg` (if `M̂_n ≥ 0`),
and the first identity `EhatC_eq_sExpHC`. The second identity `sq_mul_HhatC` is for `M = cos 2θ`.

The proof of Lemma 12.1 differs from the paper, where the Laplace transforms of both sides are
compared. Here the identities are known on `(0, 1]`, both sides belong to `𝔸₂`, and `Ω₂` is
connected, so they hold in `Ω₂` by the identity theorem (`ClassA.hh_eqOn_of_eq_Ioc`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set PowerSeries ConvFn

/-! ## Real `s`: the series (12.2) with the functions of Definition 1.1 -/

/-- The convolution powers of a family of functions of a real variable: `famPowR d a r j n` is the
coefficient of `z^j e^{inθ}` of the `r`-th power, `r ≥ 1`, of the series
`Σ_{j ≥ 1} z^j Σ_n a_{j,n}(s) e^{inθ}`. As in Definition 1.1, the modes are even and `|n₁| ≤ j d`;
`Ypow M` is the case `a = Ŷ` (`Ypow_eq_famPowR`). The power `r = 0` is the unit `δ`, which is not a
function; the value is `0` by convention. -/
def famPowR (d : ℕ) (a : ℕ → ℤ → ℝ → ℝ) : ℕ → ℕ → ℤ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, j, n, s => a j n s
  | r + 2, j, n, s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ evens (j * d),
      conv (a j₁ n₁) (famPowR d a (r + 1) (j - j₁) (n - n₁)) s

/-- `(1 * Ŷ)^{[n]}_{(j)}(s)` for real `s`. -/
def oneY (M : TrigPoly) (j : ℕ) (n : ℤ) : ℝ → ℝ := conv (fun _ => 1) (Yhat M j n)

/-- **`Ĥ^{[n]}_{(j)}(s)` for real `s ∈ [0, 2)`**: the coefficient of `z^j e^{inθ}` of the series
`Ĥ = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^{*ℓ}/ℓ` of (12.2). The terms with `ℓ > j` have no order `j`. -/
def HhatR (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℝ) : ℝ :=
  2 * ∑ ℓ ∈ Finset.Icc 1 j, famPowR M.deg (oneY M) ℓ j n s / ℓ

/-- `(s * exp_* Ĥ)^{[n]}_{(j)}(s)` for real `s`, `exp_* Ĥ = Σ_{r ≥ 0} Ĥ^{*r}/r!`. The term `r = 0`
is `s * δ = s`, in the order `0` and the mode `0`; the terms with `r > j` have no order `j`. -/
def sExpHR (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℝ) : ℝ :=
  (if j = 0 ∧ n = 0 then s else 0)
    + ∑ r ∈ Finset.Icc 1 j, conv (fun t => t) (famPowR M.deg (HhatR M) r j n) s / r.factorial

/-- The powers `Ŷ^{*r}` of (1.11) are the case `a = Ŷ` of `famPowR`. -/
theorem Ypow_eq_famPowR (M : TrigPoly) :
    ∀ (r j : ℕ) (n : ℤ), Ypow M r j n = famPowR M.deg (Yhat M) r j n
  | 0, _, _ => by
    funext s
    simp only [Ypow, famPowR]
  | 1, _, _ => by
    funext s
    simp only [Ypow, famPowR]
  | r + 2, j, n => by
    funext s
    simp only [Ypow, famPowR, Ypow_eq_famPowR M (r + 1)]

theorem hh_conv_zero_arg (a b : ℝ → ℝ) : conv a b 0 = 0 := by
  rw [conv, intervalIntegral.integral_same]

theorem famPowR_nonneg {d : ℕ} {a : ℕ → ℤ → ℝ → ℝ}
    (ha : ∀ (j : ℕ) (n : ℤ) {s : ℝ}, 0 ≤ s → 0 ≤ a j n s) :
    ∀ (r j : ℕ) (n : ℤ) {s : ℝ}, 0 ≤ s → 0 ≤ famPowR d a r j n s
  | 0, _, _, _, _ => le_rfl
  | 1, j, n, _, hs => ha j n hs
  | r + 2, j, n, s, hs => by
    rw [famPowR]
    exact Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun n₁ _ =>
      conv_nonneg hs (fun t ht => ha j₁ n₁ ht.1)
        fun t ht => famPowR_nonneg ha (r + 1) _ _ ht.1

/-- `Ĥ^{[n]}_{(j)} ≥ 0` if `M̂_n ≥ 0` for all `n` (real variable). -/
theorem HhatR_nonneg {M : TrigPoly} (hM : ∀ n, 0 ≤ M.coeff n) (j : ℕ) (n : ℤ) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ HhatR M j n s := by
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun ℓ _ => div_nonneg ?_ (Nat.cast_nonneg ℓ))
  exact famPowR_nonneg (fun j n s hs => conv_nonneg hs (fun _ _ => zero_le_one)
    fun t ht => Yhat_nonneg M hM j n ht.1) ℓ j n hs

/-! ## The bridge to the series in the ring `CZ` on `(0, 1]` -/

theorem hh_evens_add {a b : ℕ} {m n : ℤ} (hm : m ∈ evens a) (hn : n ∈ evens b) :
    m + n ∈ evens (a + b) := by
  simp only [evens, Finset.mem_filter, Finset.mem_Icc] at hm hn ⊢
  push_cast
  exact ⟨⟨by linarith [hm.1.1, hn.1.1], by linarith [hm.1.2, hn.1.2]⟩, hm.2.add hn.2⟩

/-- The coefficients of `F` are functions without `δ`-part, the order `0` vanishes, and the modes of
the order `j` are even and at most `j d` in absolute value. -/
structure HhSupp (d : ℕ) (F : CZ) : Prop where
  fst : ∀ j n, ((coeff j F).coeff n).fst = 0
  zero : coeff 0 F = 0
  supp : ∀ j, ∀ n ∉ evens (j * d), (coeff j F).coeff n = 0

theorem HhSupp.supp_le {d : ℕ} {F : CZ} (hF : HhSupp d F) {i j : ℕ} (hi : i ≤ j) {m : ℤ}
    (hm : m ∉ evens (j * d)) : (coeff i F).coeff m = 0 :=
  hF.supp i m fun h => hm (evens_mono (Nat.mul_le_mul_right _ hi) h)

theorem HhSupp.mul {d : ℕ} {F G : CZ} (hF : HhSupp d F) (hG : HhSupp d G) :
    HhSupp d (F * G) := by
  refine ⟨fst_coeff_coeff_mul hF.fst G, ?_, fun j n hn => ?_⟩
  · have h0 := hF.zero
    rw [coeff_zero_eq_constantCoeff_apply] at h0 ⊢
    rw [map_mul, h0, zero_mul]
  · rw [coeff_coeff_mul F G j n (evens (j * d)) fun i hi m hm => hF.supp_le hi hm]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun m _ => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases h1 : m ∈ evens (p.1 * d)
    · by_cases h2 : n - m ∈ evens (p.2 * d)
      · refine absurd ?_ hn
        have h3 := hh_evens_add h1 h2
        rwa [add_sub_cancel, ← add_mul, hp'] at h3
      · rw [hG.supp _ _ h2, mul_zero]
    · rw [hF.supp _ _ h1, zero_mul]

theorem HhSupp.pow_succ {d : ℕ} {F : CZ} (hF : HhSupp d F) (r : ℕ) :
    HhSupp d (F ^ (r + 1)) := by
  induction r with
  | zero => rwa [zero_add, pow_one]
  | succ r ih =>
    rw [_root_.pow_succ]
    exact ih.mul hF

theorem HhSupp.of_coeff {d : ℕ} {F : CZ} {ι : Type*} (S : ℕ → Finset ι) (c : ι → ℝ)
    (G : ι → CZ) (hG : ∀ i, HhSupp d (G i))
    (hF : ∀ j, coeff j F = ∑ i ∈ S j, c i • coeff j (G i)) : HhSupp d F := by
  refine ⟨fun j n => ?_, ?_, fun j n hn => ?_⟩
  · rw [hF, coeff_sum_smul, fst_finset_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Unitization.fst_smul, (hG i).fst, smul_zero]
  · rw [hF]
    exact Finset.sum_eq_zero fun i _ => by rw [(hG i).zero, smul_zero]
  · rw [hF, coeff_sum_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [(hG i).supp j n hn, smul_zero]

/-- **The powers in `CZ` are the convolution powers**: if on `(0, 1]` the coefficients of `F` are
the functions `a_{j,n}` (for even `n`), then the coefficients of `F^{r+1}` are the functions
`famPowR d a (r + 1) j n`. -/
theorem HhSupp.pow_apply {d : ℕ} {F : CZ} (hF : HhSupp d F) {a : ℕ → ℤ → ℝ → ℝ}
    (ha : ∀ (j : ℕ) (n : ℤ), Even n → ∀ s ∈ Ioc (0 : ℝ) 1, ((coeff j F).coeff n).snd s = a j n s) :
    ∀ (r j : ℕ) (n : ℤ), Even n → ∀ s ∈ Ioc (0 : ℝ) 1,
      ((coeff j (F ^ (r + 1))).coeff n).snd s = famPowR d a (r + 1) j n s
  | 0, j, n, hn, s, hs => by
    rw [zero_add, pow_one]
    exact ha j n hn s hs
  | r + 1, j, n, hn, s, hs => by
    classical
    have hP := hF.pow_succ r
    rw [pow_succ', coeff_coeff_mul F (F ^ (r + 1)) j n (evens (j * d))
        fun i hi m hm => hF.supp_le hi hm,
      snd_finset_sum, ConvFn.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        (∑ m ∈ evens (j * d), (coeff x F).coeff m * (coeff y (F ^ (r + 1))).coeff (n - m)).snd s)]
    simp only [famPowR]
    rw [← Finset.sum_subset (s₁ := Finset.Ioo 0 j) (s₂ := Finset.range j.succ)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hk; omega))
      (fun k hk hk' => ?_)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [snd_finset_sum, ConvFn.sum_apply]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hme : Even m := (Finset.mem_filter.mp hm).2
      rw [snd_mul_of_fst_eq_zero (hF.fst _ _) (hP.fst _ _)]
      exact mul_apply_eq_conv (fun t ht => ha k m hme t ht)
        (fun t ht => HhSupp.pow_apply hF ha r (j - k) (n - m) (hn.sub hme) t ht) hs
    · have hk0 : k = 0 ∨ k = j := by
        have h1 := Finset.mem_range.mp hk
        have h2 : ¬(0 < k ∧ k < j) := fun h => hk' (Finset.mem_Ioo.mpr h)
        omega
      rw [snd_finset_sum, ConvFn.sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases hk0 with rfl | rfl
      · rw [hF.zero]
        simp
      · rw [Nat.sub_self, hP.zero]
        simp

theorem hhSupp_aZ (M : TrigPoly) : HhSupp M.deg (aZ M) := by
  have hc : ∀ j n, (coeff j (aZ M)).coeff n = ((powF 0 * YF M j n : ConvFn) : CU) := fun j n => by
    rw [aZ, e0Z_eq, coeff_coeff_ιZ_mul, coeff_coeff_YZ, Unitization.inr_mul]
  refine ⟨fun j n => by rw [hc, Unitization.fst_inr], ?_, fun j n hn => ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_aZ]
  · rw [hc, YF_eq_zero_of_notMem M j hn, mul_zero, Unitization.inr_zero]

theorem hhSupp_HZ (M : TrigPoly) : HhSupp M.deg (HZ M) :=
  HhSupp.of_coeff (fun j => Finset.range j) (fun ℓ : ℕ => 2 / ((ℓ : ℝ) + 1))
    (fun ℓ => aZ M ^ (ℓ + 1)) (hhSupp_aZ M).pow_succ (coeff_HZ M)

/-- On `(0, 1]` the coefficients of `aZ M` are the functions `1 * Ŷ`. -/
theorem hh_aZ_apply (M : TrigPoly) (j : ℕ) (n : ℤ) (hn : Even n) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
    ((coeff j (aZ M)).coeff n).snd s = oneY M j n s := by
  rw [aZ, e0Z_eq, coeff_coeff_ιZ_mul, coeff_coeff_YZ, ← Unitization.inr_mul, Unitization.snd_inr]
  exact mul_apply_eq_conv (fun t ht => by rw [powF_apply_of_mem 0 ht, pow_zero])
    (fun t ht => YF_apply M j hn ht) hs

theorem hh_sum_Icc_one_eq (j : ℕ) (f : ℕ → ℝ) :
    ∑ ℓ ∈ Finset.Icc 1 j, f ℓ = ∑ ℓ ∈ Finset.range j, f (ℓ + 1) := by
  have h : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [add_comm]

/-- **On `(0, 1]` the function `HhatR` is the function `Hhat`** of `Lemma121Fun` (the coefficient of
the series `HZ` in the ring `CZ`), for even `n`. -/
theorem HhatR_eq_Hhat (M : TrigPoly) (j : ℕ) (n : ℤ) (hn : Even n) (s : ℝ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : HhatR M j n s = Hhat M j n s := by
  rw [Hhat, coeff_HZ, coeff_sum_smul, snd_finset_sum, ConvFn.sum_apply, HhatR, hh_sum_Icc_one_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Unitization.snd_smul, coe_smul, Pi.smul_apply, smul_eq_mul,
    (hhSupp_aZ M).pow_apply (hh_aZ_apply M) ℓ j n hn s hs]
  push_cast
  ring

/-- **The first identity (12.3) on `(0, 1]`** with the powers `Ĥ^{*r}` written as convolutions. -/
theorem Ehat_eq_sExpHR (M : TrigPoly) (j : ℕ) {n : ℤ} (hn : Even n) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : Ehat M j n s = sExpHR M j n s := by
  have hH := hhSupp_HZ M
  rw [← EZ_apply M j hn hs, coeff_EZ_HZ, coeff_sum_smul, snd_finset_sum, ConvFn.sum_apply,
    Finset.sum_range_succ', add_comm, sExpHR, hh_sum_Icc_one_eq]
  congr 1
  · rw [pow_zero, mul_one, e1Z, coeff_coeff_ιZ]
    split_ifs
    · rw [Unitization.snd_smul, Unitization.snd_inr, coe_smul, Pi.smul_apply,
        powF_apply_of_mem 1 hs]
      simp
    · simp
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Unitization.snd_smul, coe_smul, Pi.smul_apply, smul_eq_mul, e1Z, coeff_coeff_ιZ_mul,
      snd_mul_of_fst_eq_zero (Unitization.fst_inr ℝ (powF 1)) ((hH.pow_succ r).fst j n),
      Unitization.snd_inr, mul_apply_eq_conv (φ := fun t => t)
        (ψ := famPowR M.deg (HhatR M) (r + 1) j n)
        (fun t ht => by rw [powF_apply_of_mem 1 ht, pow_one])
        (fun t ht => hH.pow_apply (fun j n hn s hs => (HhatR_eq_Hhat M j n hn s hs).symm)
          r j n hn t ht) hs]
    ring

/-! ## `Ĥ` through the powers of `Ŷ` -/

/-- `1^{*(r+1)} = s^r/r!` (the Beta integral). -/
theorem hh_e0Z_pow_succ (r : ℕ) : e0Z ^ (r + 1) = ((1 : ℝ) / r.factorial) • ιZ (powF r) := by
  induction r with
  | zero => simp [e0Z_eq]
  | succ r ih =>
    rw [_root_.pow_succ, ih, smul_mul_assoc, e0Z_eq, ← ιZ_mul, powF_mul_powF, ιZ_smul, smul_smul]
    congr 1
    simp only [Poly.beta, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    push_cast
    have h1 : (r.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- On `(0, 1]`: `((1 * Ŷ)^{*(ℓ+1)})^{[n]}_{(j)} = (s^ℓ/ℓ!) * (Ŷ^{*(ℓ+1)})^{[n]}_{(j)}`. -/
theorem famPowR_oneY_eq (M : TrigPoly) (ℓ j : ℕ) (n : ℤ) (hn : Even n) (s : ℝ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : famPowR M.deg (oneY M) (ℓ + 1) j n s
      = 1 / (ℓ.factorial : ℝ) * conv (fun t => t ^ ℓ) (Ypow M (ℓ + 1) j n) s := by
  rw [← (hhSupp_aZ M).pow_apply (hh_aZ_apply M) ℓ j n hn s hs, aZ, mul_pow, hh_e0Z_pow_succ,
    smul_mul_assoc, coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    Unitization.snd_smul, coe_smul, Pi.smul_apply, smul_eq_mul, coeff_coeff_ιZ_mul,
    snd_mul_of_fst_eq_zero (Unitization.fst_inr ℝ (powF ℓ)) (fst_coeff_coeff_YZ_pow M ℓ j n),
    Unitization.snd_inr, mul_apply_eq_conv (φ := fun t => t ^ ℓ) (ψ := Ypow M (ℓ + 1) j n)
      (fun t ht => powF_apply_of_mem ℓ ht) (fun t ht => YZ_pow_apply M ℓ j hn ht) hs]

/-- **On `(0, 1]`: `Ĥ^{[n]}_{(j)} = 2 Σ_{ℓ=1}^{j} (s^{ℓ-1}/ℓ!) * (Ŷ^{*ℓ})^{[n]}_{(j)}`.** -/
theorem HhatR_eq_Ypow (M : TrigPoly) (j : ℕ) (n : ℤ) (hn : Even n) (s : ℝ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : HhatR M j n s
      = 2 * ∑ ℓ ∈ Finset.Icc 1 j,
        conv (fun t => t ^ (ℓ - 1) / (ℓ.factorial : ℝ)) (Ypow M ℓ j n) s := by
  rw [HhatR, hh_sum_Icc_one_eq, hh_sum_Icc_one_eq]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [famPowR_oneY_eq M ℓ j n hn s hs, Nat.add_sub_cancel, conv, conv, Nat.factorial_succ,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h2 ⊢
  field_simp

theorem hh_Ehat_zero_arg (M : TrigPoly) (j : ℕ) (n : ℤ) : Ehat M j n 0 = 0 := by
  rw [Ehat]
  split_ifs
  · rfl
  · rfl
  · exact Finset.sum_eq_zero fun r _ => hh_conv_zero_arg _ _

end Separatrix.Borel

namespace Separatrix.Laplace

open Complex Set Filter Topology Separatrix.Borel
open scoped Real

/-! ## Complex `s`: convolution powers of families of functions -/

/-- The convolution powers of a family of functions of a complex variable: `famPowC d a r j n` is
the coefficient of `z^j e^{inθ}` of the `r`-th power, `r ≥ 1`, of the series
`Σ_{j ≥ 1} z^j Σ_n a_{j,n}(s) e^{inθ}`. The first index runs over `|n₁| ≤ j d`; no term of the
product is lost (`famPowC_succ_succ_tsum`). `YpowC M` is the case `a = Ŷ` (`YpowC_eq_famPowC`). The
power `r = 0` is the unit `δ`, which is not a function; the value is `0` by convention. -/
def famPowC (d : ℕ) (a : ℕ → ℤ → ℂ → ℂ) : ℕ → ℕ → ℤ → ℂ → ℂ
  | 0, _, _, _ => 0
  | 1, j, n, s => a j n s
  | r + 2, j, n, s => ∑ j₁ ∈ Finset.Ioo 0 j, ∑ n₁ ∈ ints (j * d),
      convA (a j₁ n₁) (famPowC d a (r + 1) (j - j₁) (n - n₁)) s

/-- `(1 * Ŷ)^{[n]}_{(j)}(s)` for complex `s`. -/
def oneYC (M : TrigPoly) (j : ℕ) (n : ℤ) : ℂ → ℂ := convA (fun _ => 1) (YC M j n)

/-- **`Ĥ^{[n]}_{(j)}(s)` for complex `s`**: the coefficient of `z^j e^{inθ}` of the series
`Ĥ = 2 Σ_{ℓ ≥ 1} (1 * Ŷ)^{*ℓ}/ℓ` of (12.2). The terms with `ℓ > j` have no order `j`
(`hasSum_HhatC`). -/
def HhatC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  2 * ∑ ℓ ∈ Finset.Icc 1 j, famPowC M.deg (oneYC M) ℓ j n s / ℓ

/-- `(s * exp_* Ĥ)^{[n]}_{(j)}(s)` for complex `s`, `exp_* Ĥ = Σ_{r ≥ 0} Ĥ^{*r}/r!`. The term
`r = 0` is `s * δ = s`, in the order `0` and the mode `0`; the terms with `r > j` have no order `j`
(`hasSum_sExpHC`). -/
def sExpHC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) : ℂ :=
  (if j = 0 ∧ n = 0 then s else 0)
    + ∑ r ∈ Finset.Icc 1 j, convA (fun t => t) (famPowC M.deg (HhatC M) r j n) s / r.factorial

/-- The powers `Ŷ^{*r}` for complex `s` are the case `a = Ŷ` of `famPowC`. -/
theorem YpowC_eq_famPowC (M : TrigPoly) :
    ∀ (r j : ℕ) (n : ℤ), YpowC M r j n = famPowC M.deg (YC M) r j n
  | 0, _, _ => by
    funext s
    simp only [YpowC, famPowC]
  | 1, _, _ => by
    funext s
    simp only [YpowC, famPowC]
  | r + 2, j, n => by
    funext s
    simp only [YpowC, famPowC, YpowC_eq_famPowC M (r + 1)]

theorem hh_convA_zero_arg (f g : ℂ → ℂ) : convA f g 0 = 0 := by
  rw [convA, zero_mul]

theorem hh_convA_zero_fun_left (g : ℂ → ℂ) : convA (fun _ => 0) g = fun _ => 0 := by
  funext s
  simp [convA]

theorem hh_convA_zero_fun_right (f : ℂ → ℂ) : convA f (fun _ => 0) = fun _ => 0 := by
  funext s
  simp [convA]

/-- For real `x ∈ [0, 2)` the convolution of the class is the convolution of Definition 1.1. -/
theorem hh_convA_ofReal_eq {F G : ℂ → ℂ} {f g : ℝ → ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hF : ∀ t : ℝ, 0 < t → t < 2 → F t = (f t : ℂ))
    (hG : ∀ t : ℝ, 0 < t → t < 2 → G t = (g t : ℂ)) : convA F G x = (conv f g x : ℂ) := by
  rw [convA_ofReal, conv, ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le hx0, intervalIntegral.integral_of_le hx0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 : F t = (f t : ℂ) := hF t ht.1 (by linarith [ht.2])
  have h2 : G ((x : ℂ) - t) = (g (x - t) : ℂ) := by
    rw [show ((x : ℂ) - t) = ((x - t : ℝ) : ℂ) by push_cast; ring]
    exact hG (x - t) (by linarith [ht.2]) (by linarith [ht.1])
  rw [h1, h2, ofReal_mul]

section Powers

variable {d : ℕ} {a : ℕ → ℤ → ℂ → ℂ}

theorem classA_famPowC (ha : ∀ j n, ClassA 2 (a j n)) :
    ∀ (r j : ℕ) (n : ℤ), ClassA 2 (famPowC d a r j n)
  | 0, _, _ => ClassA.zero
  | 1, j, n => ha j n
  | r + 2, _, _ => ClassA.sum _ fun j₁ _ => ClassA.sum _ fun n₁ _ =>
      (ha j₁ n₁).convA two_pos (classA_famPowC ha (r + 1) _ _)

theorem famPowC_zero_arg (ha : ∀ j n, a j n 0 = 0) :
    ∀ (r j : ℕ) (n : ℤ), famPowC d a r j n 0 = 0
  | 0, _, _ => rfl
  | 1, j, n => ha j n
  | r + 2, j, n => by
    rw [famPowC]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => hh_convA_zero_arg _ _

theorem famPowC_eq_zero_of_not_even (ha : ∀ j n, ¬Even n → a j n = fun _ => 0) :
    ∀ (r j : ℕ) (n : ℤ), ¬Even n → famPowC d a r j n = fun _ => 0
  | 0, _, _, _ => rfl
  | 1, j, n, hn => ha j n hn
  | r + 2, j, n, hn => by
    funext s
    rw [famPowC]
    refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun n₁ _ => ?_
    by_cases h1 : Even n₁
    · rw [famPowC_eq_zero_of_not_even ha (r + 1) _ (n - n₁)
        fun h => hn (by simpa using h1.add h), hh_convA_zero_fun_right]
    · rw [ha j₁ n₁ h1, hh_convA_zero_fun_left]

/-- The `r`-th power has no orders below `r`. -/
theorem famPowC_eq_zero_of_lt (h0 : ∀ n, a 0 n = fun _ => 0) :
    ∀ (r j : ℕ) (n : ℤ), j < r → famPowC d a r j n = fun _ => 0
  | 0, _, _, _ => rfl
  | 1, j, n, hj => by
    obtain rfl : j = 0 := by omega
    exact h0 n
  | r + 2, j, n, hj => by
    funext s
    rw [famPowC]
    refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun n₁ _ => ?_
    have hj₁' := Finset.mem_Ioo.mp hj₁
    rw [famPowC_eq_zero_of_lt h0 (r + 1) (j - j₁) (n - n₁) (by omega), hh_convA_zero_fun_right]

theorem hh_lt_abs_of_notMem_ints {B : ℕ} {n : ℤ} (hn : n ∉ ints B) : (B : ℤ) < |n| :=
  not_le.mp fun h => hn (mem_ints_iff.mpr h)

/-- **The product of the powers is the full product**: the restriction `|n₁| ≤ j d` in the
definition of `famPowC` omits only zero terms,
`(a * b)_{j,n} = Σ_{j₁ + j₂ = j} Σ_{n₁ + n₂ = n} a_{j₁,n₁} * b_{j₂,n₂}` with all integers `n₁`. -/
theorem famPowC_succ_succ_tsum
    (ha : ∀ (j : ℕ) (n : ℤ), ((j * d : ℕ) : ℤ) < |n| → a j n = fun _ => 0) (r j : ℕ) (n : ℤ)
    (s : ℂ) : famPowC d a (r + 2) j n s = ∑ j₁ ∈ Finset.Ioo 0 j, ∑' n₁ : ℤ,
      convA (a j₁ n₁) (famPowC d a (r + 1) (j - j₁) (n - n₁)) s := by
  rw [famPowC]
  refine Finset.sum_congr rfl fun j₁ hj₁ => (tsum_eq_sum fun n₁ hn₁ => ?_).symm
  have h1 : j₁ * d ≤ j * d := Nat.mul_le_mul_right _ (Finset.mem_Ioo.mp hj₁).2.le
  have h2 := hh_lt_abs_of_notMem_ints hn₁
  rw [ha j₁ n₁ (lt_of_le_of_lt (by exact_mod_cast h1) h2), hh_convA_zero_fun_left]

theorem famPowC_eq_zero_of_deg
    (ha : ∀ (j : ℕ) (n : ℤ), ((j * d : ℕ) : ℤ) < |n| → a j n = fun _ => 0) :
    ∀ (r j : ℕ) (n : ℤ), ((j * d : ℕ) : ℤ) < |n| → famPowC d a r j n = fun _ => 0
  | 0, _, _, _ => rfl
  | 1, j, n, hn => ha j n hn
  | r + 2, j, n, hn => by
    funext s
    rw [famPowC]
    refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun n₁ _ => ?_
    have hj₁' := Finset.mem_Ioo.mp hj₁
    by_cases h1 : ((j₁ * d : ℕ) : ℤ) < |n₁|
    · rw [ha j₁ n₁ h1, hh_convA_zero_fun_left]
    · have h2 : (((j - j₁) * d : ℕ) : ℤ) < |n - n₁| := by
        have hs : (((j - j₁) * d : ℕ) : ℤ) = ((j * d : ℕ) : ℤ) - ((j₁ * d : ℕ) : ℤ) := by
          rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right _ hj₁'.2.le)]
        have h3 : |n| ≤ |n₁| + |n - n₁| := by
          calc |n| = |n₁ + (n - n₁)| := by rw [add_sub_cancel]
            _ ≤ |n₁| + |n - n₁| := abs_add_le _ _
        rw [not_lt] at h1
        linarith
      rw [famPowC_eq_zero_of_deg ha (r + 1) _ _ h2, hh_convA_zero_fun_right]

/-- **The complex powers extend the real ones** from `[0, 2)`. -/
theorem famPowC_ofReal {b : ℕ → ℤ → ℝ → ℝ} (hodd : ∀ j n, ¬Even n → a j n = fun _ => 0)
    (h : ∀ (j : ℕ) (n : ℤ) (x : ℝ), 0 ≤ x → x < 2 → a j n x = (b j n x : ℂ)) :
    ∀ (r j : ℕ) (n : ℤ) (x : ℝ), 0 ≤ x → x < 2 →
      famPowC d a r j n x = (famPowR d b r j n x : ℂ)
  | 0, _, _, _, _, _ => by simp only [famPowC, famPowR, ofReal_zero]
  | 1, j, n, x, h0, h2 => h j n x h0 h2
  | r + 2, j, n, x, h0, h2 => by
    rw [famPowC, famPowR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Complex.ofReal_sum, sum_ints_eq_evens _ fun n₁ hn₁ => by
      rw [hodd j₁ n₁ hn₁, hh_convA_zero_fun_left]]
    exact Finset.sum_congr rfl fun n₁ _ => hh_convA_ofReal_eq h0 h2
      (fun t ht0 ht2 => h j₁ n₁ t ht0.le ht2)
      fun t ht0 ht2 => famPowC_ofReal hodd h (r + 1) _ _ t ht0.le ht2

end Powers

/-! ## The functions `1 * Ŷ` -/

section OneY

variable {M : TrigPoly}

theorem classA_oneYC (hM : M.Gap) (j : ℕ) (n : ℤ) : ClassA 2 (oneYC M j n) :=
  (ClassA.const 1).convA two_pos (classA_YC' M hM j n)

theorem oneYC_zero_arg (M : TrigPoly) (j : ℕ) (n : ℤ) : oneYC M j n 0 = 0 := hh_convA_zero_arg _ _

theorem oneYC_eq_zero_of_not_even (hM : M.PeriodPi) (j : ℕ) (n : ℤ) (hn : ¬Even n) :
    oneYC M j n = fun _ => 0 := by
  rw [oneYC, YC_eq_zero_of_not_even hM j hn, hh_convA_zero_fun_right]

theorem oneYC_zero_ord (M : TrigPoly) (n : ℤ) : oneYC M 0 n = fun _ => 0 := by
  rw [oneYC, YC_zero_ord, hh_convA_zero_fun_right]

theorem oneYC_eq_zero_of_deg (M : TrigPoly) (j : ℕ) (n : ℤ) (hn : ((j * M.deg : ℕ) : ℤ) < |n|) :
    oneYC M j n = fun _ => 0 := by
  have h : YC M j n = fun _ => 0 :=
    funext (YC_QC_eq_zero M j n fun h => absurd (mem_ints_iff.mp h) (not_le.mpr hn)).2
  rw [oneYC, h, hh_convA_zero_fun_right]

theorem oneYC_ofReal (hM : M.PeriodPi) (j : ℕ) (n : ℤ) (x : ℝ) (h0 : 0 ≤ x) (h2 : x < 2) :
    oneYC M j n x = (oneY M j n x : ℂ) :=
  hh_convA_ofReal_eq h0 h2 (fun _ _ _ => ofReal_one.symm)
    fun _ ht0 ht2 => (YC_EhatC_ofReal_all hM j n ht0 ht2).1

end OneY

/-! ## The functions `Ĥ` -/

section Hhat

variable {M : TrigPoly}

/-- **The definition of `HhatC` is formula (12.2)**: the coefficient of `z^j e^{inθ}` of the sum
over all `ℓ ≥ 1`. -/
theorem hasSum_HhatC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) :
    HasSum (fun ℓ : ℕ => 2 * famPowC M.deg (oneYC M) (ℓ + 1) j n s / ((ℓ + 1 : ℕ) : ℂ))
      (HhatC M j n s) := by
  have h : HhatC M j n s = ∑ ℓ ∈ Finset.range j,
      2 * famPowC M.deg (oneYC M) (ℓ + 1) j n s / ((ℓ + 1 : ℕ) : ℂ) := by
    rw [HhatC, Finset.mul_sum, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun ℓ : ℕ =>
      2 * famPowC M.deg (oneYC M) ℓ j n s / (ℓ : ℂ)) 0 j 1]
    exact Finset.sum_congr (by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
      fun ℓ _ => (mul_div_assoc _ _ _).symm
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_
  rw [famPowC_eq_zero_of_lt (oneYC_zero_ord M) (ℓ + 1) j n (by
    rw [Finset.mem_range] at hℓ
    omega), mul_zero, zero_div]

theorem HhatC_zero_arg (M : TrigPoly) (j : ℕ) (n : ℤ) : HhatC M j n 0 = 0 := by
  rw [HhatC, Finset.sum_eq_zero fun ℓ _ => by
    rw [famPowC_zero_arg (oneYC_zero_arg M) ℓ j n, zero_div], mul_zero]

/-- The series (12.2) begins with the order `j = 1`. -/
theorem HhatC_zero_ord (M : TrigPoly) (n : ℤ) : HhatC M 0 n = fun _ => 0 := by
  funext s
  simp [HhatC]

theorem HhatC_eq_zero_of_not_even (hM : M.PeriodPi) (j : ℕ) (n : ℤ) (hn : ¬Even n) :
    HhatC M j n = fun _ => 0 := by
  funext s
  rw [HhatC, Finset.sum_eq_zero fun ℓ _ => by
    rw [famPowC_eq_zero_of_not_even (oneYC_eq_zero_of_not_even hM) ℓ j n hn, zero_div], mul_zero]

theorem HhatC_eq_zero_of_deg (M : TrigPoly) (j : ℕ) (n : ℤ) (hn : ((j * M.deg : ℕ) : ℤ) < |n|) :
    HhatC M j n = fun _ => 0 := by
  funext s
  rw [HhatC, Finset.sum_eq_zero fun ℓ _ => by
    rw [famPowC_eq_zero_of_deg (oneYC_eq_zero_of_deg M) ℓ j n hn, zero_div], mul_zero]

theorem ClassA.hh_div_const {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) (c : ℂ) :
    ClassA N (fun s => f s / c) := by
  have h := hf.const_mul c⁻¹
  have e : (fun s => c⁻¹ * f s) = fun s => f s / c := by
    funext s
    rw [div_eq_inv_mul]
  rwa [e] at h

/-- **`Ĥ^{[n]}_{(j)}` belongs to the class `𝔸₂`**, for every background of period `π` (more
generally, for every background with the frequencies in `Nℤ`, `N ≥ 2`). -/
theorem classA_HhatC (hM : M.Gap) (j : ℕ) (n : ℤ) : ClassA 2 (HhatC M j n) :=
  (ClassA.sum _ fun ℓ _ =>
    (classA_famPowC (classA_oneYC hM) ℓ j n).hh_div_const (ℓ : ℂ)).const_mul 2

/-- **`HhatC` extends `HhatR`** from the interval `[0, 2)`. -/
theorem HhatC_ofReal (hM : M.PeriodPi) (j : ℕ) (n : ℤ) (x : ℝ) (h0 : 0 ≤ x) (h2 : x < 2) :
    HhatC M j n x = (HhatR M j n x : ℂ) := by
  rw [HhatC, HhatR, Complex.ofReal_mul, Complex.ofReal_sum, ofReal_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [famPowC_ofReal (oneYC_eq_zero_of_not_even hM) (oneYC_ofReal hM) ℓ j n x h0 h2,
    Complex.ofReal_div, ofReal_natCast]

/-- **On `(0, 1]` the function `HhatC` is the function `Hhat`** of `Lemma121Fun`. -/
theorem HhatC_eq_Hhat (hM : M.PeriodPi) (j : ℕ) (n : ℤ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HhatC M j n x = (Hhat M j n x : ℂ) := by
  by_cases hn : Even n
  · rw [HhatC_ofReal hM j n x hx.1.le (by linarith [hx.2]), HhatR_eq_Hhat M j n hn x hx]
  · rw [HhatC_eq_zero_of_not_even hM j n hn, Hhat, evenZ_HZ M j n hn]
    simp

/-- **`Ĥ^{[n]}_{(j)}` is real and nonnegative on `[0, 2)`** if `M̂_n ≥ 0` for all `n`. -/
theorem HhatC_nonneg (hM : M.PeriodPi) (hpos : ∀ n, 0 ≤ M.coeff n) (j : ℕ) (n : ℤ) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 2) : (HhatC M j n s).im = 0 ∧ 0 ≤ (HhatC M j n s).re := by
  rw [HhatC_ofReal hM j n s hs.1 hs.2, ofReal_im, ofReal_re]
  exact ⟨rfl, HhatR_nonneg hpos j n hs.1⟩

/-- **`Ĥ^{[n]}_{(j)}(s) = O(s)` at zero.** -/
theorem HhatC_isBigO (hM : M.Gap) (j : ℕ) (n : ℤ) : HhatC M j n =O[𝓝 0] fun s => s := by
  have hd : DifferentiableAt ℂ (HhatC M j n) 0 := (classA_HhatC hM j n).diff.differentiableAt
    ((isOpen_Omega 2).mem_nhds (zero_mem_Omega two_pos))
  have h := hd.isBigO_sub
  simpa only [HhatC_zero_arg, sub_zero] using h

/-- The same for real `s`: `Ĥ^{[n]}_{(j)}(s) = O(s)` as `s → 0`, `s ≥ 0`. -/
theorem HhatR_isBigO (hM : M.PeriodPi) (j : ℕ) (n : ℤ) :
    HhatR M j n =O[𝓝[≥] 0] fun s => s := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≥] 0) (𝓝 0) := by
    have h := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    rwa [ofReal_zero] at h
  have h2 := ((HhatC_isBigO hM.gap j n).comp_tendsto h1).norm_norm
  refine Asymptotics.IsBigO.of_norm_norm (h2.congr' ?_ (Eventually.of_forall fun x => ?_))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (two_pos : (0 : ℝ) < 2))] with x h0 h3
    rw [Function.comp_apply, HhatC_ofReal hM j n x h0 h3, Complex.norm_real]
  · exact Complex.norm_real x

end Hhat

/-! ## The series `s * exp_* Ĥ` -/

section SExp

variable {M : TrigPoly}

/-- **The definition of `sExpHC`**: the coefficient of `z^j e^{inθ}` of the sum over all `r ≥ 0`. -/
theorem hasSum_sExpHC (M : TrigPoly) (j : ℕ) (n : ℤ) (s : ℂ) :
    HasSum (fun r : ℕ => if r = 0 then (if j = 0 ∧ n = 0 then s else 0)
      else convA (fun t => t) (famPowC M.deg (HhatC M) r j n) s / (r.factorial : ℂ))
      (sExpHC M j n s) := by
  have h : sExpHC M j n s = ∑ r ∈ Finset.range (j + 1),
      if r = 0 then (if j = 0 ∧ n = 0 then s else 0)
        else convA (fun t => t) (famPowC M.deg (HhatC M) r j n) s / (r.factorial : ℂ) := by
    rw [Finset.sum_range_succ', add_comm, sExpHC, Finset.range_eq_Ico, Finset.sum_Ico_add'
      (fun r : ℕ => if r = 0 then (if j = 0 ∧ n = 0 then s else 0)
        else convA (fun t => t) (famPowC M.deg (HhatC M) r j n) s / (r.factorial : ℂ)) 0 j 1]
    congr 1
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
      fun r hr => ?_
    have hr0 : r ≠ 0 := by
      have := (Finset.mem_Ico.mp hr).1
      omega
    simp only [hr0, ↓reduceIte]
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun r hr => ?_
  rw [Finset.mem_range, not_lt] at hr
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte]
  rw [famPowC_eq_zero_of_lt (HhatC_zero_ord M) r j n (by omega), hh_convA_zero_fun_right, zero_div]

theorem classA_sExpHC (hM : M.Gap) (j : ℕ) (n : ℤ) : ClassA 2 (sExpHC M j n) := by
  have hid : ClassA 2 (fun s : ℂ => s) := by
    simpa using (ClassA.const (N := 2) 1).mul_id
  refine ClassA.add ?_ (ClassA.sum _ fun r _ => ((hid.convA two_pos
    (classA_famPowC (classA_HhatC hM) r j n)).hh_div_const (r.factorial : ℂ)))
  by_cases h : j = 0 ∧ n = 0
  · simpa only [h, and_self, ↓reduceIte] using hid
  · simpa only [h, ↓reduceIte] using ClassA.zero

theorem sExpHC_eq_zero_of_not_even (hM : M.PeriodPi) (j : ℕ) (n : ℤ) (hn : ¬Even n) :
    sExpHC M j n = fun _ => 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, rfl⟩
  funext s
  rw [sExpHC, Finset.sum_eq_zero fun r _ => by
    rw [famPowC_eq_zero_of_not_even (HhatC_eq_zero_of_not_even hM) r j n hn,
      hh_convA_zero_fun_right, zero_div]]
  simp [hn0]

theorem sExpHC_ofReal (hM : M.PeriodPi) (j : ℕ) (n : ℤ) (x : ℝ) (h0 : 0 ≤ x) (h2 : x < 2) :
    sExpHC M j n x = (sExpHR M j n x : ℂ) := by
  rw [sExpHC, sExpHR, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · split_ifs
    · rfl
    · exact ofReal_zero.symm
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [hh_convA_ofReal_eq h0 h2 (f := fun t => t) (g := famPowR M.deg (HhatR M) r j n)
      (fun _ _ _ => rfl) fun t ht0 ht2 => famPowC_ofReal (HhatC_eq_zero_of_not_even hM)
        (HhatC_ofReal hM) r j n t ht0.le ht2, Complex.ofReal_div, ofReal_natCast]

end SExp

/-! ## The identity theorem in `Ω₂` -/

/-- `Ω_N` is connected: it is star-shaped with respect to `0`. -/
theorem hh_isPreconnected_Omega {N : ℝ} (hN : 0 < N) : IsPreconnected (Omega N) := by
  have h : StarConvex ℝ (0 : ℂ) (Omega N) := starConvex_zero_iff.mpr fun s hs t h0 h1 => by
    rw [Complex.real_smul]
    exact ofReal_mul_mem_Omega hN hs ⟨h0, h1⟩
  exact (h.isPathConnected (zero_mem_Omega hN)).isConnected.isPreconnected

/-- **The identity theorem for the class `𝔸₂`**: two functions of the class that coincide on
`(0, 1]` coincide on `Ω₂`. -/
theorem ClassA.hh_eqOn_of_eq_Ioc {f g : ℂ → ℂ} (hf : ClassA 2 f) (hg : ClassA 2 g)
    (h : ∀ x : ℝ, x ∈ Ioc (0 : ℝ) 1 → f x = g x) : EqOn f g (Omega 2) := by
  have hU := isOpen_Omega 2
  have h2 : ((1 / 2 : ℝ) : ℂ) ∈ Omega 2 := mem_Omega_two_of_real (by norm_num) (by norm_num)
  refine (hf.diff.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hg.diff.analyticOnNhd hU) (hh_isPreconnected_Omega two_pos) h2 ?_
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 / 2)) (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx => fun h => hx (ofReal_injective h))
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))] with x hx
  exact h x ⟨hx.1, hx.2.le⟩

/-! ## The functions `Ê` on `[0, 2)` -/

theorem hh_EhatC_zero_arg (M : TrigPoly) (j : ℕ) (n : ℤ) : EhatC M j n 0 = 0 := by
  rw [EhatC]
  split_ifs
  · rfl
  · rfl
  · exact Finset.sum_eq_zero fun r _ => hh_convA_zero_arg _ _

theorem hh_EhatC_ofReal_Ico {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ) {x : ℝ} (h0 : 0 ≤ x)
    (h2 : x < 2) : EhatC M j n x = (Ehat M j n x : ℂ) := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h, ofReal_zero, hh_EhatC_zero_arg, hh_Ehat_zero_arg, ofReal_zero]
  · exact (YC_EhatC_ofReal_all hM j n h h2).2

theorem hh_EhatC_eq_zero_of_not_even {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ)
    (hn : ¬Even n) : EhatC M j n = fun _ => 0 := by
  have h2 : M.PeriodN 2 := fun k hk => hM k (Int.not_even_iff_odd.mp fun he =>
    hk (by exact_mod_cast he.two_dvd))
  exact EhatC_eq_zero_of_not_dvd h2 j fun h => hn (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-! ## The identities (12.3) in `Ω₂` -/

/-- **The first identity (12.3) in `Ω₂`**, for every background of period `π`, every order `j ≥ 0`
and every integer `n`: `Ê^{[n]}_{(j)} = (s * exp_* Ĥ)^{[n]}_{(j)}`. -/
theorem EhatC_eq_sExpHC {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ) {s : ℂ}
    (hs : s ∈ Omega 2) : EhatC M j n s = sExpHC M j n s := by
  by_cases hn : Even n
  · refine ClassA.hh_eqOn_of_eq_Ioc (classA_EhatC' M hM.gap j n) (classA_sExpHC hM.gap j n)
      (fun x hx => ?_) hs
    have hx2 : x < 2 := by linarith [hx.2]
    rw [hh_EhatC_ofReal_Ico hM j n hx.1.le hx2, sExpHC_ofReal hM j n x hx.1.le hx2,
      Ehat_eq_sExpHR M j hn hx]
  · rw [hh_EhatC_eq_zero_of_not_even hM j n hn, sExpHC_eq_zero_of_not_even hM j n hn]

/-- **The second identity (12.3) in `Ω₂`**, for `M = cos 2θ`, `j ≥ 1` and every integer `n`. -/
theorem sq_mul_HhatC {j : ℕ} (hj : 1 ≤ j) (n : ℤ) {s : ℂ} (hs : s ∈ Omega 2) :
    ((n : ℂ) - s) ^ 2 * HhatC (TrigPoly.cos 2) j n s
      = 2 * EhatC (TrigPoly.cos 2) j n s + EhatC (TrigPoly.cos 2) (j - 1) (n - 2) s
        + EhatC (TrigPoly.cos 2) (j - 1) (n + 2) s := by
  have hM := cos_two_periodPi
  by_cases hn : Even n
  · have hL : ClassA 2 (fun s => ((n : ℂ) - s) ^ 2 * HhatC (TrigPoly.cos 2) j n s) := by
      have h := ((classA_HhatC hM.gap j n).sub_mul (n : ℂ)).sub_mul (n : ℂ)
      have e : (fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * HhatC (TrigPoly.cos 2) j n s))
          = fun s => ((n : ℂ) - s) ^ 2 * HhatC (TrigPoly.cos 2) j n s := by
        funext s
        ring
      rwa [e] at h
    have hE := classA_EhatC' (TrigPoly.cos 2) hM.gap
    have hR : ClassA 2 (fun s => 2 * EhatC (TrigPoly.cos 2) j n s
        + EhatC (TrigPoly.cos 2) (j - 1) (n - 2) s + EhatC (TrigPoly.cos 2) (j - 1) (n + 2) s) :=
      (((hE j n).const_mul 2).add (hE _ _)).add (hE _ _)
    refine hL.hh_eqOn_of_eq_Ioc hR (fun x hx => ?_) hs
    have hx2 : x < 2 := by linarith [hx.2]
    have h := lemma_12_1_b hj hn hx
    change ((n : ℂ) - x) ^ 2 * HhatC (TrigPoly.cos 2) j n x = 2 * EhatC (TrigPoly.cos 2) j n x
      + EhatC (TrigPoly.cos 2) (j - 1) (n - 2) x + EhatC (TrigPoly.cos 2) (j - 1) (n + 2) x
    rw [HhatC_eq_Hhat hM j n hx, hh_EhatC_ofReal_Ico hM _ _ hx.1.le hx2,
      hh_EhatC_ofReal_Ico hM _ _ hx.1.le hx2, hh_EhatC_ofReal_Ico hM _ _ hx.1.le hx2]
    exact_mod_cast h
  · have h1 : ¬Even (n - 2) := fun h => hn (by simpa using h.add even_two)
    have h2 : ¬Even (n + 2) := fun h => hn (by simpa using h.sub even_two)
    rw [HhatC_eq_zero_of_not_even hM j n hn, hh_EhatC_eq_zero_of_not_even hM j n hn,
      hh_EhatC_eq_zero_of_not_even hM _ _ h1, hh_EhatC_eq_zero_of_not_even hM _ _ h2]
    simp

/-- **`Ĥ` through the powers `Ŷ^{*ℓ}`**, in the form of (1.11):
`Ĥ^{[n]}_{(j)} = 2 Σ_{ℓ=1}^{j} (s^{ℓ-1}/ℓ!) * (Ŷ^{*ℓ})^{[n]}_{(j)}` in `Ω₂`. -/
theorem HhatC_eq_YpowC {M : TrigPoly} (hM : M.PeriodPi) (j : ℕ) (n : ℤ) {s : ℂ}
    (hs : s ∈ Omega 2) : HhatC M j n s = 2 * ∑ ℓ ∈ Finset.Icc 1 j,
      convA (fun t => t ^ (ℓ - 1) / (ℓ.factorial : ℂ)) (YpowC M ℓ j n) s := by
  have h2 : M.PeriodN 2 := fun k hk => hM k (Int.not_even_iff_odd.mp fun he =>
    hk (by exact_mod_cast he.two_dvd))
  by_cases hn : Even n
  · have hR : ClassA 2 (fun s => 2 * ∑ ℓ ∈ Finset.Icc 1 j,
        convA (fun t => t ^ (ℓ - 1) / (ℓ.factorial : ℂ)) (YpowC M ℓ j n) s) :=
      (ClassA.sum _ fun ℓ _ => ((ClassA.pow (ℓ - 1)).hh_div_const (ℓ.factorial : ℂ)).convA two_pos
        (classA_YpowC' M hM.gap ℓ j n)).const_mul 2
    refine (classA_HhatC hM.gap j n).hh_eqOn_of_eq_Ioc hR (fun x hx => ?_) hs
    have hx2 : x < 2 := by linarith [hx.2]
    rw [HhatC_ofReal hM j n x hx.1.le hx2, HhatR_eq_Ypow M j n hn x hx, Complex.ofReal_mul,
      Complex.ofReal_sum, ofReal_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => (hh_convA_ofReal_eq hx.1.le hx2 (fun t _ _ => ?_)
      fun t ht0 ht2 => YpowC_ofReal hM ℓ j n hn t ht0 ht2).symm
    push_cast
    rfl
  · have hn2 : ¬(((2 : ℕ) : ℤ) ∣ n) := fun h => hn (even_iff_two_dvd.mpr (by exact_mod_cast h))
    rw [HhatC_eq_zero_of_not_even hM j n hn, Finset.sum_eq_zero fun ℓ _ => by
      rw [YpowC_eq_zero_of_not_dvd h2 ℓ j n hn2, hh_convA_zero_fun_right], mul_zero]

/-! ## The statements of Section 12.1 -/

/-- **The paragraph "The functions `Ĥ`" of Section 12.1**, for `M = cos 2θ`: the functions
`Ĥ^{[n]}_{(j)}` of (12.2) belong to the class `𝔸₂`, are real and nonnegative on `[0, 2)`, and are
`O(s)` at zero. -/
theorem Hhat_class (j : ℕ) (n : ℤ) :
    ClassA 2 (HhatC (TrigPoly.cos 2) j n) ∧
      (∀ s ∈ Ico (0 : ℝ) 2, (HhatC (TrigPoly.cos 2) j n s).im = 0 ∧
        0 ≤ (HhatC (TrigPoly.cos 2) j n s).re) ∧
      HhatC (TrigPoly.cos 2) j n =O[𝓝 0] fun s => s :=
  ⟨classA_HhatC cos_two_periodPi.gap j n,
    fun _ hs => HhatC_nonneg cos_two_periodPi cos_two_coeff_nonneg j n hs,
    HhatC_isBigO cos_two_periodPi.gap j n⟩

/-- **Lemma 12.1**: for `M = cos 2θ`, `j ≥ 1` and all `s ∈ Ω₂ = ℂ ∖ {s ∈ ℝ : |s| ≥ 2}`,
`Ê^{[n]}_{(j)} = (s * exp_* Ĥ)^{[n]}_{(j)}` and
`(n - s)² Ĥ^{[n]}_{(j)} = 2 Ê^{[n]}_{(j)} + Ê^{[n-2]}_{(j-1)} + Ê^{[n+2]}_{(j-1)}` (formula (12.3)).
In the paper `n ∈ 2ℤ`; here `n` is any integer, for odd `n` all the terms vanish. -/
theorem lemma_12_1_Omega {j : ℕ} (hj : 1 ≤ j) (n : ℤ) {s : ℂ} (hs : s ∈ Omega 2) :
    EhatC (TrigPoly.cos 2) j n s = sExpHC (TrigPoly.cos 2) j n s ∧
      ((n : ℂ) - s) ^ 2 * HhatC (TrigPoly.cos 2) j n s
        = 2 * EhatC (TrigPoly.cos 2) j n s + EhatC (TrigPoly.cos 2) (j - 1) (n - 2) s
          + EhatC (TrigPoly.cos 2) (j - 1) (n + 2) s :=
  ⟨EhatC_eq_sExpHC cos_two_periodPi j n hs, sq_mul_HhatC hj n hs⟩

/-- **Lemma 12.1 on the interval `[0, 2)`** for the functions `Ê` of Definition 1.1 (formula (1.11))
and the functions `Ĥ` of (12.2) of a real variable. -/
theorem lemma_12_1_Ico {j : ℕ} (hj : 1 ≤ j) (n : ℤ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 2) :
    Ehat (TrigPoly.cos 2) j n s = sExpHR (TrigPoly.cos 2) j n s ∧
      ((n : ℝ) - s) ^ 2 * HhatR (TrigPoly.cos 2) j n s
        = 2 * Ehat (TrigPoly.cos 2) j n s + Ehat (TrigPoly.cos 2) (j - 1) (n - 2) s
          + Ehat (TrigPoly.cos 2) (j - 1) (n + 2) s := by
  have hM := cos_two_periodPi
  obtain ⟨h1, h2⟩ := lemma_12_1_Omega hj n (mem_Omega_two_of_real hs.1 hs.2)
  rw [hh_EhatC_ofReal_Ico hM _ _ hs.1 hs.2, sExpHC_ofReal hM _ _ _ hs.1 hs.2] at h1
  rw [HhatC_ofReal hM _ _ _ hs.1 hs.2, hh_EhatC_ofReal_Ico hM _ _ hs.1 hs.2,
    hh_EhatC_ofReal_Ico hM _ _ hs.1 hs.2, hh_EhatC_ofReal_Ico hM _ _ hs.1 hs.2] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Separatrix.Laplace
