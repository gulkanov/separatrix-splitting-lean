module

public import Separatrix.Borel.Prop129
public import Separatrix.Certificate.Lemma

/-!
# The certificate satisfies the hypotheses of Proposition 12.9

`Certificate/Lemma.lean` proves Lemma 12.11 and the other hypotheses of Proposition 12.9 for the
polynomials (12.26), (12.28) in real form (`Certificate.prop_12_9_hypotheses`,
`Certificate.lemma_12_11`).
Proposition 12.9 is proved for functions with values in `[0, +∞]` (`prop_12_9`, structure
`P129Hyp`). Here the polynomials are taken with values in `[0, +∞]` (`ENNReal.ofReal`), and the
real conditions are carried over.

* `econv_ofReal_eq`: on `(0, 1]` the convolution of `ofReal a` and `ofReal b` is `ofReal` of the
  real convolution, for continuous `a, b` that are nonnegative on `(0, 1]`.
* `certHyp`: the polynomials satisfy `P129Hyp`.
* `lintegral_cUb_one`: `∫₀¹ Ū₁ = 1 - κ₀`, formula (12.29), for the function with values in
  `[0, +∞]`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-! ## The polynomials (12.26), (12.28) with values in `[0, +∞]` -/

/-- `B̂₁` with values in `[0, +∞]`. -/
def cB1 (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.B1hat t)

/-- `B̂₅` with values in `[0, +∞]`. -/
def cB5 (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.B5hat t)

/-- `d̂` with values in `[0, +∞]`. -/
def cdh (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.dhat t)

/-- `d̂₋` with values in `[0, +∞]`. -/
def cdhm (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.dhatMinus t)

/-- `D̄_i` with values in `[0, +∞]`. -/
def cDb (i : Fin 6) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.Dbar i t)

/-- `N̄_i` with values in `[0, +∞]`. -/
def cNb (i : Fin 6) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.Nbar i t)

/-- `S̄` with values in `[0, +∞]`. -/
def cSb (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Certificate.Sbar t)

/-! ## Nonnegativity on `(0, 1]` -/

theorem cert_nonneg {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    0 ≤ Certificate.B1hat t ∧ 0 ≤ Certificate.B5hat t ∧ 0 ≤ Certificate.dhat t ∧
      0 ≤ Certificate.dhatMinus t ∧ (∀ i, 0 ≤ Certificate.Dbar i t) ∧
      (∀ i, 0 ≤ Certificate.Nbar i t) ∧ 0 ≤ Certificate.Sbar t := by
  obtain ⟨hB1, hB5, hd, hdm, -⟩ := Certificate.majorants t ht
  obtain ⟨-, -, hreg, -, -⟩ := Certificate.regularity
  obtain ⟨hD, hN, hS⟩ := hreg t ht
  have h12 : 0 ≤ 12 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hr : (0 : ℝ) ≤ Certificate.rPlus := by norm_num [Certificate.rPlus]
  refine ⟨le_trans (div_nonneg hr (sq_nonneg _)) hB1, le_trans (div_nonneg hr (sq_nonneg _)) hB5,
    le_trans ?_ hd, hdm, hD, hN, hS⟩
  exact div_nonneg (mul_nonneg (mul_nonneg hr (sq_nonneg t)) h12) (by positivity)

theorem Bhat_nonneg (i : Fin 6) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ Certificate.Bhat i t := by
  obtain ⟨hB1, hB5, -⟩ := cert_nonneg ht
  unfold Certificate.Bhat
  split_ifs
  · exact hB1
  · exact hB5
  · exact le_rfl

theorem Wbar_nonneg (i : Fin 6) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ Certificate.Wbar i t := by
  obtain ⟨-, -, -, -, hD, -, hS⟩ := cert_nonneg ht
  unfold Certificate.Wbar
  refine add_nonneg (add_nonneg (Bhat_nonneg i ht) (hD i)) ?_
  split_ifs
  · exact hS
  · exact le_rfl

theorem Ubar_nonneg (i : Fin 6) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ Certificate.Ubar i t :=
  add_nonneg (Wbar_nonneg i ht) ((cert_nonneg ht).2.2.2.2.2.1 i)

theorem Rbar_nonneg {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ Certificate.Rbar t := by
  obtain ⟨-, -, -, -, hD, hN, -⟩ := cert_nonneg ht
  unfold Certificate.Rbar
  exact add_nonneg (add_nonneg (add_nonneg (hD 1) (hD 5)) (hN 1)) (hN 5)

/-! ## The functions (12.24) -/

theorem BhE_cert (i : Fin 6) (t : ℝ) :
    BhE cB1 cB5 i t = ENNReal.ofReal (Certificate.Bhat i t) := by
  unfold BhE Certificate.Bhat cB1 cB5
  split_ifs <;> simp

theorem WbE_cert (i : Fin 6) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    WbE cB1 cB5 cDb cSb i t = ENNReal.ofReal (Certificate.Wbar i t) := by
  obtain ⟨-, -, -, -, hD, -, hS⟩ := cert_nonneg ht
  unfold WbE Certificate.Wbar
  rw [BhE_cert]
  split_ifs
  · rw [ENNReal.ofReal_add (add_nonneg (Bhat_nonneg i ht) (hD i)) hS,
      ENNReal.ofReal_add (Bhat_nonneg i ht) (hD i)]
    rfl
  · rw [add_zero, add_zero, ENNReal.ofReal_add (Bhat_nonneg i ht) (hD i)]
    rfl

theorem UbE_cert (i : Fin 6) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    UbE cB1 cB5 cDb cNb cSb i t = ENNReal.ofReal (Certificate.Ubar i t) := by
  unfold UbE Certificate.Ubar
  rw [WbE_cert i ht, ENNReal.ofReal_add (Wbar_nonneg i ht) ((cert_nonneg ht).2.2.2.2.2.1 i)]
  rfl

theorem RbE_cert {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    RbE cDb cNb t = ENNReal.ofReal (Certificate.Rbar t) := by
  obtain ⟨-, -, -, -, hD, hN, -⟩ := cert_nonneg ht
  unfold RbE Certificate.Rbar
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (hD 1) (hD 5)) (hN 1)) (hN 5),
    ENNReal.ofReal_add (add_nonneg (hD 1) (hD 5)) (hN 1), ENNReal.ofReal_add (hD 1) (hD 5)]
  rfl

/-! ## Convolutions -/

/-- On `(0, 1]` the convolution of `ofReal a` and `ofReal b` is `ofReal` of the real convolution
`∫₀ˢ a(t) b(s - t) dt`, for continuous `a`, `b` nonnegative on `(0, 1]`. -/
theorem econv_ofReal_eq {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ a t) (hb0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ b t)
    {f g : ℝ → ℝ≥0∞} (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = ENNReal.ofReal (a t))
    (hg : ∀ t ∈ Ioc (0 : ℝ) 1, g t = ENNReal.ofReal (b t)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    econv f g s = ENNReal.ofReal (Certificate.conv a b s) := by
  rw [econv_of_mem _ _ hs]
  have hmem : ∀ t ∈ Ioo (0 : ℝ) s, t ∈ Ioc (0 : ℝ) 1 ∧ s - t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨⟨ht.1, ht.2.le.trans hs.2⟩, ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩⟩
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
    rw [hf t (hmem t ht).1, hg _ (hmem t ht).2, ← ENNReal.ofReal_mul (ha0 t (hmem t ht).1)]]
  have hcont : Continuous fun t => a t * b (s - t) :=
    ha.mul (hb.comp (continuous_const.sub continuous_id))
  have hint : IntegrableOn (fun t => a t * b (s - t)) (Ioo 0 s) :=
    (hcont.integrableOn_Icc (a := 0) (b := s)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo
    fun t ht => by
      simp only [Pi.zero_apply]
      exact mul_nonneg (ha0 t (hmem t ht).1) (hb0 _ (hmem t ht).2))]
  rw [Certificate.conv, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]

/-- The same for `1 * a`. -/
theorem econv_one_ofReal_eq {a : ℝ → ℝ} (ha : Continuous a) (ha0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ a t)
    {g : ℝ → ℝ≥0∞} (hg : ∀ t ∈ Ioc (0 : ℝ) 1, g t = ENNReal.ofReal (a t)) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    econv (fun _ => 1) g s = ENNReal.ofReal (Certificate.one_conv a s) := by
  rw [econv_comm, econv_ofReal_eq ha continuous_const ha0 (fun _ _ => zero_le_one) hg
    (fun _ _ => ENNReal.ofReal_one.symm) hs]
  simp only [Certificate.conv, Certificate.one_conv, mul_one]

theorem conv_nonneg_cert {a b : ℝ → ℝ} (ha0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ a t)
    (hb0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ b t) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ Certificate.conv a b s := by
  rw [Certificate.conv, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg_of_ae_restrict (ae_restrict_of_forall_mem measurableSet_Ioo
    fun t ht => ?_)
  exact mul_nonneg (ha0 t ⟨ht.1, ht.2.le.trans hs.2⟩)
    (hb0 _ ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩)

/-! ## The hypotheses of Proposition 12.9 -/

theorem continuous_Bhat (i : Fin 6) : Continuous (Certificate.Bhat i) :=
  continuous_if_const _ (fun _ => Certificate.continuous_functions.1)
    fun _ => continuous_if_const _ (fun _ => Certificate.continuous_functions.2.1)
      fun _ => continuous_const

theorem continuous_Wbar (i : Fin 6) : Continuous (Certificate.Wbar i) := by
  obtain ⟨-, -, -, -, cD, -, cS⟩ := Certificate.continuous_functions
  exact ((continuous_Bhat i).add (cD i)).add
    (continuous_if_const _ (fun _ => cS) fun _ => continuous_const)

theorem continuous_Ubar (i : Fin 6) : Continuous (Certificate.Ubar i) :=
  (continuous_Wbar i).add (Certificate.continuous_functions.2.2.2.2.2.1 i)

theorem continuous_Rbar : Continuous Certificate.Rbar := by
  obtain ⟨-, -, -, -, cD, cN, -⟩ := Certificate.continuous_functions
  exact (((cD 1).add (cD 5)).add (cN 1)).add (cN 5)

/-- A common bound on `(0, 1]` for the polynomials (12.26) (except `d̂₋`) and (12.28). -/
theorem cert_bdd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s ∈ Ioc (0 : ℝ) 1, cB1 s ≤ C ∧ cB5 s ≤ C ∧
    cdh s ≤ C ∧ (∀ i, cDb i s ≤ C) ∧ (∀ i, cNb i s ≤ C) ∧ cSb s ≤ C := by
  obtain ⟨c1, c5, cd, -, cD, cN, cS⟩ := Certificate.continuous_functions
  set F : ℝ → ℝ := fun t => |Certificate.B1hat t| + |Certificate.B5hat t| + |Certificate.dhat t|
    + ∑ i, |Certificate.Dbar i t| + ∑ i, |Certificate.Nbar i t| + |Certificate.Sbar t| with hF
  have cF : Continuous F := by
    refine ((((c1.abs.add c5.abs).add cd.abs).add ?_).add ?_).add cS.abs
    · exact continuous_finsetSum _ fun i _ => (cD i).abs
    · exact continuous_finsetSum _ fun i _ => (cN i).abs
  obtain ⟨C0, hC0⟩ := Certificate.boundedOn01_of_continuous cF
  refine ⟨ENNReal.ofReal C0, ENNReal.ofReal_ne_top, fun s hs => ?_⟩
  have hFs : F s ≤ C0 := (le_abs_self _).trans (hC0 s hs)
  have hD : ∀ i, |Certificate.Dbar i s| ≤ ∑ j, |Certificate.Dbar j s| := fun i =>
    Finset.single_le_sum (f := fun j => |Certificate.Dbar j s|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hN : ∀ i, |Certificate.Nbar i s| ≤ ∑ j, |Certificate.Nbar j s| := fun i =>
    Finset.single_le_sum (f := fun j => |Certificate.Nbar j s|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h0 := abs_nonneg (Certificate.B1hat s)
  have h1 := abs_nonneg (Certificate.B5hat s)
  have h2 := abs_nonneg (Certificate.dhat s)
  have h3 : 0 ≤ ∑ j, |Certificate.Dbar j s| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h4 : 0 ≤ ∑ j, |Certificate.Nbar j s| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h5 := abs_nonneg (Certificate.Sbar s)
  simp only [hF] at hFs
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_,
    fun i => ENNReal.ofReal_le_ofReal ?_, fun i => ENNReal.ofReal_le_ofReal ?_,
    ENNReal.ofReal_le_ofReal ?_⟩
  · linarith [le_abs_self (Certificate.B1hat s)]
  · linarith [le_abs_self (Certificate.B5hat s)]
  · linarith [le_abs_self (Certificate.dhat s)]
  · linarith [le_abs_self (Certificate.Dbar i s), hD i]
  · linarith [le_abs_self (Certificate.Nbar i s), hN i]
  · linarith [le_abs_self (Certificate.Sbar s)]

/-- **The certificate satisfies the hypotheses of Proposition 12.9**: the polynomials (12.26),
(12.28), taken with values in `[0, +∞]`, satisfy `P129Hyp`. -/
theorem certHyp : P129Hyp cB1 cB5 cdh cdhm cDb cNb cSb := by
  obtain ⟨c1, c5, cd, cdm, cD, cN, cS⟩ := Certificate.continuous_functions
  have hI := Certificate.condI
  have hII := Certificate.condII
  have hK : ∀ i s, 0 ≤ Certificate.K i s := fun i s => div_nonneg zero_le_two (sq_nonneg _)
  have hU2 : ∀ i j : Fin 6, ∀ t ∈ Ioc (0 : ℝ) 1, UbE cB1 cB5 cDb cNb cSb i t
      + UbE cB1 cB5 cDb cNb cSb j t
      = ENNReal.ofReal (Certificate.Ubar i t + Certificate.Ubar j t) := fun i j t ht => by
    rw [UbE_cert i ht, UbE_cert j ht, ENNReal.ofReal_add (Ubar_nonneg i ht) (Ubar_nonneg j ht)]
  refine ⟨ENNReal.measurable_ofReal.comp c1.measurable,
    ENNReal.measurable_ofReal.comp c5.measurable, ENNReal.measurable_ofReal.comp cd.measurable,
    fun i => ENNReal.measurable_ofReal.comp (cD i).measurable,
    fun i => ENNReal.measurable_ofReal.comp (cN i).measurable,
    ENNReal.measurable_ofReal.comp cS.measurable, cert_bdd, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · -- the inequalities (12.23)
    obtain ⟨h1, h5, hd, -, hdm⟩ := Certificate.majorants s hs
    exact ⟨ENNReal.ofReal_le_ofReal h1, ENNReal.ofReal_le_ofReal h5, ENNReal.ofReal_le_ofReal hd,
      ENNReal.ofReal_le_ofReal hdm⟩
  · -- conditions (I)
    obtain ⟨hI1, hI2, hI3⟩ := hI s hs
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · rw [econv_one_ofReal_eq
        (a := fun t => Certificate.Ubar (i - 1) t + Certificate.Ubar (i + 1) t)
        ((continuous_Ubar (i - 1)).add (continuous_Ubar (i + 1)))
        (fun t ht => add_nonneg (Ubar_nonneg _ ht) (Ubar_nonneg _ ht)) (hU2 (i - 1) (i + 1)) hs,
        ← ENNReal.ofReal_mul (mul_nonneg (hK i s) (by norm_num [Certificate.rPlus]))]
      exact ENNReal.ofReal_le_ofReal (hI1 i).le
    · have hc : ∀ h : Fin 6, econv (fun t => sv t * WbE cB1 cB5 cDb cSb h t)
          (UbE cB1 cB5 cDb cNb cSb (i - h)) s
          = ENNReal.ofReal (Certificate.conv (fun t => t * Certificate.Wbar h t)
              (Certificate.Ubar (i - h)) s) := fun h =>
        econv_ofReal_eq (a := fun t => t * Certificate.Wbar h t)
          (continuous_id.mul (continuous_Wbar h)) (continuous_Ubar (i - h))
          (fun t ht => mul_nonneg ht.1.le (Wbar_nonneg h ht)) (fun t ht => Ubar_nonneg _ ht)
          (fun t ht => by rw [sv, WbE_cert h ht, ← ENNReal.ofReal_mul ht.1.le])
          (fun t ht => UbE_cert _ ht) hs
      rw [Finset.sum_congr rfl fun h _ => hc h, ← ENNReal.ofReal_sum_of_nonneg fun h _ =>
        conv_nonneg_cert (fun t ht => mul_nonneg ht.1.le (Wbar_nonneg h ht))
          (fun t ht => Ubar_nonneg _ ht) hs, sv, cNb, ← ENNReal.ofReal_mul hs.1.le]
      exact ENNReal.ofReal_le_ofReal (hI2 i).le
    · rw [econv_one_ofReal_eq (a := fun t => Certificate.dhat t + Certificate.Rbar t)
        (cd.add continuous_Rbar)
        (fun t ht => add_nonneg (cert_nonneg ht).2.2.1 (Rbar_nonneg ht))
        (fun t ht => by rw [cdh, RbE_cert ht,
          ENNReal.ofReal_add (cert_nonneg ht).2.2.1 (Rbar_nonneg ht)]) hs,
        ← ENNReal.ofReal_mul (by norm_num [Certificate.rPlus]), cSb,
        ← ENNReal.ofReal_mul (sq_nonneg s)]
      exact ENNReal.ofReal_le_ofReal hI3.le
  · -- conditions (II)
    obtain ⟨hII1, hII2⟩ := hII s hs
    refine ⟨fun i => ?_, ?_⟩
    · rw [econv_one_ofReal_eq (continuous_Ubar i) (fun t ht => Ubar_nonneg i ht)
        (fun t ht => UbE_cert i ht) hs, hU2 (i - 1) (i + 1) s hs,
        ← ENNReal.ofReal_mul (by norm_num [Certificate.rMinus])]
      exact ENNReal.ofReal_le_ofReal (hII1 i)
    · rw [econv_one_ofReal_eq (continuous_Ubar 0) (fun t ht => Ubar_nonneg 0 ht)
        (fun t ht => UbE_cert 0 ht) hs, cdhm, RbE_cert hs,
        ← ENNReal.ofReal_add (cert_nonneg hs).2.2.2.1 (Rbar_nonneg hs),
        ← ENNReal.ofReal_mul (by norm_num [Certificate.rMinus])]
      exact ENNReal.ofReal_le_ofReal hII2

/-- `∫₀¹ Ū₁ = 1 - κ₀`, formula (12.29), for `Ū₁` with values in `[0, +∞]`. -/
theorem lintegral_cUb_one :
    ∫⁻ s in Ioc (0 : ℝ) 1, UbE cB1 cB5 cDb cNb cSb 1 s
      = ENNReal.ofReal (1 - Certificate.kappa0) := by
  rw [setLIntegral_congr_fun measurableSet_Ioc fun s hs => UbE_cert 1 hs,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_Ubar 1).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
        simp only [Pi.zero_apply]
        exact Ubar_nonneg 1 hs),
    ← intervalIntegral.integral_of_le zero_le_one, Certificate.integral_Ubar_one]
  congr 1
  norm_num [Certificate.kappa0]

end Separatrix.Borel
