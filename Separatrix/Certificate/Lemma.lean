module

public import Separatrix.Certificate.Lists
public import Separatrix.Certificate.Data

/-!
# Lemma 12.11 (certificate)

The statement `lemma_12_11` is Lemma 12.11 of the paper together with the inequalities (12.23)
for the majorants, which the paper derives from the factorizations (12.27). These are the 37
inequalities and the integral listed in Appendix B.

The proof is computational. The kernel computes the 37 polynomials from the definitions and
checks a Bernstein certificate for each of them (`check_*` below, by `decide +kernel`; no
`native_decide`). The theorems of `Separatrix.Poly` turn these checks into the inequalities
between the functions of `Separatrix.Certificate.Defs`.
-/

@[expose] public section

namespace Separatrix.Certificate

open Separatrix.Poly

/-! ## Computations done by the kernel -/

theorem check_M : certM1.check polyM1 false = true ∧ certM5.check polyM5 false = true ∧
    certMd.check polyMd false = true ∧ certMdm.check polyMdm false = true := by
  decide +kernel

theorem check_drop_M : isZero (polyMdFull.take 2) = true ∧ isZero (polyMdmFull.take 2) = true := by
  decide +kernel

theorem check_g : (∀ i : Fin 6, (certgD i).check (lcubic (tabD i)) true = true) ∧
    (∀ i : Fin 6, (certgN i).check (lcubic (tabN i)) true = true) ∧
    certgS.check (lcubic tabS) true = true := by
  decide +kernel

theorem check_QD : ∀ i : Fin 6, isZero ((polyQDFull i).take (pexp i)) = true ∧
    (certQD i).check (polyQD i) true = true := by
  decide +kernel

theorem check_QN : ∀ i : Fin 6, isZero ((polyQNFull i).take (pexp i + 1)) = true ∧
    (certQN i).check (polyQN i) true = true := by
  decide +kernel

theorem check_QS : isZero (polyQSFull.take 3) = true ∧ certQS.check polyQS true = true := by
  decide +kernel

theorem check_T : ∀ i : Fin 6, isZero ((polyTFull i).take (pexp i - 1)) = true ∧
    (certT i).check (polyT i) false = true := by
  decide +kernel

theorem check_TS : isZero (polyTSFull.take 2) = true ∧ certTS.check polyTS false = true := by
  decide +kernel

theorem check_integral : (integ (lU 1)).sum = 96257079 / 102400000 := by
  decide +kernel

/-! ## From the checks to inequalities -/

theorem rPlusQ_cast : ((rPlusQ : ℚ) : ℝ) = rPlus := by simp [rPlusQ, rPlus]

theorem rMinusQ_cast : ((rMinusQ : ℚ) : ℝ) = rMinus := by simp [rMinusQ, rMinus]

theorem pos_of_drop {L : List ℚ} {n : ℕ} {c : Cert} (hz : isZero (L.take n) = true)
    (hc : c.check (L.drop n) true = true) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    0 < ev L s := by
  rw [ev_drop hz]
  exact mul_pos (pow_pos hs.1 _) (Cert.pos hc ⟨hs.1.le, hs.2⟩)

theorem nonneg_of_drop {L : List ℚ} {n : ℕ} {c : Cert} (hz : isZero (L.take n) = true)
    (hc : c.check (L.drop n) false = true) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ ev L s := by
  rw [ev_drop hz]
  exact mul_nonneg (pow_nonneg hs.1.le _) (Cert.nonneg hc ⟨hs.1.le, hs.2⟩)

theorem Ubar_eq (i : Fin 6) : Ubar i = ev (lU i) := funext fun s => (ev_lU i s).symm

theorem one_conv_Ubar_add (i j : Fin 6) (s : ℝ) :
    one_conv (fun t => Ubar i t + Ubar j t) s = ev (integ (add (lU i) (lU j))) s := by
  have : (fun t => Ubar i t + Ubar j t) = ev (add (lU i) (lU j)) := by
    funext t; rw [ev_add, ev_lU, ev_lU]
  rw [one_conv, this, integral_ev]

theorem conv_term (h j : Fin 6) (s : ℝ) :
    conv (fun t => t * Wbar h t) (Ubar j) s = ev (Poly.conv (shift 1 (lW h)) (lU j)) s := by
  rw [← integral_conv, conv]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [ev_shift, ev_lW, ev_lU, pow_one]

theorem sq_kfreq_pos (i : Fin 6) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    0 < ((kfreq i : ℝ) - s) ^ 2 := by
  have hne : (kfreq i : ℝ) - s ≠ 0 := by
    fin_cases i <;> simp [kfreq] <;> linarith [hs.1, hs.2]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))

/-! ## The parts of the lemma -/

theorem g_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, 0 < gD i s) ∧ (∀ i, 0 < gN i s) ∧ 0 < gS s := by
  obtain ⟨hD, hN, hS⟩ := check_g
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [gD, ← ev_lcubic]; exact Cert.pos (hD i) hs
  · rw [gN, ← ev_lcubic]; exact Cert.pos (hN i) hs
  · rw [gS, ← ev_lcubic]; exact Cert.pos hS hs

theorem majorants : Majorants := by
  intro s hs
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  obtain ⟨h1, h5, hd, hdm⟩ := check_M
  obtain ⟨zd, zdm⟩ := check_drop_M
  have e1 := Cert.nonneg h1 hs'
  have e5 := Cert.nonneg h5 hs'
  have ed := nonneg_of_drop zd hd hs
  have edm := nonneg_of_drop zdm hdm hs
  simp only [polyM1, polyM5, ev_sub, ev_mul, ev_lB1, ev_lB5, ev_cons, ev_nil] at e1 e5
  simp only [polyMdFull, polyMdmFull, ev_sub, ev_smul, ev_mul, ev_ldhat, ev_ldhatMinus,
    ev_cons, ev_nil] at ed edm
  rw [rPlusQ_cast] at e1 e5 ed
  rw [rMinusQ_cast] at edm
  push_cast at e1 e5 ed edm
  have p2 : 0 < (2 - s) ^ 2 := pow_pos (by linarith [hs.2]) 2
  have p2' : 0 < (2 + s) ^ 2 := pow_pos (by linarith [hs.1]) 2
  have p4 : 0 < 2 * (4 - s ^ 2) ^ 2 := by
    have : 0 < 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ p2]; nlinarith
  · rw [div_le_iff₀ p2']; nlinarith
  · rw [div_le_iff₀ p4]; nlinarith
  · have h12 : 0 ≤ 12 - s ^ 2 := by nlinarith [hs.1, hs.2]
    unfold dhatMinus rMinus
    apply mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (sq_nonneg s) h12)
      (by norm_num))) (by positivity)
  · rw [le_div_iff₀ p4]; nlinarith

theorem condI : CondI := by
  intro s hs
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · -- the first inequality (I)
    obtain ⟨hz, hc⟩ := check_QD i
    have e := pos_of_drop hz hc hs
    simp only [polyQDFull, ev_sub, ev_mul, ev_smul, ev_lK, ev_lD] at e
    rw [rPlusQ_cast] at e
    have hk := sq_kfreq_pos i hs
    rw [one_conv_Ubar_add, K]
    have : 2 / ((kfreq i : ℝ) - s) ^ 2 * (rPlus / 2) * ev (integ (add (lU (i - 1)) (lU (i + 1)))) s
        = rPlus * ev (integ (add (lU (i - 1)) (lU (i + 1)))) s / ((kfreq i : ℝ) - s) ^ 2 := by
      field_simp
    rw [this, div_lt_iff₀ hk]
    linarith
  · -- the second inequality (I)
    obtain ⟨hz, hc⟩ := check_QN i
    have e := pos_of_drop hz hc hs
    simp only [polyQNFull, ev_sub, ev_shift, ev_lN, ev_sum, List.map_map, pow_one] at e
    have hsum : ∑ h : Fin 6, conv (fun t => t * Wbar h t) (Ubar (i - h)) s
        = ((List.finRange 6).map ((fun p => ev p s) ∘ fun h =>
            Poly.conv (shift 1 (lW h)) (lU (i - h)))).sum := by
      simp only [conv_term, Function.comp_def, ← List.ofFn_eq_map, List.sum_ofFn]
    rw [hsum]
    linarith
  · -- the third inequality (I)
    obtain ⟨hz, hc⟩ := check_QS
    have e := pos_of_drop hz hc hs
    simp only [polyQSFull, ev_sub, ev_shift, ev_smul, ev_lS] at e
    rw [rPlusQ_cast] at e
    have : one_conv (fun t => dhat t + Rbar t) s = ev (integ (add ldhat lR)) s := by
      have hf : (fun t => dhat t + Rbar t) = ev (add ldhat lR) := by
        funext t; rw [ev_add, ev_ldhat, ev_lR]
      rw [one_conv, hf, integral_ev]
    rw [this]
    linarith

theorem condII : CondII := by
  intro s hs
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨hz, hc⟩ := check_T i
    have e := nonneg_of_drop hz hc hs
    simp only [polyTFull, ev_sub, ev_smul, ev_add, ev_lU] at e
    push_cast at e
    rw [rMinusQ_cast] at e
    rw [one_conv, Ubar_eq i, integral_ev]
    linarith
  · obtain ⟨hz, hc⟩ := check_TS
    have e := nonneg_of_drop hz hc hs
    simp only [polyTSFull, ev_sub, ev_smul, ev_add, ev_ldhatMinus, ev_lR] at e
    push_cast at e
    rw [rMinusQ_cast] at e
    rw [one_conv, Ubar_eq 0, integral_ev]
    linarith

theorem integral_Ubar_one : (∫ s in (0 : ℝ)..1, Ubar 1 s) = 96257079 / 102400000 := by
  rw [Ubar_eq 1, integral_ev, ev_one, check_integral]
  push_cast
  ring

/-! ## Lemma 12.11 -/

/-- **Lemma 12.11 (certificate)**, together with the inequalities (12.23) for the majorants.
The polynomials `g^D_i`, `g^N_i`, `g^S` are positive on `[0, 1]`; the majorants (12.26) satisfy
(12.23); the functions (12.28) with the majorants (12.26) satisfy conditions (I) with strict
inequalities and conditions (II); and `∫₀¹ Ū₁ = 96257079/102400000 = 1 - κ₀ < 0.9401`. -/
theorem lemma_12_11 :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (∀ i, 0 < gD i s) ∧ (∀ i, 0 < gN i s) ∧ 0 < gS s) ∧
    Majorants ∧ CondI ∧ CondII ∧
    (∫ s in (0 : ℝ)..1, Ubar 1 s) = 96257079 / 102400000 ∧
    (96257079 / 102400000 : ℝ) = 1 - kappa0 ∧ (96257079 / 102400000 : ℝ) < 0.9401 := by
  refine ⟨fun s hs => g_pos hs, majorants, condI, condII, integral_Ubar_one, ?_, ?_⟩
  · simp only [kappa0]; norm_num
  · norm_num

/-! ## The other hypotheses of Proposition 12.9 -/

theorem continuous_of_ev {f : ℝ → ℝ} {p : List ℚ} (h : ∀ s, ev p s = f s) : Continuous f := by
  rw [show f = ev p from funext fun s => (h s).symm]
  exact continuous_ev p

/-- The majorants (12.26) and the functions (12.28) are continuous on `ℝ`. -/
theorem continuous_functions :
    Continuous B1hat ∧ Continuous B5hat ∧ Continuous dhat ∧ Continuous dhatMinus ∧
    (∀ i, Continuous (Dbar i)) ∧ (∀ i, Continuous (Nbar i)) ∧ Continuous Sbar :=
  ⟨continuous_of_ev ev_lB1, continuous_of_ev ev_lB5, continuous_of_ev ev_ldhat,
    continuous_of_ev ev_ldhatMinus, fun i => continuous_of_ev (ev_lD i),
    fun i => continuous_of_ev (ev_lN i), continuous_of_ev ev_lS⟩

theorem boundedOn01_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : BoundedOn01 f := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun s hs => by simpa only [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩⟩

/-- The hypotheses of Proposition 12.9 that Lemma 12.11 does not state: boundedness and
measurability of the majorants (12.26), and nonnegativity, boundedness and measurability of the
functions (12.28). -/
theorem regularity : Regularity := by
  obtain ⟨c1, c5, cd, cdm, cD, cN, cS⟩ := continuous_functions
  refine ⟨⟨boundedOn01_of_continuous c1, boundedOn01_of_continuous c5,
      boundedOn01_of_continuous cd, boundedOn01_of_continuous cdm⟩,
    ⟨c1.measurable, c5.measurable, cd.measurable, cdm.measurable⟩, fun s hs => ?_,
    ⟨fun i => boundedOn01_of_continuous (cD i), fun i => boundedOn01_of_continuous (cN i),
      boundedOn01_of_continuous cS⟩,
    ⟨fun i => (cD i).measurable, fun i => (cN i).measurable, cS.measurable⟩⟩
  obtain ⟨hD, hN, hS⟩ := g_pos ⟨hs.1.le, hs.2⟩
  exact ⟨fun i => mul_nonneg (pow_nonneg hs.1.le _) (hD i).le,
    fun i => mul_nonneg (pow_nonneg hs.1.le _) (hN i).le, mul_nonneg hs.1.le hS.le⟩

/-- The majorants (12.26) and the functions (12.28) satisfy all the hypotheses of
Proposition 12.9: the inequalities (12.23), `Regularity`, and conditions (I) and (II). -/
theorem prop_12_9_hypotheses : Majorants ∧ Regularity ∧ CondI ∧ CondII :=
  ⟨majorants, regularity, condI, condII⟩

/-! ## Formulas printed in the paper -/

/-- The factorizations (12.27). -/
theorem factorizations (s : ℝ) :
    B1hat s * (2 - s) ^ 2 - rPlus = rPlus / 256 * s ^ 7 * (1 - s) * (20 - 9 * s) ∧
    B5hat s * (2 + s) ^ 2 - rPlus = rPlus / 256 * s ^ 7 * (16 + 7 * s) ∧
    2 * (4 - s ^ 2) ^ 2 * dhat s - rPlus * s ^ 2 * (12 - s ^ 2)
      = rPlus / 2304 * s ^ 8 * (12 - s ^ 2) * (1 - s ^ 2) * (64 - 13 * s ^ 2) ∧
    rMinus * s ^ 2 * (12 - s ^ 2) - 2 * (4 - s ^ 2) ^ 2 * dhatMinus s
      = rMinus / 256 * s ^ 8 * (12 - s ^ 2) * (16 - 3 * s ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [B1hat, B5hat, dhat, dhatMinus, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    push_cast <;> ring

/-- Formula (B.1): the polynomial `Ū₁`. -/
theorem Ubar_one_formula (s : ℝ) :
    Ubar 1 s = (4525504 + 4525504 * s + 6569808 * s ^ 2 + 7067872 * s ^ 3 - 5929140 * s ^ 4
      + 13935252 * s ^ 5 + 494977 * s ^ 6 + 636399 * s ^ 7) / 12800000 := by
  have h : isZero (sub (lU 1) [4525504 / 12800000, 4525504 / 12800000, 6569808 / 12800000,
      7067872 / 12800000, -5929140 / 12800000, 13935252 / 12800000, 494977 / 12800000,
      636399 / 12800000]) = true := by decide +kernel
  rw [← ev_lU, ev_eq_of_isZero_sub h]
  simp only [ev_cons, ev_nil]
  push_cast
  ring

/-- Formula (B.5). By (B.3), `Q^D_i = s^{-p_i} [(k_i - s)² D̄_i - r₊ 1*(Ū_{i-1} + Ū_{i+1})]`.
Here `i = 1`, so `k₁ = 2`, `p₁ = 2`, `i - 1 = 0` and `i + 1 = 2`. The formula is stated for
`s ≠ 0`, where `s^{-p₁}` is defined; at `s = 0` the paper means the value of the polynomial. -/
theorem QD1_formula {s : ℝ} (hs : s ≠ 0) :
    (((kfreq 1 : ℝ) - s) ^ 2 * Dbar 1 s
        - rPlus * one_conv (fun t => Ubar (1 - 1) t + Ubar (1 + 1) t) s) / s ^ pexp 1
      = (27297705 + 3279504430 * s - 16928204285 * s ^ 2 + 30755290926 * s ^ 3
        - 21695500000 * s ^ 4 + 4710500000 * s ^ 5) / (5 * 10 ^ 9) := by
  have h : isZero (sub (polyQD 1) [27297705 / (5 * 10 ^ 9), 3279504430 / (5 * 10 ^ 9),
      -16928204285 / (5 * 10 ^ 9), 30755290926 / (5 * 10 ^ 9), -21695500000 / (5 * 10 ^ 9),
      4710500000 / (5 * 10 ^ 9)]) = true := by decide +kernel
  have hfull : ev (polyQDFull 1) s = ((kfreq 1 : ℝ) - s) ^ 2 * Dbar 1 s
      - rPlus * one_conv (fun t => Ubar (1 - 1) t + Ubar (1 + 1) t) s := by
    rw [one_conv_Ubar_add, polyQDFull, ev_sub, ev_mul, ev_smul, ev_lK, ev_lD, rPlusQ_cast]
  rw [← hfull, ev_drop (check_QD 1).1, mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  change ev (polyQD 1) s = _
  rw [ev_eq_of_isZero_sub h]
  simp only [ev_cons, ev_nil]
  push_cast
  ring

end Separatrix.Certificate
