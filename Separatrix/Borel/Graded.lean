module

public import Separatrix.Borel.Families

/-!
# Families graded by the order in `|μ|`

The proof of Lemma 12.3 treats `Φⁿ[0]` as a series in
powers of `|μ|`. Here a graded family `a = (a_j)_{j ≥ 0}` stands for the series `Σ_j ε^j a_j`; its
value at `ε` is `ev ε a`.

* `gmul`: the product of graded families (the Cauchy product in `j`); `ev_gmul`: `ev` turns it into
  the product `fmul` of families.
* `sPowG`, `calEG`, `calEplusG`, `PhiG`: `s * a^{*r}`, `ℰ`, `ℰ - s` and `Φ` acting on the
  coefficients. In `PhiG` the factor `ε = 2√2 λ` becomes a shift of the order by one.
* `ev_PhiG`: `ev ε (PhiG a) = Phi ε (ev ε a)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal

/-! ## Rearranging double sums -/

theorem tsum_prod_eq_tsum_antidiagonal (c : ℕ × ℕ → ℝ≥0∞) :
    ∑' p, c p = ∑' j, ∑ p ∈ Finset.antidiagonal j, c p := by
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq c, tsum_sigma']
  congr 1
  funext j
  exact Finset.tsum_subtype (Finset.antidiagonal j) c

/-! ## Graded families -/

/-- A graded family: `a j` is the coefficient of `ε^j`. -/
abbrev GFam : Type := ℕ → Fam

/-- All members of all coefficients are measurable. -/
def GMeas (a : GFam) : Prop := ∀ j, FamMeas (a j)

/-- The product of graded families: the Cauchy product in `j` of the products `fmul`. -/
def gmul (a b : GFam) : GFam := fun j k s =>
  ∑ p ∈ Finset.antidiagonal j, fmul (a p.1) (b p.2) k s

/-- The value `Σ_j ε^j a_j` of a graded family at `ε`. -/
def ev (ε : ℝ≥0∞) (a : GFam) : Fam := fun k s => ∑' j, ε ^ j * a j k s

theorem GMeas.gmul {a b : GFam} (ha : GMeas a) (hb : GMeas b) : GMeas (gmul a b) :=
  fun _ k => Finset.measurable_sum _ fun p _ => (ha p.1).fmul (hb p.2) k

theorem famMeas_ev (ε : ℝ≥0∞) {a : GFam} (ha : GMeas a) : FamMeas (ev ε a) :=
  fun k => measurable_tsum' fun j => (ha j k).const_mul _

theorem gmul_mono {a a' b b' : GFam} (ha : a ≤ a') (hb : b ≤ b') : gmul a b ≤ gmul a' b' :=
  fun _ k s => Finset.sum_le_sum fun p _ => fmul_mono (ha p.1) (hb p.2) k s

theorem ev_mono (ε : ℝ≥0∞) {a a' : GFam} (ha : a ≤ a') : ev ε a ≤ ev ε a' :=
  fun k s => tsum_le_tsum fun j => mul_le_mul' le_rfl (ha j k s)

/-- `ev` turns the product of graded families into the product of families. -/
theorem ev_gmul (ε : ℝ≥0∞) {a b : GFam} (ha : GMeas a) (hb : GMeas b) :
    ev ε (gmul a b) = fmul (ev ε a) (ev ε b) := by
  funext k s
  have hR : fmul (ev ε a) (ev ε b) k s
      = ∑' j₁, ∑' j₂, ε ^ j₁ * ε ^ j₂ * fmul (a j₁) (b j₂) k s := by
    have h1 : ∀ k₁, econv (ev ε a k₁) (ev ε b (k - k₁)) s
        = ∑' j₁, ∑' j₂, ε ^ j₁ * ε ^ j₂ * econv (a j₁ k₁) (b j₂ (k - k₁)) s := by
      intro k₁
      have hbm : Measurable (ev ε b (k - k₁)) := famMeas_ev ε hb (k - k₁)
      change econv (fun t => ∑' j₁, ε ^ j₁ * a j₁ k₁ t) (ev ε b (k - k₁)) s = _
      rw [econv_tsum_left (fun j₁ => (ha j₁ k₁).const_mul _) hbm]
      congr 1
      funext j₁
      rw [econv_const_mul_left _ (ha j₁ k₁) hbm]
      change ε ^ j₁ * econv (a j₁ k₁) (fun t => ∑' j₂, ε ^ j₂ * b j₂ (k - k₁) t) s = _
      rw [econv_tsum_right (ha j₁ k₁) (fun j₂ => (hb j₂ _).const_mul _), ← ENNReal.tsum_mul_left]
      congr 1
      funext j₂
      rw [econv_const_mul_right _ (ha j₁ k₁) (hb j₂ _), mul_assoc]
    simp only [fmul, h1]
    rw [tsum_comm]
    congr 1
    funext j₁
    rw [tsum_comm]
    congr 1
    funext j₂
    rw [ENNReal.tsum_mul_left]
  rw [hR, ← tsum_prod' (f := fun p : ℕ × ℕ => ε ^ p.1 * ε ^ p.2 * fmul (a p.1) (b p.2) k s),
    tsum_prod_eq_tsum_antidiagonal]
  simp only [ev, gmul]
  congr 1
  funext j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← pow_add, Finset.mem_antidiagonal.mp hp]

/-! ## `ℰ` and `Φ` on graded families -/

/-- The function `s` as a graded family of order `0`. -/
def sG : GFam := fun j => if j = 0 then sFam else fun _ _ => 0

/-- `s * a^{*r}` for graded families. -/
def sPowG (a : GFam) : ℕ → GFam
  | 0 => sG
  | r + 1 => gmul (sPowG a r) a

/-- `ℰ[a] = Σ_r s * a^{*r} / r!` for graded families. -/
def calEG (a : GFam) : GFam := fun j k s =>
  ∑' r, ((r.factorial : ℝ≥0∞))⁻¹ * sPowG a r j k s

/-- `Σ_{r ≥ 1} s * a^{*r} / r!` for graded families. -/
def calEplusG (a : GFam) : GFam := fun j k s =>
  ∑' r, (((r + 1).factorial : ℝ≥0∞))⁻¹ * sPowG a (r + 1) j k s

/-- The operator `Φ` on graded families: the coefficient of `ε^j` in `Φ[Σ_i ε^i a_i]`. The
factor `ε = 2√2 λ` in (12.5) shifts the order by one. -/
def PhiG (a : GFam) : GFam := fun j k s =>
  (Ioc (0 : ℝ) 1).indicator (fun s =>
    (2 * calEplusG a j k s
      + (if j = 0 then 0 else calEG a (j - 1) (k - 2) s + calEG a (j - 1) (k + 2) s))
      / ENNReal.ofReal (((k : ℝ) - s) ^ 2)) s

theorem gMeas_sG : GMeas sG := by
  intro j
  by_cases hj : j = 0
  · simp only [sG, hj, ↓reduceIte]
    exact famMeas_sFam
  · simp only [sG, hj, ↓reduceIte]
    exact fun _ => measurable_const

theorem GMeas.sPowG {a : GFam} (ha : GMeas a) (r : ℕ) : GMeas (sPowG a r) := by
  induction r with
  | zero => exact gMeas_sG
  | succ r ih => exact ih.gmul ha

theorem GMeas.calEG {a : GFam} (ha : GMeas a) : GMeas (calEG a) := fun j k =>
  measurable_tsum' fun r => (ha.sPowG r j k).const_mul _

theorem GMeas.calEplusG {a : GFam} (ha : GMeas a) : GMeas (calEplusG a) := fun j k =>
  measurable_tsum' fun r => (ha.sPowG (r + 1) j k).const_mul _

theorem GMeas.PhiG {a : GFam} (ha : GMeas a) : GMeas (PhiG a) := by
  intro j k
  refine Measurable.indicator ?_ measurableSet_Ioc
  refine Measurable.div ?_ ?_
  · refine ((ha.calEplusG j k).const_mul 2).add ?_
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact measurable_const
    · simp only [hj, ↓reduceIte]
      exact (ha.calEG _ _).add (ha.calEG _ _)
  · exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)

theorem sPowG_mono {a a' : GFam} (ha : a ≤ a') (r : ℕ) : sPowG a r ≤ sPowG a' r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact gmul_mono ih ha

theorem calEG_mono {a a' : GFam} (ha : a ≤ a') : calEG a ≤ calEG a' := fun j k s =>
  tsum_le_tsum fun r => mul_le_mul' le_rfl (sPowG_mono ha r j k s)

theorem calEplusG_mono {a a' : GFam} (ha : a ≤ a') : calEplusG a ≤ calEplusG a' := fun j k s =>
  tsum_le_tsum fun r => mul_le_mul' le_rfl (sPowG_mono ha (r + 1) j k s)

theorem PhiG_mono {a a' : GFam} (ha : a ≤ a') : PhiG a ≤ PhiG a' := by
  intro j k s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [PhiG, indicator_of_mem hs]
    gcongr
    · exact calEplusG_mono ha j k s
    · split_ifs
      · exact le_rfl
      · exact add_le_add (calEG_mono ha _ _ s) (calEG_mono ha _ _ s)
  · simp only [PhiG, indicator_of_notMem hs, le_refl]

/-! ## Values -/

theorem ev_sG (ε : ℝ≥0∞) : ev ε sG = sFam := by
  funext k s
  rw [ev, tsum_eq_single 0]
  · simp [sG]
  · intro j hj
    simp [sG, hj]

theorem ev_sPowG (ε : ℝ≥0∞) {a : GFam} (ha : GMeas a) (r : ℕ) :
    ev ε (sPowG a r) = sPow (ev ε a) r := by
  induction r with
  | zero => exact ev_sG ε
  | succ r ih => rw [sPowG, sPow, ev_gmul ε (ha.sPowG r) ha, ih]

theorem ev_calEG (ε : ℝ≥0∞) {a : GFam} (ha : GMeas a) : ev ε (calEG a) = calE (ev ε a) := by
  funext k s
  simp only [ev, calEG, calE]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  congr 1
  funext r
  rw [← congrFun (congrFun (ev_sPowG ε ha r) k) s, ev, ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  ring

theorem ev_calEplusG (ε : ℝ≥0∞) {a : GFam} (ha : GMeas a) :
    ev ε (calEplusG a) = calEplus (ev ε a) := by
  funext k s
  simp only [ev, calEplusG, calEplus]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  congr 1
  funext r
  rw [← congrFun (congrFun (ev_sPowG ε ha (r + 1)) k) s, ev, ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  ring

/-- The factor `ε` as a shift of the order. -/
theorem tsum_pow_mul_shift (ε : ℝ≥0∞) (y : ℕ → ℝ≥0∞) :
    ∑' j, ε ^ j * (if j = 0 then 0 else y (j - 1)) = ε * ∑' j, ε ^ j * y j := by
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  simp only [↓reduceIte, mul_zero, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
  congr 1
  funext j
  ring

/-- `ev` turns `PhiG` into `Φ`. -/
theorem ev_PhiG (ε : ℝ≥0∞) {a : GFam} (ha : GMeas a) : ev ε (PhiG a) = Phi ε (ev ε a) := by
  funext k s
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [ev, PhiG, Phi, indicator_of_mem hs]
    simp_rw [div_eq_mul_inv, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    congr 1
    simp_rw [mul_add]
    rw [tsum_add]
    congr 1
    · simp_rw [mul_left_comm _ (2 : ℝ≥0∞)]
      rw [ENNReal.tsum_mul_left, ← congrFun (congrFun (ev_calEplusG ε ha) k) s, ev]
    · have h := tsum_pow_mul_shift ε fun j => calEG a j (k - 2) s + calEG a j (k + 2) s
      have h' : (fun j => ε ^ j * if j = 0 then 0
          else calEG a (j - 1) (k - 2) s + calEG a (j - 1) (k + 2) s)
          = fun j => ε ^ j * (if j = 0 then 0
            else (fun j => calEG a j (k - 2) s + calEG a j (k + 2) s) (j - 1)) := rfl
      rw [h', h, ← congrFun (congrFun (ev_calEG ε ha) (k - 2)) s,
        ← congrFun (congrFun (ev_calEG ε ha) (k + 2)) s]
      simp only [ev]
      rw [← mul_add, ← tsum_add]
      simp_rw [mul_add]
  · simp [ev, PhiG, Phi, indicator_of_notMem hs]

/-! ## The order `0` -/

theorem calEG_eq (a : GFam) (j : ℕ) (k : ℤ) (s : ℝ) :
    calEG a j k s = sG j k s + calEplusG a j k s := by
  rw [calEG, tsum_eq_zero_add' CompleteLattice.summable]
  simp [calEplusG, sPowG]

theorem fmul_zero_right (A : Fam) : fmul A (fun _ _ => 0) = fun _ _ => 0 := by
  funext k s
  simp only [fmul]
  exact (tsum_congr fun k₁ => econv_zero_right _ s).trans tsum_zero

/-- If `a` has no term of order `0`, then neither has `s * a^{*(r+1)}`. -/
theorem sPowG_succ_zero {a : GFam} (ha0 : a 0 = fun _ _ => 0) (r : ℕ) :
    sPowG a (r + 1) 0 = fun _ _ => 0 := by
  funext k s
  simp only [sPowG, gmul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ha0]
  exact congrFun (congrFun (fmul_zero_right _) k) s

theorem calEplusG_zero {a : GFam} (ha0 : a 0 = fun _ _ => 0) (k : ℤ) (s : ℝ) :
    calEplusG a 0 k s = 0 := by
  simp only [calEplusG, sPowG_succ_zero ha0, mul_zero, tsum_zero]

end Separatrix.Borel
