module

public import Separatrix.Borel.FamExp

/-!
# Sums over classes of modes

The sums `A_{⟨i⟩}` of Section 12.4. The modes
`k = 2m` are divided into six classes by the residue of `m = k/2` modulo `6`; class indices are
elements of `Fin 6`, whose arithmetic is modulo `6`.

* `cls A i = Σ_{m ≡ i (mod 6)} A_{2m}`, `cmul`: the product of class families,
  `(a * b)_i = Σ_h a_h * b_{i-h}`.
* `cls_fmul`: passing to the sums over classes commutes with the product (for families without
  odd modes), as stated before (12.21).
* `cls_fpow`, `cls_expP`, `cls_expP2`: the same for powers and for `exp_* - δ`, `exp_* - δ - id`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Borel

open MeasureTheory Set
open scoped ENNReal
open Fin.CommRing

/-- A family without odd modes. -/
def EvenFam (A : Fam) : Prop := ∀ k, ¬Even k → ∀ s, A k s = 0

/-- A family indexed by the six classes of modes. -/
abbrev CFam : Type := Fin 6 → ℝ → ℝ≥0∞

/-- All members of a class family are measurable. -/
def CMeas (a : CFam) : Prop := ∀ i, Measurable (a i)

/-- The indicator of `m ≡ i (mod 6)`. -/
def cind (m : ℤ) (i : Fin 6) : ℝ≥0∞ := if ((m : Fin 6)) = i then 1 else 0

/-- `A_{⟨i⟩} = Σ_{m ≡ i (mod 6)} A_{2m}`. -/
def cls (A : Fam) : CFam := fun i s => ∑' m : ℤ, cind m i * A (2 * m) s

/-- The product of class families: `(a * b)_i = Σ_h a_h * b_{i-h}`. -/
def cmul (a b : CFam) : CFam := fun i s => ∑ h : Fin 6, econv (a h) (b (i - h)) s

theorem CMeas.cls {A : Fam} (hA : FamMeas A) : CMeas (cls A) := fun _ =>
  measurable_tsum' fun _ => (hA _).const_mul _

theorem CMeas.cmul {a b : CFam} (ha : CMeas a) (hb : CMeas b) : CMeas (cmul a b) := fun _ =>
  Finset.measurable_sum _ fun h _ => measurable_econv (ha h) (hb _)

theorem cls_mono {A A' : Fam} (h : A ≤ A') : cls A ≤ cls A' := fun _ s =>
  tsum_le_tsum fun _ => mul_le_mul' le_rfl (h _ s)

theorem cmul_mono {a a' b b' : CFam} (ha : a ≤ a') (hb : b ≤ b') : cmul a b ≤ cmul a' b' :=
  fun _ s => Finset.sum_le_sum fun h _ => econv_mono (ha h) (hb _) s

theorem sum_cind_mul (m₁ m₂ : ℤ) (i : Fin 6) :
    ∑ h : Fin 6, cind m₁ h * cind m₂ (i - h) = cind (m₁ + m₂) i := by
  rw [Finset.sum_eq_single ((m₁ : Fin 6))]
  · have e : (((m₂ : ℤ) : Fin 6) = i - (m₁ : Fin 6)) ↔ (((m₁ + m₂ : ℤ) : Fin 6) = i) := by
      rw [Int.cast_add, eq_sub_iff_add_eq, add_comm]
    simp only [cind, ↓reduceIte, one_mul, e]
  · intro b _ hb
    simp [cind, Ne.symm hb]
  · simp

/-- The modes of a family without odd modes are the modes `2m`. -/
theorem tsum_even {f : ℤ → ℝ≥0∞} (hf : ∀ k, ¬Even k → f k = 0) :
    ∑' k, f k = ∑' m, f (2 * m) := by
  have hinj : Function.Injective (fun m : ℤ => 2 * m) := fun a b h => by
    simp only at h
    omega
  refine (hinj.tsum_eq ?_).symm
  intro k hk
  by_contra hc
  apply hk
  refine hf k fun he => hc ?_
  obtain ⟨r, hr⟩ := he
  exact ⟨r, by simp only; omega⟩

/-- **Passing to class sums commutes with the product.** -/
theorem cls_fmul {A B : Fam} (hA : FamMeas A) (hB : FamMeas B) (hAe : EvenFam A) :
    cls (fmul A B) = cmul (cls A) (cls B) := by
  funext i s
  have h1 : ∀ m : ℤ, fmul A B (2 * m) s
      = ∑' m₁ : ℤ, econv (A (2 * m₁)) (B (2 * (m - m₁))) s := by
    intro m
    rw [fmul, tsum_even (f := fun k₁ => econv (A k₁) (B (2 * m - k₁)) s)]
    · congr 1
      funext m₁
      rw [show 2 * m - 2 * m₁ = 2 * (m - m₁) by ring]
    · intro k hk
      rw [show A k = fun _ => 0 from funext (hAe k hk), econv_zero_left]
  have hL : cls (fmul A B) i s
      = ∑' m₁ : ℤ, ∑' m₂ : ℤ, cind (m₁ + m₂) i * econv (A (2 * m₁)) (B (2 * m₂)) s := by
    simp only [cls, h1]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    congr 1
    funext m₁
    rw [← (Equiv.addLeft m₁).tsum_eq]
    congr 1
    funext m₂
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  have hR : cmul (cls A) (cls B) i s
      = ∑' m₁ : ℤ, ∑' m₂ : ℤ, cind (m₁ + m₂) i * econv (A (2 * m₁)) (B (2 * m₂)) s := by
    have hterm : ∀ h : Fin 6, econv (cls A h) (cls B (i - h)) s
        = ∑' m₁ : ℤ, ∑' m₂ : ℤ,
            cind m₁ h * cind m₂ (i - h) * econv (A (2 * m₁)) (B (2 * m₂)) s := by
      intro h
      change econv (fun t => ∑' m₁, cind m₁ h * A (2 * m₁) t) (cls B (i - h)) s = _
      rw [econv_tsum_left (fun m₁ => (hA _).const_mul _) ((CMeas.cls hB) (i - h))]
      congr 1
      funext m₁
      rw [econv_const_mul_left _ (hA _) ((CMeas.cls hB) (i - h))]
      change cind m₁ h * econv (A (2 * m₁))
        (fun t => ∑' m₂, cind m₂ (i - h) * B (2 * m₂) t) s = _
      rw [econv_tsum_right (hA _) (fun m₂ => (hB _).const_mul _), ← ENNReal.tsum_mul_left]
      congr 1
      funext m₂
      rw [econv_const_mul_right _ (hA _) (hB _)]
      ring
    simp only [cmul, hterm]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    congr 1
    funext m₁
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    congr 1
    funext m₂
    rw [← Finset.sum_mul, sum_cind_mul]
  rw [hL, hR]

/-! ## Products, powers and exponentials -/

theorem EvenFam.fmul {A B : Fam} (hA : EvenFam A) (hB : EvenFam B) : EvenFam (fmul A B) := by
  intro k hk s
  simp only [Separatrix.Borel.fmul]
  refine (tsum_congr fun k₁ => ?_).trans tsum_zero
  by_cases h1 : Even k₁
  · have h2 : ¬Even (k - k₁) := fun h => hk (by simpa using h.add h1)
    rw [show B (k - k₁) = fun _ => 0 from funext (hB _ h2), econv_zero_right]
  · rw [show A k₁ = fun _ => 0 from funext (hA _ h1), econv_zero_left]

theorem EvenFam.fpow {C : Fam} (hC : EvenFam C) (l : ℕ) :
    EvenFam (Separatrix.Borel.fpow C l) := by
  induction l with
  | zero => exact hC
  | succ l ih => exact ih.fmul hC

theorem EvenFam.expP {C : Fam} (hC : EvenFam C) : EvenFam (Separatrix.Borel.expP C) := by
  intro k hk s
  simp only [Separatrix.Borel.expP, hC.fpow _ k hk s, mul_zero, tsum_zero]

theorem EvenFam.expP2 {C : Fam} (hC : EvenFam C) : EvenFam (Separatrix.Borel.expP2 C) := by
  intro k hk s
  simp only [Separatrix.Borel.expP2, hC.fpow _ k hk s, mul_zero, tsum_zero]

theorem EvenFam.fscale {C : Fam} (hC : EvenFam C) (φ : ℝ → ℝ≥0∞) :
    EvenFam (Separatrix.Borel.fscale φ C) := by
  intro k hk s
  simp only [Separatrix.Borel.fscale, hC k hk s, mul_zero]

/-- `c^{*(l+1)}` for class families. -/
def cfpow (c : CFam) : ℕ → CFam
  | 0 => c
  | l + 1 => cmul (cfpow c l) c

/-- `exp_* c - δ` for class families. -/
def cexpP (c : CFam) : CFam := fun i s => ∑' l, (((l + 1).factorial : ℝ≥0∞))⁻¹ * cfpow c l i s

/-- `exp_* c - δ - c` for class families. -/
def cexpP2 (c : CFam) : CFam := fun i s =>
  ∑' l, (((l + 1 + 1).factorial : ℝ≥0∞))⁻¹ * cfpow c (l + 1) i s

theorem cls_fpow {C : Fam} (hC : FamMeas C) (hCe : EvenFam C) (l : ℕ) :
    cls (fpow C l) = cfpow (cls C) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change cls (fmul (fpow C l) C) = cmul (cfpow (cls C) l) (cls C)
    rw [cls_fmul (hC.fpow l) hC (hCe.fpow l), ih]

theorem cls_tsum_const (X : ℕ → Fam) (c : ℕ → ℝ≥0∞) :
    cls (fun k s => ∑' l, c l * X l k s) = fun i s => ∑' l, c l * cls (X l) i s := by
  funext i s
  simp only [cls]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  congr 1
  funext l
  congr 1
  funext m
  ring

theorem cls_expP {C : Fam} (hC : FamMeas C) (hCe : EvenFam C) :
    cls (expP C) = cexpP (cls C) := by
  rw [show expP C = fun k s => ∑' l, (((l + 1).factorial : ℝ≥0∞))⁻¹ * fpow C l k s from rfl,
    cls_tsum_const]
  funext i s
  simp only [cexpP, cls_fpow hC hCe]

theorem cls_expP2 {C : Fam} (hC : FamMeas C) (hCe : EvenFam C) :
    cls (expP2 C) = cexpP2 (cls C) := by
  rw [show expP2 C = fun k s =>
      ∑' l, (((l + 1 + 1).factorial : ℝ≥0∞))⁻¹ * fpow C (l + 1) k s from rfl, cls_tsum_const]
  funext i s
  simp only [cexpP2, cls_fpow hC hCe]

theorem cls_fscale (φ : ℝ → ℝ≥0∞) (A : Fam) :
    cls (fscale φ A) = fun i s => φ s * cls A i s := by
  funext i s
  simp only [cls, fscale]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext m
  ring

/-- **Formula (12.15) for the sums over classes**: `s N_⟨i⟩ = Σ_h (s W_⟨h⟩) * U_⟨i-h⟩`. -/
theorem cls_sv_expP2 {W : Fam} (hW : FamMeas W) (hWe : EvenFam W) (i : Fin 6) (s : ℝ) :
    sv s * cls (expP2 W) i s = cmul (fun h t => sv t * cls W h t) (cls (expP W)) i s := by
  have h1 : (fun i s => sv s * cls (expP2 W) i s) = cls (fmul (fscale sv W) (expP W)) := by
    rw [← cls_fscale]
    congr 1
    funext k t
    exact sv_expP2 hW k t
  have h2 := congrFun (congrFun h1 i) s
  rw [h2, cls_fmul (hW.fscale measurable_sv) hW.expP (hWe.fscale sv), cls_fscale]

/-- A single mode does not exceed the sum over its class. -/
theorem le_cls (A : Fam) (m : ℤ) (s : ℝ) : A (2 * m) s ≤ cls A (m : Fin 6) s := by
  have h := le_tsum (fun m' : ℤ => cind m' (m : Fin 6) * A (2 * m') s) m
  simp only [cind, ↓reduceIte, one_mul] at h
  exact h

end Separatrix.Borel
