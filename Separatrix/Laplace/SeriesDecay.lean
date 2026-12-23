module

public import Separatrix.Laplace.SeriesBt

/-!
# Decay of the coefficients of `B^±` and `W^±` (Section 11.4, Step 4)

* `Cls hΩ S ω`: the holomorphic functions on `Ω` all of whose derivatives satisfy
  `|∂ⁱh(x)| ≤ C_i ω_i(x)` on `S`; `ClsP`: the same for all Fourier modes of an element of `TR Ω`.
  Products, derivatives and inclusions between the classes (`Cls.mul_mem`, `Cls.dHol_mem`,
  `Cls.mono`). With `ω_i(x) = |x|^{-k-i}` (`wk k`) these classes express "`O(|x|^{-k})` together
  with all derivatives".
* `BigOs f m`: `f(s) = O(s^m)` at zero; closed under sums, convolution, `dslope` and division by
  `n - s`. `BigOs_BtC`: the Borel functions of the modes of `B̃^±` are `O(s)` at zero; for the mode
  `n = 0` this uses that the mean of `p` is zero and that `Ê^{[n]}_{(j)}(s) = O(s²)` for `j ≥ 1`.
* `KB`: the Borel functions `f ∈ 𝔸₂` and `ĝ(s)/(n - s)`, `ĝ ∈ 𝔸₂`, `n ≠ 0`; closed under
  multiplication by `-s`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

/-! ## Iterated derivatives in `Hol Ω` -/

section Iter

variable {Ω : Set ℂ} (hΩ : IsOpen Ω)

theorem iterate_dHol_add (i : ℕ) (a b : Hol Ω) :
    (dHol hΩ)^[i] (a + b) = (dHol hΩ)^[i] a + (dHol hΩ)^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

theorem iterate_dHol_smul (i : ℕ) (c : ℂ) (a : Hol Ω) :
    (dHol hΩ)^[i] (c • a) = c • (dHol hΩ)^[i] a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.map_smul]

theorem iterate_dHol_zero (i : ℕ) : (dHol hΩ)^[i] (0 : Hol Ω) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem iterate_dHol_mul (i : ℕ) (a b : Hol Ω) :
    (dHol hΩ)^[i] (a * b) = ∑ pq ∈ antidiagonal i,
      (i.choose pq.1 : Hol Ω) * ((dHol hΩ)^[pq.1] a * (dHol hΩ)^[pq.2] b) :=
  iterate_leibniz (dHol hΩ).toLinearMap.toAddMonoidHom
    (fun a b => by
      change dHol hΩ (a * b) = dHol hΩ a * b + a * dHol hΩ b
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring)
    (fun k => by
      change dHol hΩ (k : Hol Ω) = 0
      exact Derivation.map_natCast _ k) i a b

theorem Hol.fn_natCast (n : ℕ) : (n : Hol Ω).fn = fun _ => (n : ℂ) := by
  rw [← map_natCast (algebraMap ℂ (Hol Ω)) n, Hol.fn_algebraMap]

end Iter

/-! ## Classes of functions with bounded derivatives -/

section Cls

variable {Ω : Set ℂ} (hΩ : IsOpen Ω)

/-- **The functions `h` with `‖∂ⁱh(x)‖ ≤ C_i ω_i(x)` on `S`** for every `i`. -/
def Cls (S : Set ℂ) (ω : ℕ → ℂ → ℝ) : Submodule ℂ (Hol Ω) where
  carrier := {h | ∀ i : ℕ, ∃ C : ℝ, ∀ x : Ω, (x : ℂ) ∈ S →
    ‖((dHol hΩ)^[i] h).fn x‖ ≤ C * ω i x}
  add_mem' {a b} ha hb i := by
    obtain ⟨Ca, hCa⟩ := ha i
    obtain ⟨Cb, hCb⟩ := hb i
    refine ⟨Ca + Cb, fun x hx => ?_⟩
    rw [iterate_dHol_add, Hol.fn_add, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hCa x hx) (hCb x hx))
  zero_mem' i := ⟨0, fun x _ => by rw [iterate_dHol_zero, Hol.fn_zero]; simp⟩
  smul_mem' c a ha i := by
    obtain ⟨Ca, hCa⟩ := ha i
    refine ⟨‖c‖ * Ca, fun x hx => ?_⟩
    rw [iterate_dHol_smul, Hol.fn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCa x hx) (norm_nonneg c)

variable {hΩ}

theorem mem_Cls {S : Set ℂ} {ω : ℕ → ℂ → ℝ} {h : Hol Ω} :
    h ∈ Cls hΩ S ω ↔ ∀ i : ℕ, ∃ C : ℝ, ∀ x : Ω, (x : ℂ) ∈ S →
      ‖((dHol hΩ)^[i] h).fn x‖ ≤ C * ω i x := Iff.rfl

/-- The bound with a nonnegative constant. -/
theorem Cls.bound_abs {S : Set ℂ} {ω : ℕ → ℂ → ℝ} (hω : ∀ i x, x ∈ S → 0 ≤ ω i x) {h : Hol Ω}
    (hh : h ∈ Cls hΩ S ω) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Ω, (x : ℂ) ∈ S → ‖((dHol hΩ)^[i] h).fn x‖ ≤ C * ω i x := by
  obtain ⟨C, hC⟩ := hh i
  exact ⟨|C|, abs_nonneg C, fun x hx => (hC x hx).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (hω i x hx))⟩

/-- **Products**: `Cls ω₁ · Cls ω₂ ⊆ Cls ω₃` when `ω₁(a) ω₂(b) ≤ ω₃(a + b)`. -/
theorem Cls.mul_mem {S : Set ℂ} {ω₁ ω₂ ω₃ : ℕ → ℂ → ℝ}
    (h₁ : ∀ i x, x ∈ S → 0 ≤ ω₁ i x) (h₂ : ∀ i x, x ∈ S → 0 ≤ ω₂ i x)
    (hω : ∀ a b x, x ∈ S → ω₁ a x * ω₂ b x ≤ ω₃ (a + b) x) {a b : Hol Ω}
    (ha : a ∈ Cls hΩ S ω₁) (hb : b ∈ Cls hΩ S ω₂) : a * b ∈ Cls hΩ S ω₃ := by
  intro i
  choose Ca hCa0 hCa using Cls.bound_abs h₁ ha
  choose Cb hCb0 hCb using Cls.bound_abs h₂ hb
  refine ⟨∑ pq ∈ antidiagonal i, (i.choose pq.1 : ℝ) * (Ca pq.1 * Cb pq.2), fun x hx => ?_⟩
  rw [iterate_dHol_mul, Hol.fn_sum, Finset.sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pq hpq => ?_)
  have hs := mem_antidiagonal.mp hpq
  rw [Hol.fn_mul, Pi.mul_apply, Hol.fn_natCast, Hol.fn_mul, Pi.mul_apply, norm_mul, norm_mul,
    Complex.norm_natCast]
  have hA := hCa pq.1 x hx
  have hB := hCb pq.2 x hx
  have hw := hω pq.1 pq.2 x hx
  rw [hs] at hw
  calc (i.choose pq.1 : ℝ) * (‖((dHol hΩ)^[pq.1] a).fn x‖ * ‖((dHol hΩ)^[pq.2] b).fn x‖)
      ≤ (i.choose pq.1 : ℝ) * ((Ca pq.1 * ω₁ pq.1 x) * (Cb pq.2 * ω₂ pq.2 x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB (norm_nonneg _)
          (mul_nonneg (hCa0 _) (h₁ _ _ hx))) (Nat.cast_nonneg _)
    _ = (i.choose pq.1 : ℝ) * (Ca pq.1 * Cb pq.2) * (ω₁ pq.1 x * ω₂ pq.2 x) := by ring
    _ ≤ (i.choose pq.1 : ℝ) * (Ca pq.1 * Cb pq.2) * ω₃ i x :=
        mul_le_mul_of_nonneg_left hw
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCa0 _) (hCb0 _)))

/-- **Inclusions**: `Cls ω₁ ⊆ Cls ω₂` when `ω₁ ≤ c ω₂`. -/
theorem Cls.mono {S : Set ℂ} {ω₁ ω₂ : ℕ → ℂ → ℝ} (h₁ : ∀ i x, x ∈ S → 0 ≤ ω₁ i x) (c : ℝ)
    (hω : ∀ i x, x ∈ S → ω₁ i x ≤ c * ω₂ i x) {a : Hol Ω} (ha : a ∈ Cls hΩ S ω₁) :
    a ∈ Cls hΩ S ω₂ := by
  intro i
  obtain ⟨C, hC0, hC⟩ := Cls.bound_abs h₁ ha i
  refine ⟨C * c, fun x hx => (hC x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hω i x hx) hC0

/-- **Derivatives**: `∂ₓ (Cls ω₁) ⊆ Cls ω₂` when `ω₁(i + 1) ≤ ω₂(i)`. -/
theorem Cls.dHol_mem {S : Set ℂ} {ω₁ ω₂ : ℕ → ℂ → ℝ} (h₁ : ∀ i x, x ∈ S → 0 ≤ ω₁ i x)
    (hω : ∀ i x, x ∈ S → ω₁ (i + 1) x ≤ ω₂ i x) {a : Hol Ω} (ha : a ∈ Cls hΩ S ω₁) :
    dHol hΩ a ∈ Cls hΩ S ω₂ := by
  intro i
  obtain ⟨C, hC0, hC⟩ := Cls.bound_abs h₁ ha (i + 1)
  refine ⟨C, fun x hx => ?_⟩
  rw [← Function.iterate_succ_apply]
  exact (hC x hx).trans (mul_le_mul_of_nonneg_left (hω i x hx) hC0)

/-- The weights `ω_i(x) = |x|^{-k-i}`. -/
def wk (k : ℕ) : ℕ → ℂ → ℝ := fun i x => ‖x‖⁻¹ ^ (k + i)

theorem wk_nonneg (k i : ℕ) (x : ℂ) : 0 ≤ wk k i x := by
  unfold wk
  positivity

theorem wk_mul (k l a b : ℕ) (x : ℂ) : wk k a x * wk l b x = wk (k + l) (a + b) x := by
  unfold wk
  rw [← pow_add]
  congr 1
  omega

theorem wk_succ (k i : ℕ) (x : ℂ) : wk k (i + 1) x = wk (k + 1) i x := by
  unfold wk
  congr 1
  omega

theorem wk_le {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (hx : δ ≤ ‖x‖) {k l : ℕ} (hlk : l ≤ k) (i : ℕ) :
    wk k i x ≤ δ⁻¹ ^ (k - l) * wk l i x := by
  unfold wk
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hδ hx
  have h1 : ‖x‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hx
  rw [show k + i = (k - l) + (l + i) by omega, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)

/-! ## The classes in `TR Ω` -/

variable (hΩ)

/-- **All Fourier modes in `Cls ω`.** -/
def ClsP (S : Set ℂ) (ω : ℕ → ℂ → ℝ) : Submodule ℂ (TR Ω) where
  carrier := {P | ∀ n, P.coeff n ∈ Cls hΩ S ω}
  add_mem' {P Q} hP hQ n := by
    rw [coeff_add, Finsupp.add_apply]
    exact (Cls hΩ S ω).add_mem (hP n) (hQ n)
  zero_mem' n := by
    rw [coeff_zero, Finsupp.zero_apply]
    exact (Cls hΩ S ω).zero_mem
  smul_mem' c P hP n := by
    rw [coeff_smul, Finsupp.smul_apply]
    exact (Cls hΩ S ω).smul_mem c (hP n)

variable {hΩ}

theorem mem_ClsP {S : Set ℂ} {ω : ℕ → ℂ → ℝ} {P : TR Ω} :
    P ∈ ClsP hΩ S ω ↔ ∀ n, P.coeff n ∈ Cls hΩ S ω := Iff.rfl

theorem single_mem_ClsP {S : Set ℂ} {ω : ℕ → ℂ → ℝ} (m : ℤ) {a : Hol Ω}
    (ha : a ∈ Cls hΩ S ω) : single m a ∈ ClsP hΩ S ω := by
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact (Cls hΩ S ω).zero_mem

theorem ClsP.mul_mem {S : Set ℂ} {ω₁ ω₂ ω₃ : ℕ → ℂ → ℝ}
    (h₁ : ∀ i x, x ∈ S → 0 ≤ ω₁ i x) (h₂ : ∀ i x, x ∈ S → 0 ≤ ω₂ i x)
    (hω : ∀ a b x, x ∈ S → ω₁ a x * ω₂ b x ≤ ω₃ (a + b) x) {P Q : TR Ω}
    (hP : P ∈ ClsP hΩ S ω₁) (hQ : Q ∈ ClsP hΩ S ω₂) : P * Q ∈ ClsP hΩ S ω₃ := by
  intro n
  rw [coeff_mul_apply_left, Finsupp.sum]
  exact Submodule.sum_mem _ fun m _ => Cls.mul_mem h₁ h₂ hω (hP m) (hQ _)

theorem ClsP.mono {S : Set ℂ} {ω₁ ω₂ : ℕ → ℂ → ℝ} (h₁ : ∀ i x, x ∈ S → 0 ≤ ω₁ i x) (c : ℝ)
    (hω : ∀ i x, x ∈ S → ω₁ i x ≤ c * ω₂ i x) {P : TR Ω} (hP : P ∈ ClsP hΩ S ω₁) :
    P ∈ ClsP hΩ S ω₂ := fun n => Cls.mono h₁ c hω (hP n)

theorem ClsP.DxR_mem {S : Set ℂ} {ω₁ ω₂ : ℕ → ℂ → ℝ} (h₁ : ∀ i x, x ∈ S → 0 ≤ ω₁ i x)
    (hω : ∀ i x, x ∈ S → ω₁ (i + 1) x ≤ ω₂ i x) {P : TR Ω} (hP : P ∈ ClsP hΩ S ω₁) :
    DxR hΩ P ∈ ClsP hΩ S ω₂ := fun n => by
  rw [coeff_DxR]
  exact Cls.dHol_mem h₁ hω (hP n)

theorem ClsP.DθR_mem {S : Set ℂ} {ω : ℕ → ℂ → ℝ} {P : TR Ω} (hP : P ∈ ClsP hΩ S ω) :
    DθR P ∈ ClsP hΩ S ω := fun n => by
  rw [coeff_DθR]
  exact (Cls hΩ S ω).smul_mem _ (hP n)

theorem ClsP.algebraMap_mul_mem {S : Set ℂ} {ω : ℕ → ℂ → ℝ} (c : ℂ) {P : TR Ω}
    (hP : P ∈ ClsP hΩ S ω) : algebraMap ℂ (TR Ω) c * P ∈ ClsP hΩ S ω := by
  rw [← Algebra.smul_def]
  exact (ClsP hΩ S ω).smul_mem c hP

/-- `|e^{inθ}|`-sums: the elements of `ClsP ω` are bounded by `C ω₀` on `S`. -/
theorem ClsP.bound_evC {S : Set ℂ} {ω : ℕ → ℂ → ℝ} (hS : S ⊆ Ω) {P : TR Ω}
    (hP : P ∈ ClsP hΩ S ω) : ∃ C : ℝ, ∀ x ∈ S, ∀ θ : ℝ, ‖evC P x θ‖ ≤ C * ω 0 x := by
  have hc : ∀ n, ∃ C, ∀ x ∈ S, ‖extO (P.coeff n).fn x‖ ≤ C * ω 0 x := fun n => by
    obtain ⟨C, hC⟩ := hP n 0
    exact ⟨C, fun x hx => by rw [extO_of_mem _ (hS hx)]; exact hC ⟨x, hS hx⟩ hx⟩
  choose C hC using hc
  refine ⟨∑ n ∈ P.coeff.support, C n, fun x hx θ => ?_⟩
  rw [evC_eq_sum, Finsupp.sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_cexp_int_mul_I, mul_one]
  exact hC n x hx

end Cls

/-! ## The subalgebra `O(1/|x|)` with derivatives, and the ideal `O(|x|^{-2})` -/

section Sub

variable {Ω : Set ℂ} (hΩ : IsOpen Ω) {S : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hS : ∀ x ∈ S, δ ≤ ‖x‖)

theorem wk_nonneg' (k : ℕ) : ∀ i x, x ∈ S → 0 ≤ wk k i x := fun i x _ => wk_nonneg k i x

include hδ hS in
theorem ClsP.mul_mem_wk {k l m : ℕ} (hm : m ≤ k + l) {P Q : TR Ω}
    (hP : P ∈ ClsP hΩ S (wk k)) (hQ : Q ∈ ClsP hΩ S (wk l)) : P * Q ∈ ClsP hΩ S (wk m) := by
  have h := ClsP.mul_mem (ω₃ := wk (k + l)) (wk_nonneg' k) (wk_nonneg' l)
    (fun a b x _ => (wk_mul k l a b x).le) hP hQ
  exact ClsP.mono (wk_nonneg' (k + l)) _ (fun i x hx => wk_le hδ (hS x hx) hm i) h

theorem ClsP.DxR_mem_wk {k : ℕ} {P : TR Ω} (hP : P ∈ ClsP hΩ S (wk k)) :
    DxR hΩ P ∈ ClsP hΩ S (wk (k + 1)) :=
  ClsP.DxR_mem (wk_nonneg' k) (fun i x _ => (wk_succ k i x).le) hP

include hδ hS in
theorem ClsP.mono_wk {k l : ℕ} (hlk : l ≤ k) {P : TR Ω} (hP : P ∈ ClsP hΩ S (wk k)) :
    P ∈ ClsP hΩ S (wk l) :=
  ClsP.mono (wk_nonneg' k) _ (fun i x hx => wk_le hδ (hS x hx) hlk i) hP

/-- **`O(1/|x|)` with all derivatives** (with `|x| ≥ δ > 0` on `S`), a non-unital subalgebra. -/
def subW : NonUnitalSubalgebra ℂ (TR Ω) where
  toSubmodule := ClsP hΩ S (wk 1)
  mul_mem' hP hQ := ClsP.mul_mem_wk hΩ hδ hS (by norm_num) hP hQ

theorem mem_subW {P : TR Ω} : P ∈ subW hΩ hδ hS ↔ P ∈ ClsP hΩ S (wk 1) := Iff.rfl

theorem subW_DxR {P : TR Ω} (hP : P ∈ subW hΩ hδ hS) : DxR hΩ P ∈ subW hΩ hδ hS :=
  ClsP.mono_wk hΩ hδ hS (by norm_num) (ClsP.DxR_mem_wk hΩ hP)

end Sub

/-! ## Borel functions `O(s^m)` at zero -/

/-- **`f(s) = O(s^m)` at zero.** -/
def BigOs (f : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, ∀ s : ℂ, ‖s‖ ≤ ρ → ‖f s‖ ≤ C * ‖s‖ ^ m

theorem BigOs.abs {f : ℂ → ℂ} {m : ℕ} (h : BigOs f m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ ρ → ‖f s‖ ≤ C * ‖s‖ ^ m := by
  obtain ⟨ρ, hρ, C, hC⟩ := h
  exact ⟨ρ, hρ, |C|, abs_nonneg C, fun s hs => (hC s hs).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem BigOs.zero (m : ℕ) : BigOs (fun _ => 0) m := ⟨1, one_pos, 0, fun s _ => by simp⟩

theorem BigOs.congr {f g : ℂ → ℂ} {m : ℕ} (h : BigOs f m) (e : f = g) : BigOs g m := e ▸ h

theorem BigOs.add {f g : ℂ → ℂ} {m : ℕ} (hf : BigOs f m) (hg : BigOs g m) :
    BigOs (fun s => f s + g s) m := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁0, hC₁⟩ := hf.abs
  obtain ⟨ρ₂, hρ₂, C₂, hC₂0, hC₂⟩ := hg.abs
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, C₁ + C₂, fun s hs => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ s (hs.trans (min_le_left _ _)))
    (hC₂ s (hs.trans (min_le_right _ _))))

theorem BigOs.const_mul {f : ℂ → ℂ} {m : ℕ} (c : ℂ) (hf : BigOs f m) :
    BigOs (fun s => c * f s) m := by
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := hf.abs
  refine ⟨ρ, hρ, ‖c‖ * C, fun s hs => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg c)

theorem BigOs.neg {f : ℂ → ℂ} {m : ℕ} (hf : BigOs f m) : BigOs (fun s => -f s) m :=
  (hf.const_mul (-1)).congr (funext fun s => by ring)

theorem BigOs.sum {ι : Type*} (S : Finset ι) {F : ι → ℂ → ℂ} {m : ℕ}
    (h : ∀ i ∈ S, BigOs (F i) m) : BigOs (fun s => ∑ i ∈ S, F i s) m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (BigOs.zero m).congr (funext fun s => by simp)
  | insert a S ha ih =>
    have h1 := (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h1.congr (funext fun s => by rw [Finset.sum_insert ha])

theorem BigOs.mono {f : ℂ → ℂ} {m m' : ℕ} (hf : BigOs f m') (h : m ≤ m') : BigOs f m := by
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := hf.abs
  refine ⟨min ρ 1, lt_min hρ one_pos, C, fun s hs => (hC s (hs.trans (min_le_left _ _))).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg s) (hs.trans (min_le_right _ _)) h) hC0

theorem BigOs.neg_pow_mul {f : ℂ → ℂ} {m : ℕ} (hf : BigOs f m) (k : ℕ) :
    BigOs (fun s => (-s) ^ k * f s) (m + k) := by
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := hf.abs
  refine ⟨ρ, hρ, C, fun s hs => ?_⟩
  rw [norm_mul, norm_pow, norm_neg, pow_add]
  calc ‖s‖ ^ k * ‖f s‖ ≤ ‖s‖ ^ k * (C * ‖s‖ ^ m) :=
        mul_le_mul_of_nonneg_left (hC s hs) (by positivity)
    _ = C * (‖s‖ ^ m * ‖s‖ ^ k) := by ring

theorem BigOs.div_sub {f : ℂ → ℂ} {m : ℕ} (hf : BigOs f m) {n : ℤ} (hn : n ≠ 0) :
    BigOs (fun s => f s / (((n : ℝ) : ℂ) - s)) m := by
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := hf.abs
  refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), 2 * C, fun s hs => ?_⟩
  have hs1 : ‖s‖ ≤ 1 / 2 := hs.trans (min_le_right _ _)
  have hn1 : (1 : ℝ) ≤ ‖((n : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn
  have hd : (1 / 2 : ℝ) ≤ ‖((n : ℝ) : ℂ) - s‖ := by
    have := norm_sub_norm_le ((n : ℝ) : ℂ) s
    linarith
  rw [norm_div]
  rw [div_le_iff₀ (by linarith)]
  calc ‖f s‖ ≤ C * ‖s‖ ^ m := hC s (hs.trans (min_le_left _ _))
    _ = 2 * C * ‖s‖ ^ m * (1 / 2) := by ring
    _ ≤ 2 * C * ‖s‖ ^ m * ‖((n : ℝ) : ℂ) - s‖ :=
        mul_le_mul_of_nonneg_left hd (by positivity)

/-- Functions of `𝔸₂` are bounded near zero. -/
theorem ClassA.bigOs_zero {f : ℂ → ℂ} (hf : ClassA 2 f) : BigOs f 0 := by
  obtain ⟨C, K, hC⟩ := hf.bound 1 one_pos
  exact ⟨1, one_pos, _, ClassA.bound_ball hC⟩

/-- `f = s · (dslope f 0)`: functions of `𝔸₂` vanishing at zero are `O(s)`. -/
theorem ClassA.bigOs_one {f : ℂ → ℂ} (hf : ClassA 2 f) (h0 : f 0 = 0) : BigOs f 1 := by
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := (hf.dslope two_pos).bigOs_zero.abs
  refine ⟨ρ, hρ, C, fun s hs => ?_⟩
  have h := sub_smul_dslope f 0 s
  rw [sub_zero, smul_eq_mul, h0, sub_zero] at h
  rw [← h, norm_mul, pow_one, mul_comm]
  have := hC s hs
  rw [pow_zero, mul_one] at this
  exact mul_le_mul_of_nonneg_right this (norm_nonneg s)

/-- **`dslope` lowers the order at zero by one.** -/
theorem ClassA.bigOs_dslope {f : ℂ → ℂ} (hf : ClassA 2 f) {m : ℕ} (h : BigOs f (m + 1)) :
    BigOs (_root_.dslope f 0) m := by
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := h.abs
  have hf0 : f 0 = 0 := by
    have := hC 0 (by simp [hρ.le])
    rw [norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hne : ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ ρ → ‖_root_.dslope f 0 s‖ ≤ C * ‖s‖ ^ m := by
    intro s hs0 hs
    rw [dslope_of_ne _ hs0, slope_def_field, hf0, sub_zero, sub_zero, norm_div]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    rw [div_le_iff₀ hs']
    calc ‖f s‖ ≤ C * ‖s‖ ^ (m + 1) := hC s hs
      _ = C * ‖s‖ ^ m * ‖s‖ := by ring
  refine ⟨ρ, hρ, C, fun s hs => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · -- at zero, by continuity
    have hcont : ContinuousAt (_root_.dslope f 0) 0 :=
      ((hf.dslope two_pos).diff.differentiableAt
        ((isOpen_Omega 2).mem_nhds (zero_mem_Omega two_pos))).continuousAt
    have h1 : Tendsto (fun s => ‖_root_.dslope f 0 s‖) (𝓝[≠] (0 : ℂ))
        (𝓝 ‖_root_.dslope f 0 0‖) :=
      (hcont.norm.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℂ => C * ‖s‖ ^ m) (𝓝[≠] (0 : ℂ)) (𝓝 (C * ‖(0 : ℂ)‖ ^ m)) :=
      ((continuous_const.mul (continuous_norm.pow m)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    have hball : Metric.ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hρ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with s hs1 hs2
    rw [Metric.mem_ball, dist_zero_right] at hs2
    exact hne s hs1 hs2.le
  · exact hne s hs0 hs

/-- **Convolution adds the orders at zero** (plus one). -/
theorem BigOs.convA {f g : ℂ → ℂ} {a b : ℕ} (hf : BigOs f a) (hg : BigOs g b) :
    BigOs (convA f g) (a + b + 1) := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁0, hC₁⟩ := hf.abs
  obtain ⟨ρ₂, hρ₂, C₂, hC₂0, hC₂⟩ := hg.abs
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, C₁ * C₂, fun s hs => ?_⟩
  have hs₁ : ‖s‖ ≤ ρ₁ := hs.trans (min_le_left _ _)
  have hs₂ : ‖s‖ ≤ ρ₂ := hs.trans (min_le_right _ _)
  have hint : ‖∫ τ in (0 : ℝ)..1, f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)‖
      ≤ C₁ * C₂ * ‖s‖ ^ (a + b) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hτ1 : τ ≤ 1 := hτ.2
    have hn1 : ‖(τ : ℂ) * s‖ ≤ ‖s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0]
      exact mul_le_of_le_one_left (norm_nonneg s) hτ1
    have hn2 : ‖((1 - τ : ℝ) : ℂ) * s‖ ≤ ‖s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg s) (by linarith)
    rw [norm_mul, pow_add]
    calc ‖f ((τ : ℂ) * s)‖ * ‖g (((1 - τ : ℝ) : ℂ) * s)‖
        ≤ (C₁ * ‖(τ : ℂ) * s‖ ^ a) * (C₂ * ‖((1 - τ : ℝ) : ℂ) * s‖ ^ b) :=
          mul_le_mul (hC₁ _ (hn1.trans hs₁)) (hC₂ _ (hn2.trans hs₂)) (norm_nonneg _)
            (by positivity)
      _ ≤ (C₁ * ‖s‖ ^ a) * (C₂ * ‖s‖ ^ b) := by
          gcongr
      _ = C₁ * C₂ * (‖s‖ ^ a * ‖s‖ ^ b) := by ring
  rw [Separatrix.Laplace.convA, norm_mul]
  calc ‖s‖ * ‖∫ τ in (0 : ℝ)..1, f ((τ : ℂ) * s) * g (((1 - τ : ℝ) : ℂ) * s)‖
      ≤ ‖s‖ * (C₁ * C₂ * ‖s‖ ^ (a + b) * |(1 : ℝ) - 0|) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg s)
    _ = C₁ * C₂ * ‖s‖ ^ (a + b + 1) := by
        rw [sub_zero, abs_one, mul_one, pow_succ]
        ring

theorem bigOs_pow_div_fact (r : ℕ) :
    BigOs (fun t : ℂ => t ^ (r + 1) / (r.factorial : ℂ)) (r + 1) := by
  refine ⟨1, one_pos, 1, fun s _ => ?_⟩
  rw [norm_div, norm_pow, Complex.norm_natCast, one_mul]
  have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r)
  exact div_le_self (by positivity) h1

/-- **`Ê^{[n]}_{(j)}(s) = O(s²)` for `j ≥ 1`.** -/
theorem bigOs_EhatC (M : TrigPoly) (hM : M.Gap) {j : ℕ} (hj : j ≠ 0) (n : ℤ) :
    BigOs (EhatC M j n) 2 := by
  rw [EhatC_pos M hj]
  refine BigOs.sum _ fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have h := ((bigOs_pow_div_fact r).mono (show 1 ≤ r + 1 by omega)).convA
    (classA_YpowC' M hM r j n).bigOs_zero
  exact h

/-- **`Ŝ^{[0]}_{(j)}(s) = O(s²)`** when the mean of `p` is zero. -/
theorem bigOs_SC_zero (M p : TrigPoly) (hM : M.Gap) (hp0 : p.MeanZero) (j : ℕ) :
    BigOs (SC M p j 0) 2 := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    refine (BigOs.zero 2).congr (funext fun s => ?_)
    symm
    simp only [SC]
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = 0
    · subst hm
      rw [show p.coeff 0 = 0 from hp0]
      simp
    · rw [EhatC_zero_ne M (show (0 : ℤ) - m ≠ 0 by omega)]
      simp
  · refine BigOs.const_mul 2 (BigOs.sum _ fun m _ => ?_)
    exact (bigOs_EhatC M hM hj.ne' (0 - m)).const_mul _

/-- **The Borel functions of the modes of `B̃` are `O(s)` at zero.** -/
theorem bigOs_BtC (M p : TrigPoly) (hM : M.Gap) (hp0 : p.MeanZero) (j : ℕ) (n : ℤ) :
    BigOs (BtC M p j n) 1 := by
  unfold BtC
  split_ifs with hn
  · exact (classA_SC M p hM j 0).bigOs_dslope (bigOs_SC_zero M p hM hp0 j)
  · exact ((classA_SC M p hM j n).bigOs_one (SC_zero M p j n)).neg.div_sub hn

/-! ## The Borel functions `𝔸₂ ∪ 𝔸₂/(n - s)` -/

/-- The Borel functions `f ∈ 𝔸₂` and `ĝ(s)/(n - s)` with `ĝ ∈ 𝔸₂`, real `n ≠ 0`. -/
def KB (f : ℂ → ℂ) : Prop :=
  ClassA 2 f ∨ ∃ g : ℂ → ℂ, ∃ n : ℝ, ClassA 2 g ∧ n ≠ 0 ∧ f = fun s => g s / ((n : ℂ) - s)

theorem KB.neg_mul {f : ℂ → ℂ} (hf : KB f) : KB (fun s => -s * f s) := by
  rcases hf with hf | ⟨g, n, hg, hn, rfl⟩
  · exact Or.inl hf.neg_mul_id
  · refine Or.inr ⟨fun s => -s * g s, n, hg.neg_mul_id, hn, funext fun s => ?_⟩
    ring

theorem KB.neg_pow_mul {f : ℂ → ℂ} (hf : KB f) (k : ℕ) : KB (fun s => (-s) ^ k * f s) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := ih.neg_mul
    have e : (fun s => -s * ((-s) ^ k * f s)) = fun s => (-s) ^ (k + 1) * f s := by
      funext s
      ring
    rwa [e] at h

theorem KB_BtC (M p : TrigPoly) (hM : M.Gap) (j : ℕ) (n : ℤ) : KB (BtC M p j n) := by
  unfold BtC
  split_ifs with hn
  · exact Or.inl ((classA_SC M p hM j 0).dslope two_pos)
  · exact Or.inr ⟨fun s => -SC M p j n s, n, (classA_SC M p hM j n).neg,
      Int.cast_ne_zero.mpr hn, rfl⟩

namespace LapT

variable (L : LapT)

theorem adm_KB {f : ℂ → ℂ} (hf : KB f) : L.Adm f := by
  rcases hf with hf | ⟨g, n, hg, hn, rfl⟩
  · exact L.adm_classA hf
  · exact L.adm_div hg hn

/-- `∂ₓ 𝓛 f = 𝓛(-s f)` in `Hol Ω`. -/
theorem dHol_LHa_KB {f : ℂ → ℂ} (hf : KB f) :
    dHol L.isOpen (L.LHa f) = L.LHa (fun s => -s * f s) := by
  apply Hol.ext
  intro x
  rw [dHol_apply, L.LHa_apply (L.adm_KB hf.neg_mul)]
  have h : extO (L.LHa f).fn =ᶠ[𝓝 (x : ℂ)] L.T f :=
    eventually_of_mem (L.isOpen.mem_nhds x.property) fun y hy => by
      rw [extO_of_mem _ hy, L.LHa_apply (L.adm_KB hf)]
  rw [h.deriv_eq]
  exact (L.hasDerivAt_adm (L.adm_KB hf) x.property).deriv

theorem iterate_dHol_LHa {f : ℂ → ℂ} (hf : KB f) (i : ℕ) :
    (dHol L.isOpen)^[i] (L.LHa f) = L.LHa (fun s => (-s) ^ i * f s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, L.dHol_LHa_KB (hf.neg_pow_mul i)]
    congr 1
    funext s
    ring

/-- **The decay hypothesis on `S`**: the transforms of the Borel functions of `KB` that are
`O(s^m)` at zero are `O(|x|^{-m-1})` on `S`. -/
def DecayK (S : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, ∀ m : ℕ, KB f → BigOs f m → ∃ C : ℝ, ∀ x ∈ S, ‖L.T f x‖ ≤ C * ‖x‖⁻¹ ^ (m + 1)

/-- **The transform of an `O(s^m)` Borel function is `O(|x|^{-m-1})` with all derivatives.** -/
theorem LHa_mem_Cls {S : Set ℂ} (hdec : L.DecayK S) {f : ℂ → ℂ} {m : ℕ} (hf : KB f)
    (hm : BigOs f m) : L.LHa f ∈ Cls L.isOpen S (wk (m + 1)) := by
  intro i
  obtain ⟨C, hC⟩ := hdec _ (m + i) (hf.neg_pow_mul i) (hm.neg_pow_mul i)
  refine ⟨C, fun x hx => ?_⟩
  rw [L.iterate_dHol_LHa hf, L.LHa_apply (L.adm_KB (hf.neg_pow_mul i))]
  have e : wk (m + 1) i x = ‖(x : ℂ)‖⁻¹ ^ (m + i + 1) := by
    unfold wk
    congr 1
    omega
  rw [e]
  exact hC x hx

end LapT

/-! ## Coefficients of `F(x + Z)` in an ideal -/

section Ideal

variable {R : Type*} [CommRing R] [Algebra ℂ R] (A : NonUnitalSubalgebra ℂ R) (I : Submodule ℂ R)

theorem coeff_mul_mem_ideal (hAI : ∀ a ∈ A, ∀ b ∈ I, a * b ∈ I) {F G : R⟦X⟧}
    (hF : ∀ k, PowerSeries.coeff k F ∈ A) (hG : ∀ k, PowerSeries.coeff k G ∈ I) (n : ℕ) :
    PowerSeries.coeff n (F * G) ∈ I := by
  rw [PowerSeries.coeff_mul]
  exact Submodule.sum_mem _ fun q _ => hAI _ (hF _) _ (hG _)

theorem coeff_taylorC_mem_sub (D : Derivation ℂ R R) (hD : ∀ a ∈ I, D a ∈ I) {F : R⟦X⟧}
    (hF : ∀ k, PowerSeries.coeff k F ∈ I) (m n : ℕ) :
    PowerSeries.coeff n (taylorC D F m) ∈ I := by
  have hit : ∀ m n, PowerSeries.coeff n ((liftD D)^[m] F) ∈ I := by
    intro m
    induction m with
    | zero => exact hF
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply', coeff_liftD]
      exact hD _ (ih n)
  rw [taylorC, PowerSeries.coeff_C_mul, ← Algebra.smul_def]
  exact I.smul_mem _ (hit m n)

/-- **The coefficients of `F(x + Z)` lie in an ideal `I` of `A`** if those of `F` lie in `I` and
those of `Z` in `A`. -/
theorem coeff_tshift_mem_ideal (D : Derivation ℂ R R) (hD : ∀ a ∈ I, D a ∈ I)
    (hAI : ∀ a ∈ A, ∀ b ∈ I, a * b ∈ I) {Z F : R⟦X⟧} (hZ : ∀ k, PowerSeries.coeff k Z ∈ A)
    (hF : ∀ k, PowerSeries.coeff k F ∈ I) (n : ℕ) :
    PowerSeries.coeff n (tshift D Z F) ∈ I := by
  rw [tshift, evZ, PowerSeries.coeff_mk]
  refine Submodule.sum_mem _ fun m _ => ?_
  rcases m with _ | m
  · rw [pow_zero, one_mul, taylorC_zero]
    exact hF n
  · exact coeff_mul_mem_ideal A I hAI (coeff_pow_mem A hZ m)
      (coeff_taylorC_mem_sub I D hD hF (m + 1)) n

end Ideal

/-! ## The decay of `𝒵^±`, `B̃^±`, `B^±` and `W^±` -/

namespace LapT

variable (L : LapT) {M : TrigPoly} (p : TrigPoly) {S : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
  (hS : ∀ x ∈ S, δ ≤ ‖x‖)

theorem DecayK.classA {S : Set ℂ} (hdec : L.DecayK S) :
    ∀ f, ClassA 2 f → ∃ C, ∀ x ∈ S, ‖L.T f x‖ ≤ C / ‖x‖ := fun f hf => by
  obtain ⟨C, hC⟩ := hdec f 0 (Or.inl hf) hf.bigOs_zero
  exact ⟨C, fun x hx => by rw [div_eq_mul_inv, ← pow_one ‖x‖⁻¹]; exact hC x hx⟩

theorem yR_mem_ClsP (hM : M.Gap) (hdec : L.DecayK S) (j : ℕ) :
    L.yR M j ∈ ClsP L.isOpen S (wk 1) := by
  rw [yR, famR]
  refine Submodule.sum_mem _ fun n _ => single_mem_ClsP n ?_
  rw [← L.LHa_eq_LH (classA_YC' M hM j n)]
  exact L.LHa_mem_Cls hdec (Or.inl (classA_YC' M hM j n)) (classA_YC' M hM j n).bigOs_zero

include hδ hS in
/-- **`𝒵^±_j = O(1/|x|)`** with all derivatives. -/
theorem coeff_Zser_mem (hM : M.Gap) (hdec : L.DecayK S) (j : ℕ) :
    PowerSeries.coeff j (L.Zser M) ∈ subW L.isOpen hδ hS :=
  coeff_fixZ_mem (subW L.isOpen hδ hS) (DxR L.isOpen) (fun _ ha => subW_DxR L.isOpen hδ hS ha)
    (L.constantCoeff_Yser M)
    (fun k => by rw [coeff_Yser]; exact (mem_subW L.isOpen hδ hS).mpr (L.yR_mem_ClsP hM hdec k))
    j

/-- **`B̃^±_j = O(|x|^{-2})`** with all derivatives. -/
theorem coeff_Btser_mem (hM : M.Gap) (hp0 : p.MeanZero) (hdec : L.DecayK S)
    (E : ℕ → Finset ℤ) (j : ℕ) : PowerSeries.coeff j (L.Btser M p E) ∈ ClsP L.isOpen S (wk 2) := by
  rw [Btser, PowerSeries.coeff_mk]
  exact Submodule.sum_mem _ fun n _ => single_mem_ClsP n
    (L.LHa_mem_Cls hdec (KB_BtC M p hM j n) (bigOs_BtC M p hM hp0 j n))

include hδ hS in
/-- **`B^±_j = O(|x|^{-2})`** with all derivatives. -/
theorem coeff_Bser_mem (hM : M.Gap) (hp0 : p.MeanZero) (hdec : L.DecayK S)
    (E : ℕ → Finset ℤ) (j : ℕ) : PowerSeries.coeff j (L.Bser M p E) ∈ ClsP L.isOpen S (wk 2) :=
  coeff_tshift_mem_ideal (subW L.isOpen hδ hS) (ClsP L.isOpen S (wk 2)) (DxR L.isOpen)
    (fun _ ha => ClsP.mono_wk L.isOpen hδ hS (by norm_num) (ClsP.DxR_mem_wk L.isOpen ha))
    (fun _ ha _ hb => ClsP.mul_mem_wk L.isOpen hδ hS (k := 1) (l := 2) (by norm_num)
      ((mem_subW L.isOpen hδ hS).mp ha) hb)
    (fun k => L.coeff_Zser_mem hδ hS hM hdec k) (fun k => L.coeff_Btser_mem p hM hp0 hdec E k) j

/-- The coefficient `W^±_j` as a function of `(x, θ)`. -/
def Wt (M : TrigPoly) (E : ℕ → Finset ℤ) (j : ℕ) : ℂ → ℝ → ℂ :=
  evC (PowerSeries.coeff j (L.Wser M p E))

include hδ hS in
/-- **`W^±_j = O(1/|x|)`** on `S`. -/
theorem bound_Wt (hSΩ : S ⊆ L.Ω) (hM : M.Gap) (hp0 : p.MeanZero) (hdec : L.DecayK S)
    (E : ℕ → Finset ℤ) (j : ℕ) :
    ∃ C, ∀ x ∈ S, ∀ θ : ℝ, ‖L.Wt p M E j x θ‖ ≤ C / ‖x‖ := by
  have hB := L.coeff_Bser_mem p hδ hS hM hp0 hdec E j
  have hDB : DxR L.isOpen (PowerSeries.coeff j (L.Bser M p E)) ∈ ClsP L.isOpen S (wk 3) :=
    ClsP.DxR_mem_wk L.isOpen hB
  obtain ⟨C, hC⟩ := ClsP.bound_evC hSΩ hDB
  refine ⟨|C| / 4, fun x hx θ => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hδ (hS x hx)
  rw [Wt, Wser, PowerSeries.coeff_C_mul, coeff_liftD, pow_two, evC_mul, evC_mul, evC_mul,
    evC_algebraMap (hSΩ hx), evC_coordR (hSΩ hx)]
  have he := (hC x hx θ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (wk_nonneg 3 0 x))
  unfold wk at he
  rw [norm_mul, norm_mul, norm_mul]
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4]
  calc 1 / 4 * (‖x‖ * ‖x‖) * ‖evC (DxR L.isOpen (PowerSeries.coeff j (L.Bser M p E))) x θ‖
      ≤ 1 / 4 * (‖x‖ * ‖x‖) * (|C| * ‖x‖⁻¹ ^ (3 + 0)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = |C| / 4 / ‖x‖ := by
        have hx3 : ‖x‖ ^ 3 ≠ 0 := by positivity
        rw [add_zero, inv_pow]
        field_simp

theorem reg_Wt {S : Set ℂ} (hSΩ : S ⊆ L.Ω) (M : TrigPoly) (E : ℕ → Finset ℤ) (j : ℕ) :
    Reg S (L.Wt p M E j) :=
  reg_evC L.isOpen _ hSΩ

end LapT

end Separatrix.Laplace
