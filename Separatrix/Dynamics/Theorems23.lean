module

public import Separatrix.Dynamics.Theorem1
public import Separatrix.Laplace.Theorem2
public import Separatrix.Borel.Theorem3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Theorems 2 and 3 from Theorem 1

The paper derives the asymptotics (1.14) of Theorems 2 and 3 from
Theorem 1: for `f = cos α₁ + cos α₂` one has `A_f = -1` and `p_f = cos θ`, and the functions `G`,
`G_B` are bounded away from zero on the real axis, so the remainder `o(1)` of (1.7) becomes a
factor `1 + o(1)`.

* `TrigPoly2`: real even trigonometric polynomials in two angles; `TrigPoly2.Af` and
  `TrigPoly2.pf`: `A_f` and `p_f` of (1.6); `dilate2 m`: `M(θ) = m(2θ)` of (1.5).
* `fEx`: `f = cos α₁ + cos α₂`, with `Af_fEx : A_f = -1` and `pf_fEx : p_f = cos θ`;
  `dilate2_cos_two : M = cos 4θ` for `m = cos 2θ` and `dilate2_cos_one : M = cos 2θ` for
  `m = cos θ`.
* `DeltaF`, `Xfac`: the determinant `Δ(η^c, ε', η) = (Jg)² F` and the factor
  `η^{2c-1/2} exp[-πω₂/(2g√η)]` of (1.7).
* `rel_asymp`: the passage from `[a + o(1)] X` to `a X (1 + o(1))` and `re Δ > 0` when `a` is
  bounded below by a positive constant.
* `theorem_2_of_prop_2_1`, `theorem_3_of_prop_2_1`: **the asymptotics (1.14) of Theorems 2
  and 3 and the positivity of `Δ`**, from the conclusion of Proposition 2.1 for these data.
  For Theorem 2 the series (1.12) must converge on the real axis; under the hypotheses `H1`, `H2`
  of Theorem 4 it does (`gSummable_cos_four_of_H2`). For Theorem 3 it converges by
  `GB_summable`, and `GB_ge` gives `G_B ≥ κ₀ · 2π`.

The determinant `F` of the paper is real for real `τ` (Sections 5–6); here `F` is an arbitrary
complex function, so the positivity is stated for `re Δ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Trigonometric polynomials in two angles, `A_f`, `p_f`, `M` -/

theorem trigPoly_ext {P Q : TrigPoly} (hc : ∀ n, P.coeff n = Q.coeff n) (hd : P.deg = Q.deg) :
    P = Q := by
  rcases P with ⟨c₁, d₁, n₁, z₁⟩
  rcases Q with ⟨c₂, d₂, n₂, z₂⟩
  obtain rfl : c₁ = c₂ := funext hc
  obtain rfl : d₁ = d₂ := hd
  rfl

/-- A real even trigonometric polynomial in two angles,
`f(α) = Σ_{j,ℓ} f̂_{j,ℓ} e^{i(jα₁ + ℓα₂)}`. -/
structure TrigPoly2 where
  coeff : ℤ × ℤ → ℝ
  deg : ℕ
  coeff_neg : ∀ k, coeff (-k) = coeff k
  coeff_eq_zero : ∀ k : ℤ × ℤ, (deg : ℤ) < |k.1| ∨ (deg : ℤ) < |k.2| → coeff k = 0

namespace TrigPoly2

/-- `A_f = -Σ_j j² f̂_{j,0}` (formula (1.6)). -/
def Af (f : TrigPoly2) : ℝ :=
  -∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, (j : ℝ) ^ 2 * f.coeff (j, 0)

/-- `p_f(θ) = (f(0, θ) - f(0, θ + π))/2`, the odd harmonics of `θ ↦ f(0, θ)` (formula (1.6)):
`p̂_ℓ = Σ_j f̂_{j,ℓ}` for odd `ℓ` and `0` for even `ℓ`. -/
def pf (f : TrigPoly2) : TrigPoly where
  coeff ℓ := if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, ℓ) else 0
  deg := f.deg
  coeff_neg ℓ := by
    split_ifs with h1 h2 h2
    · refine Finset.sum_nbij' (fun j => -j) (fun j => -j) (fun j hj => ?_) (fun j hj => ?_)
        (fun j _ => neg_neg j) (fun j _ => neg_neg j) (fun j _ => ?_)
      · rw [Finset.mem_Icc] at hj ⊢
        constructor <;> omega
      · rw [Finset.mem_Icc] at hj ⊢
        constructor <;> omega
      · simpa using f.coeff_neg (-j, ℓ)
    · exfalso
      omega
    · exfalso
      omega
    · rfl
  coeff_eq_zero ℓ hℓ := by
    split_ifs
    · exact Finset.sum_eq_zero fun j _ => f.coeff_eq_zero _ (Or.inr hℓ)
    · rfl

end TrigPoly2

/-- `M(θ) = m(2θ)` (formula (1.5)): `M̂_n = m̂_{n/2}` for even `n` and `0` for odd `n`. -/
def dilate2 (m : TrigPoly) : TrigPoly where
  coeff n := if n % 2 = 0 then m.coeff (n / 2) else 0
  deg := 2 * m.deg
  coeff_neg n := by
    split_ifs with h1 h2 h2
    · rw [show -n / 2 = -(n / 2) by omega, m.coeff_neg]
    · exfalso
      omega
    · exfalso
      omega
    · rfl
  coeff_eq_zero n hn := by
    split_ifs with h
    · refine m.coeff_eq_zero _ ?_
      push_cast at hn
      rw [lt_abs] at hn ⊢
      omega
    · rfl

/-- **`f = cos α₁ + cos α₂`**. -/
def fEx : TrigPoly2 where
  coeff k := (if k.2 = 0 ∧ (k.1 = 1 ∨ k.1 = -1) then 1 / 2 else 0)
    + (if k.1 = 0 ∧ (k.2 = 1 ∨ k.2 = -1) then 1 / 2 else 0)
  deg := 1
  coeff_neg k := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    congr 1
    · exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    · exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  coeff_eq_zero k hk := by
    have hk' : 1 < k.1 ∨ 1 < -k.1 ∨ 1 < k.2 ∨ 1 < -k.2 := by
      simp only [Nat.cast_one, lt_abs] at hk
      tauto
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem Icc_fEx : Finset.Icc (-((fEx.deg : ℕ) : ℤ)) (fEx.deg : ℤ) = {-1, 0, 1} := by
  change Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1}
  decide

/-- **`A_f = -1`** for `f = cos α₁ + cos α₂`. -/
theorem Af_fEx : fEx.Af = -1 := by
  rw [TrigPoly2.Af, Icc_fEx, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [fEx]

/-- **`p_f = cos θ`** for `f = cos α₁ + cos α₂`. -/
theorem pf_fEx : fEx.pf = TrigPoly.cos 1 := by
  refine trigPoly_ext (fun ℓ => ?_) rfl
  change (if ℓ % 2 = 1 then ∑ j ∈ Finset.Icc (-((fEx.deg : ℕ) : ℤ)) (fEx.deg : ℤ),
    fEx.coeff (j, ℓ) else 0) = (TrigPoly.cos 1).coeff ℓ
  rw [Icc_fEx, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [fEx, TrigPoly.cos, Nat.cast_one]
  split_ifs <;> first | (exfalso; omega) | (norm_num; done) | simp_all

/-- `M = cos 4θ` for `m = cos 2θ`. -/
theorem dilate2_cos_two : dilate2 (TrigPoly.cos 2) = TrigPoly.cos 4 := by
  refine trigPoly_ext (fun n => ?_) rfl
  simp only [dilate2, TrigPoly.cos, Nat.cast_ofNat]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- `M = cos 2θ` for `m = cos θ`. -/
theorem dilate2_cos_one : dilate2 (TrigPoly.cos 1) = TrigPoly.cos 2 := by
  refine trigPoly_ext (fun n => ?_) rfl
  simp only [dilate2, TrigPoly.cos, Nat.cast_one, Nat.cast_ofNat]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-! ## The passage to `1 + o(1)` -/

/-- `Δ(η^c, ε', η) = (Jg)² F(h, μ, ν, τ)` with the parameters (2.1) and `ε = η^c`
(formula (2.6)). -/
def DeltaF (F : ℝ → ℝ → ℝ → ℂ → ℂ) (J g ω₁ ω₂ c η ε' : ℝ) : ℂ :=
  ((J * g) ^ 2 : ℂ) * F (g * √η / ω₂) (ε' / (J * g ^ 2)) (ω₁ * √η / g)
    ((η ^ c / (J * g ^ 2) : ℝ) : ℂ)

/-- The factor `η^{2c-1/2} exp[-πω₂/(2g√η)]` of formula (1.7). -/
def Xfac (g ω₂ c η : ℝ) : ℝ := η ^ (2 * c - 1 / 2) * Real.exp (-(π * ω₂ / (2 * g * √η)))

theorem eventually_Xfac_pos (g ω₂ c : ℝ) : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < Xfac g ω₂ c η := by
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact mul_pos (Real.rpow_pos_of_pos hη _) (Real.exp_pos _)

/-- **From `[a + o(1)] X` to `a X (1 + o(1))`.** If `a ≥ a₀ > 0` on `S`, `X > 0` eventually and
`‖Δ - a X‖ ≤ ε X` eventually for every `ε > 0`, then `‖Δ - a X‖ ≤ ε a X` eventually for every
`ε > 0`, and eventually `re Δ > 0`. -/
theorem rel_asymp {α β : Type*} {l : Filter α} {S : Set β} {Δ : α → β → ℂ} {a : β → ℝ}
    {X : α → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ b ∈ S, a₀ ≤ a b) (hX : ∀ᶠ x in l, 0 < X x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ b ∈ S, ‖Δ x b - (a b : ℂ) * (X x : ℂ)‖ ≤ ε * X x) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ b ∈ S,
        ‖Δ x b - (a b : ℂ) * (X x : ℂ)‖ ≤ ε * (a b * X x)) ∧
      ∀ᶠ x in l, ∀ b ∈ S, 0 < (Δ x b).re := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · filter_upwards [h (ε * a₀) (mul_pos hε ha₀), hX] with x hx hXx b hb
    calc ‖Δ x b - (a b : ℂ) * (X x : ℂ)‖ ≤ ε * a₀ * X x := hx b hb
      _ ≤ ε * a b * X x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha b hb) hε.le) hXx.le
      _ = ε * (a b * X x) := by ring
  · filter_upwards [h (a₀ / 2) (half_pos ha₀), hX] with x hx hXx b hb
    have h1 := (Complex.abs_re_le_norm _).trans (hx b hb)
    have h2 : (Δ x b - (a b : ℂ) * (X x : ℂ)).re = (Δ x b).re - a b * X x := by
      simp
    rw [h2] at h1
    have h3 := (abs_le.mp h1).1
    have h4 : a₀ * X x ≤ a b * X x := mul_le_mul_of_nonneg_right (ha b hb) hXx.le
    have h5 : 0 < a₀ * X x := mul_pos ha₀ hXx
    linarith

/-! ## Theorems 2 and 3 -/

/-- Under the hypotheses `H1`, `H2` of Theorem 4 the series (1.12) for `G_{cos 4θ, cos θ}`
converges on the real axis (Theorem 4, item (1)). -/
theorem gSummable_cos_four_of_H2
    {H : ∀ t : ℝ, H1 (fun θ => (TrigPoly.cos 4).evalC θ + t * (TrigPoly.cos 1).evalC θ)}
    (h2 : H2 H) (μ : ℝ) : GSummable (TrigPoly.cos 4) (TrigPoly.cos 1) μ :=
  ((theorem_4_item_1 h2 cos_four_meanZero cos_four_periodPi cos_one_oddHarmonics).2.2 μ).1

/-- **Theorem 2 from Proposition 2.1.** For `f = cos α₁ + cos α₂` and `m = cos 2θ` one has
`A_f = -1`, `p_f = cos θ` and `M = cos 4θ`. If the series (1.12) for `G = G_{cos 4θ, cos θ}`
converges on the real axis (by `gSummable_cos_four_of_H2` this follows from `H1`, `H2`), the
conclusion of Proposition 2.1 gives formula (1.14):
`Δ(η^c, ε', η) = (8ω₂/g³) G(μ) η^{2c-1/2} exp[-πω₂/(2g√η)] (1 + o(1))` as `η → 0+`, uniformly
in `|ε'| ≤ K`, and `re Δ > 0` for small `η`. -/
theorem theorem_2_of_prop_2_1 {F : ℝ → ℝ → ℝ → ℂ → ℂ} {P : ℕ}
    (hF : Prop21Concl F fEx.Af (fun μ => (Gfun (dilate2 (TrigPoly.cos 2)) fEx.pf μ : ℂ)) P)
    (hs : ∀ μ : ℝ, GSummable (TrigPoly.cos 4) (TrigPoly.cos 1) μ)
    {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : ((3 * P + 2 : ℕ) : ℝ) / 2 < c) {K : ℝ} (hK : 0 < K) :
    fEx.Af = -1 ∧ fEx.pf = TrigPoly.cos 1 ∧ dilate2 (TrigPoly.cos 2) = TrigPoly.cos 4 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
        ‖DeltaF F J g ω₁ ω₂ c η ε'
            - ((8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) :
                ℝ) : ℂ) * (Xfac g ω₂ c η : ℂ)‖
          ≤ ε * (8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2))
              * Xfac g ω₂ c η)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, 0 < (DeltaF F J g ω₁ ω₂ c η ε').re := by
  refine ⟨Af_fEx, pf_fEx, dilate2_cos_two, ?_⟩
  rw [Af_fEx, pf_fEx, dilate2_cos_two] at hF
  refine rel_asymp (l := 𝓝[>] (0 : ℝ)) (S := Icc (-K) K)
    (Δ := fun η ε' => DeltaF F J g ω₁ ω₂ c η ε')
    (a := fun ε' => 8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)))
    (X := Xfac g ω₂ c) (a₀ := 8 * ω₂ / g ^ 3 * (2 * π)) (by positivity)
    (fun ε' _ => mul_le_mul_of_nonneg_left (theorem_2_G (hs _)).2.2.2.2 (by positivity))
    (eventually_Xfac_pos g ω₂ c) (fun ε hε => ?_)
  filter_upwards [theorem_1_of_prop_2_1 hF hJ hg hω₂ hc hK hε] with η hη ε' hε'
  have e : ((8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) :
      ℝ) : ℂ) = -(8 * ω₂ / g ^ 3) * ((-1 : ℝ) : ℂ)
        * ((Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) : ℝ) : ℂ) := by
    push_cast
    ring
  change ‖DeltaF F J g ω₁ ω₂ c η ε'
      - ((8 * ω₂ / g ^ 3 * Gfun (TrigPoly.cos 4) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) :
          ℝ) : ℂ) * (Xfac g ω₂ c η : ℂ)‖ ≤ ε * Xfac g ω₂ c η
  rw [e]
  exact hη ε' hε'

/-- `G_B(μ) ≥ κ₀ · 2π` for all real `μ` (from the bounds (1.17) and `sinh λ ≥ λ`). -/
theorem GB_ge (μ : ℝ) : Certificate.kappa0 * (2 * π) ≤ GB μ := by
  obtain ⟨-, hpos, hneg, -⟩ := theorem_3_bounds
  have hk1 : Certificate.kappa0 ≤ 1 := by norm_num [Certificate.kappa0]
  have hk0 : 0 ≤ Certificate.kappa0 := by norm_num [Certificate.kappa0]
  rcases le_or_gt 0 μ with hμ | hμ
  · calc Certificate.kappa0 * (2 * π) ≤ 1 * (2 * π) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = 2 * π := one_mul _
      _ ≤ GB μ := hpos μ hμ
  · have hl : 0 < |μ| / √8 := div_pos (abs_pos.mpr hμ.ne) (by positivity)
    have hs : 1 ≤ Real.sinh (|μ| / √8) / (|μ| / √8) := by
      rw [le_div_iff₀ hl, one_mul]
      exact Real.self_le_sinh_iff.mpr hl.le
    calc Certificate.kappa0 * (2 * π) = Certificate.kappa0 * (2 * π) * 1 := (mul_one _).symm
      _ ≤ Certificate.kappa0 * (2 * π) * (Real.sinh (|μ| / √8) / (|μ| / √8)) :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg hk0 (by positivity))
      _ ≤ GB μ := hneg μ hμ

/-- **Theorem 3 from Proposition 2.1.** For `f = cos α₁ + cos α₂` and `m = cos θ` one has
`M = cos 2θ`, and the conclusion of Proposition 2.1 gives formula (1.14) with `G_B` in place of
`G`: `Δ(η^c, ε', η) = (8ω₂/g³) G_B(μ) η^{2c-1/2} exp[-πω₂/(2g√η)] (1 + o(1))` as `η → 0+`,
uniformly in `|ε'| ≤ K`, and `re Δ > 0` for small `η`. -/
theorem theorem_3_of_prop_2_1 {F : ℝ → ℝ → ℝ → ℂ → ℂ} {P : ℕ}
    (hF : Prop21Concl F fEx.Af (fun μ => (Gfun (dilate2 (TrigPoly.cos 1)) fEx.pf μ : ℂ)) P)
    {J g ω₁ ω₂ c : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂)
    (hc : ((3 * P + 2 : ℕ) : ℝ) / 2 < c) {K : ℝ} (hK : 0 < K) :
    dilate2 (TrigPoly.cos 1) = TrigPoly.cos 2 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K,
        ‖DeltaF F J g ω₁ ω₂ c η ε'
            - ((8 * ω₂ / g ^ 3 * GB (ε' / (J * g ^ 2)) : ℝ) : ℂ) * (Xfac g ω₂ c η : ℂ)‖
          ≤ ε * (8 * ω₂ / g ^ 3 * GB (ε' / (J * g ^ 2)) * Xfac g ω₂ c η)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε' ∈ Icc (-K) K, 0 < (DeltaF F J g ω₁ ω₂ c η ε').re := by
  refine ⟨dilate2_cos_one, ?_⟩
  rw [Af_fEx, pf_fEx, dilate2_cos_one] at hF
  have hk0 : 0 < Certificate.kappa0 := by norm_num [Certificate.kappa0]
  refine rel_asymp (l := 𝓝[>] (0 : ℝ)) (S := Icc (-K) K)
    (Δ := fun η ε' => DeltaF F J g ω₁ ω₂ c η ε')
    (a := fun ε' => 8 * ω₂ / g ^ 3 * GB (ε' / (J * g ^ 2)))
    (X := Xfac g ω₂ c) (a₀ := 8 * ω₂ / g ^ 3 * (Certificate.kappa0 * (2 * π)))
    (mul_pos (by positivity) (mul_pos hk0 (by positivity)))
    (fun ε' _ => mul_le_mul_of_nonneg_left (GB_ge _) (by positivity))
    (eventually_Xfac_pos g ω₂ c) (fun ε hε => ?_)
  filter_upwards [theorem_1_of_prop_2_1 hF hJ hg hω₂ hc hK hε] with η hη ε' hε'
  have e : ((8 * ω₂ / g ^ 3 * GB (ε' / (J * g ^ 2)) : ℝ) : ℂ) = -(8 * ω₂ / g ^ 3)
      * ((-1 : ℝ) : ℂ) * ((Gfun (TrigPoly.cos 2) (TrigPoly.cos 1) (ε' / (J * g ^ 2)) : ℝ) : ℂ) := by
    rw [GB]
    push_cast
    ring
  change ‖DeltaF F J g ω₁ ω₂ c η ε'
      - ((8 * ω₂ / g ^ 3 * GB (ε' / (J * g ^ 2)) : ℝ) : ℂ) * (Xfac g ω₂ c η : ℂ)‖
        ≤ ε * Xfac g ω₂ c η
  rw [e]
  exact hη ε' hε'

end Separatrix.Dynamics
