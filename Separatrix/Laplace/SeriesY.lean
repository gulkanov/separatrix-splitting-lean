module

public import Separatrix.Laplace.LapT
public import Separatrix.Laplace.YCmode

/-!
# The series `Y^±` and equation (11.14) (Section 11.3, Step 2)

* `mv P n x`: the value at `x` of the coefficient of `e^{inθ}` of `P ∈ TR Ω`; `TR_ext`, `mv_mul`
  (the convolution of the modes).
* `famR L E g = Σ_{n ∈ E} e^{inθ} 𝓛 g_n`; `calDR_famR`: on the mode `n` the operator
  `𝒟 = ∂ₓ - i∂_θ` multiplies the transform by `n - s`.
* `T_kconv`: the transform of the convolution with the kernel of (1.10) is
  `𝓛f 𝓛((n₂-s)² g) + 𝓛((n₁-s)² f) 𝓛g - 2 𝓛((n₁-s) f) 𝓛((n₂-s) g)`, that is, the bilinear form
  `f 𝒟²g + g 𝒟²f - 2 𝒟f 𝒟g` on the modes `n₁`, `n₂`.
* `Yser L M`: the series `Y^± = Σ_j z^j Σ_n e^{inθ} 𝓛^± Ŷ^{[n]}_{(j)}` of (11.13), and
  `eq_11_14`: **equation (11.14)** `ξ 𝒟²Y - 2𝒟Y = zM + Y 𝒟²Y - (𝒟Y)²`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

/-! ## The coefficients of the modes -/

section Modes

variable {Ω : Set ℂ}

/-- The value at `x ∈ Ω` of the coefficient of `e^{inθ}` of `P ∈ TR Ω`. -/
def mv (P : TR Ω) (n : ℤ) (x : Ω) : ℂ := (P.coeff n).fn x

theorem mv_zero (n : ℤ) (x : Ω) : mv (0 : TR Ω) n x = 0 := rfl

theorem mv_add (P Q : TR Ω) (n : ℤ) (x : Ω) : mv (P + Q) n x = mv P n x + mv Q n x := rfl

theorem mv_sub (P Q : TR Ω) (n : ℤ) (x : Ω) : mv (P - Q) n x = mv P n x - mv Q n x := rfl

theorem mv_sum {ι : Type*} (S : Finset ι) (P : ι → TR Ω) (n : ℤ) (x : Ω) :
    mv (∑ i ∈ S, P i) n x = ∑ i ∈ S, mv (P i) n x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mv_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mv_add, ih]

theorem mv_single (m : ℤ) (a : Hol Ω) (n : ℤ) (x : Ω) :
    mv (single m a) n x = if m = n then a.fn x else 0 := by
  unfold mv
  rw [coeff_single, Finsupp.single_apply]
  split_ifs <;> rfl

theorem mv_sum_single (E : Finset ℤ) (g : ℤ → Hol Ω) (n : ℤ) (x : Ω) :
    mv (∑ m ∈ E, single m (g m)) n x = if n ∈ E then (g n).fn x else 0 := by
  rw [mv_sum]
  simp_rw [mv_single]
  exact Finset.sum_ite_eq' E n fun m => (g m).fn x

/-- **The modes of a product**: `(P Q)_n = Σ_m P_m Q_{n-m}`. -/
theorem mv_mul (P Q : TR Ω) {S : Finset ℤ} (hS : P.coeff.support ⊆ S) (n : ℤ) (x : Ω) :
    mv (P * Q) n x = ∑ m ∈ S, mv P m x * mv Q (n - m) x := by
  unfold mv
  rw [coeff_mul_apply_left, Finsupp.sum_of_support_subset P.coeff hS
    (fun h r => r * Q.coeff (-h + n)) fun m _ => zero_mul _, Hol.fn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [neg_add_eq_sub]
  rfl

theorem mv_single_zero_mul (a : Hol Ω) (P : TR Ω) (n : ℤ) (x : Ω) :
    mv (single 0 a * P) n x = a.fn x * mv P n x := by
  unfold mv
  rw [coeff_single_zero_mul]
  rfl

theorem mv_algebraMap_mul (c : ℂ) (P : TR Ω) (n : ℤ) (x : Ω) :
    mv (algebraMap ℂ (TR Ω) c * P) n x = c * mv P n x := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, mv_single_zero_mul]
  rfl

theorem mv_coordR_mul (P : TR Ω) (n : ℤ) (x : Ω) :
    mv (coordR Ω * P) n x = (x : ℂ) * mv P n x := by
  rw [coordR, mv_single_zero_mul]
  rfl

theorem TR_ext {P Q : TR Ω} (h : ∀ n x, mv P n x = mv Q n x) : P = Q :=
  AddMonoidAlgebra.ext (Finsupp.ext fun n => Hol.ext fun x => h n x)

theorem support_sum_single_subset (E : Finset ℤ) (g : ℤ → Hol Ω) :
    (∑ m ∈ E, single m (g m)).coeff.support ⊆ E := by
  intro n hn
  by_contra h
  rw [Finsupp.mem_support_iff, coeff_sum, Finsupp.finsetSum_apply] at hn
  apply hn
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with hmn
  · exact absurd (hmn ▸ hm) h
  · rfl

theorem mv_trigR (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) (x : Ω) :
    mv (trigR Ω s c) n x = if n ∈ s then c n else 0 := by
  rw [trigR, mv_sum_single]
  split_ifs <;> rfl

/-- `𝒟 = ∂ₓ - i∂_θ` on `TR Ω`. -/
def calDR (hΩ : IsOpen Ω) (P : TR Ω) : TR Ω := DxR hΩ P - algebraMap ℂ (TR Ω) I * DθR P

theorem coeff_calD (hΩ : IsOpen Ω) (F : (TR Ω)⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j (calD (DxR hΩ) DθR F) = calDR hΩ (PowerSeries.coeff j F) := by
  rw [calD, map_sub, PowerSeries.coeff_C_mul, coeff_liftD, coeff_liftD]
  rfl

end Modes

/-! ## Sums of transforms over the modes -/

namespace LapT

variable (L : LapT)

/-- `Σ_{n ∈ E} e^{inθ} 𝓛 g_n`. -/
def famR (E : Finset ℤ) (g : ℤ → ℂ → ℂ) : TR L.Ω := ∑ n ∈ E, single n (L.LH (g n))

theorem support_famR (E : Finset ℤ) (g : ℤ → ℂ → ℂ) : (L.famR E g).coeff.support ⊆ E :=
  support_sum_single_subset E _

theorem mv_famR (E : Finset ℤ) {g : ℤ → ℂ → ℂ} (hg : ∀ n, ClassA 2 (g n))
    (hz : ∀ n, n ∉ E → ∀ s, g n s = 0) (n : ℤ) (x : L.Ω) :
    mv (L.famR E g) n x = L.T (g n) x := by
  rw [famR, mv_sum_single]
  split_ifs with hn
  · exact L.LH_apply (hg n) x
  · have h : g n = fun _ => 0 := funext (hz n hn)
    rw [h, L.T_zero]

/-- `𝓛((a + b s + c s²) f)` for a function given in this form. -/
theorem T_quad' {f : ℂ → ℂ} (hf : ClassA 2 f) (a b c : ℂ) {x : ℂ} (hx : x ∈ L.Ω) {F : ℂ → ℂ}
    (hF : ∀ s, F s = (a + b * s + c * s ^ 2) * f s) :
    L.T F x = a * L.T f x + b * L.T (fun s => s * f s) x + c * L.T (fun s => s ^ 2 * f s) x := by
  rw [show F = fun s => (a + b * s + c * s ^ 2) * f s from funext hF]
  exact L.T_quad hf a b c hx

/-- **On the mode `n` the operator `𝒟` multiplies the transform by `n - s`.** -/
theorem calDR_famR (E : Finset ℤ) {g : ℤ → ℂ → ℂ} (hg : ∀ n, ClassA 2 (g n)) :
    calDR L.isOpen (L.famR E g) = L.famR E (fun n s => ((n : ℂ) - s) * g n s) := by
  unfold calDR famR
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [DxR_single, DθR_single, L.dHol_LH (hg n), AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, single_mul_single, zero_add, ← single_sub]
  congr 1
  have hA : ClassA 2 (fun s => ((n : ℂ) - s) * g n s) := (hg n).sub_mul n
  apply Hol.ext
  intro x
  change (L.LH (fun s => -s * g n s)).fn x - I * ((I * n) * (L.LH (g n)).fn x)
    = (L.LH (fun s => ((n : ℂ) - s) * g n s)).fn x
  rw [L.LH_apply (hg n).neg_mul_id, L.LH_apply (hg n), L.LH_apply hA,
    L.T_quad' (hg n) 0 (-1) 0 x.property (F := fun s => -s * g n s) fun s => by ring,
    L.T_quad' (hg n) (n : ℂ) (-1) 0 x.property (F := fun s => ((n : ℂ) - s) * g n s)
      fun s => by ring]
  linear_combination (-(n : ℂ) * L.T (g n) x) * I_mul_I

/-- **The transform of the convolution with the kernel of (1.10)**: on the modes `n₁`, `n₂` it is
the bilinear form `f 𝒟²g + g 𝒟²f - 2 𝒟f 𝒟g`. -/
theorem T_kconv {f g : ℂ → ℂ} (hf : ClassA 2 f) (hg : ClassA 2 g) (n₁ n₂ : ℂ) {x : ℂ}
    (hx : x ∈ L.Ω) :
    L.T (kconv (n₁ - n₂) f g) x
      = L.T f x * L.T (fun s => (n₂ - s) * ((n₂ - s) * g s)) x
        + L.T (fun s => (n₁ - s) * ((n₁ - s) * f s)) x * L.T g x
        - 2 * (L.T (fun s => (n₁ - s) * f s) x * L.T (fun s => (n₂ - s) * g s) x) := by
  set a := n₁ - n₂ with ha
  have hF₁ : ClassA 2 (fun u => (a - u) ^ 2 * f u) := by
    have h := (hf.sub_mul a).sub_mul a
    have e : (fun u => (a - u) * ((a - u) * f u)) = fun u => (a - u) ^ 2 * f u := by
      funext u
      ring
    rwa [e] at h
  have hF₂ : ClassA 2 (fun u => (a - u) * f u) := hf.sub_mul a
  have hG₂ : ClassA 2 (fun u => u * g u) := hg.mul_id
  have hG₃ : ClassA 2 (fun u => u ^ 2 * g u) := hg.pow_mul 2
  have hc₁ := hF₁.convA two_pos hg
  have hc₂ := hF₂.convA two_pos hG₂
  have hc₃ := hf.convA two_pos hG₃
  have hk : kconv a f g = fun t => (convA (fun u => (a - u) ^ 2 * f u) g t
      + 2 * convA (fun u => (a - u) * f u) (fun u => u * g u) t)
      + convA f (fun u => u ^ 2 * g u) t := rfl
  rw [hk, L.add (hc₁.add (hc₂.const_mul 2)) hc₃ hx, L.add hc₁ (hc₂.const_mul 2) hx,
    L.const_mul, L.conv hF₁ hg hx, L.conv hF₂ hG₂ hx, L.conv hf hG₃ hx,
    L.T_quad' hf (a ^ 2) (-2 * a) 1 hx (F := fun u => (a - u) ^ 2 * f u) fun s => by ring,
    L.T_quad' hf a (-1) 0 hx (F := fun u => (a - u) * f u) fun s => by ring,
    L.T_quad' hg 0 1 0 hx (F := fun u => u * g u) fun s => by ring,
    L.T_quad' hg 0 0 1 hx (F := fun u => u ^ 2 * g u) fun s => by ring,
    L.T_quad' hg (n₂ ^ 2) (-2 * n₂) 1 hx (F := fun s => (n₂ - s) * ((n₂ - s) * g s))
      fun s => by ring,
    L.T_quad' hf (n₁ ^ 2) (-2 * n₁) 1 hx (F := fun s => (n₁ - s) * ((n₁ - s) * f s))
      fun s => by ring,
    L.T_quad' hf n₁ (-1) 0 hx (F := fun s => (n₁ - s) * f s) fun s => by ring,
    L.T_quad' hg n₂ (-1) 0 hx (F := fun s => (n₂ - s) * g s) fun s => by ring, ha]
  ring

end LapT

/-- A sum over the antidiagonal whose end terms vanish is a sum over `0 < a < j`. -/
theorem sum_antidiagonal_eq_sum_Ioo {β : Type*} [AddCommMonoid β] (F : ℕ → ℕ → β) (j : ℕ)
    (h0 : ∀ b, F 0 b = 0) (h1 : ∀ a, F a 0 = 0) :
    ∑ p ∈ Finset.antidiagonal j, F p.1 p.2 = ∑ a ∈ Finset.Ioo 0 j, F a (j - a) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine Finset.sum_subset (fun a ha => ?_) fun a ha ha' => ?_
  · rw [Finset.mem_Ioo] at ha
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at ha
    rw [Finset.mem_Ioo] at ha'
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h]
      exact h0 _
    · have : a = j := by omega
      rw [this, Nat.sub_self]
      exact h1 _

/-! ## The series `Y^±` and equation (11.14) -/

theorem coeff_X_mul_C {R : Type*} [CommRing R] (j : ℕ) (a : R) :
    PowerSeries.coeff j (PowerSeries.X * PowerSeries.C a) = if j = 1 then a else 0 := by
  rcases j with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    simp

namespace LapT

variable (L : LapT) (M : TrigPoly)

/-- The coefficient of `z^j` of `Y^±` (11.13): `Σ_n e^{inθ} 𝓛 Ŷ^{[n]}_{(j)}`. -/
def yR (j : ℕ) : TR L.Ω := L.famR (ints (j * M.deg)) fun n => YC M j n

/-- **The series `Y^± = Σ_j z^j Σ_n e^{inθ} 𝓛^± Ŷ^{[n]}_{(j)}`** of (11.13). -/
def Yser : (TR L.Ω)⟦X⟧ := PowerSeries.mk (L.yR M)

/-- The profile `M(θ) = Σ_n M_n e^{inθ}` in `TR Ω`. -/
def MR : TR L.Ω := trigR L.Ω (Finset.Icc (-(M.deg : ℤ)) M.deg) fun n => (M.coeff n : ℂ)

theorem coeff_Yser (j : ℕ) : PowerSeries.coeff j (L.Yser M) = L.yR M j :=
  PowerSeries.coeff_mk _ _

variable {M}

theorem calDR_yR (hM : M.Gap) (j : ℕ) :
    calDR L.isOpen (L.yR M j)
      = L.famR (ints (j * M.deg)) fun n s => ((n : ℂ) - s) * YC M j n s :=
  L.calDR_famR _ fun n => classA_YC' M hM j n

theorem calDR_calDR_yR (hM : M.Gap) (j : ℕ) :
    calDR L.isOpen (calDR L.isOpen (L.yR M j))
      = L.famR (ints (j * M.deg)) fun n s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s) := by
  rw [L.calDR_yR hM, L.calDR_famR _ fun n => (classA_YC' M hM j n).sub_mul n]

theorem mv_yR (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    mv (L.yR M j) n x = L.T (YC M j n) x :=
  L.mv_famR _ (fun n => classA_YC' M hM j n) (fun n hn s => (YC_QC_eq_zero M j n hn).2 s) n x

theorem mv_calDR_yR (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    mv (calDR L.isOpen (L.yR M j)) n x = L.T (fun s => ((n : ℂ) - s) * YC M j n s) x := by
  rw [L.calDR_yR hM]
  exact L.mv_famR _ (fun n => (classA_YC' M hM j n).sub_mul n)
    (fun n hn s => by rw [(YC_QC_eq_zero M j n hn).2 s, mul_zero]) n x

theorem mv_calDR_calDR_yR (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    mv (calDR L.isOpen (calDR L.isOpen (L.yR M j))) n x
      = L.T (fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s)) x := by
  rw [L.calDR_calDR_yR hM]
  exact L.mv_famR _ (fun n => ((classA_YC' M hM j n).sub_mul n).sub_mul n)
    (fun n hn s => by rw [(YC_QC_eq_zero M j n hn).2 s, mul_zero, mul_zero]) n x

theorem support_yR {a j : ℕ} (h : a ≤ j) : (L.yR M a).coeff.support ⊆ ints (j * M.deg) :=
  (L.support_famR _ _).trans (ints_mono (Nat.mul_le_mul_right _ h))

theorem support_calDR_yR (hM : M.Gap) {a j : ℕ} (h : a ≤ j) :
    (calDR L.isOpen (L.yR M a)).coeff.support ⊆ ints (j * M.deg) := by
  rw [L.calDR_yR hM]
  exact (L.support_famR _ _).trans (ints_mono (Nat.mul_le_mul_right _ h))

theorem support_calDR_calDR_yR (hM : M.Gap) {a j : ℕ} (h : a ≤ j) :
    (calDR L.isOpen (calDR L.isOpen (L.yR M a))).coeff.support ⊆ ints (j * M.deg) := by
  rw [L.calDR_calDR_yR hM]
  exact (L.support_famR _ _).trans (ints_mono (Nat.mul_le_mul_right _ h))

theorem mv_MR (n : ℤ) (x : L.Ω) : mv (L.MR M) n x = M.coeff n := by
  rw [MR, mv_trigR]
  split_ifs with h
  · rfl
  · have h' : (M.deg : ℤ) < |n| := by
      rw [Finset.mem_Icc] at h
      rcases le_or_gt 0 n with hn | hn
      · rw [abs_of_nonneg hn]
        omega
      · rw [abs_of_neg hn]
        omega
    rw [M.coeff_eq_zero n h']
    simp

/-- The left side of (11.14) on the mode `n` of the order `j`: `M_n δ_{j1} + 𝓛 Q̂^{[n]}_{(j)}`
(multiplication by `ξ`, Lemma 11.6(1), and the mode identity). -/
theorem lhs_mode (hM0 : M.MeanZero) (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    (x : ℂ) * L.T (fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s)) x
      - (L.T (fun s => ((n : ℂ) - s) * YC M j n s) x
        + L.T (fun s => ((n : ℂ) - s) * YC M j n s) x)
      = (if j = 1 then (M.coeff n : ℂ) else 0) + L.T (QC M j n) x := by
  have hY := classA_YC' M hM j n
  have hQ := classA_QC' M hM j n
  have hF : ClassA 2 (fun s => ((n : ℂ) - s) ^ 2 * YC M j n s) := by
    have h := (hY.sub_mul n).sub_mul n
    have e : (fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s))
        = fun s => ((n : ℂ) - s) ^ 2 * YC M j n s := by
      funext s
      ring
    rwa [e] at h
  have hD : ClassA 2 (fun s => ((n : ℂ) - s) * YC M j n s) := hY.sub_mul n
  have e1 : (fun s => ((n : ℂ) - s) * (((n : ℂ) - s) * YC M j n s))
      = fun s => ((n : ℂ) - s) ^ 2 * YC M j n s := by
    funext s
    ring
  have hderiv : L.T (deriv fun s => ((n : ℂ) - s) ^ 2 * YC M j n s) x
      = L.T (fun s => QC M j n s + 2 * (((n : ℂ) - s) * YC M j n s)) x := by
    refine L.congr (fun s hs => ?_) x.property
    have hsΩ : s ∈ Omega 2 := fun h => absurd h hs
    have hs0 : s ≠ 0 := fun h => hs (by rw [h, zero_im])
    rw [(mode_identity M hM j n hsΩ hs0).deriv]
    ring
  rw [e1, L.mul_x hF x.property, hderiv, L.add hQ (hD.const_mul 2) x.property, L.const_mul,
    sq_mul_YC_zero M hM0 j n]
  ring

/-- `𝓛 Q̂^{[n]}_{(j)}` as a sum over the antidiagonal of transforms of the convolutions (1.10). -/
theorem T_QC (hM : M.Gap) (j : ℕ) (n : ℤ) (x : L.Ω) :
    L.T (QC M j n) x = 1 / 2 * ∑ p ∈ Finset.antidiagonal j, ∑ m ∈ ints (j * M.deg),
      L.T (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ)) (fun u => YC M p.1 m u)
        (fun u => YC M p.2 (n - m) u)) x := by
  have hk : ∀ a b : ℕ, ∀ m : ℤ, ClassA 2 (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ))
      (fun u => YC M a m u) (fun u => YC M b (n - m) u)) := fun a b m =>
    ClassA.kconv two_pos (classA_YC' M hM a m) (classA_YC' M hM b (n - m)) _
  have e : QC M j n = fun t => 1 / 2 * ∑ j₁ ∈ Finset.Ioo 0 j, ∑ m ∈ ints (j * M.deg),
      kconv ((m : ℂ) - ((n - m : ℤ) : ℂ)) (fun u => YC M j₁ m u)
        (fun u => YC M (j - j₁) (n - m) u) t := funext (QC_eq' M j n)
  rw [e, L.const_mul, L.T_sum _ (fun j₁ _ => ClassA.sum _ fun m _ => hk j₁ (j - j₁) m)
    x.property]
  congr 1
  rw [sum_antidiagonal_eq_sum_Ioo (fun a b => ∑ m ∈ ints (j * M.deg),
    L.T (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ)) (fun u => YC M a m u)
      (fun u => YC M b (n - m) u)) x) j]
  · refine Finset.sum_congr rfl fun j₁ _ => ?_
    exact L.T_sum _ (fun m _ => hk j₁ (j - j₁) m) x.property
  · intro b
    refine Finset.sum_eq_zero fun m _ => ?_
    have hz : (fun u => YC M 0 m u) = fun _ => 0 := by
      funext u
      rw [YC]
      simp
    rw [hz, kconv_zero_left, L.T_zero]
  · intro a
    refine Finset.sum_eq_zero fun m _ => ?_
    have hz : (fun u => YC M 0 (n - m) u) = fun _ => 0 := by
      funext u
      rw [YC]
      simp
    rw [hz, kconv_zero_right, L.T_zero]

/-- **Equation (11.14)**: `ξ 𝒟²Y - 2𝒟Y = zM + Y 𝒟²Y - (𝒟Y)²` for `Y = Y^±`, `𝒟 = ∂ₓ - i∂_θ`. -/
theorem eq_11_14 (hM0 : M.MeanZero) (hM : M.Gap) :
    PowerSeries.C (coordR L.Ω) * calD (DxR L.isOpen) DθR (calD (DxR L.isOpen) DθR (L.Yser M))
        - 2 * calD (DxR L.isOpen) DθR (L.Yser M)
      = PowerSeries.X * PowerSeries.C (L.MR M)
        + L.Yser M * calD (DxR L.isOpen) DθR (calD (DxR L.isOpen) DθR (L.Yser M))
        - calD (DxR L.isOpen) DθR (L.Yser M) ^ 2 := by
  -- the symmetrization `Y W = (Y W + W Y)/2`
  have hh : PowerSeries.C (algebraMap ℂ (TR L.Ω) (1 / 2)) * (2 : (TR L.Ω)⟦X⟧) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := TR L.Ω)) 2, ← map_ofNat (algebraMap ℂ (TR L.Ω)) 2,
      ← map_mul, ← map_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one, map_one]
  have hsym : ∀ W : (TR L.Ω)⟦X⟧, L.Yser M * W
      = PowerSeries.C (algebraMap ℂ (TR L.Ω) (1 / 2)) * (L.Yser M * W + W * L.Yser M) := by
    intro W
    rw [mul_comm W (L.Yser M), ← two_mul, ← mul_assoc, hh, one_mul]
  rw [hsym, sq]
  refine PowerSeries.ext fun j => TR_ext fun n x => ?_
  simp only [two_mul, map_sub, map_add, PowerSeries.coeff_C_mul, coeff_X_mul_C]
  simp only [PowerSeries.coeff_mul, coeff_calD, coeff_Yser, mv_sub, mv_add, mv_algebraMap_mul,
    mv_coordR_mul, mv_sum, L.mv_calDR_calDR_yR hM, L.mv_calDR_yR hM]
  rw [L.lhs_mode hM0 hM, L.T_QC hM]
  -- the modes of the products
  have hprod : ∀ p ∈ Finset.antidiagonal j,
      mv (L.yR M p.1 * calDR L.isOpen (calDR L.isOpen (L.yR M p.2))) n x
        + mv (calDR L.isOpen (calDR L.isOpen (L.yR M p.1)) * L.yR M p.2) n x
        - 2 * mv (calDR L.isOpen (L.yR M p.1) * calDR L.isOpen (L.yR M p.2)) n x
      = ∑ m ∈ ints (j * M.deg), L.T (kconv ((m : ℂ) - ((n - m : ℤ) : ℂ))
          (fun u => YC M p.1 m u) (fun u => YC M p.2 (n - m) u)) x := by
    intro p hp
    have ha : p.1 ≤ j := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [mv_mul _ _ (L.support_yR ha), mv_mul _ _ (L.support_calDR_calDR_yR hM ha),
      mv_mul _ _ (L.support_calDR_yR hM ha), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [L.mv_yR hM, L.mv_yR hM, L.mv_calDR_yR hM, L.mv_calDR_yR hM, L.mv_calDR_calDR_yR hM,
      L.mv_calDR_calDR_yR hM,
      L.T_kconv (classA_YC' M hM p.1 m) (classA_YC' M hM p.2 (n - m)) _ _ x.property]
  have hsum := Finset.sum_congr rfl hprod
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← hsum]
  split_ifs
  · rw [mv_MR]
    ring
  · rw [mv_zero]
    ring

end LapT

theorem DθR_coordR {Ω : Set ℂ} : DθR (coordR Ω) = 0 := by
  rw [coordR, DθR_single, Int.cast_zero, mul_zero, zero_smul, single_zero]

theorem calD_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) (F G : (TR Ω)⟦X⟧) :
    calD (DxR hΩ) DθR (F - G) = calD (DxR hΩ) DθR F - calD (DxR hΩ) DθR G := by
  simp only [calD, map_sub]
  ring

theorem calD_C_coordR {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    calD (DxR hΩ) DθR (PowerSeries.C (coordR Ω)) = 1 := by
  rw [calD, liftD_C, liftD_C, DxR_coordR, DθR_coordR, map_one, map_zero, mul_zero, sub_zero]

theorem calD_one {Ω : Set ℂ} (hΩ : IsOpen Ω) : calD (DxR hΩ) DθR (1 : (TR Ω)⟦X⟧) = 0 := by
  rw [calD, liftD_one, liftD_one, mul_zero, sub_zero]

/-- **Equation (11.15)** for `x = ξ - Y^±`: `(𝒟x)² - x 𝒟²x = 1 + zM`, equivalent to (11.14). -/
theorem LapT.eq_11_15 (L : LapT) {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.Gap) :
    calD (DxR L.isOpen) DθR (PowerSeries.C (coordR L.Ω) - L.Yser M) ^ 2
        - (PowerSeries.C (coordR L.Ω) - L.Yser M)
          * calD (DxR L.isOpen) DθR (calD (DxR L.isOpen) DθR
            (PowerSeries.C (coordR L.Ω) - L.Yser M))
      = 1 + PowerSeries.X * PowerSeries.C (L.MR M) := by
  rw [calD_sub, calD_C_coordR, calD_sub, calD_one]
  linear_combination L.eq_11_14 hM0 hM

end Separatrix.Laplace
