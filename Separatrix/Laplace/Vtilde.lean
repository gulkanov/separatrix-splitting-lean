module

public import Separatrix.Laplace.SeriesY
public import Separatrix.Laplace.FormalClosed
public import Separatrix.Laplace.SectorBound

/-!
# The background `ṽ^±` and the identification (11.17) (Section 11.3, Step 3)

* `LapT.Zser`, `LapT.vser`: the solution `𝒵^±` of `𝒵 = Y^±(x + 𝒵)` and `ṽ^± = (𝒟Y^±)(x + 𝒵^±)`
  of (11.16); `LapT.vt j` is the coefficient `ṽ^±_j` as a function of `(x, θ)`.
* `LapT.eq_11_6_vser`: `ṽ^±` satisfies equation (11.6) with `g = M` (from (11.14) by
  `newton_to_gamma`); `LapT.vt_eq`: the same equation for the coefficients, in the form (11.7).
* `LapT.bound_vt`: `ṽ^±_j = O(1/|x|)` wherever the transforms of `𝔸₂` are (`LapT.subA`: the
  transforms form a subalgebra closed under `∂ₓ`, and the coefficients of `𝒵`, `ṽ` lie in it).
* `LapT.v_eq_vt`, `eq_11_17_U`, `eq_11_17_S`: **equality (11.17)** `v^u_j = ṽ^+_j` on `S^u`,
  `v^s_j = ṽ^-_j` on `S^s`, by Lemma 11.3 and induction on `j`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

theorem norm_cexp_int_mul_I (n : ℤ) (θ : ℝ) : ‖cexp ((n : ℂ) * θ * I)‖ = 1 := by
  rw [show (n : ℂ) * θ * I = ((n * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

section Coeff

variable {Ω : Set ℂ}

theorem coeff_coeffMapL (φ : ℤ → Hol Ω →ₗ[ℂ] Hol Ω) (P : TR Ω) (n : ℤ) :
    (coeffMapL φ P).coeff n = φ n (P.coeff n) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [map_add, coeff_add, Finsupp.add_apply, hP, hQ, coeff_add,
      Finsupp.add_apply, map_add]
  | single m a =>
    rw [coeffMapL_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [map_zero]

theorem coeff_DxR (hΩ : IsOpen Ω) (P : TR Ω) (n : ℤ) :
    (DxR hΩ P).coeff n = dHol hΩ (P.coeff n) :=
  coeff_coeffMapL _ P n

theorem coeff_DθR (P : TR Ω) (n : ℤ) : (DθR P).coeff n = (I * n : ℂ) • P.coeff n :=
  coeff_coeffMapL _ P n

theorem evC_eq_sum (P : TR Ω) (x : ℂ) (θ : ℝ) :
    evC P x θ = P.coeff.sum fun n a => extO a.fn x * cexp ((n : ℂ) * θ * I) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [evC_zero, coeff_zero, Finsupp.sum_zero_index]
  | add P Q hP hQ =>
    rw [evC_add, hP, hQ, coeff_add, Finsupp.sum_add_index']
    · intro n
      rw [Hol.fn_zero]
      simp [extO]
    · intro n a b
      rw [Hol.fn_add, extO_add, Pi.add_apply, add_mul]
  | single m a =>
    rw [evC_single, coeff_single, Finsupp.sum_single_index]
    rw [Hol.fn_zero]
    simp [extO]

end Coeff

namespace LapT

variable (L : LapT)

/-! ## The transforms form a subalgebra -/

theorem LH_zero : L.LH (fun _ => 0) = 0 :=
  Hol.ext fun x => by
    rw [L.LH_apply ClassA.zero, L.T_zero]
    rfl

/-- **The transforms `𝓛 f`, `f ∈ 𝔸₂`**, a non-unital subalgebra of `Hol Ω`. -/
def subA : NonUnitalSubalgebra ℂ (Hol L.Ω) where
  carrier := {a | ∃ g, ClassA 2 g ∧ a = L.LH g}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, (L.LH_add hf hg).symm⟩
  zero_mem' := ⟨fun _ => 0, ClassA.zero, L.LH_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.convA two_pos hg, (L.LH_conv hf hg).symm⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨_, hf.const_mul c, (L.LH_const_mul c hf).symm⟩

/-- The elements of `TR Ω` whose coefficients are transforms. -/
def subP : NonUnitalSubalgebra ℂ (TR L.Ω) where
  carrier := {P | ∀ n, P.coeff n ∈ L.subA}
  add_mem' {P Q} hP hQ n := L.subA.add_mem (hP n) (hQ n)
  zero_mem' _ := L.subA.zero_mem
  mul_mem' {P Q} hP hQ n := by
    rw [coeff_mul_apply_left, Finsupp.sum]
    exact sum_mem fun h _ => L.subA.mul_mem (hP h) (hQ _)
  smul_mem' c P hP n := L.subA.smul_mem c (hP n)

theorem mem_subP {P : TR L.Ω} : P ∈ L.subP ↔ ∀ n, P.coeff n ∈ L.subA := Iff.rfl

theorem single_mem_subP {m : ℤ} {a : Hol L.Ω} (ha : a ∈ L.subA) : single m a ∈ L.subP := by
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact L.subA.zero_mem

theorem famR_mem (E : Finset ℤ) {g : ℤ → ℂ → ℂ} (hg : ∀ n, ClassA 2 (g n)) :
    L.famR E g ∈ L.subP :=
  L.subP.sum_mem fun n _ => L.single_mem_subP ⟨g n, hg n, rfl⟩

theorem DxR_mem {P : TR L.Ω} (hP : P ∈ L.subP) : DxR L.isOpen P ∈ L.subP := by
  intro n
  rw [coeff_DxR]
  obtain ⟨g, hg, hgP⟩ := hP n
  rw [hgP, L.dHol_LH hg]
  exact ⟨_, hg.neg_mul_id, rfl⟩

theorem DθR_mem {P : TR L.Ω} (hP : P ∈ L.subP) : DθR P ∈ L.subP := by
  intro n
  rw [coeff_DθR]
  exact L.subA.smul_mem _ (hP n)

/-- **The elements of `subP` are `O(1/|x|)`** wherever the transforms of `𝔸₂` are. -/
theorem bound_evC {S : Set ℂ} (hS : S ⊆ L.Ω)
    (hdec : ∀ f, ClassA 2 f → ∃ C, ∀ x ∈ S, ‖L.T f x‖ ≤ C / ‖x‖) {P : TR L.Ω}
    (hP : P ∈ L.subP) : ∃ C, ∀ x ∈ S, ∀ θ : ℝ, ‖evC P x θ‖ ≤ C / ‖x‖ := by
  have hc : ∀ n, ∃ C, ∀ x ∈ S, ‖extO (P.coeff n).fn x‖ ≤ C / ‖x‖ := by
    intro n
    obtain ⟨g, hg, hgP⟩ := hP n
    obtain ⟨C, hC⟩ := hdec g hg
    exact ⟨C, fun x hx => by rw [hgP, L.extO_LH hg (hS hx)]; exact hC x hx⟩
  choose C hC using hc
  refine ⟨∑ n ∈ P.coeff.support, C n, fun x hx θ => ?_⟩
  rw [evC_eq_sum, Finsupp.sum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_cexp_int_mul_I, mul_one]
  exact hC n x hx

/-! ## `𝒵^±`, `ṽ^±` and equation (11.6) -/

variable (M : TrigPoly)

/-- **`𝒵^±`**: the solution of `𝒵 = Y^±(x + 𝒵)`. -/
def Zser : (TR L.Ω)⟦X⟧ := fixZ (DxR L.isOpen) (L.Yser M)

/-- **`ṽ^± = (𝒟Y^±)(x + 𝒵^±)`** (11.16). -/
def vser : (TR L.Ω)⟦X⟧ :=
  tshift (DxR L.isOpen) (L.Zser M) (calD (DxR L.isOpen) DθR (L.Yser M))

/-- The coefficient `ṽ^±_j` as a function of `(x, θ)` (zero outside `Ω`). -/
def vt (j : ℕ) : ℂ → ℝ → ℂ := evC (PowerSeries.coeff j (L.vser M))

theorem yR_zero : L.yR M 0 = 0 := by
  have hz : ∀ n, YC M 0 n = fun _ => 0 := fun n => funext fun s => by
    rw [YC]
    simp
  simp only [yR, famR, hz, L.LH_zero, single_zero, Finset.sum_const_zero]

theorem constantCoeff_Yser : PowerSeries.constantCoeff (L.Yser M) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Yser, L.yR_zero]

variable {M}

/-- **Equation (11.6) with `g = M` for `ṽ^±`**:
`x [(1 - ṽ) ṽₓ - i ṽ_θ] = 2ṽ - ṽ² + zM`. -/
theorem eq_11_6_vser (hM0 : M.MeanZero) (hM : M.Gap) :
    PowerSeries.C (coordR L.Ω) * ((1 - L.vser M) * liftD (DxR L.isOpen) (L.vser M)
        - PowerSeries.C (algebraMap ℂ (TR L.Ω) I) * liftD DθR (L.vser M))
      = 2 * L.vser M - L.vser M ^ 2 + PowerSeries.X * PowerSeries.C (L.MR M) :=
  newton_to_gamma (DxR L.isOpen) DθR (DθR_DxR L.isOpen) (DxR_coordR L.isOpen)
    (DxR_trigR L.isOpen _ _) (L.constantCoeff_Yser M) (L.eq_11_14 hM0 hM)

theorem coeff_zero_vser : PowerSeries.coeff 0 (L.vser M) = 0 := by
  rw [vser, tshift, evZ, PowerSeries.coeff_mk]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, taylorC_zero]
  rw [coeff_calD, coeff_Yser, L.yR_zero]
  simp [calDR]

theorem vt_zero (x : ℂ) (θ : ℝ) : L.vt M 0 x θ = 0 := by
  rw [vt, L.coeff_zero_vser, evC_zero]

/-- The coefficient of `z^j` of equation (11.6) for `ṽ^±` in `TR Ω`. -/
theorem coeff_eq_11_6 (hM0 : M.MeanZero) (hM : M.Gap) (j : ℕ) :
    coordR L.Ω * (DxR L.isOpen (PowerSeries.coeff j (L.vser M))
        - ∑ p ∈ antidiagonal j, PowerSeries.coeff p.1 (L.vser M)
          * DxR L.isOpen (PowerSeries.coeff p.2 (L.vser M))
        - algebraMap ℂ (TR L.Ω) I * DθR (PowerSeries.coeff j (L.vser M)))
      = (PowerSeries.coeff j (L.vser M) + PowerSeries.coeff j (L.vser M))
        - ∑ p ∈ antidiagonal j, PowerSeries.coeff p.1 (L.vser M) * PowerSeries.coeff p.2 (L.vser M)
        + (if j = 1 then L.MR M else 0) := by
  have h := congrArg (PowerSeries.coeff j) (L.eq_11_6_vser hM0 hM)
  simp only [two_mul, sq, sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_C_mul,
    coeff_X_mul_C] at h
  simp only [PowerSeries.coeff_mul, coeff_liftD] at h
  rw [← h]

/-- **Equation (11.7) for `ṽ^±_j`** (the form of `Sol.eq` with `t = 0`). -/
theorem vt_eq (hM0 : M.MeanZero) (hM : M.Gap) (j : ℕ) {x : ℂ} (hx : x ∈ L.Ω) (θ : ℝ) :
    x * (deriv (fun y => L.vt M j y θ) x - I * deriv (fun θ' => L.vt M j x θ') θ)
        - 2 * L.vt M j x θ
      = x * ∑ kl ∈ antidiagonal j, L.vt M kl.1 x θ * deriv (fun y => L.vt M kl.2 y θ) x
        - ∑ kl ∈ antidiagonal j, L.vt M kl.1 x θ * L.vt M kl.2 x θ
        + if j = 1 then M.evalC θ else 0 := by
  have h := congrArg (fun P => evC P x θ) (L.coeff_eq_11_6 hM0 hM j)
  simp only [evC_mul, evC_sub, evC_add, evC_sum, evC_coordR hx] at h
  simp only [vt, deriv_evC_x L.isOpen _ hx, deriv_evC_θ]
  rw [evC_algebraMap hx] at h
  have hM' : evC (if j = 1 then L.MR M else 0) x θ = if j = 1 then M.evalC θ else 0 := by
    split_ifs
    · rw [MR, evC_trigR hx]
      rfl
    · exact evC_zero x θ
  rw [hM'] at h
  linear_combination h

/-! ## The bound and the identification -/

theorem coeff_vser_mem (hM : M.Gap) (j : ℕ) : PowerSeries.coeff j (L.vser M) ∈ L.subP := by
  have hY : ∀ k, PowerSeries.coeff k (L.Yser M) ∈ L.subP := fun k => by
    rw [coeff_Yser]
    exact L.famR_mem _ fun n => classA_YC' M hM k n
  have hD : ∀ a ∈ L.subP, DxR L.isOpen a ∈ L.subP := fun a ha => L.DxR_mem ha
  have hZ := coeff_fixZ_mem L.subP (DxR L.isOpen) hD (L.constantCoeff_Yser M) hY
  have hDY := coeff_calD_mem L.subP (DxR L.isOpen) DθR hD (fun a ha => L.DθR_mem ha) hY
  exact coeff_tshift_mem L.subP (DxR L.isOpen) hD hZ hDY j

/-- **`ṽ^±_j = O(1/|x|)`** wherever the transforms of `𝔸₂` are. -/
theorem bound_vt (hM : M.Gap) {S : Set ℂ} (hS : S ⊆ L.Ω)
    (hdec : ∀ f, ClassA 2 f → ∃ C, ∀ x ∈ S, ‖L.T f x‖ ≤ C / ‖x‖) (j : ℕ) :
    ∃ C, ∀ x ∈ S, ∀ θ : ℝ, ‖L.vt M j x θ‖ ≤ C / ‖x‖ :=
  L.bound_evC hS hdec (L.coeff_vser_mem hM j)

theorem reg_vt {S : Set ℂ} (hS : S ⊆ L.Ω) (j : ℕ) : Reg S (L.vt M j) :=
  reg_evC L.isOpen _ hS

/-- **Equality (11.17)**: a solution family of (11.7) for the profiles `M + t p` whose domain
`D 0` lies in `Ω` and on which the transforms of `𝔸₂` are `O(1/|x|)` has `v_j = ṽ_j` on `D 0`. -/
theorem v_eq_vt (hM0 : M.MeanZero) (hM : M.Gap) {Mf p : ℂ → ℂ} (S : Sol Mf p)
    (hMf : ∀ θ : ℝ, Mf θ = M.evalC θ) (hD : S.D 0 ⊆ L.Ω)
    (hdec : ∀ f, ClassA 2 f → ∃ C, ∀ x ∈ S.D 0, ‖L.T f x‖ ≤ C / ‖x‖) (j : ℕ) :
    ∀ x ∈ S.D 0, ∀ θ : ℝ, S.v j x θ = L.vt M j x θ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hU := S.isOpen 0
    have hregv : Reg (S.D 0) (S.v j) := S.reg_v j
    have hregt : Reg (S.D 0) (L.vt M j) := L.reg_vt hD j
    -- the terms of the right side of (11.7) agree
    have hterm : ∀ x ∈ S.D 0, ∀ θ : ℝ, ∀ kl ∈ antidiagonal j,
        S.v kl.1 x θ * deriv (fun y => S.v kl.2 y θ) x
            = L.vt M kl.1 x θ * deriv (fun y => L.vt M kl.2 y θ) x
          ∧ S.v kl.1 x θ * S.v kl.2 x θ = L.vt M kl.1 x θ * L.vt M kl.2 x θ := by
      intro x hx θ kl hkl
      have hs := mem_antidiagonal.mp hkl
      have hv0 : ∀ y ∈ S.D 0, S.v 0 y θ = 0 := fun y hy => S.zero 0 y hy θ
      have hdv0 : deriv (fun y => S.v 0 y θ) x = 0 := by
        have h : (fun y => S.v 0 y θ) =ᶠ[𝓝 x] fun _ => 0 :=
          eventually_of_mem (hU.mem_nhds hx) fun y hy => hv0 y hy
        rw [h.deriv_eq, deriv_const]
      have hdt0 : deriv (fun y => L.vt M 0 y θ) x = 0 := by
        simp only [L.vt_zero, deriv_const]
      rcases Nat.eq_zero_or_pos kl.1 with h1 | h1
      · rw [h1, hv0 x hx, L.vt_zero]
        simp
      rcases Nat.eq_zero_or_pos kl.2 with h2 | h2
      · rw [h2, hv0 x hx, L.vt_zero, hdv0, hdt0]
        simp
      have ha : kl.1 < j := by omega
      have hb : kl.2 < j := by omega
      have hd : deriv (fun y => S.v kl.2 y θ) x = deriv (fun y => L.vt M kl.2 y θ) x := by
        have h : (fun y => S.v kl.2 y θ) =ᶠ[𝓝 x] fun y => L.vt M kl.2 y θ :=
          eventually_of_mem (hU.mem_nhds hx) fun y hy => ih kl.2 hb y hy θ
        exact h.deriv_eq
      rw [ih kl.1 ha x hx θ, ih kl.2 hb x hx θ, hd]
      exact ⟨rfl, rfl⟩
    -- the difference solves the homogeneous equation
    have heq : ∀ x ∈ S.D 0, ∀ θ : ℝ,
        x * (deriv (fun y => S.v j y θ - L.vt M j y θ) x
          - I * deriv (fun θ' => S.v j x θ' - L.vt M j x θ') θ)
          - 2 * (S.v j x θ - L.vt M j x θ) = 0 := by
      intro x hx θ
      have hv : x * (deriv (fun y => S.v j y θ) x - I * deriv (fun θ' => S.v j x θ') θ)
            - 2 * S.v j x θ
          = x * ∑ kl ∈ antidiagonal j, S.v kl.1 x θ * deriv (fun y => S.v kl.2 y θ) x
            - ∑ kl ∈ antidiagonal j, S.v kl.1 x θ * S.v kl.2 x θ
            + if j = 1 then Mf θ + ((0 : ℝ) : ℂ) * p θ else 0 := S.eq 0 x hx θ j
      simp only [ofReal_zero, zero_mul, add_zero] at hv
      have ht := L.vt_eq hM0 hM j (hD hx) θ
      rw [deriv_fun_sub (hregv.diff_x x hx θ) (hregt.diff_x x hx θ),
        deriv_fun_sub (hregv.diff_θ x hx θ) (hregt.diff_θ x hx θ)]
      have hs1 := Finset.sum_congr rfl fun kl hkl => (hterm x hx θ kl hkl).1
      have hs2 := Finset.sum_congr rfl fun kl hkl => (hterm x hx θ kl hkl).2
      rw [hs1, hs2, hMf θ] at hv
      linear_combination hv - ht
    -- the bound
    obtain ⟨C₁, hC₁⟩ := S.bound 0 j
    obtain ⟨C₂, hC₂⟩ := L.bound_vt hM hD hdec j
    have hb : ∀ x ∈ S.D 0, x ≠ 0 → ∀ θ : ℝ,
        ‖S.v j x θ - L.vt M j x θ‖ ≤ (C₁ + C₂) / ‖x‖ := by
      intro x hx _ θ
      rw [add_div]
      exact (norm_sub_le _ _).trans (add_le_add (hC₁ x hx θ) (hC₂ x hx θ))
    obtain ⟨x₀, α, hα, hrays⟩ := S.rays {0}
    have h0 : (0 : ℝ) ∈ ({0} : Finset ℝ) := Finset.mem_singleton_self 0
    have hzero := lemma_11_3_reg hU (S.convex 0).isPreconnected
      (fun t ht => (hrays 0 h0 t ht).1) hα (fun t ht => (hrays 0 h0 t ht).2)
      (hregv.sub hregt) hb heq
    intro x hx θ
    exact sub_eq_zero.mp (hzero x hx θ)

end LapT

/-! ## Equality (11.17) for the sectors of (E2) -/

section Family

variable {M : TrigPoly} {p : ℂ → ℂ} (H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p θ))

/-- **Equality (11.17) on `S^u`**: `v^u_j = ṽ^+_j`. -/
theorem eq_11_17_U (hM0 : M.MeanZero) (hM : M.Gap) (j : ℕ) :
    ∀ x ∈ (H 0).domU, ∀ θ : ℝ, (solU H).v j x θ = lapPlus.vt M j x θ :=
  lapPlus.v_eq_vt hM0 hM (solU H) (fun _ => rfl) (H 0).domU_subset_Dplus
    (fun _ hf => (H 0).decayU hf) j

/-- **Equality (11.17) on `S^s`**: `v^s_j = ṽ^-_j`. -/
theorem eq_11_17_S (hM0 : M.MeanZero) (hM : M.Gap) (j : ℕ) :
    ∀ x ∈ (H 0).domS, ∀ θ : ℝ, (solS H).v j x θ = lapMinus.vt M j x θ :=
  lapMinus.v_eq_vt hM0 hM (solS H) (fun _ => rfl) (H 0).domS_subset_Dminus
    (fun _ hf => (H 0).decayS hf) j

end Family

end Separatrix.Laplace
