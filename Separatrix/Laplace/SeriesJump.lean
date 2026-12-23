module

public import Separatrix.Laplace.SeriesW

/-!
# The jump `B^+ - B^-` on the real axis (Section 11.4, Step 5)

* `map_tshift`, `map_fixZ`: algebra homomorphisms commuting with the derivations commute with the
  Taylor shift and with the solution of `Z = Y(x + Z)`.
* `resHol`, `resTR`: restriction of holomorphic functions (and of their Fourier polynomials) to a
  smaller open set; they commute with `∂ₓ` and `∂_θ`. Both `TR Dplus` and `TR Dminus` restrict to
  the right half-plane `RHP`, where `B^+` and `B^-` can be compared.
* `coeff_tshift_sub_self_mem`, `coeff_tshift_sub_tshift_mem`, `coeff_fixZ_sub_mem`: the differences
  `F(x + Z) - F`, `F(x + Z₁) - F(x + Z₂)` and `𝒵₁ - 𝒵₂` lie in an ideal `I` of `A` when the data
  do.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

/-! ## Homomorphisms commuting with the derivations -/

section Map

variable {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
  (D : Derivation ℂ R R) (D' : Derivation ℂ R' R') (φ : R →ₐ[ℂ] R')
  (hφ : ∀ a, φ (D a) = D' (φ a))

include hφ in
theorem map_liftD (F : R⟦X⟧) :
    PowerSeries.map (φ : R →+* R') (liftD D F) = liftD D' (PowerSeries.map (φ : R →+* R') F) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_liftD, coeff_liftD, PowerSeries.coeff_map]
  exact hφ _

include hφ in
theorem map_iterate_liftD (m : ℕ) (F : R⟦X⟧) :
    PowerSeries.map (φ : R →+* R') ((liftD D)^[m] F)
      = (liftD D')^[m] (PowerSeries.map (φ : R →+* R') F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_liftD D D' φ hφ, ih]

include hφ in
theorem map_taylorC (F : R⟦X⟧) (m : ℕ) :
    PowerSeries.map (φ : R →+* R') (taylorC D F m)
      = taylorC D' (PowerSeries.map (φ : R →+* R') F) m := by
  rw [taylorC, taylorC, map_mul, PowerSeries.map_C, map_iterate_liftD D D' φ hφ]
  congr 2
  exact φ.commutes _

theorem map_evZ (Z : R⟦X⟧) (c : ℕ → R⟦X⟧) :
    PowerSeries.map (φ : R →+* R') (evZ Z c)
      = evZ (PowerSeries.map (φ : R →+* R') Z) fun m => PowerSeries.map (φ : R →+* R') (c m) := by
  ext n
  rw [evZ, evZ, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← PowerSeries.coeff_map, map_mul, map_pow]

include hφ in
/-- **The Taylor shift commutes with `φ`.** -/
theorem map_tshift (Z F : R⟦X⟧) :
    PowerSeries.map (φ : R →+* R') (tshift D Z F)
      = tshift D' (PowerSeries.map (φ : R →+* R') Z) (PowerSeries.map (φ : R →+* R') F) := by
  rw [tshift, tshift, map_evZ]
  congr 1
  funext m
  exact map_taylorC D D' φ hφ F m

include hφ in
/-- **The solution of `Z = Y(x + Z)` commutes with `φ`.** -/
theorem map_fixZ {Y : R⟦X⟧} (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.map (φ : R →+* R') (fixZ D Y) = fixZ D' (PowerSeries.map (φ : R →+* R') Y) := by
  have hY' : PowerSeries.constantCoeff (PowerSeries.map (φ : R →+* R') Y) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY, map_zero]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : PowerSeries.coeff n (PowerSeries.map (φ : R →+* R') (fixZ D Y))
        = PowerSeries.coeff n (tshift D' (PowerSeries.map (φ : R →+* R') (fixZ D Y))
          (PowerSeries.map (φ : R →+* R') Y)) := by
      conv_lhs => rw [fixZ_eq D hY]
      rw [map_tshift D D' φ hφ]
    rw [h1, fixZ_eq D' hY']
    exact coeff_tshift_congr D' hY' fun k hk => ih k hk

end Map

/-! ## Restriction to a smaller open set -/

section Res

variable {Ω Ω' : Set ℂ} (h : Ω' ⊆ Ω)

theorem res_mem (f : Hol Ω) : (fun x : Ω' => f.fn ⟨x, h x.property⟩) ∈ holSub Ω' := by
  rw [mem_holSub]
  have hd : DifferentiableOn ℂ (extO f.fn) Ω := mem_holSub.mp f.fn_mem
  refine (hd.mono h).congr fun x hx => ?_
  rw [extO_of_mem _ hx, extO_of_mem _ (h hx)]

/-- **Restriction** of holomorphic functions from `Ω` to `Ω' ⊆ Ω`. -/
def resHol : Hol Ω →ₐ[ℂ] Hol Ω' where
  toFun f := Hol.mk (fun x : Ω' => f.fn ⟨x, h x.property⟩) (res_mem h f)
  map_one' := Hol.ext fun _ => rfl
  map_mul' _ _ := Hol.ext fun _ => rfl
  map_zero' := Hol.ext fun _ => rfl
  map_add' _ _ := Hol.ext fun _ => rfl
  commutes' _ := Hol.ext fun _ => rfl

theorem resHol_fn (f : Hol Ω) (x : Ω') : (resHol h f).fn x = f.fn ⟨x, h x.property⟩ := rfl

theorem dHol_resHol (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (f : Hol Ω) :
    dHol hΩ' (resHol h f) = resHol h (dHol hΩ f) := by
  apply Hol.ext
  intro x
  rw [dHol_apply, resHol_fn, dHol_apply]
  have he : extO (resHol h f).fn =ᶠ[𝓝 (x : ℂ)] extO f.fn :=
    eventually_of_mem (hΩ'.mem_nhds x.property) fun y hy => by
      rw [extO_of_mem _ hy, extO_of_mem _ (h hy)]
      rfl
  exact he.deriv_eq

/-- **Restriction** of the Fourier polynomials. -/
def resTR : TR Ω →ₐ[ℂ] TR Ω' := AddMonoidAlgebra.mapAlgHom ℤ (resHol h)

theorem coeff_resTR (P : TR Ω) (n : ℤ) : (resTR h P).coeff n = resHol h (P.coeff n) :=
  AddMonoidAlgebra.coeff_mapAlgHom _ _ _

theorem mv_resTR (P : TR Ω) (n : ℤ) (x : Ω') : mv (resTR h P) n x = mv P n ⟨x, h x.property⟩ := by
  unfold mv
  rw [coeff_resTR]
  rfl

theorem DxR_resTR (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (P : TR Ω) :
    resTR h (DxR hΩ P) = DxR hΩ' (resTR h P) := by
  refine TR_ext fun n x => ?_
  unfold mv
  rw [coeff_resTR, coeff_DxR, coeff_DxR, coeff_resTR, dHol_resHol h hΩ hΩ']

theorem DθR_resTR (P : TR Ω) : resTR h (DθR P) = DθR (resTR h P) := by
  refine TR_ext fun n x => ?_
  unfold mv
  rw [coeff_resTR, coeff_DθR, coeff_DθR, coeff_resTR, map_smul]

theorem evC_resTR (P : TR Ω) {x : ℂ} (hx : x ∈ Ω') (θ : ℝ) : evC (resTR h P) x θ = evC P x θ := by
  rw [evC_eq_sum, evC_eq_sum]
  have hsupp : (resTR h P).coeff.support ⊆ P.coeff.support := by
    intro n hn
    rw [Finsupp.mem_support_iff] at hn ⊢
    intro h0
    apply hn
    rw [coeff_resTR, h0, map_zero]
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun n _ => by rw [Hol.fn_zero]; simp [extO])]
  refine Finset.sum_congr rfl fun n _ => ?_
  beta_reduce
  rw [extO_of_mem _ hx, extO_of_mem _ (h hx), coeff_resTR]
  rfl

end Res

/-! ## Differences in an ideal -/

section Ideal

variable {R : Type*} [CommRing R] [Algebra ℂ R] (D : Derivation ℂ R R)
  (A : NonUnitalSubalgebra ℂ R) (I : Submodule ℂ R)

/-- `F(x + Z) - F` lies in `I` when `Z ∈ A`, `F ∈ J` and `A J ⊆ I`. -/
theorem coeff_tshift_sub_self_mem (J : Submodule ℂ R) (hDJ : ∀ a ∈ J, D a ∈ J)
    (hAJ : ∀ a ∈ A, ∀ b ∈ J, a * b ∈ I) {Z F : R⟦X⟧} (hZ : ∀ k, PowerSeries.coeff k Z ∈ A)
    (hF : ∀ k, PowerSeries.coeff k F ∈ J) (n : ℕ) :
    PowerSeries.coeff n (tshift D Z F) - PowerSeries.coeff n F ∈ I := by
  rw [tshift, evZ, PowerSeries.coeff_mk, Finset.sum_range_succ', pow_zero, one_mul, taylorC_zero,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [PowerSeries.coeff_mul]
  exact Submodule.sum_mem _ fun q _ =>
    hAJ _ (coeff_pow_mem A hZ m q.1) _ (coeff_taylorC_mem_sub J D hDJ hF (m + 1) q.2)

theorem coeff_pow_sub_pow_mem (hAI : ∀ a ∈ A, ∀ b ∈ I, a * b ∈ I) {Z₁ Z₂ : R⟦X⟧}
    (h₁ : ∀ k, PowerSeries.coeff k Z₁ ∈ A) (h₂ : ∀ k, PowerSeries.coeff k Z₂ ∈ A)
    (h : ∀ k, PowerSeries.coeff k Z₁ - PowerSeries.coeff k Z₂ ∈ I) (m n : ℕ) :
    PowerSeries.coeff n (Z₁ ^ (m + 1)) - PowerSeries.coeff n (Z₂ ^ (m + 1)) ∈ I := by
  induction m generalizing n with
  | zero => simpa using h n
  | succ m ih =>
    have e : Z₁ ^ (m + 1 + 1) - Z₂ ^ (m + 1 + 1)
        = Z₁ * (Z₁ ^ (m + 1) - Z₂ ^ (m + 1)) + Z₂ ^ (m + 1) * (Z₁ - Z₂) := by ring
    rw [← map_sub, e, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine I.add_mem (Submodule.sum_mem _ fun q _ => ?_) (Submodule.sum_mem _ fun q _ => ?_)
    · rw [map_sub]
      exact hAI _ (h₁ _) _ (ih q.2)
    · rw [map_sub]
      exact hAI _ (coeff_pow_mem A h₂ m q.1) _ (h q.2)

/-- `F(x + Z₁) - F(x + Z₂)` lies in `I` when `Z₁ - Z₂` does. -/
theorem coeff_tshift_sub_tshift_mem (hDA : ∀ a ∈ A, D a ∈ A)
    (hAI : ∀ a ∈ A, ∀ b ∈ I, a * b ∈ I) {Z₁ Z₂ F : R⟦X⟧}
    (h₁ : ∀ k, PowerSeries.coeff k Z₁ ∈ A) (h₂ : ∀ k, PowerSeries.coeff k Z₂ ∈ A)
    (h : ∀ k, PowerSeries.coeff k Z₁ - PowerSeries.coeff k Z₂ ∈ I)
    (hF : ∀ k, PowerSeries.coeff k F ∈ A) (n : ℕ) :
    PowerSeries.coeff n (tshift D Z₁ F) - PowerSeries.coeff n (tshift D Z₂ F) ∈ I := by
  rw [tshift, tshift, evZ, evZ, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun m _ => ?_
  rcases m with _ | m
  · rw [pow_zero, pow_zero, sub_self]
    exact I.zero_mem
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [← sub_mul, mul_comm]
    exact hAI _ (coeff_taylorC_mem A D hDA hF (m + 1) q.2) _
      (coeff_pow_sub_pow_mem A I hAI h₁ h₂ h m q.1)

/-- **`𝒵₁ - 𝒵₂` lies in `I` when `Y₁ - Y₂` does.** -/
theorem coeff_fixZ_sub_mem (hDA : ∀ a ∈ A, D a ∈ A) (hDI : ∀ a ∈ I, D a ∈ I)
    (hAI : ∀ a ∈ A, ∀ b ∈ I, a * b ∈ I) {Y₁ Y₂ : R⟦X⟧}
    (hY₁0 : PowerSeries.constantCoeff Y₁ = 0) (hY₂0 : PowerSeries.constantCoeff Y₂ = 0)
    (hY₁ : ∀ k, PowerSeries.coeff k Y₁ ∈ A) (hY₂ : ∀ k, PowerSeries.coeff k Y₂ ∈ A)
    (hY : ∀ k, PowerSeries.coeff k Y₁ - PowerSeries.coeff k Y₂ ∈ I) (n : ℕ) :
    PowerSeries.coeff n (fixZ D Y₁) - PowerSeries.coeff n (fixZ D Y₂) ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    classical
    let Z₁ : R⟦X⟧ := PowerSeries.mk fun k => if k < n then PowerSeries.coeff k (fixZ D Y₁) else 0
    let Z₂ : R⟦X⟧ := PowerSeries.mk fun k => if k < n then PowerSeries.coeff k (fixZ D Y₂) else 0
    have hZ₁ : ∀ k, PowerSeries.coeff k Z₁ ∈ A := fun k => by
      simp only [Z₁, PowerSeries.coeff_mk]
      split_ifs
      · exact coeff_fixZ_mem A D hDA hY₁0 hY₁ k
      · exact A.zero_mem
    have hZ₂ : ∀ k, PowerSeries.coeff k Z₂ ∈ A := fun k => by
      simp only [Z₂, PowerSeries.coeff_mk]
      split_ifs
      · exact coeff_fixZ_mem A D hDA hY₂0 hY₂ k
      · exact A.zero_mem
    have hZ : ∀ k, PowerSeries.coeff k Z₁ - PowerSeries.coeff k Z₂ ∈ I := fun k => by
      simp only [Z₁, Z₂, PowerSeries.coeff_mk]
      split_ifs with hk
      · exact ih k hk
      · rw [sub_self]
        exact I.zero_mem
    have e₁ : PowerSeries.coeff n (fixZ D Y₁) = PowerSeries.coeff n (tshift D Z₁ Y₁) := by
      rw [fixZ_eq D hY₁0, coeff_tshift_congr D hY₁0 (Z₂ := Z₁) fun k hk => by
        simp only [Z₁, PowerSeries.coeff_mk, hk, ↓reduceIte]]
    have e₂ : PowerSeries.coeff n (fixZ D Y₂) = PowerSeries.coeff n (tshift D Z₂ Y₂) := by
      rw [fixZ_eq D hY₂0, coeff_tshift_congr D hY₂0 (Z₂ := Z₂) fun k hk => by
        simp only [Z₂, PowerSeries.coeff_mk, hk, ↓reduceIte]]
    have hsplit : tshift D Z₁ Y₁ = tshift D Z₁ (Y₁ - Y₂) + tshift D Z₁ Y₂ := by
      rw [← tshift_add, sub_add_cancel]
    rw [e₁, e₂, hsplit, map_add, add_sub_assoc]
    refine I.add_mem ?_ (coeff_tshift_sub_tshift_mem D A I hDA hAI hZ₁ hZ₂ hZ hY₂ n)
    refine coeff_tshift_mem_ideal A I D hDI hAI hZ₁ (fun k => ?_) n
    rw [map_sub]
    exact hY k

end Ideal

/-! ## The right half-plane and the half-line `x ≥ 1` -/

/-- The right half-plane, contained in `D⁺` and in `D⁻`. -/
def RHP : Set ℂ := {x | 0 < x.re}

theorem isOpen_RHP : IsOpen RHP := isOpen_lt continuous_const continuous_re

theorem RHP_subset_Dplus : RHP ⊆ Dplus := fun x hx =>
  mem_Dplus_iff.mpr fun h => by
    have h0 : (0 : ℝ) < x.re := hx
    linarith [h.1]

theorem RHP_subset_Dminus : RHP ⊆ Dminus := fun x hx =>
  mem_Dminus_iff.mpr fun h => by
    have h0 : (0 : ℝ) < x.re := hx
    linarith [h.1]

/-- The half-line `x ≥ 1` of the real axis. -/
def Rge : Set ℂ := {x | x.im = 0 ∧ 1 ≤ x.re}

theorem Rge_subset_RHP : Rge ⊆ RHP := fun x hx => by
  have h0 : (0 : ℝ) < x.re := by linarith [hx.2]
  exact h0

theorem eq_ofReal_of_mem_Rge {x : ℂ} (hx : x ∈ Rge) : x = (x.re : ℂ) :=
  Complex.ext (by simp) (by simp [hx.1])

theorem ofReal_mem_Rge {x : ℝ} (hx : 1 ≤ x) : (x : ℂ) ∈ Rge := ⟨by simp, by simpa using hx⟩

theorem norm_of_mem_Rge {x : ℂ} (hx : x ∈ Rge) : ‖x‖ = x.re := by
  have h := eq_ofReal_of_mem_Rge hx
  calc ‖x‖ = ‖((x.re : ℝ) : ℂ)‖ := by rw [← h]
    _ = x.re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]

theorem one_le_norm_of_mem_Rge {x : ℂ} (hx : x ∈ Rge) : 1 ≤ ‖x‖ := by
  rw [norm_of_mem_Rge hx]
  exact hx.2

/-! ## Weights on the half-line -/

/-- `e^{-x}`. -/
def wE : ℕ → ℂ → ℝ := fun _ x => Real.exp (-x.re)

/-- `e^{-x}/x`. -/
def wE1 : ℕ → ℂ → ℝ := fun _ x => Real.exp (-x.re) * ‖x‖⁻¹

/-- `e^{-3x/2}`. -/
def wS : ℕ → ℂ → ℝ := fun _ x => Real.exp (-(3 / 2 * x.re))

theorem wE_nonneg : ∀ i x, x ∈ Rge → 0 ≤ wE i x := fun _ _ _ => (Real.exp_pos _).le

theorem wE1_nonneg : ∀ i x, x ∈ Rge → 0 ≤ wE1 i x := fun _ _ _ => by
  unfold wE1
  positivity

theorem wS_nonneg : ∀ i x, x ∈ Rge → 0 ≤ wS i x := fun _ _ _ => (Real.exp_pos _).le

theorem le_exp_half {r : ℝ} (hr : 1 ≤ r) : r ≤ Real.exp (r / 2) := by
  have h1 : r / 4 + 1 ≤ Real.exp (r / 4) := Real.add_one_le_exp _
  have h2 : Real.exp (r / 2) = Real.exp (r / 4) * Real.exp (r / 4) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : (r / 4 + 1) * (r / 4 + 1) ≤ Real.exp (r / 4) * Real.exp (r / 4) :=
    mul_le_mul h1 h1 (by linarith) (Real.exp_pos _).le
  rw [h2]
  nlinarith [sq_nonneg (r / 4 - 1)]

theorem wS_le_wE1 : ∀ i x, x ∈ Rge → wS i x ≤ 1 * wE1 i x := fun _ x hx => by
  unfold wS wE1
  rw [one_mul, norm_of_mem_Rge hx]
  have hr : 1 ≤ x.re := hx.2
  have hr0 : 0 < x.re := by linarith
  have e : Real.exp (-(3 / 2 * x.re)) = Real.exp (-x.re) * (Real.exp (x.re / 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hr0 (le_exp_half hr)) (Real.exp_pos _).le

theorem wS_le_wE : ∀ i x, x ∈ Rge → wS i x ≤ 1 * wE i x := fun i x hx => by
  refine (wS_le_wE1 i x hx).trans ?_
  unfold wE1 wE
  rw [one_mul, one_mul]
  have h1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_norm_of_mem_Rge hx)
  exact mul_le_of_le_one_right (Real.exp_pos _).le h1

theorem wk_one_le_one {x : ℂ} (hx : x ∈ Rge) (a : ℕ) : wk 1 a x ≤ ‖x‖⁻¹ := by
  unfold wk
  have h1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_norm_of_mem_Rge hx)
  rw [pow_add, pow_one]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h1)

theorem wk1_mul_wS : ∀ a b x, x ∈ Rge → wk 1 a x * wS b x ≤ wS (a + b) x := fun a _ x hx => by
  have h1 : wk 1 a x ≤ 1 :=
    (wk_one_le_one hx a).trans (inv_le_one_of_one_le₀ (one_le_norm_of_mem_Rge hx))
  exact mul_le_of_le_one_left (Real.exp_pos _).le h1

theorem wk1_mul_wE : ∀ a b x, x ∈ Rge → wk 1 a x * wE b x ≤ wE1 (a + b) x := fun a _ x hx => by
  unfold wE1 wE
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (wk_one_le_one hx a) (Real.exp_pos _).le

/-! ## Transfer of the classes by restriction -/

section Transfer

variable {Ω Ω' : Set ℂ} (h : Ω' ⊆ Ω) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')

theorem iterate_dHol_resHol (i : ℕ) (a : Hol Ω) :
    (dHol hΩ')^[i] (resHol h a) = resHol h ((dHol hΩ)^[i] a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dHol_resHol h hΩ hΩ']

theorem Cls_resHol {S : Set ℂ} {ω : ℕ → ℂ → ℝ} {a : Hol Ω}
    (ha : a ∈ Cls hΩ S ω) : resHol h a ∈ Cls hΩ' S ω := fun i => by
  obtain ⟨C, hC⟩ := ha i
  exact ⟨C, fun x hx => by
    rw [iterate_dHol_resHol h hΩ hΩ', resHol_fn]
    exact hC ⟨x, h x.property⟩ hx⟩

theorem ClsP_resTR {S : Set ℂ} {ω : ℕ → ℂ → ℝ} {P : TR Ω}
    (hP : P ∈ ClsP hΩ S ω) : resTR h P ∈ ClsP hΩ' S ω := fun n => by
  rw [coeff_resTR]
  exact Cls_resHol h hΩ hΩ' (hP n)

end Transfer

/-! ## The function `e^{-x}` -/

theorem expC_mem : (fun x : RHP => cexp (-(x : ℂ))) ∈ holSub RHP := by
  rw [mem_holSub]
  have hd : DifferentiableOn ℂ (fun x : ℂ => cexp (-x)) RHP :=
    (differentiable_exp.comp differentiable_neg).differentiableOn
  exact hd.congr fun x hx => by rw [extO_of_mem _ hx]

/-- `e^{-x}` on the right half-plane. -/
def expC : Hol RHP := Hol.mk (fun x : RHP => cexp (-(x : ℂ))) expC_mem

theorem dHol_expC : dHol isOpen_RHP expC = -expC := by
  apply Hol.ext
  intro x
  rw [dHol_apply, Hol.fn_neg, Pi.neg_apply]
  have he : extO expC.fn =ᶠ[𝓝 (x : ℂ)] fun y => cexp (-y) :=
    eventually_of_mem (isOpen_RHP.mem_nhds x.property) fun y hy => by
      rw [extO_of_mem _ hy]
      rfl
  rw [he.deriv_eq, ((hasDerivAt_neg (x : ℂ)).cexp).deriv]
  change cexp (-(x : ℂ)) * (-1) = -cexp (-(x : ℂ))
  ring

theorem iterate_dHol_expC (i : ℕ) : (dHol isOpen_RHP)^[i] expC = (-1 : ℂ) ^ i • expC := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, dHol_expC, pow_succ, mul_smul,
      smul_neg, neg_smul, one_smul]
    rw [smul_neg]

theorem expC_mem_Cls : expC ∈ Cls isOpen_RHP Rge wE := fun i => ⟨1, fun x _ => by
  rw [iterate_dHol_expC, Hol.fn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, one_mul]
  change ‖cexp (-(x : ℂ))‖ ≤ Real.exp (-(x : ℂ).re)
  rw [Complex.norm_exp, neg_re]⟩

/-! ## The decay hypothesis on the half-line -/

theorem decayK_Rge_plus : lapPlus.DecayK Rge := fun _ _ hf hm => by
  obtain ⟨C, hC⟩ := hf.Lplus_le hm (ε := π / 2) (δ := 1) (by positivity)
    (by linarith [Real.pi_pos]) one_pos
  refine ⟨C, fun x hx => hC x ?_ (one_le_norm_of_mem_Rge hx)⟩
  have ha : arg (I * x) = π / 2 :=
    arg_eq_pi_div_two_iff.mpr ⟨by simp [hx.1], by simp; linarith [hx.2]⟩
  rw [ha, abs_of_pos (by positivity)]
  linarith

theorem decayK_Rge_minus : lapMinus.DecayK Rge := fun _ _ hf hm => by
  obtain ⟨C, hC⟩ := hf.Lminus_le hm (ε := π / 2) (δ := 1) (by positivity)
    (by linarith [Real.pi_pos]) one_pos
  refine ⟨C, fun x hx => hC x ?_ (one_le_norm_of_mem_Rge hx)⟩
  have ha : arg (-I * x) = -(π / 2) :=
    arg_eq_neg_pi_div_two_iff.mpr ⟨by simp [hx.1], by simp; linarith [hx.2]⟩
  rw [ha, abs_neg, abs_of_pos (by positivity)]
  linarith

/-! ## The jumps of the transforms on the half-line -/

theorem iterate_dHol_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) (i : ℕ) (a b : Hol Ω) :
    (dHol hΩ)^[i] (a - b) = (dHol hΩ)^[i] a - (dHol hΩ)^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_sub]

theorem RHP_sub_plus : RHP ⊆ lapPlus.Ω := RHP_subset_Dplus

theorem RHP_sub_minus : RHP ⊆ lapMinus.Ω := RHP_subset_Dminus

/-- **The jump `𝓛⁺ f - 𝓛⁻ f`** on the right half-plane. -/
def jumpH (f : ℂ → ℂ) : Hol RHP :=
  resHol RHP_sub_plus (lapPlus.LHa f) - resHol RHP_sub_minus (lapMinus.LHa f)

theorem jumpH_fn {f : ℂ → ℂ} (hf : KB f) (x : RHP) :
    (jumpH f).fn x = Lplus f x - Lminus f x := by
  rw [jumpH, Hol.fn_sub, Pi.sub_apply, resHol_fn, resHol_fn, lapPlus.LHa_apply (lapPlus.adm_KB hf),
    lapMinus.LHa_apply (lapMinus.adm_KB hf)]
  rfl

theorem iterate_dHol_jumpH {f : ℂ → ℂ} (hf : KB f) (i : ℕ) :
    (dHol isOpen_RHP)^[i] (jumpH f) = jumpH (fun s => (-s) ^ i * f s) := by
  rw [jumpH, jumpH, iterate_dHol_sub,
    iterate_dHol_resHol RHP_sub_plus lapPlus.isOpen isOpen_RHP,
    iterate_dHol_resHol RHP_sub_minus lapMinus.isOpen isOpen_RHP,
    lapPlus.iterate_dHol_LHa hf i, lapMinus.iterate_dHol_LHa hf i]

/-- The Borel functions whose jump is `O(e^{-3x/2})`: no pole in `(0, 2)`. -/
def KBs (f : ℂ → ℂ) : Prop :=
  ClassA 2 f ∨ ∃ g : ℂ → ℂ, ∃ n : ℝ, ClassA 2 g ∧ n < 0 ∧ f = fun s => g s / ((n : ℂ) - s)

theorem KBs.kb {f : ℂ → ℂ} (hf : KBs f) : KB f := by
  rcases hf with hf | ⟨g, n, hg, hn, rfl⟩
  · exact Or.inl hf
  · exact Or.inr ⟨g, n, hg, hn.ne, rfl⟩

theorem KBs.neg_pow_mul {f : ℂ → ℂ} (hf : KBs f) (k : ℕ) : KBs (fun s => (-s) ^ k * f s) := by
  rcases hf with hf | ⟨g, n, hg, hn, rfl⟩
  · exact Or.inl (hf.neg_pow_mul k)
  · exact Or.inr ⟨fun s => (-s) ^ k * g s, n, hg.neg_pow_mul k, hn,
      neg_pow_mul_div_sub g n k⟩

/-- **Lemma 11.6(3) on the half-line**: the jump is `O(e^{-3x/2})` with all derivatives. -/
theorem jumpH_mem_wS {f : ℂ → ℂ} (hf : KBs f) : jumpH f ∈ Cls isOpen_RHP Rge wS := by
  intro i
  have hfi := hf.neg_pow_mul i
  have hbd : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      ‖Lplus (fun s => (-s) ^ i * f s) x - Lminus (fun s => (-s) ^ i * f s) x‖
        ≤ C * Real.exp (-((2 - 1 / 2) * x)) := by
    rcases hfi with hg | ⟨g, n, hg, hn, he⟩
    · exact lemma_11_6_3 two_pos hg (by norm_num)
    · rw [he]
      exact lemma_11_6_3_div_sub two_pos hn hg (by norm_num)
  obtain ⟨C, hC⟩ := hbd
  refine ⟨C, fun x hx => ?_⟩
  rw [iterate_dHol_jumpH hf.kb, jumpH_fn hfi.kb]
  have hx' := eq_ofReal_of_mem_Rge hx
  have h := hC (x : ℂ).re hx.2
  rw [← hx'] at h
  refine h.trans (le_of_eq ?_)
  unfold wS
  congr 2
  ring

theorem ClassA.kbs {f : ℂ → ℂ} (hf : ClassA 2 f) : KBs f := Or.inl hf

theorem kbs_div_sub {g : ℂ → ℂ} (hg : ClassA 2 g) {n : ℤ} (hn : n ≠ 1) (hn0 : n ≠ 0) :
    KBs (fun s => g s / (((n : ℝ) : ℂ) - s)) := by
  rcases lt_or_gt_of_ne hn0 with h | h
  · exact Or.inr ⟨g, n, hg, by exact_mod_cast h, rfl⟩
  · have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_pos (by exact_mod_cast h)]
      have : (2 : ℤ) ≤ n := by omega
      exact_mod_cast this
    exact Or.inl (hg.div_sub two_pos h2)

/-- **Lemma 11.6(4) on the half-line**: for `ĝ ∈ 𝔸₂`, the jump of `ĝ(s)/(1 - s)` is
`2πi ĝ(1) e^{-x} + O(e^{-3x/2})` with all derivatives. -/
theorem jumpH_one_mem {g : ℂ → ℂ} (hg : ClassA 2 g) :
    jumpH (fun s => g s / (((1 : ℝ) : ℂ) - s)) - (2 * π * I * g 1) • expC
      ∈ Cls isOpen_RHP Rge wS := by
  have hkb : KB (fun s => g s / (((1 : ℝ) : ℂ) - s)) := Or.inr ⟨g, 1, hg, one_ne_zero, rfl⟩
  intro i
  have hkbi : KB (fun s => (-s) ^ i * g s / (((1 : ℝ) : ℂ) - s)) :=
    Or.inr ⟨fun s => (-s) ^ i * g s, 1, hg.neg_pow_mul i, one_ne_zero, rfl⟩
  obtain ⟨C, hC⟩ := lemma_11_6_4 two_pos one_pos one_lt_two (hg.neg_pow_mul i)
    (δ := 1 / 2) (by norm_num)
  have hC' : ∀ x : ℝ, 1 ≤ x →
      ‖Lplus (fun s => (-s) ^ i * g s / (((1 : ℝ) : ℂ) - s)) x
        - Lminus (fun s => (-s) ^ i * g s / (((1 : ℝ) : ℂ) - s)) x
        - 2 * π * I * ((-((1 : ℝ) : ℂ)) ^ i * g ((1 : ℝ) : ℂ)) * cexp (-(((1 : ℝ) : ℂ) * x))‖
        ≤ C * Real.exp (-((2 - 1 / 2) * x)) := hC
  refine ⟨C, fun x hx => ?_⟩
  rw [iterate_dHol_sub, iterate_dHol_jumpH hkb, neg_pow_mul_div_sub, iterate_dHol_smul,
    iterate_dHol_expC, Hol.fn_sub, Pi.sub_apply, jumpH_fn hkbi, Hol.fn_smul, Pi.smul_apply,
    Hol.fn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hx' := eq_ofReal_of_mem_Rge hx
  have h := hC' (x : ℂ).re hx.2
  rw [← hx'] at h
  have e1 : expC.fn x = cexp (-(((1 : ℝ) : ℂ) * (x : ℂ))) := by
    change cexp (-(x : ℂ)) = _
    simp
  rw [e1]
  have e2 : (2 * π * I * g 1) * ((-1 : ℂ) ^ i * cexp (-(((1 : ℝ) : ℂ) * (x : ℂ))))
      = 2 * π * I * ((-((1 : ℝ) : ℂ)) ^ i * g ((1 : ℝ) : ℂ)) * cexp (-(((1 : ℝ) : ℂ) * x)) := by
    push_cast
    ring
  rw [e2]
  refine h.trans (le_of_eq ?_)
  unfold wS
  congr 2
  ring

/-! ## The jump of `B^±` -/

theorem resTR_single {Ω Ω' : Set ℂ} (h : Ω' ⊆ Ω) (n : ℤ) (a : Hol Ω) :
    resTR h (single n a) = single n (resHol h a) :=
  AddMonoidAlgebra.mapAlgHom_single _ _ _

/-- The modes used for both signs: those of `-2pℰ^+` and of `-2pℰ^-`, and the mode `1`. -/
def Ejump (M p : TrigPoly) (j : ℕ) : Finset ℤ :=
  (PowerSeries.coeff j (lapPlus.Gser M p)).coeff.support
    ∪ (PowerSeries.coeff j (lapMinus.Gser M p)).coeff.support ∪ {1}

theorem Ejump_plus (M p : TrigPoly) (j : ℕ) :
    (PowerSeries.coeff j (lapPlus.Gser M p)).coeff.support ⊆ Ejump M p j := fun _ hn =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hn)

theorem Ejump_minus (M p : TrigPoly) (j : ℕ) :
    (PowerSeries.coeff j (lapMinus.Gser M p)).coeff.support ⊆ Ejump M p j := fun _ hn =>
  Finset.mem_union_left _ (Finset.mem_union_right _ hn)

theorem one_mem_Ejump (M p : TrigPoly) (j : ℕ) : (1 : ℤ) ∈ Ejump M p j :=
  Finset.mem_union_right _ (Finset.mem_singleton_self 1)

/-- The coefficient `2πi ĝ(1)` of `e^{-x}` in the jump of the mode `1` of `B̃_j`,
`ĝ = -Ŝ^{[1]}_{(j)}`. -/
def cJ (M p : TrigPoly) (j : ℕ) : ℂ := 2 * π * I * (-SC M p j 1 1)

theorem BtC_one (M p : TrigPoly) (j : ℕ) :
    BtC M p j 1 = fun s => -SC M p j 1 s / (((1 : ℝ) : ℂ) - s) := by
  funext s
  simp [BtC]

section JumpB

theorem hRge : ∀ x ∈ Rge, (1 : ℝ) ≤ ‖x‖ := fun _ hx => one_le_norm_of_mem_Rge hx

/-- `O(1/x)` with all derivatives on the half-line. -/
abbrev AR : NonUnitalSubalgebra ℂ (TR RHP) := subW isOpen_RHP one_pos hRge

/-- `O(e^{-3x/2})` with all derivatives. -/
abbrev IS : Submodule ℂ (TR RHP) := ClsP isOpen_RHP Rge wS

/-- `O(e^{-x})` with all derivatives. -/
abbrev JE : Submodule ℂ (TR RHP) := ClsP isOpen_RHP Rge wE

/-- `O(e^{-x}/x)` with all derivatives. -/
abbrev I1 : Submodule ℂ (TR RHP) := ClsP isOpen_RHP Rge wE1

theorem AR_mul_IS : ∀ a ∈ AR, ∀ b ∈ IS, a * b ∈ IS := fun _ ha _ hb =>
  ClsP.mul_mem (wk_nonneg' 1) wS_nonneg wk1_mul_wS ((mem_subW _ _ _).mp ha) hb

theorem AR_mul_JE : ∀ a ∈ AR, ∀ b ∈ JE, a * b ∈ I1 := fun _ ha _ hb =>
  ClsP.mul_mem (wk_nonneg' 1) wE_nonneg wk1_mul_wE ((mem_subW _ _ _).mp ha) hb

theorem AR_DxR : ∀ a ∈ AR, DxR isOpen_RHP a ∈ AR := fun _ ha => subW_DxR _ _ _ ha

theorem IS_DxR : ∀ a ∈ IS, DxR isOpen_RHP a ∈ IS := fun _ ha =>
  ClsP.DxR_mem wS_nonneg (fun _ _ _ => le_rfl) ha

theorem JE_DxR : ∀ a ∈ JE, DxR isOpen_RHP a ∈ JE := fun _ ha =>
  ClsP.DxR_mem wE_nonneg (fun _ _ _ => le_rfl) ha

theorem I1_DxR : ∀ a ∈ I1, DxR isOpen_RHP a ∈ I1 := fun _ ha =>
  ClsP.DxR_mem wE1_nonneg (fun _ _ _ => le_rfl) ha

theorem IS_le_I1 {a : TR RHP} (ha : a ∈ IS) : a ∈ I1 := ClsP.mono wS_nonneg 1 wS_le_wE1 ha

theorem IS_le_JE {a : TR RHP} (ha : a ∈ IS) : a ∈ JE := ClsP.mono wS_nonneg 1 wS_le_wE ha

variable {M : TrigPoly} (p : TrigPoly)

/-- `resTR` from `D⁺` and from `D⁻` to the right half-plane. -/
abbrev resP : TR lapPlus.Ω →ₐ[ℂ] TR RHP := resTR RHP_sub_plus

abbrev resM : TR lapMinus.Ω →ₐ[ℂ] TR RHP := resTR RHP_sub_minus

theorem DxR_resP (P : TR lapPlus.Ω) :
    resP (DxR lapPlus.isOpen P) = DxR isOpen_RHP (resP P) :=
  DxR_resTR RHP_sub_plus lapPlus.isOpen isOpen_RHP P

theorem DxR_resM (P : TR lapMinus.Ω) :
    resM (DxR lapMinus.isOpen P) = DxR isOpen_RHP (resM P) :=
  DxR_resTR RHP_sub_minus lapMinus.isOpen isOpen_RHP P

/-- The restricted series. -/
abbrev mapP : (TR lapPlus.Ω)⟦X⟧ →+* (TR RHP)⟦X⟧ := PowerSeries.map (resP : TR lapPlus.Ω →+* TR RHP)

abbrev mapM : (TR lapMinus.Ω)⟦X⟧ →+* (TR RHP)⟦X⟧ :=
  PowerSeries.map (resM : TR lapMinus.Ω →+* TR RHP)

theorem coeff_mapP (F : (TR lapPlus.Ω)⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (mapP F) = resP (PowerSeries.coeff k F) := by
  rw [PowerSeries.coeff_map]
  rfl

theorem coeff_mapM (F : (TR lapMinus.Ω)⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (mapM F) = resM (PowerSeries.coeff k F) := by
  rw [PowerSeries.coeff_map]
  rfl

theorem constantCoeff_mapP_Yser (M : TrigPoly) :
    PowerSeries.constantCoeff (mapP (lapPlus.Yser M)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mapP,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, lapPlus.constantCoeff_Yser M, map_zero]

theorem constantCoeff_mapM_Yser (M : TrigPoly) :
    PowerSeries.constantCoeff (mapM (lapMinus.Yser M)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mapM,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, lapMinus.constantCoeff_Yser M, map_zero]

theorem coeff_mapP_Yser_mem (hM : M.Gap) (k : ℕ) :
    PowerSeries.coeff k (mapP (lapPlus.Yser M)) ∈ AR := by
  rw [coeff_mapP, LapT.coeff_Yser]
  exact ClsP_resTR RHP_sub_plus lapPlus.isOpen isOpen_RHP
    (lapPlus.yR_mem_ClsP hM decayK_Rge_plus k)

theorem coeff_mapM_Yser_mem (hM : M.Gap) (k : ℕ) :
    PowerSeries.coeff k (mapM (lapMinus.Yser M)) ∈ AR := by
  rw [coeff_mapM, LapT.coeff_Yser]
  exact ClsP_resTR RHP_sub_minus lapMinus.isOpen isOpen_RHP
    (lapMinus.yR_mem_ClsP hM decayK_Rge_minus k)

/-- **`Y^+ - Y^- = O(e^{-3x/2})`** on the half-line (Lemma 11.6(3)). -/
theorem coeff_Yser_jump_mem (hM : M.Gap) (k : ℕ) :
    PowerSeries.coeff k (mapP (lapPlus.Yser M)) - PowerSeries.coeff k (mapM (lapMinus.Yser M))
      ∈ IS := by
  rw [coeff_mapP, coeff_mapM, LapT.coeff_Yser, LapT.coeff_Yser, LapT.yR, LapT.yR, LapT.famR,
    LapT.famR, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [resTR_single, resTR_single, ← single_sub]
  refine single_mem_ClsP n ?_
  rw [← lapPlus.LHa_eq_LH (classA_YC' M hM k n), ← lapMinus.LHa_eq_LH (classA_YC' M hM k n)]
  exact jumpH_mem_wS (classA_YC' M hM k n).kbs

theorem mapP_Zser : mapP (lapPlus.Zser M) = fixZ (DxR isOpen_RHP) (mapP (lapPlus.Yser M)) :=
  map_fixZ (DxR lapPlus.isOpen) (DxR isOpen_RHP) resP DxR_resP (lapPlus.constantCoeff_Yser M)

theorem mapM_Zser : mapM (lapMinus.Zser M) = fixZ (DxR isOpen_RHP) (mapM (lapMinus.Yser M)) :=
  map_fixZ (DxR lapMinus.isOpen) (DxR isOpen_RHP) resM DxR_resM (lapMinus.constantCoeff_Yser M)

theorem coeff_mapP_Zser_mem (hM : M.Gap) (k : ℕ) :
    PowerSeries.coeff k (mapP (lapPlus.Zser M)) ∈ AR := by
  rw [mapP_Zser]
  exact coeff_fixZ_mem AR (DxR isOpen_RHP) AR_DxR (constantCoeff_mapP_Yser M)
    (coeff_mapP_Yser_mem hM) k

theorem coeff_mapM_Zser_mem (hM : M.Gap) (k : ℕ) :
    PowerSeries.coeff k (mapM (lapMinus.Zser M)) ∈ AR := by
  rw [mapM_Zser]
  exact coeff_fixZ_mem AR (DxR isOpen_RHP) AR_DxR (constantCoeff_mapM_Yser M)
    (coeff_mapM_Yser_mem hM) k

/-- **`𝒵^+ - 𝒵^- = O(e^{-3x/2})`** on the half-line. -/
theorem coeff_Zser_jump_mem (hM : M.Gap) (k : ℕ) :
    PowerSeries.coeff k (mapP (lapPlus.Zser M)) - PowerSeries.coeff k (mapM (lapMinus.Zser M))
      ∈ IS := by
  rw [mapP_Zser, mapM_Zser]
  exact coeff_fixZ_sub_mem (DxR isOpen_RHP) AR IS AR_DxR IS_DxR AR_mul_IS
    (constantCoeff_mapP_Yser M) (constantCoeff_mapM_Yser M) (coeff_mapP_Yser_mem hM)
    (coeff_mapM_Yser_mem hM) (coeff_Yser_jump_mem hM) k

theorem coeff_mapP_Btser_mem (hM : M.Gap) (hp0 : p.MeanZero) (E : ℕ → Finset ℤ) (k : ℕ) :
    PowerSeries.coeff k (mapP (lapPlus.Btser M p E)) ∈ AR := by
  rw [coeff_mapP]
  exact ClsP.mono_wk isOpen_RHP one_pos hRge (by norm_num)
    (ClsP_resTR RHP_sub_plus lapPlus.isOpen isOpen_RHP
      (lapPlus.coeff_Btser_mem p hM hp0 decayK_Rge_plus E k))

theorem coeff_mapM_Btser_mem (hM : M.Gap) (hp0 : p.MeanZero) (E : ℕ → Finset ℤ) (k : ℕ) :
    PowerSeries.coeff k (mapM (lapMinus.Btser M p E)) ∈ AR := by
  rw [coeff_mapM]
  exact ClsP.mono_wk isOpen_RHP one_pos hRge (by norm_num)
    (ClsP_resTR RHP_sub_minus lapMinus.isOpen isOpen_RHP
      (lapMinus.coeff_Btser_mem p hM hp0 decayK_Rge_minus E k))

/-- The main term `c_j e^{-x} e^{iθ}`. -/
def mainB (M p : TrigPoly) (j : ℕ) : TR RHP := single 1 (cJ M p j • expC)

theorem mainB_mem (M p : TrigPoly) (j : ℕ) : mainB M p j ∈ JE :=
  single_mem_ClsP 1 ((Cls isOpen_RHP Rge wE).smul_mem _ expC_mem_Cls)

/-- **The jump of `B̃_j`** (formula (11.19)):
`B̃^+_j - B̃^-_j = c_j e^{-x} e^{iθ} + O(e^{-3x/2})`. -/
theorem coeff_Btser_jump_mem (hM : M.Gap) (j : ℕ) :
    PowerSeries.coeff j (mapP (lapPlus.Btser M p (Ejump M p)))
        - PowerSeries.coeff j (mapM (lapMinus.Btser M p (Ejump M p))) - mainB M p j ∈ IS := by
  rw [coeff_mapP, coeff_mapM, LapT.Btser, LapT.Btser, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    map_sum, map_sum, ← Finset.sum_sub_distrib]
  have e : ∀ n ∈ Ejump M p j, resP (single n (lapPlus.LHa (BtC M p j n)))
      - resM (single n (lapMinus.LHa (BtC M p j n))) = single n (jumpH (BtC M p j n)) := by
    intro n _
    rw [resTR_single, resTR_single, ← single_sub]
    rfl
  rw [Finset.sum_congr rfl e, ← Finset.add_sum_erase _ _ (one_mem_Ejump M p j), mainB,
    add_sub_right_comm, ← single_sub]
  refine IS.add_mem (single_mem_ClsP 1 ?_) (Submodule.sum_mem _ fun n hn => single_mem_ClsP n ?_)
  · rw [BtC_one, cJ]
    exact jumpH_one_mem (classA_SC M p hM j 1).neg
  · have hn1 : n ≠ 1 := Finset.ne_of_mem_erase hn
    unfold BtC
    split_ifs with hn0
    · exact jumpH_mem_wS ((classA_SC M p hM j 0).dslope two_pos).kbs
    · exact jumpH_mem_wS (kbs_div_sub (classA_SC M p hM j n).neg hn1 hn0)

theorem coeff_Btser_jump_mem_JE (hM : M.Gap) (j : ℕ) :
    PowerSeries.coeff j (mapP (lapPlus.Btser M p (Ejump M p)))
        - PowerSeries.coeff j (mapM (lapMinus.Btser M p (Ejump M p))) ∈ JE := by
  have h := JE.add_mem (IS_le_JE (coeff_Btser_jump_mem p hM j)) (mainB_mem M p j)
  rwa [sub_add_cancel] at h

theorem mapP_Bser (E : ℕ → Finset ℤ) :
    mapP (lapPlus.Bser M p E)
      = tshift (DxR isOpen_RHP) (mapP (lapPlus.Zser M)) (mapP (lapPlus.Btser M p E)) :=
  map_tshift (DxR lapPlus.isOpen) (DxR isOpen_RHP) resP DxR_resP _ _

theorem mapM_Bser (E : ℕ → Finset ℤ) :
    mapM (lapMinus.Bser M p E)
      = tshift (DxR isOpen_RHP) (mapM (lapMinus.Zser M)) (mapM (lapMinus.Btser M p E)) :=
  map_tshift (DxR lapMinus.isOpen) (DxR isOpen_RHP) resM DxR_resM _ _

/-- **The jump of `B_j`**: `B^+_j - B^-_j = c_j e^{-x} e^{iθ} + O(e^{-x}/x)` with all derivatives
(Step 5 of Section 11.4). -/
theorem coeff_Bser_jump_mem (hM : M.Gap) (hp0 : p.MeanZero) (j : ℕ) :
    PowerSeries.coeff j (mapP (lapPlus.Bser M p (Ejump M p)))
        - PowerSeries.coeff j (mapM (lapMinus.Bser M p (Ejump M p))) - mainB M p j ∈ I1 := by
  set D := DxR isOpen_RHP
  set Zp := mapP (lapPlus.Zser M)
  set Zm := mapM (lapMinus.Zser M)
  set Bp := mapP (lapPlus.Btser M p (Ejump M p))
  set Bm := mapM (lapMinus.Btser M p (Ejump M p))
  have hsplit : tshift D Zp Bp = tshift D Zp (Bp - Bm) + tshift D Zp Bm := by
    rw [← tshift_add, sub_add_cancel]
  have hΔ : ∀ k, PowerSeries.coeff k (Bp - Bm) ∈ JE := fun k => by
    rw [map_sub]
    exact coeff_Btser_jump_mem_JE p hM k
  have h1 := coeff_tshift_sub_self_mem D AR I1 JE JE_DxR AR_mul_JE (coeff_mapP_Zser_mem hM) hΔ j
  have h2 := coeff_tshift_sub_tshift_mem D AR IS AR_DxR AR_mul_IS (coeff_mapP_Zser_mem hM)
    (coeff_mapM_Zser_mem hM) (coeff_Zser_jump_mem hM) (coeff_mapM_Btser_mem p hM hp0 (Ejump M p)) j
  have h3 := coeff_Btser_jump_mem p hM j
  rw [mapP_Bser, mapM_Bser, hsplit, map_add]
  have e : PowerSeries.coeff j (tshift D Zp (Bp - Bm)) + PowerSeries.coeff j (tshift D Zp Bm)
        - PowerSeries.coeff j (tshift D Zm Bm) - mainB M p j
      = (PowerSeries.coeff j (tshift D Zp (Bp - Bm)) - PowerSeries.coeff j (Bp - Bm))
        + (PowerSeries.coeff j Bp - PowerSeries.coeff j Bm - mainB M p j)
        + (PowerSeries.coeff j (tshift D Zp Bm) - PowerSeries.coeff j (tshift D Zm Bm)) := by
    rw [map_sub]
    ring
  rw [e]
  exact I1.add_mem (I1.add_mem h1 (IS_le_I1 h3)) (IS_le_I1 h2)

theorem DxR_mainB (M p : TrigPoly) (j : ℕ) : DxR isOpen_RHP (mainB M p j) = -mainB M p j := by
  rw [mainB, DxR_single, Derivation.map_smul, dHol_expC, smul_neg, single_neg]

/-- **The jump of `∂ₓB_j`** on the half-line. -/
theorem DxR_Bser_jump_mem (hM : M.Gap) (hp0 : p.MeanZero) (j : ℕ) :
    resP (DxR lapPlus.isOpen (PowerSeries.coeff j (lapPlus.Bser M p (Ejump M p))))
        - resM (DxR lapMinus.isOpen (PowerSeries.coeff j (lapMinus.Bser M p (Ejump M p))))
        + mainB M p j ∈ I1 := by
  have h := I1_DxR _ (coeff_Bser_jump_mem p hM hp0 j)
  rw [map_sub, map_sub, DxR_mainB, sub_neg_eq_add, coeff_mapP, coeff_mapM, ← DxR_resP,
    ← DxR_resM] at h
  exact h

end JumpB

end Separatrix.Laplace
