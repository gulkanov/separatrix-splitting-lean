module

public import Separatrix.Dynamics.FourierTransport
public import Separatrix.Dynamics.Lemma72Item5
public import Separatrix.Dynamics.Lemma82Core
public import Separatrix.Dynamics.TwoFourier
public import Separatrix.Dynamics.OsgoodN

/-!
# Equations (7.7) and (7.8) for two angles

Section 7.2. The end of Lemma 7.2, item 5: the passage from the transport equation in the
straightened coordinates, `-i ∂_y X + (1 - iW₀') ω · ∂_β X = S̃`, to the Fourier coefficients in
both angles.

* `fcoeff2_eq`: `c_k(F)` for two angles as an iterated coefficient; `cK F k = c_k(F)` for a function
  on `ℂ × ℂ`.
* `continuous_fcoeff_snd`, `fcoeff2_add`, `fcoeff2_const_mul`.
* `fcoeff2_fst`, `fcoeff2_snd`: `c_k(∂_j F) = i k_j c_k(F)`.
* `hasDerivAt_cK_transport`: **equation (7.7)**: if `∂_y X = c(y) ω · ∂_β X + s(y, β)`, then
  `X_k' = i (k · ω) c(y) X_k + s_k`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory
open scoped Real Interval

/-- The Fourier coefficient `c_k(F)` of a function on `ℂ × ℂ`, `2π`-periodic in both angles. -/
def cK (F : ℂ × ℂ → ℂ) (k : ℤ × ℤ) : ℂ := fcoeff2 (fun w₁ w₂ => F (w₁, w₂)) k

/-- `c_k(F)` as an iterated coefficient. -/
theorem fcoeff2_eq (F : ℂ → ℂ → ℂ) (k : ℤ × ℤ) :
    fcoeff2 F k = fcoeff (fun w₂ => fcoeff (fun w₁ => F w₁ w₂) k.1) k.2 := by
  unfold fcoeff2 fcoeff
  rw [pow_two, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  change (2 * π : ℂ)⁻¹ * (∫ x : ℝ in (0)..(2 * π), F x y * cexp (-(I * (k.1 * x + k.2 * y))))
    = (2 * π : ℂ)⁻¹ * (∫ x : ℝ in (0)..(2 * π), F x y * cexp (-(I * k.1 * x)))
      * cexp (-(I * k.2 * y))
  rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  change F x y * cexp (-(I * (k.1 * x + k.2 * y)))
    = F x y * cexp (-(I * k.1 * x)) * cexp (-(I * k.2 * y))
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The inner coefficient is continuous in the second angle. -/
theorem continuous_fcoeff_snd {F : ℂ × ℂ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F (p.1, p.2))
    (k : ℤ) : Continuous fun x₂ : ℝ => fcoeff (fun w₁ => F (w₁, x₂)) k := by
  unfold fcoeff
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₂ : ℝ) (x : ℝ) => F (x, x₂) * cexp (-(I * k * x))) ?_ _ _)
  have h1 : Continuous fun p : ℝ × ℝ => F (p.2, p.1) := hF.comp continuous_swap
  have h2 : Continuous fun p : ℝ × ℝ => cexp (-(I * k * (p.2 : ℂ))) := by fun_prop
  exact h1.mul h2

theorem continuous_slice_fst {F : ℂ × ℂ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F (p.1, p.2))
    (x₂ : ℝ) : Continuous fun x : ℝ => (fun w₁ => F (w₁, x₂)) x := by
  have h1 : Continuous fun x : ℝ => ((x, x₂) : ℝ × ℝ) := by fun_prop
  exact hF.comp h1

theorem cK_add {F G : ℂ × ℂ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F (p.1, p.2))
    (hG : Continuous fun p : ℝ × ℝ => G (p.1, p.2)) (k : ℤ × ℤ) :
    cK (fun β => F β + G β) k = cK F k + cK G k := by
  unfold cK
  rw [fcoeff2_eq, fcoeff2_eq, fcoeff2_eq,
    ← fcoeff_add (continuous_fcoeff_snd hF k.1) (continuous_fcoeff_snd hG k.1)]
  unfold fcoeff
  congr 1
  refine intervalIntegral.integral_congr fun x₂ _ => ?_
  have h1 := fcoeff_add (F := fun w₁ => F (w₁, x₂)) (G := fun w₁ => G (w₁, x₂))
    (continuous_slice_fst hF x₂) (continuous_slice_fst hG x₂) k.1
  unfold fcoeff at h1
  simp only
  rw [h1]

theorem cK_const_mul (c : ℂ) (F : ℂ × ℂ → ℂ) (k : ℤ × ℤ) :
    cK (fun β => c * F β) k = c * cK F k := by
  unfold cK
  rw [fcoeff2_eq, fcoeff2_eq, ← fcoeff_const_mul]
  congr 1
  funext w₂
  exact fcoeff_const_mul c _ k.1

/-- `c_k(F)` depends only on the values at the real angles. -/
theorem cK_congr {F G : ℂ × ℂ → ℂ} (h : ∀ x : ℝ × ℝ, F (x.1, x.2) = G (x.1, x.2)) (k : ℤ × ℤ) :
    cK F k = cK G k := by
  unfold cK fcoeff2
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  rw [h (x, y)]

/-- `|c_k(F)| ≤ M` if `|F| ≤ M` at the real angles. -/
theorem norm_cK_le {F : ℂ × ℂ → ℂ} {M : ℝ} (hF : Continuous fun p : ℝ × ℝ => F (p.1, p.2))
    (hM : ∀ x : ℝ × ℝ, ‖F (x.1, x.2)‖ ≤ M) (k : ℤ × ℤ) : ‖cK F k‖ ≤ M := by
  unfold cK
  rw [fcoeff2_eq]
  exact norm_fcoeff_le_of_real (continuous_fcoeff_snd hF k.1) (fun x₂ =>
    norm_fcoeff_le_of_real (continuous_slice_fst hF x₂) (fun x => hM (x, x₂)) k.1) k.2

/-- The points with real angles lie in `𝕋²_r`. -/
theorem real_mem_polyStrip {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ) :
    ((x.1 : ℂ), (x.2 : ℂ)) ∈ polyStrip r := by
  constructor <;> simp [hr]

/-- The derivative in a direction is continuous at the real angles. -/
theorem continuous_fderiv_real {F : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (polyStrip r)) (v : ℂ × ℂ) :
    Continuous fun x : ℝ × ℝ => fderiv ℂ F (x.1, x.2) v := by
  have h1 : ContinuousOn (fun β => fderiv ℂ F β v) (polyStrip r) := by
    have h2 := (analyticOnNhd_of_differentiableOn (isOpen_polyStrip r) hF).fderiv
    exact h2.continuousOn.clm_apply continuousOn_const
  exact h1.comp_continuous (by fun_prop) fun x => real_mem_polyStrip hr x

theorem continuous_real {F : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (polyStrip r)) : Continuous fun x : ℝ × ℝ => F (x.1, x.2) :=
  hF.continuousOn.comp_continuous (by fun_prop) fun x => real_mem_polyStrip hr x

/-- **Integration by parts in the slow angle**: `c_k(∂₁F) = i k₁ c_k(F)`. -/
theorem cK_fst {F : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hF : DifferentiableOn ℂ F (polyStrip r))
    (hper : ∀ β ∈ polyStrip r, F (β.1 + 2 * π, β.2) = F β) (k : ℤ × ℤ) :
    cK (fun β => fderiv ℂ F β (1, 0)) k = I * k.1 * cK F k := by
  unfold cK
  rw [fcoeff2_eq, fcoeff2_eq, ← fcoeff_const_mul]
  unfold fcoeff
  congr 1
  refine intervalIntegral.integral_congr fun x₂ _ => ?_
  have h1 := fcoeff_deriv_of_periodic (F := fun w₁ => F (w₁, x₂))
    (F' := fun w₁ => fderiv ℂ F (w₁, x₂) (1, 0)) (fun x => ?_)
    (continuous_slice_fst (F := fun β => fderiv ℂ F β (1, 0)) (continuous_fderiv_real hr hF _) x₂)
    ?_ k.1
  · unfold fcoeff at h1
    simp only
    rw [h1]
  · have h2 : HasFDerivAt F (fderiv ℂ F ((x : ℂ), (x₂ : ℂ))) ((x : ℂ), (x₂ : ℂ)) :=
      (hF.differentiableAt ((isOpen_polyStrip r).mem_nhds
        (real_mem_polyStrip hr (x, x₂)))).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => ((t : ℂ), (x₂ : ℂ))) ((1 : ℂ), (0 : ℂ)) x :=
      ((hasDerivAt_id x).ofReal_comp).prodMk (hasDerivAt_const x _)
    exact (h2.restrictScalars ℝ).comp_hasDerivAt x h3
  · have h2 := hper _ (real_mem_polyStrip hr (0, x₂))
    simpa using h2

/-- **Integration by parts in the fast angle**: `c_k(∂₂F) = i k₂ c_k(F)`. -/
theorem cK_snd {F : ℂ × ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hF : DifferentiableOn ℂ F (polyStrip r))
    (hper : ∀ β ∈ polyStrip r, F (β.1, β.2 + 2 * π) = F β)
    (hM : ∀ x : ℝ × ℝ, ‖fderiv ℂ F (x.1, x.2) (0, 1)‖ ≤ M) (k : ℤ × ℤ) :
    cK (fun β => fderiv ℂ F β (0, 1)) k = I * k.2 * cK F k := by
  unfold cK
  rw [fcoeff2_eq, fcoeff2_eq]
  refine fcoeff_deriv_of_periodic (F := fun w₂ => fcoeff (fun w₁ => F (w₁, w₂)) k.1)
    (F' := fun w₂ => fcoeff (fun w₁ => fderiv ℂ F (w₁, w₂) (0, 1)) k.1) (fun x₂ => ?_)
    (continuous_fcoeff_snd (F := fun β => fderiv ℂ F β (0, 1)) (continuous_fderiv_real hr hF _) k.1)
    ?_ k.2
  · refine hasDerivAt_fcoeff_param (G := fun (x₂ : ℝ) w₁ => F (w₁, x₂))
      (G' := fun (x₂ : ℝ) w₁ => fderiv ℂ F (w₁, x₂) (0, 1)) (C := M) one_pos (fun t _ x => ?_)
      (fun t _ x => hM (x, t)) (fun t _ => continuous_slice_fst (continuous_real hr hF) t)
      (continuous_slice_fst (F := fun β => fderiv ℂ F β (0, 1)) (continuous_fderiv_real hr hF _) x₂)
      k.1
    have h2 : HasFDerivAt F (fderiv ℂ F ((x : ℂ), (t : ℂ))) ((x : ℂ), (t : ℂ)) :=
      (hF.differentiableAt ((isOpen_polyStrip r).mem_nhds
        (real_mem_polyStrip hr (x, t)))).hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => ((x : ℂ), (s : ℂ))) ((0 : ℂ), (1 : ℂ)) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_id t).ofReal_comp)
    exact (h2.restrictScalars ℝ).comp_hasDerivAt t h3
  · unfold fcoeff
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 := hper _ (real_mem_polyStrip hr (x, 0))
    simp only [Complex.ofReal_zero, zero_add] at h2
    simp only
    rw [show ((2 * π : ℝ) : ℂ) = 2 * π by push_cast; ring, h2, Complex.ofReal_zero]

/-- **Equation (7.7) for two angles.** Let `X(y, ·)`, `y ∈ (y₁, y₂)`, be holomorphic on `𝕋²_r`,
bounded by `M` and `2π`-periodic in each angle, `|c(y)| ≤ M_c`, `s(y, ·)` continuous and bounded by
`M_s` at the real angles, and let `∂_y X = c(y) ω · ∂_β X + s(y, β)` at the real angles. Then
`(c_k(X))' = c(y) i (k · ω) c_k(X) + c_k(s)`. -/
theorem hasDerivAt_cK_transport {X : ℝ → ℂ × ℂ → ℂ} {c : ℝ → ℂ} {s : ℝ → ℂ × ℂ → ℂ} {ω : ℂ × ℂ}
    {y₁ y₂ r M Mc Ms : ℝ} (hr : 0 < r)
    (hX : ∀ y ∈ Ioo y₁ y₂, DifferentiableOn ℂ (X y) (polyStrip r))
    (hper1 : ∀ y ∈ Ioo y₁ y₂, ∀ β ∈ polyStrip r, X y (β.1 + 2 * π, β.2) = X y β)
    (hper2 : ∀ y ∈ Ioo y₁ y₂, ∀ β ∈ polyStrip r, X y (β.1, β.2 + 2 * π) = X y β)
    (hM : ∀ y ∈ Ioo y₁ y₂, ∀ β ∈ polyStrip r, ‖X y β‖ ≤ M)
    (hc : ∀ y ∈ Ioo y₁ y₂, ‖c y‖ ≤ Mc)
    (hs : ∀ y ∈ Ioo y₁ y₂, Continuous fun x : ℝ × ℝ => s y (x.1, x.2))
    (hsM : ∀ y ∈ Ioo y₁ y₂, ∀ x : ℝ × ℝ, ‖s y (x.1, x.2)‖ ≤ Ms)
    (hd : ∀ y ∈ Ioo y₁ y₂, ∀ x : ℝ × ℝ, HasDerivAt (fun y' => X y' (x.1, x.2))
      (c y * fderiv ℂ (X y) (x.1, x.2) ω + s y (x.1, x.2)) y)
    {y : ℝ} (hy : y ∈ Ioo y₁ y₂) (k : ℤ × ℤ) :
    HasDerivAt (fun y => cK (X y) k)
      (c y * (I * (k.1 * ω.1 + k.2 * ω.2)) * cK (X y) k + cK (s y) k) y := by
  have hMc : 0 ≤ Mc := (norm_nonneg _).trans (hc y hy)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy _ (real_mem_polyStrip hr (0, 0)))
  have hball : ∀ y' ∈ Ioo y₁ y₂, ∃ δ > 0, ball y' δ ⊆ Ioo y₁ y₂ := fun y' hy' =>
    Metric.isOpen_iff.mp isOpen_Ioo y' hy'
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ → ℂ × ℂ → ℂ, G' = fun y β => c y * fderiv ℂ (X y) β ω + s y β :=
    ⟨_, rfl⟩
  have hsplit : ∀ y β, fderiv ℂ (X y) β ω
      = ω.1 * fderiv ℂ (X y) β (1, 0) + ω.2 * fderiv ℂ (X y) β (0, 1) := by
    intro y β
    have e : ω = ω.1 • ((1 : ℂ), (0 : ℂ)) + ω.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the bound of the derivative at the real angles
  have hder : ∀ y' ∈ Ioo y₁ y₂, ∀ x : ℝ × ℝ, ‖fderiv ℂ (X y') (x.1, x.2) (1, 0)‖ ≤ M / (r / 2 / 2) ∧
      ‖fderiv ℂ (X y') (x.1, x.2) (0, 1)‖ ≤ M / (r / 2 / 2) := by
    intro y' hy' x
    exact norm_dir2_le (by positivity) (analyticOnNhd_of_differentiableOn (isOpen_polyStrip r)
      (hX y' hy')) (hM y' hy') (real_mem_polyStrip (by linarith) x)
  obtain ⟨C, hC⟩ : ∃ C, C = Mc * (‖ω.1‖ * (M / (r / 2 / 2)) + ‖ω.2‖ * (M / (r / 2 / 2))) + Ms :=
    ⟨_, rfl⟩
  have hG'b : ∀ y' ∈ Ioo y₁ y₂, ∀ x : ℝ × ℝ, ‖G' y' (x.1, x.2)‖ ≤ C := by
    intro y' hy' x
    obtain ⟨h1, h2⟩ := hder y' hy' x
    rw [hG', hC]
    simp only
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hsM y' hy' x))
    rw [norm_mul]
    refine mul_le_mul (hc y' hy') ?_ (norm_nonneg _) hMc
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hG'c : ∀ y' ∈ Ioo y₁ y₂, Continuous fun x : ℝ × ℝ => G' y' (x.1, x.2) := by
    intro y' hy'
    rw [hG']
    exact (continuous_const.mul (continuous_fderiv_real hr (hX y' hy') ω)).add (hs y' hy')
  -- the inner coefficient
  have hin : ∀ y' ∈ Ioo y₁ y₂, ∀ x₂ : ℝ, HasDerivAt (fun y => fcoeff (fun w₁ => X y (w₁, x₂)) k.1)
      (fcoeff (fun w₁ => G' y' (w₁, x₂)) k.1) y' := by
    intro y' hy' x₂
    obtain ⟨δ, hδ0, hδ⟩ := hball y' hy'
    refine hasDerivAt_fcoeff_param (G := fun y w₁ => X y (w₁, x₂)) (G' := fun y w₁ => G' y (w₁, x₂))
      (C := C) hδ0 (fun t ht x => ?_) (fun t ht x => hG'b t (hδ ht) (x, x₂))
      (fun t ht => continuous_slice_fst (continuous_real hr (hX t (hδ ht))) x₂)
      (continuous_slice_fst (hG'c y' hy') x₂) k.1
    rw [hG']
    exact hd t (hδ ht) (x, x₂)
  -- the outer coefficient
  have hout : HasDerivAt (fun y => cK (X y) k) (cK (G' y) k) y := by
    obtain ⟨δ, hδ0, hδ⟩ := hball y hy
    unfold cK
    simp only [fcoeff2_eq]
    exact hasDerivAt_fcoeff_param (G := fun y w₂ => fcoeff (fun w₁ => X y (w₁, w₂)) k.1)
      (G' := fun y w₂ => fcoeff (fun w₁ => G' y (w₁, w₂)) k.1) (C := C) hδ0
      (fun t ht x₂ => hin t (hδ ht) x₂)
      (fun t ht x₂ => norm_fcoeff_le_of_real (continuous_slice_fst (hG'c t (hδ ht)) x₂)
        (fun x => hG'b t (hδ ht) (x, x₂)) k.1)
      (fun t ht => continuous_fcoeff_snd (continuous_real hr (hX t (hδ ht))) k.1)
      (continuous_fcoeff_snd (hG'c y hy) k.1) k.2
  convert hout using 1
  have c1 := continuous_fderiv_real hr (hX y hy) (1, 0)
  have c2 := continuous_fderiv_real hr (hX y hy) (0, 1)
  have e1 : cK (fun β => fderiv ℂ (X y) β ω) k = I * (k.1 * ω.1 + k.2 * ω.2) * cK (X y) k := by
    have e2 : (fun β => fderiv ℂ (X y) β ω)
        = fun β => ω.1 * fderiv ℂ (X y) β (1, 0) + ω.2 * fderiv ℂ (X y) β (0, 1) :=
      funext fun β => hsplit y β
    rw [e2, cK_add (F := fun β => ω.1 * fderiv ℂ (X y) β (1, 0))
      (G := fun β => ω.2 * fderiv ℂ (X y) β (0, 1)) (continuous_const.mul c1)
      (continuous_const.mul c2), cK_const_mul, cK_const_mul, cK_fst hr (hX y hy) (hper1 y hy),
      cK_snd hr (hX y hy) (hper2 y hy) fun x => (hder y hy x).2]
    ring
  rw [hG', cK_add (F := fun β => c y * fderiv ℂ (X y) β ω)
    (continuous_const.mul (continuous_fderiv_real hr (hX y hy) ω)) (hs y hy), cK_const_mul, e1]
  ring

end Separatrix.Dynamics
