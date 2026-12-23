module

public import Separatrix.Dynamics.CylHarmonics
public import Separatrix.Dynamics.OsgoodN

/-!
# S7, part 2. The section `y = 0` of a cylinder as a function of `(b, θ)`

`G(b, θ) = g_b(0, θ)`, where `g_b` is the cylinder with the slow phase `b`.

* `s7_mem_NR`, `s7_mem_polyStrip`: the points `(iy + ζ, b + iνy, θ)` lie in the domain of `𝒟`.
* `s7_field_diff`: the field `E(iy + ζ, b + iνy, θ)` is holomorphic in `(b, ζ, θ)`.
* `s7_section`: **`G` is analytic at zero, `G(0, 0) = 0`, `|G_θ(0, 0)| ≤ Ch/κ`,
  `|G_b(0, 0)| ≤ C√h`**.
* `s7_stab`: `|G_θ(0, 0) - G⁰_θ(0, 0)| ≤ Ch(s + √h)` for the solution and the frozen solution.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- For `|y| ≤ a - 3κh`, `|ζ| < δ(y)/16` the point `iy + ζ` lies in `NR κ h`, and
`δ(iy + ζ) ≥ δ(y)/2`. -/
theorem s7_mem_NR {κ h y : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hy : |y| ≤ Yk κ h) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) (dy y / 16)) :
    (y : ℂ) * I + ζ ∈ NR κ h ∧ dy y / 2 ≤ dltU ((y : ℂ) * I + ζ) := by
  have hκh : 0 < κ * h := mul_pos hκ hh
  have h1 : 3 * (κ * h) ≤ dy y := by
    unfold dy
    unfold Yk at hy
    linarith
  rw [mem_ball_zero_iff] at hζ
  have hre : ((y : ℂ) * I + ζ).re = ζ.re := by simp
  have him : ((y : ℂ) * I + ζ).im = y + ζ.im := by simp
  have h2 : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
  have h3 : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
  have h4 : |y + ζ.im| ≤ |y| + |ζ.im| := abs_add_le _ _
  have h5 : 15 / 16 * dy y ≤ dltU ((y : ℂ) * I + ζ) := by
    unfold dltU
    rw [him]
    unfold dy at hζ ⊢
    linarith
  refine ⟨⟨by linarith, ?_⟩, by linarith⟩
  rw [hre]
  linarith

/-- For `|b| ≤ √h ≤ 49/100`, `|ν| ≤ Ah ≤ 1/4`, `|y| ≤ a` the angles `(b + iνy, θ)` lie in `𝕋²₁`. -/
theorem s7_mem_polyStrip {A κ h ν y : ℝ} (hκ : 0 < κ) (hh : 0 < h) (h1 : √h ≤ 49 / 100)
    (h2 : A * h ≤ 1 / 4) (hν : |ν| ≤ A * h) (hy : |y| ≤ Yk κ h) {b θ : ℂ} (hb : ‖b‖ ≤ √h)
    (hθ : θ ∈ strip (1 / 2)) : ((b + ν * y * I, θ) : ℂ × ℂ) ∈ polyStrip 1 := by
  have hκh : 0 < κ * h := mul_pos hκ hh
  have h3 : |y| ≤ 2 := by
    unfold Yk at hy
    linarith [aSing_lt_two]
  have h4 : |(b + ν * y * I).im| ≤ ‖b‖ + |ν| * |y| := by
    have e : (b + (ν : ℂ) * (y : ℂ) * I).im = b.im + ν * y := by
      rw [Complex.add_im, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
      simp
    rw [e, ← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add (Complex.abs_im_le_norm b) le_rfl)
  have h5 : |ν| * |y| ≤ 1 / 4 * 2 := mul_le_mul (hν.trans h2) h3 (abs_nonneg _) (by norm_num)
  have hθ' : |θ.im| < 1 / 2 := hθ
  exact ⟨by linarith, by linarith⟩

/-- **The field of the cylinders is holomorphic in `(b, ζ, θ)`** for `|b| < √h`. -/
theorem s7_field_diff {K : ℂ × ℂ → ℂ} {A κ h ν B B' : ℝ} {F : ℂ × ℂ × ℂ → ℂ} (hh : 0 < h)
    (hκ : 1 ≤ κ) (h1 : √h ≤ 49 / 100) (h2 : A * h ≤ 1 / 4) (hν : |ν| ≤ A * h)
    (hK : ∀ α, K (-α) = K α)
    (hF : Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F) {y : ℝ} (hy : |y| ≤ Yk κ h) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => fieldOf F ν p.1 y p.2.1 p.2.2)
      (ball (0 : ℂ) (√h) ×ˢ (ball (0 : ℂ) (dy y / 16) ×ˢ strip (1 / 2))) := by
  intro p hp
  have hκ0 : 0 < κ := by linarith
  have h3 := (s7_mem_NR hκ0 hh hy hp.2.1).1
  have h4 := s7_mem_polyStrip hκ0 hh h1 h2 hν hy (mem_ball_zero_iff.mp hp.1).le hp.2.2
  have h5 := (DD_transport hh hκ hK hF (p := ((y : ℂ) * I + p.2.1, p.1 + ν * y * I, p.2.2))
    h3 h4).2.2.2.1
  refine DifferentiableAt.differentiableWithinAt ?_
  exact DifferentiableAt.comp (g := Esym F)
    (f := fun p : ℂ × ℂ × ℂ => (((y : ℂ) * I + p.2.1, p.1 + ν * y * I, p.2.2) : ℂ × ℂ × ℂ)) p
    h5.differentiableAt (by fun_prop)

/-- `E(-p) = E(p)`. -/
theorem s7_Esym_neg (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : Esym F (-p) = Esym F p := by
  unfold Esym
  rw [neg_neg, add_comm]

/-- `𝒟(-p) = 𝒟(p)`. -/
theorem s7_DD_neg (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : DD F (-p) = DD F p := by
  unfold DD
  rw [neg_neg, add_comm]

/-- The field of the cylinder with the slow phase `b = 0` is even. -/
theorem s7_field_even (F : ℂ × ℂ × ℂ → ℂ) (ν y : ℝ) (ζ θ : ℂ) :
    fieldOf F ν 0 (-y) (-ζ) (-θ) = fieldOf F ν 0 y ζ θ := by
  unfold fieldOf
  rw [← s7_Esym_neg F]
  congr 1
  ext
  · simp
    ring
  · simp
  · simp

/-- The disc `|θ| ≤ 1/4` lies in the strip `|Im θ| < 1/2`. -/
theorem s7_closedBall_strip {θ : ℂ} (hθ : θ ∈ closedBall (0 : ℂ) (1 / 4)) : θ ∈ strip (1 / 2) := by
  rw [mem_closedBall_zero_iff] at hθ
  have h1 := Complex.abs_im_le_norm θ
  change |θ.im| < 1 / 2
  linarith

/-- **The section `y = 0` of the cylinders**: `G(b, θ) = g_b(0, θ)` is analytic at zero,
`G(0, 0) = 0`, `|G_θ(0, 0)| ≤ Ch/κ`, `|G_b(0, 0)| ≤ C√h`. The constants depend only on `A`. -/
theorem s7_section {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ C : ℝ, 1 ≤ κ₂ ∧ 0 < C ∧ ∀ κ h ν : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → 3 * κ * h ≤ 1 →
      √h ≤ 49 / 100 → A * h ≤ 1 / 4 → |ν| ≤ A * h →
      ∀ (K : ℂ × ℂ → ℂ) (B B' : ℝ) (F : ℂ × ℂ × ℂ → ℂ), (∀ α, K (-α) = K α) →
        Two.IsSol K (ν, 1 / h) (Two.Drho (κ * h)) 1 B B' F →
        (∀ b : ℂ, ‖b‖ ≤ √h → CylField (2 * A) (Yk κ h) h (fieldOf F ν b)) →
        AnalyticAt ℂ (fun q : ℂ × ℂ => gC F κ h ν q.1 0 q.2) 0 ∧ gC F κ h ν 0 0 0 = 0 ∧
          ‖deriv (fun θ => gC F κ h ν 0 0 θ) 0‖ ≤ C * h / κ ∧
          ‖deriv (fun b => gC F κ h ν b 0 0) 0‖ ≤ C * √h := by
  obtain ⟨k₁, C, hk₁, hC, hprops⟩ := cylSol_props (A := 2 * A) (by positivity)
  obtain ⟨k₂, hk₂, hodd⟩ := cylSol_odd (A := 2 * A) (by positivity)
  obtain ⟨k₃, hk₃, hparam⟩ := cylSol_param (A := 2 * A) (by positivity)
  refine ⟨max k₁ (max k₂ k₃), 2 * C, hk₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro κ h ν hκ hh hh1 hκh hs hAh hν K B B' F hK hF hfld
  have hκ₁ : k₁ ≤ κ := (le_max_left _ _).trans hκ
  have hκ₂ : k₂ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ₃ : k₃ ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hκ1 : 1 ≤ κ := hk₁.trans hκ₁
  have hκ0 : 0 < κ := by linarith
  have hsq : 0 < √h := Real.sqrt_pos.mpr hh
  have hY : |(0 : ℝ)| ≤ aSing - 3 * κ * h := by
    rw [abs_zero]
    linarith [one_le_aSing]
  have h0s : (0 : ℂ) ∈ strip (1 / 2) := by
    change |(0 : ℂ).im| < 1 / 2
    simp
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (√h) := mem_ball_self hsq
  have hcyl : ∀ b : ℂ, ‖b‖ ≤ √h → IsCyl (C * h) h (aSing - 3 * κ * h) (fieldOf F ν b)
      (gC F κ h ν b) := fun b hb =>
    (hprops (3 * κ) h (by linarith) hh hh1 hκh _ (hfld b hb)).1
  -- the joint holomorphy
  have hdiff : DifferentiableOn ℂ (fun q : ℂ × ℂ => gC F κ h ν q.1 0 q.2)
      (ball (0 : ℂ) (√h) ×ˢ strip (1 / 2)) :=
    hparam (3 * κ) h (by linarith) hh hh1 hκh (ball (0 : ℂ) (√h)) isOpen_ball
      (fun b => fieldOf F ν b) (fun b hb => hfld b (mem_ball_zero_iff.mp hb).le)
      (fun y hy => s7_field_diff hh hκ1 hs hAh hν hK hF hy) 0 hY
  have hopen : IsOpen (ball (0 : ℂ) (√h) ×ˢ strip (1 / 2)) :=
    isOpen_ball.prod (isOpen_strip (1 / 2))
  refine ⟨analyticOnNhd_of_differentiableOn hopen hdiff 0 ⟨h0b, h0s⟩, ?_, ?_, ?_⟩
  · have h1 := hodd (3 * κ) h (by linarith) hh hh1 hκh (fieldOf F ν 0)
      (hfld 0 (by rw [norm_zero]; exact hsq.le)) (fun y _ ζ _ θ _ => s7_field_even F ν y ζ θ) 0 hY
      0 h0s
    rw [neg_zero, neg_zero] at h1
    change gC F κ h ν 0 0 0 = -gC F κ h ν 0 0 0 at h1
    linear_combination (1 / 2 : ℂ) * h1
  · have h0 : ‖(0 : ℂ)‖ ≤ √h := by rw [norm_zero]; exact hsq.le
    have h1 := (hprops (3 * κ) h (by linarith) hh hh1 hκh _ (hfld 0 h0)).2.2 0 hY
    obtain ⟨m, hm⟩ : ∃ m, m = fcoeff (cylSol h (aSing - 3 * κ * h) (fieldOf F ν 0) 0) 0 :=
      ⟨_, rfl⟩
    rw [← hm] at h1
    have h2 : DifferentiableOn ℂ (gC F κ h ν 0 0) (strip (1 / 2)) := (hcyl 0 h0).holo 0 hY
    have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun θ => gC F κ h ν 0 0 θ - m) (c := 0) (R := 1 / 4) (C := C * h / (3 * κ))
      (by norm_num) ((h2.sub_const m).diffContOnCl_ball fun θ hθ => s7_closedBall_strip hθ)
      (fun θ hθ => h1 θ (s7_closedBall_strip (sphere_subset_closedBall hθ)))
    rw [deriv_sub_const] at h3
    refine h3.trans ?_
    have e : C * h / (3 * κ) / (1 / 4) = 4 / 3 * (C * h / κ) := by
      field_simp
    have h4 : 0 ≤ C * h / κ := by positivity
    rw [e, show 2 * C * h / κ = 2 * (C * h / κ) by ring]
    linarith
  · have h1 : DifferentiableOn ℂ (fun b => gC F κ h ν b 0 0) (ball (0 : ℂ) (√h)) := by
      intro b hb
      have h2 := hdiff.differentiableAt (hopen.mem_nhds (x := (b, 0)) ⟨hb, h0s⟩)
      exact (DifferentiableAt.comp (g := fun q : ℂ × ℂ => gC F κ h ν q.1 0 q.2)
        (f := fun b : ℂ => ((b, 0) : ℂ × ℂ)) b h2 (by fun_prop)).differentiableWithinAt
    have hsub : closedBall (0 : ℂ) (√h / 2) ⊆ ball 0 (√h) := closedBall_subset_ball (by linarith)
    have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun b => gC F κ h ν b 0 0) (c := 0) (R := √h / 2) (C := C * h) (by positivity)
      (h1.diffContOnCl_ball hsub) (fun b hb => (hcyl b
        (mem_ball_zero_iff.mp (hsub (sphere_subset_closedBall hb))).le).bound 0 hY 0 h0s)
    refine h3.trans (le_of_eq ?_)
    have e : √h * √h = h := Real.mul_self_sqrt hh.le
    rw [div_eq_iff (by positivity)]
    linear_combination -C * e

/-- **Stability of `G_θ(0, 0)`**: for the solution and the frozen solution of `CylInput` the
derivatives differ by `Ch(s + √h)`. -/
theorem s7_stab {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ C : ℝ, 1 ≤ κ₂ ∧ 0 < C ∧ ∀ κ h ν s : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → 3 * κ * h ≤ 1 →
      0 ≤ s → ∀ F F₀ : ℂ → ℂ × ℂ × ℂ → ℂ, CylInput A κ s h ν F F₀ → ∀ z ∈ ball (0 : ℂ) 1,
        CylField (2 * A) (Yk κ h) h (fieldOf (F z) ν 0) →
        CylField (2 * A) (Yk κ h) h (fieldOf (F₀ z) ν 0) →
          ‖deriv (fun θ => gC (F z) κ h ν 0 0 θ) 0 - deriv (fun θ => gC (F₀ z) κ h ν 0 0 θ) 0‖
            ≤ C * h * (s + √h) := by
  obtain ⟨k₁, C₁, hk₁, hC₁, hprops⟩ := cylSol_props (A := 2 * A) (by positivity)
  obtain ⟨k₂, C, hk₂, hC, hstab⟩ := cylSol_stab (A := 2 * A) (by positivity)
  refine ⟨max k₁ k₂, 8 * C * A, hk₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro κ h ν s hκ hh hh1 hκh hs F F₀ H z hz hf hf₀
  have hκ₁ : k₁ ≤ κ := (le_max_left _ _).trans hκ
  have hκ₂ : k₂ ≤ κ := (le_max_right _ _).trans hκ
  have hκ1 : 1 ≤ κ := hk₁.trans hκ₁
  have hκ0 : 0 < κ := by linarith
  have hY : |(0 : ℝ)| ≤ aSing - 3 * κ * h := by
    rw [abs_zero]
    linarith [one_le_aSing]
  have hκh0 : 0 < κ * h := mul_pos hκ0 hh
  -- the difference of the fields
  have hdiff : ∀ y : ℝ, |y| ≤ aSing - 3 * κ * h → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16),
      ∀ θ ∈ strip (1 / 2), ‖fieldOf (F z) ν 0 y ζ θ - fieldOf (F₀ z) ν 0 y ζ θ‖
        ≤ h * (A * s + 2 * A * (h / dy y)) := by
    intro y hy ζ hζ θ hθ
    obtain ⟨h1, h2⟩ := s7_mem_NR hκ0 hh hy hζ
    have hdy : 0 < dy y := by
      unfold dy
      linarith
    have h3 : ‖(0 : ℂ) + ν * y * I‖ ≤ 2 * |ν| := by
      rw [zero_add, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [aSing_lt_two]) (abs_nonneg _)
    refine (H.cmpE z hz _ h1 _ θ h3 hθ).trans ?_
    have h4 : h / dltU ((y : ℂ) * I + ζ) ≤ 2 * (h / dy y) := by
      calc h / dltU ((y : ℂ) * I + ζ) ≤ h / (dy y / 2) := by gcongr
        _ = 2 * (h / dy y) := by field_simp
    calc A * h * (s + h / dltU ((y : ℂ) * I + ζ)) ≤ A * h * (s + 2 * (h / dy y)) := by gcongr
      _ = h * (A * s + 2 * A * (h / dy y)) := by ring
  have h1 := hstab (3 * κ) h (by linarith) hh hh1 hκh _ _ hf hf₀ (A * s) (2 * A) (by positivity)
    (by positivity) hdiff 0 hY
  have h2 : DifferentiableOn ℂ (gC (F z) κ h ν 0 0) (strip (1 / 2)) :=
    (hprops (3 * κ) h (by linarith) hh hh1 hκh _ hf).1.holo 0 hY
  have h2' : DifferentiableOn ℂ (gC (F₀ z) κ h ν 0 0) (strip (1 / 2)) :=
    (hprops (3 * κ) h (by linarith) hh hh1 hκh _ hf₀).1.holo 0 hY
  have hnh : strip (1 / 2) ∈ 𝓝 (0 : ℂ) := (isOpen_strip (1 / 2)).mem_nhds (by
    change |(0 : ℂ).im| < 1 / 2
    simp)
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (f := fun θ => gC (F z) κ h ν 0 0 θ - gC (F₀ z) κ h ν 0 0 θ) (c := 0) (R := 1 / 4)
    (C := C * h * (A * s + 2 * A * √h)) (by norm_num)
    ((h2.sub h2').diffContOnCl_ball fun θ hθ => s7_closedBall_strip hθ)
    (fun θ hθ => h1 θ (s7_closedBall_strip (sphere_subset_closedBall hθ)))
  rw [deriv_fun_sub (h2.differentiableAt hnh) (h2'.differentiableAt hnh)] at h3
  refine h3.trans ?_
  have h4 : 0 ≤ C * h * A * s := by positivity
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [h4]

end Separatrix.Dynamics.Cyl
